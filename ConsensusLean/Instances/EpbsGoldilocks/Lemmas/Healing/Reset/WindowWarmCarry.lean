module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowFastVotes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.AcceptTime
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SuccessorCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- A viable witness held in an earlier honest cast's call store reaches the receiving
voter before freeze, even in the immediate successor slot. Relay the witness block itself:
the earlier ballot need not name it. -/
theorem viableWitness_stored_before_cast_freeze {g z lo hi : Time} {M : Nat} {top : Prop}
    {J W : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hn : NetService r g z)
    (hW : FrameWindow r lo hi M top J)
    {a b : HeadVote (Fintype.card V)} {i j p : Nat} (ha : EmittedAt r a i) (hb : EmittedAt r b j)
    (hab : a.slot < b.slot) (hg : g ≤ slotStart r a.slot) (hjz : evtTime r j ≤ z)
    (hil : lo ≤ evtTime r i) (hih : evtTime r i ≤ hi)
    (hjl : lo ≤ evtTime r j) (hjh : evtTime r j ≤ hi)
    (hp : p < (eventLog r (r.2.key a.signer) i).length)
    (hWi : W ∈ (fgBeforeCall r (r.2.key a.signer) i p).tree)
    (hV : (fgBeforeCall r (r.2.key a.signer) i p).IsViable W) :
    LineHeight r lo hi M top J W ∧ W.slot < b.slot ∧
      ∃ k ≤ j, W ∈ (Reads.atCut r (r.2.key b.signer) k).node.fg.tree ∧
        r.2.cutTime k < 4 * r.1.ΔAC * (b.slot - 1 : Nat) + 3 * r.1.ΔAC := by
  have hv := hh.1.1
  obtain ⟨qa, hqa, hqa', hha⟩ := emittedAt_iff.mp ha
  obtain ⟨qb, hqb, hqb', hhb⟩ := emittedAt_iff.mp hb
  have hia := (head_cast_sends hv hqa hqa').2.1 ▸ hha
  have hjb := (head_cast_sends hv hqb hqb').2.1 ▸ hhb
  obtain ⟨q, _, _, hq, _, _, _⟩ := cast_call_store hv hqb hqb'
  have hqL := (List.getElem?_eq_some_iff.mp hq).1
  have hq0 : 0 < (eventLog r (r.2.key b.signer) j).length := by omega
  have hF := floor_anc_of_frameWindow hW hh.1 hp hq0 hia hjb hil hih hjl hjh hWi hV
    (horizon_faults_below_intersection hh.2.2.2.1.1)
  have htime := (emittedAt_time hv ha).2
  have hWs := slotStart_le_of_held hv (isCall_of_log_index hp).1 hWi
  have hΔ := r.1.ΔAC_pos
  have hnonneg : 0 ≤ 4 * r.1.ΔAC := by positivity
  have hslot : W.slot ≤ a.slot := by
    by_contra! h
    have h' : (a.slot : Int) + 1 ≤ W.slot := by exact_mod_cast h
    have hm := mul_le_mul_of_nonneg_left h' hnonneg
    rw [mul_add, mul_one] at hm
    change evtTime r i ≤ _ at htime
    linarith only [hWs, hm, htime, hΔ]
  refine ⟨lineHeight_of_viable hW hh.1 hp hia hil hih hWi hV, hslot.trans_lt hab, ?_⟩
  have hgb : g ≤ 4 * r.1.ΔAC * (b.slot - 1 : Nat) := hg.trans
    (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (by omega)) hnonneg)
  exact line_stored_before_cast_freeze hv hn hjb hjz hqb hqb' hgb hab
    ⟨_, i + 1, emittedAt_lt_length hv ha, hia,
      (fgBeforeCall_tree_bounds _ i p).2 hWi, htime⟩ (by simpa [fgBeforeCall] using hF)

/-- The counted cast supplies a viable descendant of the lock. Its pre-freeze
receipt places the older PENDING line in the receiving cast's walk domain. -/
theorem confWalkDomainPending_writtenAny_warm {g z lo hi : Time} {M σ : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hn : NetService r g z)
    (hzH : z ≤ r.2.horizon) (hW : FrameWindow r lo hi M top J)
    (hCH : CommitteeHonestHalf r σ) (hσ1 : 1 ≤ σ) (hgσ : g ≤ slotStart r (σ - 1))
    (hlo : lo ≤ slotStart r σ) (hzhi : z ≤ hi) : ConfWalkDomainPending r z (WrittenAny r σ z) := by
  rw [confWalkDomainPending_iff]
  intro l n hl P hP hPr b j hb hbz hlb _ _ q hq hqb aq dq hd x hFx hxP
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  have hmono : Monotone (slotStart r) := fun _ _ h =>
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (by positivity)
  obtain ⟨-, a, i, hin, ha, hal, -, habove, _⟩ :=
    writtenAny_counted hv hnc hn hzH hh.2.2 hCH hσ1 hgσ hl
  obtain ⟨R, hR, hRr, T, hT, hTr, hRT⟩ := ballotAbove_iff.mp habove
  have hcoh := honestBlocks_coherent hh.1
  obtain rfl : R = P := hcoh.1 hR hP (hRr.trans hPr.symm)
  obtain ⟨qa, hqa, hqa', hha⟩ := emittedAt_iff.mp ha
  obtain ⟨qb, hqb', hqbe, hhb⟩ := emittedAt_iff.mp hb
  have hia := (head_cast_sends hv hqa hqa').2.1 ▸ hha
  have hjb := (head_cast_sends hv hqb' hqbe).2.1 ▸ hhb
  have hσa : σ ≤ a.slot := hal ▸ hl.2.1
  have hσb : σ ≤ b.slot := by omega
  have hil := hlo.trans ((hmono hσa).trans (emittedAt_time hv ha).1)
  have hjl := hlo.trans ((hmono hσb).trans (emittedAt_time hv hb).1)
  have hih : evtTime r i ≤ hi :=
    ((cutTime_le hv (by omega) hl.2.2.1).trans hl.2.2.2).trans hzhi
  have hjh : evtTime r j ≤ hi := hbz.trans hzhi
  have hmargin := horizon_faults_below_intersection hh.2.2.2.1.1
  obtain ⟨p, hp, W, hWi, hWV, hTW⟩ :=
    emitted_target_viable_descendant hW hh.1 ha hia hil hih hmargin hT hTr
  obtain ⟨hHeight, hWs, k, hkj, hWk, hkt⟩ := viableWitness_stored_before_cast_freeze
    hh hn hW ha hb (by omega) (hgσ.trans (hmono (by omega))) hbz hil hih hjl hjh hp hWi hWV
  obtain ⟨p', hp', hfr, hV⟩ := fgAtCast_of_frameWindow hv hW hh.1 hHeight hmargin hq hqb hjb hjl hjh
  have hWst := (fgBeforeCall_tree_bounds _ j p').1 (Family.fg_blocks_mono hv _ hkj hWk)
  have hWfr : ∃ B ∈ q.frame.tree, B.root = W.root := by
    rw [hfr]
    exact ⟨eraseBlock W, ⟨W, ⟨hWst, (hV hWst).2.2.1⟩, rfl⟩, rfl⟩
  obtain ⟨-, -, -, -, -, _, hFmem, _⟩ := castFrame_facts hv hq hqb
  have hProot : ∃ B ∈ q.frame.tree, B.root = l.target.root := by
    rcases (hFx.trans hxP).cases_tail with he | ⟨_, _, B, hB, -, ht⟩
    · exact ⟨_, hFmem, congrArg Node.root he.symm⟩
    · rcases ht with ⟨-, hr, -⟩ | ⟨-, X, hX, hr, -⟩
      · exact ⟨B, hB, hr.symm⟩
      · exact ⟨X, hX, hr⟩
  have hPW := runExtends_pending_of_anc (honestChildBinds hv hnc) hP (hRT.trans hTW) .pending
  rw [hPr] at hPW
  have hjlen := emittedAt_lt_length hv hb
  have hPW' := runExtends_in_cast hv hnc hq hqb hjlen hjb hPW hProot hWfr
  obtain ⟨A, hA⟩ := castState_of_tally hv hq hqb
  obtain ⟨⟨-, hBlocks, hEnv, hObs⟩, -, -, -, -, -, hWalk, -⟩ := castState_iff.mp hA
  have hdw : (AC.walk (Family.params (Reads.atCut r (r.2.key b.signer) j)) A q.frame q.time
      false).1.tallies.head?.bind Tally.walkDomain = some (aq, dq) := by
    unfold WalkInput at hWalk; rw [hWalk]; exact hd
  obtain ⟨-, hfreeze, -⟩ := cast_times hv hq hqb (by omega)
  exact slowCarry_domain_of_frameWindow hh.1 hW hHeight hmargin hq hqb hjb hjl hjh
    hkj hWk (by omega) hWs hBlocks hEnv hObs (by rw [hfreeze]; exact hkt) aq dq hdw x hFx
    (hxP.trans hPW')

/-- A warm served frame window supplies fast-lock carry without an early seed. -/
theorem windowFastCarry_of_window_warm {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} : WindowFastCarry r g b s₀ N M top J := by
  sorry

/-- An older fast lock in the warm part of a served frame window lies on the proposal's
beacon line, without assuming an early seed. -/
theorem olderFastBeaconCarry_of_window_warm {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hn : NetService r g b)
    (hb : b ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {k : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r k Q)
    (hwarm : s₀ + 2 * ep.k ≤ Q.slot) (hQN : Q.slot ≤ N) : OlderFastBeaconCarry r Q := by
  sorry

end Consensus.EpbsGoldilocks

end
