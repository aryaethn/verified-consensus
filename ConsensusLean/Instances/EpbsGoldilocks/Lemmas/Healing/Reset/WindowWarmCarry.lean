module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowFastVotes
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EffTarget
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RefinedAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastLockOrigin
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusNoSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.AcceptTime
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.WindowStatusCarry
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

/-- A live older caster lock has a label inside the held slow source's saved window.
The warm margin places that label after GST, so the two writing reads can be compared
using service alone. -/
theorem heldSlow_comparable_with_prefloor_castLock {g z : Time} {s₀ n j : Nat}
    (hh : HealthyRun r g) (hn : NetService r g z) (hg : g ≤ slotStart r s₀)
    {v : V} {l old : Lock} (hnL : n ≤ r.2.events.length)
    (hvL : r.2.point.HonestAt v (r.2.cutTime n))
    (hl : l ∈ (Reads.atCut r v n).node.ac.locks) (hf : l.fast = false)
    (hwarm : s₀ + ep.k ≤ l.slot)
    {a : HeadVote (Fintype.card V)} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hla : l.slot < a.slot)
    (hold : old ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.locks)
    (hs : old.slot ≤ l.slot) (hLive : a.slot ≤ old.expiry) :
    NodesComparable r l.target old.target := by
  have hv := hh.1.1
  have hj := emittedAt_lt_length hv ha
  obtain ⟨q, hq, hqa, hqh⟩ := emittedAt_iff.mp ha
  have hHon : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (j + 1)) := by
    change r.2.point.HonestAt _ (evtTime r j)
    rwa [(head_cast_sends hv hq hqa).2.1]
  have hHon' : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime j) :=
    fun h => hHon (r.2.point.faultyAt_mono (cutTime_le hv (Nat.le_succ j) hj) h)
  have hExp : old.expiry ≤ old.slot + ep.k := Family.lockExpiry_atCut r _ j old hold
  obtain ⟨_, _, _, _, hRead, hPath⟩ :=
    slowLock_window_reads hv hnL hvL hl hf (s := old.slot) (by omega) hs
  obtain ⟨_, _, _, _, hWrite, -⟩ := lock_writer_atCut hv hj.le hHon' hold
  have hΔ := r.1.ΔAC_pos
  have hnonneg : 0 ≤ 4 * r.1.ΔAC := by positivity
  have hgo : g ≤ slotStart r old.slot := hg.trans
    (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (by omega)) hnonneg)
  have hgap : (old.slot : Int) + 1 ≤ a.slot := by
    exact_mod_cast (show old.slot + 1 ≤ a.slot by omega)
  have ht := mul_le_mul_of_nonneg_left hgap hnonneg
  rw [mul_add, mul_one] at ht
  have hz := (emittedAt_time hv ha).1.trans hjz
  exact olderLock_comparable_of_savedRead hv hh.1.2 hn hWrite hRead hPath hgo (by linarith)

/-- At the first successor of a written fast lock, the frozen writer's half-cover
clips the older labels in the actual unlock to the source's refined line. -/
theorem writtenFast_first_unlock_comparable {g z : Time} {σ n j : Nat}
    (hh : HealthyRun r g) (hn : NetService r g z) (hzH : z ≤ r.2.horizon)
    (hCH : CommitteeHonestHalf r σ) (hg : g ≤ slotStart r σ)
    {l : Lock} (hl : WrittenLock r σ z l n)
    {a : HeadVote (Fintype.card V)} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hs : a.slot = l.slot + 1)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = l.target.root)
    {B : Beacon (Fintype.card V)} (hB : B ∈ q.frame.tree) (hBr : B.root = P.root)
    (hF : Extends q.frame ⟨q.frame.F.root, .pending⟩ l.target) :
    let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
    ∀ old ∈ (AC.unlock sp A q.frame q.time (AC.views sp A q.frame q.time false)
        (sp.slot q.time - 1)).locks, old.slot < sp.slot q.time - 1 →
      Extends q.frame old.target l.target ∨ Extends q.frame l.target old.target := by
  intro sp old hold hOld
  have hv := hh.1.1
  obtain ⟨⟨v, i, p, x, hW, hFW⟩, hf, hσl, hnl, hnz⟩ := hl
  have hΔ := r.1.ΔAC_pos
  have hgl : g ≤ slotStart r l.slot := hg.trans
    (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hσl) (by positivity))
  obtain ⟨S, hcount, hS, -⟩ := first_transfer_cover_of_service hv hh.1.2 hn hzH hCH hg hσl
    hnl hnz hW hFW hf (restarts_le_of_healthy hv hh.2.2 hgl v i) hP hPr ha hjz hs
    hq hqa hqh hA hB hBr
  obtain ⟨-, -, -, -, -, hRoot, -, -⟩ := castFrame_facts hv hq hqa
  exact (AC.unlock_comparable_of_opposed hRoot hF S hcount
    (fun k hk => (hS k hk).imp_right fun h => h.imp_right fun ⟨c, _, hck, hcs, hlc⟩ =>
      ⟨c, hcs, hck, hlc⟩) hold hOld).symm

/-- After the first successor, the preceding committee's honest votes supply the
unlock cover at the refined target, using only carry to earlier events. -/
theorem later_unlock_comparable {g z : Time} {σ m j : Nat}
    (hh : HealthyRun r g) (hn : NetService r g z) (hzH : z ≤ r.2.horizon)
    (hCH : CommitteeHonestHalf r σ) (hg : g ≤ slotStart r σ) (hm : σ ≤ m)
    {a : HeadVote (Fintype.card V)} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hs : m + 1 < a.slot)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    {x : Node} {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = x.root)
    {B : Beacon (Fintype.card V)} (hB : B ∈ q.frame.tree) (hBr : B.root = P.root)
    (hF : Extends q.frame ⟨q.frame.F.root, .pending⟩ x)
    (hprior : ∀ c i, i < j → EmittedAt r c i → m < c.slot →
      BallotAbove r x.root c ∧ RunExtends r x c.target) :
    let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
    ∀ old ∈ (AC.unlock sp A q.frame q.time (AC.views sp A q.frame q.time false)
        (sp.slot q.time - 1)).locks, old.slot < sp.slot q.time - 1 →
      Extends q.frame old.target x ∨ Extends q.frame x old.target := by
  classical
  intro sp old hold hOld
  have hv := hh.1.1
  have hj := emittedAt_lt_length hv ha
  have hhon : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (j + 1)) := by
    change r.2.point.HonestAt _ (evtTime r j)
    rwa [(head_cast_sends hv hq hqa).2.1]
  have hΔ := r.1.ΔAC_pos
  have hmono : Monotone (slotStart r) := fun _ _ hab =>
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hab) (by positivity)
  have hg' := hg.trans (hmono (show σ ≤ a.slot - 1 - 1 by omega))
  have hga := hg.trans (hmono (show σ ≤ a.slot - 1 by omega))
  have hRH := headRelay_iff.mp (headRelay_of_netService hv hn) a j ha (by omega) hga hjz
  have hRR := resolvedRelay_iff.mp (resolvedRelay_of_netService hv hh.1.2 hn)
    a j ha (by omega) hga hjz
  have hat := (emittedAt_time hv ha).1
  have hstep : (a.slot : Int) = ((a.slot - 1 : Nat) : Int) + 1 := by omega
  rw [hstep, mul_add, mul_one] at hat
  have hprev : 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC ≤ z := by linarith
  let T := r.2.sel (.c1 (a.slot - 1))
  let H := T.filter fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon
  have hhalf := committeeHonestHalf_iff.mp hCH (a.slot - 1) (by omega)
    (show slotStart r (a.slot - 1) ≤ r.2.horizon from by
      unfold slotStart
      linarith)
  have hcard : T.card = min (Fintype.card V) ep.headSeats := by
    have h := (show r.2.ExecutionValid from hv).selValid (.c1 (a.slot - 1))
    exact h.trans (min_comm _ _)
  have hsplit := Finset.card_filter_add_card_filter_not (s := T)
    (fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon)
  have hc : sp.committeeSize ≤ 2 * H.card := by
    change min (Fintype.card V) ep.headSeats ≤ 2 * H.card
    change H.card + (T.filter fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card =
      T.card at hsplit
    have hf : 2 * (T.filter fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card <
        min (Fintype.card V) ep.headSeats := by convert hhalf
    omega
  obtain ⟨-, -, -, -, -, hInj, _, -⟩ := castFrame_facts hv hq hqa
  refine (AC.unlock_comparable_of_opposed hInj hF H hc (fun k hk => ?_) hold hOld).symm
  obtain ⟨hkT, hkh⟩ := Finset.mem_filter.mp hk
  obtain ⟨c, i, hci, hck, hcs⟩ := honest_seat_casts hv hzH hh.2.2.2.1.2
    (a.slot - 1) (by omega) hg' hprev k hkT hkh
  have hip : i < j := by
    by_contra! h
    exact (emittedAt_time_lt hv hci ha (by omega)).not_ge
      (cutTime_le hv (by omega) (emittedAt_lt_length hv hci))
  obtain ⟨hheld, hsup, hline⟩ := seat_cover_floor hv hh.1.2 ha hq hqa hqh hA hP hB hBr hPr
    (fun c' i' hi' hc' hs' => (hprior c' i' hi' hc' hs').1) hRH hRR hci hcs (by omega)
    (hck ▸ hkh)
  have hroot := root_of_extends ⟨B, hB, rfl⟩ hline
  have hcx := runExtends_in_cast hv hh.1.2 hq hqa hj hhon
    (hprior c i hip hci (by omega)).2 ⟨B, hB, hBr.trans hPr⟩ hroot
  exact ⟨Finset.mem_image.mpr ⟨c, hheld, hck⟩, Or.inr ⟨c, hsup, hck, hcx⟩⟩

/-- Beacon ancestry supplies PENDING carry to the ballot, regardless of its target status. -/
theorem ballotAbove_pending (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {root : Nat} {b : HeadVote (Fintype.card V)}
    (hb : BallotAbove r root b) : RunExtends r ⟨root, .pending⟩ b.target := by
  obtain ⟨R, hR, hRr, T, _, hTr, hRT⟩ := ballotAbove_iff.mp hb
  have h := runExtends_pending_of_anc (honestChildBinds hv hnc) hR hRT b.target.status
  rwa [hRr, hTr] at h

/-- After the first successor, earlier beacon carry suffices to clip older labels
for the PENDING anchor. -/
theorem later_unlock_comparable_pending {g z : Time} {σ m j : Nat}
    (hh : HealthyRun r g) (hn : NetService r g z) (hzH : z ≤ r.2.horizon)
    (hCH : CommitteeHonestHalf r σ) (hg : g ≤ slotStart r σ) (hm : σ ≤ m)
    {a : HeadVote (Fintype.card V)} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hs : m + 1 < a.slot)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r)
    {B : Beacon (Fintype.card V)} (hB : B ∈ q.frame.tree) (hBr : B.root = P.root)
    (hF : Extends q.frame ⟨q.frame.F.root, .pending⟩ ⟨P.root, .pending⟩)
    (hprior : ∀ c i, i < j → EmittedAt r c i → m < c.slot → BallotAbove r P.root c) :
    let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
    ∀ old ∈ (AC.unlock sp A q.frame q.time (AC.views sp A q.frame q.time false)
        (sp.slot q.time - 1)).locks, old.slot < sp.slot q.time - 1 →
      Extends q.frame old.target ⟨P.root, .pending⟩ ∨
        Extends q.frame ⟨P.root, .pending⟩ old.target :=
  later_unlock_comparable hh hn hzH hCH hg hm ha hjz hs hq hqa hqh hA hP rfl hB hBr hF
    (fun c i hi hc hcs => ⟨hprior c i hi hc hcs, ballotAbove_pending hh.1.1 hh.1.2
      (hprior c i hi hc hcs)⟩)

/-- Compare the recorded anchor using clipping below the batch and provenance at
or above it. For the latter labels the unlock retains the live target. -/
theorem walk_anchor_comparable_of_clipping {sp : Goldilocks.AC.ACParams}
    {q : Tally sp.n} {A : State sp.n} (hA : WalkInput sp q false A)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) q.frame.tree)
    {a x : Node} {d : Node → Prop} (hd : q.walkDomain = some (a, d))
    (hF : Extends q.frame ⟨q.frame.F.root, .pending⟩ x)
    (hclip : ∀ l ∈ (AC.unlock sp A q.frame q.time (AC.views sp A q.frame q.time false)
        (sp.slot q.time - 1)).locks, l.slot < sp.slot q.time - 1 →
      Extends q.frame l.target x ∨ Extends q.frame x l.target)
    (hkeep : ∀ l ∈ A.locks, sp.slot q.time - 1 ≤ l.slot → sp.slot q.time ≤ l.expiry →
      (∃ B ∈ q.frame.tree, B.root = l.target.root) →
      Extends q.frame l.target x ∨ Extends q.frame x l.target) :
    Extends q.frame a x ∨ Extends q.frame x a := by
  rw [walkInput_anchor hA hd]
  apply Or.symm
  refine AC.anchor_comparable hF fun l hl => ?_
  obtain ⟨l₁, hl₁, -, -, -, -, -, -, hx₁⟩ := AC.mem_live hl
  refine comparable_of_extends hRoot (Or.symm ?_) hx₁
  by_cases hs : l₁.slot < sp.slot q.time - 1
  · exact hclip l₁ hl₁ hs
  · obtain ⟨l₀, hl₀, hs₀, -, -, hk, -⟩ := AC.unlock_locks hl₁
    obtain rfl := hk (by omega)
    obtain ⟨l₂, hl₂, he, hr, hslot, -, -, -, hpath⟩ := AC.mem_live hl₀
    exact (comparable_of_extends hRoot (hkeep l₂ hl₂ (by omega) he hr).symm hpath).symm

/-- A retained label with a writer in the preceding slot is comparable with the
PENDING source: the writer's earlier counted ballot, or same-slot writer comparison,
supplies the comparison. Regular writers cannot have this recent a label. -/
private theorem retained_pending_comparable_of_older_writer {g z : Time} {σ n j : Nat}
    (hh : HealthyRun r g) (hn : NetService r g z) (hzH : z ≤ r.2.horizon)
    (hCH : CommitteeHonestHalf r σ) (hσ1 : 1 ≤ σ) (hgσ : g ≤ slotStart r (σ - 1))
    {l old : Lock} (hl : WrittenAny r σ z l n)
    {a : HeadVote (Fintype.card V)} (ha : EmittedAt r a j) (hjz : evtTime r j ≤ z)
    (hla : l.slot < a.slot) (hold : old.slot + 1 = a.slot)
    {i : Nat} {p : Tally (Fintype.card V)} {x : Node}
    (hw : WrittenBy r old (j + 1) (r.2.key a.signer) i p x)
    (hgap : p.kind = .regular → old.slot + 2 ≤ a.slot)
    (hfast : p.kind = .optimistic → old.fast = true)
    (hprior : ∀ c k, k < j → EmittedAt r c k → l.slot < c.slot → BallotAbove r l.target.root c) :
    NodesComparable r ⟨l.target.root, .pending⟩ old.target := by
  have hv := hh.1.1
  have hnc := hh.1.2
  have hnreg : p.kind ≠ .regular := fun hp => by have := hgap hp; omega
  have hσl := hl.2.1
  have hw' : WrittenAny r σ z old (j + 1) :=
    ⟨⟨_, i, p, x, hw, hfast, fastWriter_iff.mpr fun hp => (hnreg hp).elim⟩,
      by omega, emittedAt_lt_length hv ha, hjz⟩
  have hΔ := r.1.ΔAC_pos
  have hnonneg : (0 : Time) ≤ 4 * r.1.ΔAC := by positivity
  rcases Nat.lt_or_eq_of_le (show l.slot ≤ old.slot by omega) with hs | hs
  · obtain ⟨-, b, k, -, hb, hbs, hExt, -, -⟩ :=
      writtenAny_counted hv hnc hn hzH hh.2.2 hCH hσ1 hgσ hw'
    have hkj : k < j := by
      by_contra! h
      exact (emittedAt_time_lt hv hb ha (by omega)).not_ge
        (cutTime_le hv (by omega) (emittedAt_lt_length hv hb))
    exact nodesComparable_of_common hv hnc (ballotAbove_pending hv hnc
      (hprior b k hkj hb (by omega))) hExt
  · have hgσ' : g ≤ slotStart r σ := hgσ.trans
      (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (Nat.sub_le σ 1)) hnonneg)
    have hsz : slotStart r l.slot + 3 * r.1.ΔAC ≤ z := by
      have ht := (emittedAt_time hv ha).1
      have ha' : (a.slot : Int) = (l.slot : Int) + 1 := by omega
      rw [ha', mul_add, mul_one] at ht
      change slotStart r l.slot + 4 * r.1.ΔAC ≤ evtTime r j at ht
      linarith only [ht, hjz, hΔ]
    obtain ⟨P, hP, hPr⟩ := (writtenAny_counted hv hnc hn hzH hh.2.2 hCH hσ1 hgσ hl).1
    have hP' : RunExtends r ⟨l.target.root, .pending⟩ l.target := by
      have h := runExtends_pending_of_anc (honestChildBinds hv hnc) hP (.refl : Anc _ P P)
        l.target.status
      rwa [hPr] at h
    rcases nodesComparable_iff.mp
        (writtenAny_sameSlot_nodes hv hnc hn hzH hCH hgσ' l n old (j + 1) hl hw' hs hsz) with h | h
    · exact nodesComparable_iff.mpr (Or.inl (runExtends_trans hP' h))
    · exact nodesComparable_of_common hv hnc hP' h

/-- Choose the actual walk input with its lock origins. Every retained label compares
with the source's PENDING prefix, using only earlier beacon carry and same-slot reads. -/
theorem walkInput_retained_pending_comparable {g z : Time} {σ n j : Nat}
    (hh : HealthyRun r g) (hn : NetService r g z) (hzH : z ≤ r.2.horizon)
    (hCH : CommitteeHonestHalf r σ) (hσ1 : 1 ≤ σ) (hgσ : g ≤ slotStart r (σ - 1))
    {l : Lock} (hl : WrittenAny r σ z l n) {a : HeadVote (Fintype.card V)}
    (ha : EmittedAt r a j) (hjz : evtTime r j ≤ z) (hla : l.slot < a.slot)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    (hroot : ∃ B ∈ q.frame.tree, B.root = l.target.root)
    (hprior : ∀ c i, i < j → EmittedAt r c i → l.slot < c.slot → BallotAbove r l.target.root c) :
    let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
    ∃ A, WalkInput sp q false A ∧ ∀ old ∈ A.locks, sp.slot q.time - 1 ≤ old.slot →
      (∃ B ∈ q.frame.tree, B.root = old.target.root) →
      Extends q.frame old.target ⟨l.target.root, .pending⟩ ∨
        Extends q.frame ⟨l.target.root, .pending⟩ old.target := by
  intro sp
  have hv := hh.1.1
  have hnc := hh.1.2
  have hj := emittedAt_lt_length hv ha
  have hHon : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (j + 1)) := by
    change r.2.point.HonestAt _ (evtTime r j)
    rwa [(head_cast_sends hv hq hqa).2.1]
  have hσl := hl.2.1
  have hhalf := committeeHonestHalf_iff.mp hCH a.slot (by omega)
    ((emittedAt_time hv ha).1.trans (hjz.trans hzH))
  obtain ⟨A, hA, hOrigins⟩ := walkInput_of_head_cast_lock_origins hv hq hqa hHon hhalf
  obtain ⟨_, hcast⟩ := castState_of_tally hv hq hqa
  have hslot : a.slot = sp.slot q.time := (castState_iff.mp hcast).2.2.1
  refine ⟨A, hA, fun old hold hkeep hOldRoot => ?_⟩
  rw [← hslot] at hkeep
  have hc : NodesComparable r ⟨l.target.root, .pending⟩ old.target := by
    rcases hOrigins old hold with ⟨b, i, hi, hb, hbs, hExt⟩ |
      ⟨hs, i, p, x, hw, hgap, hfast, -⟩
    · exact nodesComparable_of_common hv hnc (ballotAbove_pending hv hnc
        (hprior b i hi hb (by omega))) hExt
    · exact retained_pending_comparable_of_older_writer hh hn hzH hCH hσ1 hgσ hl
        ha hjz hla (by omega) hw hgap hfast hprior
  rcases nodesComparable_iff.mp hc with h | h
  · exact Or.inr (runExtends_in_cast hv hnc hq hqa hj hHon h hroot hOldRoot)
  · exact Or.inl (runExtends_in_cast hv hnc hq hqa hj hHon h hOldRoot hroot)

/-- Reuse the joint induction on sources projected to PENDING. Its earlier-event node
hypothesis then carries only PENDING prefixes; no terminal status step is needed. -/
theorem ballotAbove_writtenAny_of_pendingAnchor (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hn : NetService r g z)
    (hzH : z ≤ r.2.horizon)
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {σ : Nat} (hCH : CommitteeHonestHalf r σ) (hσ1 : 1 ≤ σ)
    (hgσ : g ≤ slotStart r (σ - 1))
    (hFG : FGAtCast r z (WrittenAny r σ z))
    (hDom : ConfWalkDomainPending r z (WrittenAny r σ z))
    (hAnc : ∀ l n, WrittenAny r σ z l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
      ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
      (∀ l' n', n' ≤ j → WrittenAny r σ z l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      (∀ l' n', n' ≤ j → WrittenAny r σ z l' n' → ∀ b j', j' < j → EmittedAt r b j' →
        l'.slot < b.slot → RunExtends r ⟨l'.target.root, .pending⟩ b.target) →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        ∀ aq dq, q.walkDomain = some (aq, dq) →
          Extends q.frame ⟨q.frame.F.root, .pending⟩ ⟨l.target.root, .pending⟩ →
          Extends q.frame aq ⟨l.target.root, .pending⟩ ∨
            Extends q.frame ⟨l.target.root, .pending⟩ aq) :
    ∀ l n, WrittenAny r σ z l n → ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z →
      l.slot < b.slot → BallotAbove r l.target.root b := by
  let pending (l : Lock) : Lock := { l with target := ⟨l.target.root, .pending⟩ }
  let Q : Lock → Nat → Prop := fun l n => ∃ L, WrittenAny r σ z L n ∧ pending L = l
  have hgσ' : g ≤ slotStart r σ := hgσ.trans
    (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (Nat.sub_le σ 1))
      (by have := r.1.ΔAC_pos; positivity))
  have hQg : ∀ l n, Q l n → g ≤ slotStart r l.slot := by
    rintro _ n ⟨L, hL, rfl⟩
    exact hgσ'.trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hL.2.1)
      (by have := r.1.ΔAC_pos; positivity))
  have hC : CountedBefore r Q := countedBefore_iff.mpr (by
    rintro _ n ⟨L, hL, rfl⟩
    obtain ⟨-, a, j, hj, ha, hs, -, hab, -⟩ := writtenAny_counted hv hnc hn hzH hH hCH hσ1 hgσ hL
    exact ⟨a, j, hj, ha, hs, hab⟩)
  have hS : SameSlotComparable r Q z := sameSlotComparable_iff.mpr (by
    rintro _ n₁ _ n₂ ⟨L₁, h₁, rfl⟩ ⟨L₂, h₂, rfl⟩ hs hz
    exact sameSlotComparable_iff.mp (writtenAny_sameSlot hv hnc hn hzH hH hCH hσ1 hgσ)
      L₁ n₁ L₂ n₂ h₁ h₂ hs hz)
  have fg : FGAtCast r z Q := fgAtCast_iff.mpr (by
    rintro _ n ⟨L, hL, rfl⟩ P hP hPr a j ha hjz hs hlines hprior
    exact fgAtCast_iff.mp hFG L n hL P hP hPr a j ha hjz hs
      (fun l i hi hl => hlines (pending l) i hi ⟨l, hl, rfl⟩) hprior)
  have dom : ConfWalkDomainPending r z Q := confWalkDomainPending_iff.mpr (by
    rintro _ n ⟨L, hL, rfl⟩ P hP hPr a j ha hjz hs hlines hprior
    exact confWalkDomainPending_iff.mp hDom L n hL P hP hPr a j ha hjz hs
      (fun l i hi hl => hlines (pending l) i hi ⟨l, hl, rfl⟩) hprior)
  have anc : ConfAnchorPendingNode r z Q := confAnchorPendingNode_iff.mpr (by
    rintro _ n ⟨L, hL, rfl⟩ P hP hPr a j ha hjz hs hlines hprior hnode
    exact hAnc L n hL P hP hPr a j ha hjz hs
      (fun l i hi hl => hlines (pending l) i hi ⟨l, hl, rfl⟩) hprior
      (fun l i hi hl => hnode (pending l) i hi ⟨l, hl, rfl⟩))
  have cover : MajorityCastCover r z Q := majorityCastCover_iff.mpr (by
    rintro _ n ⟨L, hL, rfl⟩ hg₀ P hP hPr a j ha hjz hs hlines hprior
    exact majorityCastCover_iff.mp (majorityCastCover_writtenAny hv hnc hn hzH hH hCH hgσ')
      L n hL hg₀ P hP hPr a j ha hjz hs (fun l i hi hl => hlines (pending l) i hi ⟨l, hl, rfl⟩)
      hprior)
  have hSt : StatusCarryStepIH r Q z := statusCarryStepIH_iff.mpr (by
    rintro _ n ⟨L, hL, rfl⟩ hst
    exact (hst rfl).elim)
  intro l n hl b j hb hjz hs
  exact (runExtends_of_joint_sourcesIH hv hnc (headRelay_of_netService hv hn) hC hQg hS
    (resolvedRelay_of_netService hv hnc hn) (lockLineSampled_of_netService hv hn Q)
    (lockCarryCoreNode_of_majorityCover_pending hv hnc fg dom anc cover) hSt
    (pending l) n ⟨l, hl, rfl⟩ b j hb hjz hs).1

/-- A chosen status in the recorded cast domain has a restricted viable witness.
It is either the source's own viable head or a viable head past its binding child. -/
theorem walkDomain_status_witness {sp : Goldilocks.AC.ACParams} {q : Tally sp.n}
    {A : State sp.n} (hA : WalkInput sp q false A) (hBound : BoundTree q.frame.tree)
    {aq x : Node} {dq : Node → Prop} (hd : q.walkDomain = some (aq, dq))
    (hx : dq x) (hst : x.status ≠ .pending) :
    ∃ W ∈ q.frame.tree, W ∈ q.frame.viableHeads ∧
      (W.root = x.root ∨ Extends q.frame x ⟨W.root, .pending⟩) := by
  classical
  have h := congrArg (fun l : List (Tally sp.n) => l.head?.bind Tally.walkDomain) hA
  change (AC.walk sp A q.frame q.time false).1.tallies.head?.bind Tally.walkDomain =
    q.walkDomain at h
  rw [hd] at h
  unfold AC.walk at h
  simp only [List.head?_cons, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  obtain ⟨⟨B, hB, hBr, hStatus⟩, -, -⟩ := hx
  let early := {B ∈ q.frame.tree | A.targetStamp ⟨B.root, .pending⟩ <
    Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
    ∃ C ∈ q.frame.tree, C.slot = sp.slot q.time ∧ q.frame.Anc B C}
  let S :=
    if false = true ∨ false = true ∨ q.frame.viableTree early = ∅ then q.frame.tree else early
  have hsub : S ⊆ q.frame.tree := by
    intro C hC
    dsimp only [S] at hC
    split at hC
    · exact hC
    · exact hC.1
  have hB' : B ∈ q.frame.viableTree S := hB
  have hBt := hsub hB'.1
  rcases (hStatus.resolve_left hst).2 with hV | ⟨C, hC, hbind⟩
  · exact ⟨B, hBt, hV, Or.inl hBr⟩
  · have hC' : C ∈ q.frame.viableTree S := hC
    obtain ⟨hCS, -, W, hWS, hWV, hCW⟩ := hC'
    refine ⟨W, hsub hWS, hWV, Or.inr ?_⟩
    have hstep : RefinedEdge q.frame x ⟨C.root, .pending⟩ :=
      ⟨B, hBt, hBr, Or.inr ⟨rfl, C, hsub hCS, rfl, hbind⟩⟩
    exact (Relation.ReflTransGen.single hstep).trans
      (extends_pending_of_anc_sub (fun _ hw => hw) hBound hCW)

/-- Lift a status witness from a recorded walk domain to the logged store of that cast. -/
theorem castDomain_status_witness (hv : (epbsSystem ep V).Valid r)
    {a : HeadVote (Fintype.card V)} {i : Nat} (ha : EmittedAt r a i)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) i)
    (hqa : q.emittedHead = some a) {aq x : Node} {dq : Node → Prop}
    (hd : q.walkDomain = some (aq, dq)) (hx : dq x) (hst : x.status ≠ .pending) :
    ∃ p, p < (eventLog r (r.2.key a.signer) i).length ∧
      let st := fgBeforeCall r (r.2.key a.signer) i p
      ∃ W ∈ st.tree, st.IsViable W ∧
        (W.root = x.root ∨ RunExtends r x ⟨W.root, .pending⟩) := by
  obtain ⟨p, e, _, he, _, _, hfr⟩ := cast_call_store hv hq hqa
  obtain ⟨st, hstFrame, hsub, _, _, _, _, _⟩ := castFrame_facts hv hq hqa
  have hb := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key a.signer) (i + 1))).2.1
  have hBound : BoundTree q.frame.tree := by
    rw [hstFrame]
    exact boundTree_erase (boundTree_iff.mpr fun C hC P hP =>
      boundTree_iff.mp hb C (hsub hC.1) P (hsub hP.1))
  obtain ⟨A, _, _, _, _, _, hWalk, _⟩ := walkInput_of_head_cast r hv hq hqa
  obtain ⟨W, _, hWV, hWx⟩ := walkDomain_status_witness (A := A) hWalk hBound hd hx hst
  rw [hfr] at hWV
  obtain ⟨W₀, hW₀, rfl⟩ := hWV
  refine ⟨p, (List.getElem?_eq_some_iff.mp he).1, W₀, hW₀.1, hW₀.2.2, ?_⟩
  rcases hWx with h | h
  · exact Or.inl h
  have hi := emittedAt_lt_length hv ha
  obtain ⟨q', hq', hqa', hhon⟩ := emittedAt_iff.mp ha
  obtain ⟨e', he', ht⟩ := cast_event r hv hq' hqa'
  have hCut : r.2.cutTime (i + 1) = q'.time := by
    simpa only [Model.Run.cutTime, he'] using ht
  exact Or.inr (runExtends_of_tally hv hi (hCut ▸ hhon) hq h)

/-- A supporter on a strict beacon descendant supplies a binding witness even if its
ballot was presented or retreated. Only the descendant beacon of the emitted target
matters; the original walk need not have chosen the source status at its own root. -/
theorem cast_binding_witness_of_strict_support {g lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hW : FrameWindow r lo hi M top J)
    {a : HeadVote (Fintype.card V)} {i : Nat} (ha : EmittedAt r a i)
    (hil : lo ≤ evtTime r i) (hih : evtTime r i ≤ hi) {x : Node}
    (hxa : RunExtends r x a.target) (hne : x.root ≠ a.target.root) :
    ∃ p, p < (eventLog r (r.2.key a.signer) i).length ∧
      let st := fgBeforeCall r (r.2.key a.signer) i p
      ∃ W ∈ st.tree, st.IsViable W ∧ RunExtends r x ⟨W.root, .pending⟩ := by
  have hv := hh.1.1
  obtain ⟨q, hq, hqa, hhon⟩ := emittedAt_iff.mp ha
  have hi := emittedAt_lt_length hv ha
  have hy := (head_cast_sends hv hq hqa).2.1 ▸ hhon
  obtain ⟨Q, hQ, hQr⟩ := emitted_target_held hv hq hqa
  obtain ⟨e, he, ht⟩ := cast_event r hv hq hqa
  have hCut : r.2.cutTime (i + 1) = q.time := by
    simpa only [Model.Run.cutTime, he] using ht
  have hQ' := store_subset_honestBlocks hv hi (hCut ▸ hhon) hQ
  obtain ⟨p, hp, W, hWt, hWV, hQW⟩ := emitted_target_viable_descendant hW hh.1 ha hy hil hih
    (horizon_faults_below_intersection hh.2.2.2.1.1) hQ' hQr
  have hap : RunExtends r x ⟨a.target.root, .pending⟩ := by
    obtain ⟨B, hB, h⟩ := runExtends_iff.mp hxa
    exact ⟨B, hB, extends_pending_of_root h hne⟩
  have hQWp := runExtends_pending_of_anc (honestChildBinds hv hh.1.2) hQ' hQW .pending
  rw [hQr] at hQWp
  exact ⟨p, hp, W, hWt, hWV, runExtends_trans hap hQWp⟩

/-- A kept EMPTY target has a viable witness in a cast of its slot. Use the actual chooser
when there is one. Otherwise, any honest counted supporter has a strictly later beacon
and supplies a binding witness. -/
theorem cast_witness_of_kept_empty {g lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hW : FrameWindow r lo hi M top J)
    {l : Lock} (hChosen : SupportersChoseTarget r l) (hst : l.target.status = .empty)
    {R : Beacon (Fintype.card V)} (hR : R ∈ HonestBlocks r) (hRr : R.root = l.target.root)
    {a : HeadVote (Fintype.card V)} {i : Nat} (ha : EmittedAt r a i) (has : a.slot = l.slot)
    (hxa : RunExtends r l.target a.target) (hil : lo ≤ evtTime r i) (hih : evtTime r i ≤ hi) :
    ∃ (c : HeadVote (Fintype.card V)) (j p : Nat), EmittedAt r c j ∧ c.slot = l.slot ∧
      p < (eventLog r (r.2.key c.signer) j).length ∧
      let st := fgBeforeCall r (r.2.key c.signer) j p
      ∃ W ∈ st.tree, st.IsViable W ∧
        ((W.root = l.target.root ∧ W.slot < l.slot) ∨ RunExtends r l.target ⟨W.root, .pending⟩) := by
  have hv := hh.1.1
  have hnp : l.target.status ≠ .pending := by rw [hst]; decide
  rcases (supportersChoseTarget_iff.mp hChosen) hst with ⟨y, j, q, c, aq, dq, he, hd, hx⟩ | hn
  · obtain ⟨hq, hqc, hhon, hcs, hct⟩ := exactTargetBallot_iff.mp he
    have hkey := emitted_signer_key hv hq hqc
    rw [← hkey] at hq hhon
    have hc := emittedAt_iff.mpr ⟨q, hq, hqc, hhon⟩
    obtain ⟨p, hp, W, hWt, hWV, hr | hb⟩ := castDomain_status_witness hv hc hq hqc hd hx hnp
    · have hy := (head_cast_sends hv hq hqc).2.1 ▸ hhon
      have hWH := fgBeforeCall_honestBlocks hv (emittedAt_lt_length hv hc) hy hWt
      have hShape := emitted_target_shape hv hh.1.2 hc hWH (hr.trans (congrArg Node.root hct).symm)
      have hWs := lt_of_le_of_ne hShape.1 fun heq => hnp (hct ▸ hShape.2 heq)
      exact ⟨c, j, p, hc, hcs, hp, W, hWt, hWV, Or.inl ⟨hr, hcs ▸ hWs⟩⟩
    · exact ⟨c, j, p, hc, hcs, hp, W, hWt, hWV, Or.inr hb⟩
  have hne : l.target.root ≠ a.target.root := by
    intro hr
    obtain ⟨F, _, h⟩ := runExtends_iff.mp hxa
    have hL : (⟨R.root, l.target.status⟩ : Node) = l.target := by rw [hRr]
    have hA : (⟨R.root, a.target.status⟩ : Node) = a.target := by rw [hRr, hr]
    have hstatus : l.target.status = a.target.status := by
      apply status_eq_of_extends_same (Φ := ⟨HonestBlocks r, F, ∅⟩)
        (honestBlocks_coherent hh.1).1 hR hnp
      rwa [hL, hA]
    have ht : a.target = l.target := by
      rw [← hA, ← hL, hstatus]
    obtain ⟨q, hq, hqa, hhon⟩ := emittedAt_iff.mp ha
    exact hn ⟨_, i, q, a, exactTargetBallot_iff.mpr ⟨hq, hqa, hhon, has, ht⟩⟩
  obtain ⟨p, hp, W, hWt, hWV, hWx⟩ := cast_binding_witness_of_strict_support hh hW ha hil hih hxa hne
  exact ⟨a, i, p, ha, has, hp, W, hWt, hWV, Or.inr hWx⟩

/-- A binding witness in a served window transports its status into a later cast's
recorded domain, including the immediate successor cast. -/
theorem castDomain_status_of_binding_witness {g z lo hi : Time} {M : Nat} {top : Prop}
    {J W : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hn : NetService r g z)
    (hW : FrameWindow r lo hi M top J)
    {a b : HeadVote (Fintype.card V)} {i j p : Nat} (ha : EmittedAt r a i) (hb : EmittedAt r b j)
    (hab : a.slot < b.slot) (hg : g ≤ slotStart r a.slot) (hjz : evtTime r j ≤ z)
    (hil : lo ≤ evtTime r i) (hih : evtTime r i ≤ hi)
    (hjl : lo ≤ evtTime r j) (hjh : evtTime r j ≤ hi)
    (hp : p < (eventLog r (r.2.key a.signer) i).length)
    (hWi : W ∈ (fgBeforeCall r (r.2.key a.signer) i p).tree)
    (hV : (fgBeforeCall r (r.2.key a.signer) i p).IsViable W)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key b.signer) j)
    (hqb : q.emittedHead = some b) {x : Node} (hx : ∃ P ∈ q.frame.tree, P.root = x.root)
    (hWx : RunExtends r x ⟨W.root, .pending⟩) {aq : Node} {dq : Node → Prop}
    (hd : q.walkDomain = some (aq, dq)) : dq x := by
  obtain ⟨hL, hWs, k, hkj, hWk, hk⟩ :=
    viableWitness_stored_before_cast_freeze hh hn hW ha hb hab hg hjz hil hih hjl hjh hp hWi hV
  obtain ⟨q', hq', hqb', hhon⟩ := emittedAt_iff.mp hb
  have hjb := (head_cast_sends hh.1.1 hq' hqb').2.1 ▸ hhon
  exact windowStatus_domain_below_seed hh.1 hW hL
    (horizon_faults_below_intersection hh.2.2.2.1.1) hq hqb hjb hjl hjh hkj hWk
    (by omega) hWs hx hWx hk aq dq hd

/-- A kept EMPTY target is in a later cast's recorded domain in a served window.
The source-slot time bounds cover the actual chooser, not just the counted supporter. -/
theorem castDomain_of_kept_empty {g z lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hn : NetService r g z)
    (hW : FrameWindow r lo hi M top J) {l : Lock} (hChosen : SupportersChoseTarget r l)
    (hst : l.target.status = .empty) {R : Beacon (Fintype.card V)} (hR : R ∈ HonestBlocks r)
    (hRr : R.root = l.target.root) {a b : HeadVote (Fintype.card V)} {i j : Nat}
    (ha : EmittedAt r a i) (has : a.slot = l.slot) (hxa : RunExtends r l.target a.target)
    (hb : EmittedAt r b j) (hab : l.slot < b.slot) (hg : g ≤ slotStart r l.slot)
    (hil : lo ≤ slotStart r l.slot) (hih : slotStart r l.slot + r.1.ΔAC ≤ hi)
    (hjz : evtTime r j ≤ z) (hjl : lo ≤ evtTime r j) (hjh : evtTime r j ≤ hi)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key b.signer) j)
    (hqb : q.emittedHead = some b) (hx : ∃ P ∈ q.frame.tree, P.root = l.target.root)
    {aq : Node} {dq : Node → Prop} (hd : q.walkDomain = some (aq, dq)) : dq l.target := by
  have hv := hh.1.1
  have bounds : ∀ {c k}, EmittedAt r c k → c.slot = l.slot → lo ≤ evtTime r k ∧ evtTime r k ≤ hi := by
    intro c k hc hcs
    have ht := emittedAt_time hv hc
    simpa only [hcs] using And.intro (hil.trans (hcs ▸ ht.1)) ((hcs ▸ ht.2).trans hih)
  have haTime := bounds ha has
  obtain ⟨c, k, p, hc, hcs, hp, W, hWt, hWV, hCase⟩ :=
    cast_witness_of_kept_empty hh hW hChosen hst hR hRr ha has hxa haTime.1 haTime.2
  have hcTime := bounds hc hcs
  have hcb : c.slot < b.slot := hcs ▸ hab
  rcases hCase with ⟨hr, hWs⟩ | hWx
  · obtain ⟨hL, _, t, htj, hWt', ht⟩ := viableWitness_stored_before_cast_freeze hh hn hW hc hb
      hcb (hcs ▸ hg) hjz hcTime.1 hcTime.2 hjl hjh hp hWt hWV
    obtain ⟨q', hq', hqb', hhon⟩ := emittedAt_iff.mp hb
    have hHon := (head_cast_sends hv hq' hqb').2.1 ▸ hhon
    obtain ⟨A, hA⟩ := castState_of_tally hv hq hqb
    obtain ⟨⟨-, hKeep, _, _⟩, -, -, -, -, -, hWalk, -⟩ := castState_iff.mp hA
    have hs : 0 < b.slot := by omega
    have hEq : (⟨W.root, .empty⟩ : Node) = l.target := by rw [hr, ← hst]
    rw [← hEq]
    refine windowStatus_domain_at_viableHead hh.1 hW hL
      (horizon_faults_below_intersection hh.2.2.2.1.1) hq hqb hHon hjl hjh htj hWt'
      hs (by omega) hKeep (status := .empty) ?_ (fun h => nomatch h) aq dq ?_
    · rw [(cast_times hv hq hqb hs).2.1]
      exact ht
    · unfold WalkInput at hWalk
      rwa [hWalk]
  · exact castDomain_status_of_binding_witness hh hn hW hc hb hcb (hcs ▸ hg) hjz
      hcTime.1 hcTime.2 hjl hjh hp hWt hWV hq hqb hx hWx hd

/-- Later honest ballots extend the fixed effective target of every written lock. -/
abbrev X1Eff (r : (epbsSystem ep V).Run) (σ : Nat) (z : Time) : Prop :=
  ∀ l n, WrittenAny r σ z l n → ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z →
    l.slot < a.slot → RunExtends r (effTarget r l) a.target

/-- The demoted case and genuine PENDING targets need only beacon ancestry. The status
step is used only when the effective target keeps a non-PENDING raw target. -/
theorem x1Eff_of_beacon_and_status (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {σ : Nat} {z : Time}
    (hBeacon : ∀ l n, WrittenAny r σ z l n → ∀ a j, EmittedAt r a j →
      r.2.cutTime (j + 1) ≤ z → l.slot < a.slot → BallotAbove r l.target.root a)
    (hStatus : ∀ l n, WrittenAny r σ z l n → SupportersChoseTarget r l →
      l.target.status ≠ .pending → ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z →
        l.slot < a.slot → RunExtends r l.target a.target) : X1Eff r σ z := by
  classical
  intro l n hl a j ha hjz hs
  have hp := ballotAbove_pending hv hnc (hBeacon l n hl a j ha hjz hs)
  by_cases hChosen : SupportersChoseTarget r l
  · rw [effTarget_eq_of_chosen hChosen]
    by_cases hst : l.target.status = .pending
    · rwa [← hst] at hp
    · exact hStatus l n hl hChosen hst a j ha hjz hs
  · rw [effTarget_def, ite_eq_right hChosen]
    exact hp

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
