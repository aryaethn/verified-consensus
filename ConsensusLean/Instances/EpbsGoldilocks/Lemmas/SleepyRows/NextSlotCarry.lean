module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SlottedConfirmation
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.CastRoot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The Sleepy next-slot carry of a held proposal

`SleepyReadInputs.nextSlotCarry`: when every honest HEAD of a ready, held proposal `B`'s slot
extends it and one exists, every honest HEAD of the next slot extends it. Strong induction on the
cast's event index, each cast by `nextSlot_cast_step`: the events and same-event confirmations
before the cast are compatible with `B` (older labels through `headExtends` at an honest HEAD of
`B`'s slot, `B`'s slot through its supporter, the next slot through an earlier cast), and the
predecessor committee's honest HEADs, all above `B`, are a strict majority of the cast view
(`nextSlot_view_certificate`, as `older_origin_view_certificate` with `B` for the origin). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

open Classical in
/-- **The successor cast view's honest majority above a held proposal**: when every honest HEAD
of `B`'s slot extends `B` and the cast frame's root is below `B`, the honest predecessor HEADs
are a strict majority of the slot-`(B.slot + 1)` cast view, each held once, supported and above
`B` in the cast frame. -/
theorem nextSlot_proposal_view_majority {r : (epbsSystem ep V).Run} (sleepy : SleepyRun r)
    (svc : ACServiceBefore r r.2.horizon) {B : Beacon (Fintype.card V)}
    (hpivot : ∀ a j, EmittedAt r a j → a.slot = B.slot → RunExtends r ⟨B.root, .pending⟩ a.target)
    {a : HeadVote (Fintype.card V)} {j : Nat} (has : a.slot = B.slot + 1)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j))
    (hF : RunExtends r ⟨q.frame.F.root, .pending⟩ ⟨B.root, .pending⟩) :
    ∃ H ⊆ q.heads.participants, q.heads.participants.card < 2 * H.card ∧
      ∀ k ∈ H, ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧
        Extends q.frame ⟨B.root, .pending⟩ c.target ∧ ∀ b ∈ q.heads.held, b.signer = k → b = c := by
  have hv := sleepy.1.1
  obtain ⟨hsend, htime, _, _⟩ := head_cast_sends hv hq hqa
  have ha := emittedAt_iff.mpr ⟨q, hq, hqa, htime.symm ▸ hy⟩
  have hFj := castFrame_root_above_cut sleepy.1 hsend.2.1 hy hq hqa
  have hsel := (show r.2.ExecutionValid from hv).selValid (.c1 (a.slot - 1))
  change (r.2.sel (.c1 (a.slot - 1))).card = min ep.headSeats (Fintype.card V) at hsel
  have hne : (r.2.sel (.c1 (a.slot - 1))).Nonempty := Finset.card_pos.mp (by
    rw [hsel]
    exact lt_min ep.headSeats_pos (Fintype.card_pos_iff.mpr ⟨r.2.key a.signer⟩))
  have onLine {c i} (hc : EmittedAt r c i) (hcs : c.slot = a.slot - 1) :
      RunExtends r ⟨B.root, .pending⟩ c.target :=
    hpivot c i hc (by omega)
  have hjh : evtTime r j ≤ r.2.horizon :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon
      (j + 1) hsend.2.1
  have target {c i} (hc : EmittedAt r c i) (hcs : c.slot = a.slot - 1) :=
    cast_predecessor_target_stamp sleepy.1 svc hq hqa hy hjh hc (by omega)
      (runExtends_trans hF (onLine hc hcs)) hFj
  have hslot : a.slot = (a.slot - 1) + 1 := by omega
  obtain ⟨_, _, hlo, _⟩ := head_cast_sends hv hq hqa
  have hsH : 4 * r.1.ΔAC * (a.slot - 1 : Nat) + r.1.ΔAC ≤ r.2.horizon := by
    rw [hslot] at hlo
    push_cast at hlo
    linarith [r.1.ΔAC_pos]
  apply nextSlot_view_certificate hv svc hslot hq hqa (htime.symm ▸ hy) hjh
    (fun hseats hheld _ => nextSlot_participant_margin sleepy hsH hne hseats hheld)
  · intro c i hc hcs _
    obtain ⟨B', hB', hBr, _⟩ := target hc hcs
    have hb : ∃ B ∈ q.frame.tree, B.root = c.target.root := ⟨B', hB', hBr⟩
    have hxΦ := castFrame_mem_between sleepy.1 hq hqa hy hF (onLine hc hcs) hb
    exact castFrame_extends_of_run sleepy.1 hsend.2.1 hy hq hqa hxΦ hb (onLine hc hcs)
  · intro _ _ W hblocks p e ℓ he hℓ hfr hjoin hrow henv c i hc hcs _
    obtain ⟨B', hB', hBr, hBs, hpending, u, hu, hb⟩ := target hc hcs
    have hbW := hblocks hb
    refine ⟨⟨B', hB', hBr, hBs, hpending⟩, ⟨B', u, hbW, hBr, hu⟩, fun hfull => ?_⟩
    obtain ⟨P, v, hP, hv, hbind⟩ := cast_predecessor_envelope_stamp sleepy.1 svc hq hqa ha hjh hc
      (by omega) hfull he hℓ hfr hjoin (tallyDelta_eq e ▸ hrow) hB' hBr
    exact ⟨P, v, B', u, henv hP, hv, hbW, hBr, hbind⟩

open Classical in
/-- **The Sleepy next-slot carry of a held proposal** (`SleepyReadInputs.nextSlotCarry`): when
every honest HEAD of a ready, held proposal's slot extends it, and there is one, every honest
HEAD of the next slot extends it. -/
theorem nextSlotCarry_of_sleepy : ∀ (r : (epbsSystem ep V).Run), SleepyRun r →
    ACServiceBefore r r.2.horizon → AnchoredFrames r →
    ∀ {i : Nat} {B : Beacon (Fintype.card V)}, Proposed ep r i B →
    ReadyRead ep r (r.2.key B.proposer) (evtTime r i) →
    r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC) →
    (∀ a j, EmittedAt r a j → a.slot = B.slot → RunExtends r ⟨B.root, .pending⟩ a.target) →
    (∃ a j, EmittedAt r a j ∧ a.slot = B.slot) →
    ∀ b k, EmittedAt r b k → b.slot = B.slot + 1 →
      RunExtends r ⟨B.root, .pending⟩ b.target := by
  intro r hrun hsvc hfr i B hB _ hhold hpivot ⟨a₀, j₀, ha₀, has₀⟩
  have hv := hrun.1.1
  have hnc := hrun.1.2
  have hΔ := r.1.ΔAC_pos
  have hlaws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  -- the proposal is an honest block above genesis
  have hHP : HonestProposal r i B := by
    refine ⟨hB, ?_⟩
    change r.2.point.HonestAt _ (4 * r.1.ΔAC * B.slot + r.1.ΔAC)
    rw [← Proposed.evtTime_eq hB]
    exact hhold
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hB.1).1
  have hPcut : HonestCut r (r.2.key B.proposer) (i + 1) :=
    ⟨hil, fun hf => hhold (r.2.faultyAt_mono
      (show evtTime r i ≤ evtTime r i + r.1.ΔAC by linarith) hf)⟩
  have hBi := proposal_held_after hv hnc hHP (Proposed.slot_pos hB)
  have hgb := genesis_le_store hv hPcut hBi
  have hBh := honestBlocks_of_cut hv hPcut hBi
  have hhead := headExtends r hrun hsvc hfr
  obtain ⟨w₀, j₀', q₀, e₀, ℓ₀, hw₀, he₀, hc₀, hem₀⟩ :=
    honestLogHead_iff.mp (honestLogHead_of_emitted hv ha₀)
  have hB₀ := hpivot a₀ j₀ ha₀ has₀
  -- an honest confirmation of a label below `B`'s slot is below `a₀`
  have below {y : V} {k p t : Nat} {z : Node} (hy : r.2.point.HonestAt y (evtTime r k))
      (hz : SlottedConfirmation r y k p t z) (ht : t < B.slot) :
      CompatibleNodes r z ⟨B.root, .pending⟩ :=
    run_extends_total hrun.1 (hhead y k p t z hy hz w₀ j₀' q₀ e₀ ℓ₀ a₀ hw₀ he₀ hc₀ hem₀
      (has₀ ▸ ht)) hB₀
  intro b k
  induction k using Nat.strong_induction_on generalizing b with
  | _ k ih =>
  intro hb hbs
  obtain ⟨q, hq, hqb, hqh⟩ := emittedAt_iff.mp hb
  have hjl := emittedAt_lt_length hv hb
  have hqt : evtTime r k = q.time := (head_cast_sends hv hq hqb).2.1
  have hy : r.2.point.HonestAt (r.2.key b.signer) (evtTime r k) := hqt ▸ hqh
  have hvh : r.2.point.HonestAt (r.2.key b.signer) (r.2.cutTime (k + 1)) := hy
  have hbt := emittedAt_time hv hb
  change _ ≤ evtTime r k ∧ evtTime r k ≤ _ at hbt
  rw [hbs] at hbt
  push_cast at hbt
  -- every confirmation event before the cast is compatible with `B`
  have hPa : ∀ z, EventWithin r k z → CompatibleNodes r z ⟨B.root, .pending⟩ := by
    rintro z ⟨w, k', p, hk', hw, hz⟩
    obtain ⟨t, hz⟩ := confirmedEvent_iff_exists_slot.mp hz
    have hk'l := hz.event_lt_length
    have ht_z := hlaws.cutTime_le_horizon (k' + 1) hk'l
    obtain ⟨u, n, m, c, -, hcE, hn, hcs, hzc⟩ := hz.sleepy_supporter_index hrun hsvc hw ht_z
    have hlab := event_label_le r hv hz
    have hk'k : evtTime r k' ≤ evtTime r k := Family.evtTime_le_evtTime hv hk'.le hjl
    have ht1 : t ≤ B.slot + 1 := by
      by_contra hc
      have : ((B.slot + 2 : Nat) : Time) ≤ t := Nat.cast_le.mpr (by omega)
      push_cast at this
      nlinarith
    rcases (show t < B.slot ∨ t = B.slot ∨ t = B.slot + 1 by omega) with hlt | heq | heq
    · exact below hw hz hlt
    · exact run_extends_total hrun.1 hzc (hpivot c n hcE (hcs.trans heq))
    · exact run_extends_total hrun.1 hzc (ih n (by omega) c hcE (hcs.trans heq))
  -- every confirmation of an earlier tally of the cast's event is compatible with `B`
  have hPb : ∀ (i₁ i' : Nat) (q' : Tally (Fintype.card V)) (z : Node),
      (Reads.talliesAt r (r.2.key b.signer) k)[i₁]? = some q →
      (Reads.talliesAt r (r.2.key b.signer) k)[i']? = some q' → i' < i₁ →
      Compat.Confirms (Family.params (Reads.atCut r (r.2.key b.signer) k)) q' z →
      CompatibleNodes r z ⟨B.root, .pending⟩ := by
    intro i₁ i' q' z hQi hqi hlt hz
    have hq' := List.mem_of_getElem? hqi
    have hq't : q'.time = evtTime r k :=
      (tally_frame_retained r.2 hv (r.2.key b.signer) k hjl q' hq').1
    rcases Compat.confirms_iff.mp hz with ⟨hk, hreg⟩ | ⟨hk, -⟩
    · -- a regular read in the cast's event is of an older slot
      obtain ⟨-, -, -, -, C, hC, -⟩ := Family.regular_event hv _ hq' hk
      have hpr := (AC.regTally_iff.mp hC).1
      change q'.time = 4 * r.1.ΔAC * (q'.slot + 1 : Nat) + 2 * r.1.ΔAC at hpr
      have hslt : q'.slot < B.slot := by
        by_contra hc
        have : ((B.slot + 1 : Nat) : Time) ≤ ((q'.slot + 1 : Nat) : Time) :=
          Nat.cast_le.mpr (by omega)
        push_cast at this hpr
        nlinarith
      obtain ⟨p, e, he, hqe⟩ := (mem_talliesAt_iff hv).mp hq'
      obtain ⟨ℓ, hℓ⟩ := tallyDelta_ac he hqe
      exact below hy (SlottedConfirmation.of_regular he hℓ (tallyDelta_eq e ▸ hqe) hk rfl hreg)
        hslt
    · -- an optimistic read in the cast's event is supported by an earlier cast of its slot
      have hown := own_head_absent_of_tally_lt hv hy hQi hqb hqi hlt hk
      obtain ⟨c, n, hnk, hc, hcs, hzc⟩ :=
        sleepy_optimistic_supporter_before_cast hrun hq' hk hy hz hb le_rfl (fun _ => hown)
      have hqs := (AC.optTally_iff.mp (Family.optimistic_event hv _ hq' hk)).1
      obtain ⟨_, _, hAs, _, _⟩ := walkInput_of_head_cast r hv hq hqb
      have hcs' : c.slot = B.slot + 1 := by
        rw [hcs, hqs, hq't, hqt, ← hAs, hbs]
      exact run_extends_total hrun.1 hzc (ih n hnk c hc hcs')
  -- the cast frame's root and the proposal are comparable
  rcases nodesComparable_iff.mp (castRoot_comparable hrun hjl hvh hq hqb hBh hPa hgb) with
    hFB | hBF
  · obtain ⟨H, hHK, hMK, hVotes⟩ :=
      nextSlot_proposal_view_majority hrun hsvc hpivot hbs hq hqb hy hFB
    exact nextSlot_cast_step hrun hsvc hfr hB hhold hgb hjl hvh hq hqb hbs
      ⟨H, q.heads.participants, hHK, fun _ h => h, hMK, hVotes⟩ hPa hPb
  · -- the proposal is below the cast frame's root, which every emitted target extends
    obtain ⟨A, -, -, -, -, -, -, -, -, -, -, -, ⟨self, e, he, hem⟩, -⟩ :=
      walkInput_of_head_cast_lower r hv hq hqb
    obtain ⟨st, hr, hbt', hf, -, -, -, -, -⟩ := Family.castStore_in_cut hq hqb
    have hFm : q.frame.F ∈ q.frame.tree := hf ▸ AC.erase_F_mem hr
    have hanch : ∀ y : Node, (∃ X ∈ q.frame.tree, X.root = y.root) →
        Extends q.frame ⟨q.frame.F.root, .pending⟩ y := by
      rw [hf]; exact AC.erase_anchored hbt'
    obtain ⟨T, hT, hTr⟩ := tryHead_target_root A q.frame q.time self hFm e he b hem
    have hFt := nextSlot_cast_above_run hv hjl hvh hq hqb ⟨q.frame.F, hFm, rfl⟩
      (hanch b.target ⟨T, hT, hTr⟩)
    exact runExtends_trans hBF hFt

end Consensus.EpbsGoldilocks

end
