module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # A later regular update adopts a held proposal

A reader ready at `u ≥ t + 6Δ` ticks at the regular update `t_m + 6Δ ≤ u` of slot
`m = slot(u − 6Δ) ≥ slot(B)`. Right after that tick its record or its finalized root extends
the PENDING node of a proposal `B` whose proposer was ready at `t` and honest through `t + Δ`.
This mirrors stock `later_update_adopts_at`
(`Goldilocks/Lemmas/Growing/Sleepy/Service/Later.lean:289`): the same-slot case is stock
`update_adopts_at` (`Service/Adopt.lean:263`), the later-slot case stock
`later_update_adopts_gt_at` (`Service/Later.lean:253`), which uses `headExtends`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **The update tick of a slot at or after the proposal's slot adopts it.** The reader is
ready at `u`, at most four delays after its update tick at `t_m + 6Δ`. -/
theorem update_adopts (h : SleepyRowInputs ep V) (hr : SleepyReadInputs ep V)
    (r : (epbsSystem ep V).Run)
    (hrun : SleepyRun r) (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (hready : ReadyRead ep r (r.2.key B.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC))
    {y : V} {u : Time} (hy : ReadyRead ep r y u) {m : Nat} (hsm : B.slot ≤ m)
    (hmu : 4 * r.1.ΔAC * m + 6 * r.1.ΔAC ≤ u) (hum : u < 4 * r.1.ΔAC * m + 10 * r.1.ΔAC)
    {k : Nat} (hk : r.2.events[k]? = some (.tick y (4 * r.1.ΔAC * m + 6 * r.1.ΔAC))) :
    RunExtends r ⟨B.root, .pending⟩ (Reads.atCut r y (k + 1)).node.ac.latestConfirmed ∨
      RunExtends r ⟨B.root, .pending⟩ ⟨(Reads.atCut r y (k + 1)).node.fg.F.root, .pending⟩ := by
  rcases hsm.lt_or_eq with hlt | heq
  · -- later slot: the proposal is a confirmation of slot `B.slot`, and every honest HEAD of
    -- slot `m` extends it (`headExtends`)
    sorry
  · -- same slot: the proposal holds a strict majority of the slot's retained-ready HEADs
    sorry

/-- **The slot-`m` regular update adopts the proposal.** -/
theorem slot_update_adopts (h : SleepyRowInputs ep V) (hr : SleepyReadInputs ep V)
    (r : (epbsSystem ep V).Run)
    (hrun : SleepyRun r) (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (hready : ReadyRead ep r (r.2.key B.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC))
    {y : V} {u : Time} (hu : evtTime r i + 6 * r.1.ΔAC ≤ u) (hy : ReadyRead ep r y u) :
    ∃ k ≤ ((epbsSystem ep V).trace r).endCut u,
      RunExtends r ⟨B.root, .pending⟩ (Reads.atCut r y k).node.ac.latestConfirmed ∨
        RunExtends r ⟨B.root, .pending⟩ ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ := by
  have hv := hrun.1.1
  have hΔ := r.1.ΔAC_pos
  have h4 : 0 < 4 * r.1.ΔAC := by linarith
  rw [hB.evtTime_eq] at hu
  -- the latest update before `u`: slot `m = slot(u − 6Δ)`
  let m : Nat := ((u - 6 * r.1.ΔAC) / (4 * r.1.ΔAC)).toNat
  have hu6 : 0 ≤ u - 6 * r.1.ΔAC := by
    have : (0 : Time) ≤ 4 * r.1.ΔAC * B.slot := by positivity
    linarith
  have hq : 0 ≤ (u - 6 * r.1.ΔAC) / (4 * r.1.ΔAC) := Int.ediv_nonneg hu6 h4.le
  have hm : (m : Int) = (u - 6 * r.1.ΔAC) / (4 * r.1.ΔAC) := Int.toNat_of_nonneg hq
  have hlo : 4 * r.1.ΔAC * m ≤ u - 6 * r.1.ΔAC := by
    rw [hm]; exact Int.mul_ediv_self_le h4.ne'
  have hhi : u - 6 * r.1.ΔAC < 4 * r.1.ΔAC * m + 4 * r.1.ΔAC := by
    rw [hm]
    have := Int.emod_lt_of_pos (u - 6 * r.1.ΔAC) h4
    have := Int.mul_ediv_add_emod (u - 6 * r.1.ΔAC) (4 * r.1.ΔAC)
    linarith
  have hsm : B.slot ≤ m := by
    by_contra hc
    have : (m : Int) + 1 ≤ B.slot := by exact_mod_cast Nat.lt_of_not_le hc
    nlinarith
  -- the reader ticks at its update
  let d : Time := 4 * r.1.ΔAC * m + 6 * r.1.ΔAC
  have hd0 : 0 ≤ d := by positivity
  have hdu : d ≤ u := by linarith
  have hc : (epbsSystem ep V).cDur (epbsContract ep) r = 19 * r.1.ΔAC := rfl
  have hhon : r.2.point.HonestAt y d := fun hf => hy.2.2.1 (r.2.faultyAt_mono hdu hf)
  have hawake : r.1.awake y d = true :=
    hy.2.2.2 d (max_le hd0 (by rw [hc]; linarith)) hdu
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp
    (hv.tick_total y d hd0 (hdu.trans hy.2.1) hhon hawake)
  refine ⟨k + 1, ?_, update_adopts h hr r hrun hsvc hfr hB hready hhold hy hsm hdu
    (by linarith) hk⟩
  have hkl : k < r.2.events.length := (List.getElem?_eq_some_iff.mp hk).1
  refine Nat.le_findGreatest (m := k + 1) hkl ?_
  change r.2.cutTime (k + 1) ≤ u
  simp only [Model.Run.cutTime, hk]
  exact hdu

end Consensus.EpbsGoldilocks

end
