module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The cast witness of a Sleepy deadline cast

The Sleepy supplier of `DeadlineCastWitness` (`deadlineCastWitness_sleepy`): `castWitness_of_ready`
with the proposal in the cast frame (`DeadlineCastMem`) and the FULL ancestors of the proposal
ready in every input keeping the cut's payload receipts (`deadline_full_line_ready_sleepy`, the
Sleepy analogue of `cast_fullLine_ready_of_floor_at`: the proposal's line is stored by the caster
before the deadline, and accepting its ancestry supplied the samples, as
`cast_full_line_ready_svc` for an earlier slot). -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Model Family

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **FULL ancestors of the proposal are ready at a Sleepy deadline cast**, in every input that
keeps the cut's envelopes and payload observations. -/
theorem deadline_full_line_ready_sleepy (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (_hfr : AnchoredFrames r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (_hready : ReadyRead ep r (r.2.key B.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC))
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hh : q.emittedHead = some h) (hsl : h.slot = B.slot)
    (ht : q.time = slotStart r B.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (_hc : ∀ a ja, EmittedAt r a ja → a.slot = B.slot → ja < j →
      a.target = ⟨B.root, .pending⟩)
    (hMem : B ∈ q.frame.tree) :
    let L := (Reads.atCut r y j).node.ac
    ∀ A : State (Fintype.card V), (∀ x ∈ L.envelopes, x ∈ A.envelopes) →
      (∀ x ∈ L.observations, x ∈ A.observations) →
      ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨B.root, .pending⟩ →
        ReadyPayload C A.holds (fun E => ∃ τ < q.time,
          (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id := by
  have hv := hrun.1.1
  have hti : evtTime r i = slotStart r B.slot := Proposed.evtTime_eq hB
  have hBP : HonestProposal r i B := ⟨hB, by rw [hti] at hhold; exact hhold⟩
  obtain ⟨p, e, ℓ, hp, -, -, hf⟩ := cast_call_store hv hq hh
  have hpl := (List.getElem?_eq_some_iff.mp hp).1
  obtain ⟨ev, hej, het⟩ := cast_event r hv hq hh
  have hjl := (List.getElem?_eq_some_iff.mp hej).1
  have hjt := (Family.evtTime_of hej).trans het
  have hjy : r.2.point.HonestAt y (evtTime r j) := hjt ▸ hy
  have hjc : HonestCut r y (j + 1) := ⟨hjl, hjy⟩
  -- The frame witness puts B above the actual call's floor without an older-events premise.
  have hfloor : Anc (HonestBlocks r) (fgBeforeCall r y j p).F B := by
    rw [hf] at hMem
    obtain ⟨D, ⟨hD, hFD⟩, hDB⟩ := hMem
    have hDe := (store_honest_erased hv hjc ((fgBeforeCall_tree_bounds (r := r) y j p).2 hD)).2
    exact (hDe.symm.trans hDB) ▸ hFD.mono (fgBeforeCall_honestBlocks hv hjl hjy)
  have hΔ := r.1.ΔAC_pos
  have hiHon : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i) :=
    honestAt_of_le (le_add_of_nonneg_right hΔ.le) hhold
  have hdl : deadline r y j (evtTime r i) r.1.ΔAC ≤ evtTime r j := by
    have hrs (k) (hk : k ≤ j) (hR : RestartAt r y k) : evtTime r k ≤ evtTime r i := by
      apply (head_cast_restarts hv hq hh k hk hR).trans
      rw [hti, hsl]
      exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (Nat.sub_le _ _)) (by linarith)
    calc
      _ ≤ max (evtTime r i) (evtTime r i) + r.1.ΔAC := Family.deadline_le hrs
      _ = evtTime r j := by rw [max_self, hjt, ht, hti]
  have hjH : evtTime r j ≤ r.2.horizon := by
    rw [Family.evtTime_of hej]
    exact (hv.in_horizon _ (List.mem_of_getElem? hej)).2
  have hacc := (proposal_own_accept hv hrun.1.2 hBP (Proposed.slot_pos hB)).1
  obtain ⟨a, u, f, hear, hlog, hcut, htime⟩ :=
    hsvc.relay _ i B hiHon hacc (evtTime_nonneg hv i) y j p hjy hpl (hdl.trans hjH) hdl hfloor
  have ha (haj : a ≤ j) : evtTime r a < evtTime r j :=
    htime.trans_le ((Family.deadline_mono hv haj _ _).trans hdl)
  have haj : a < j := by
    rcases hear with h | ⟨rfl, _⟩
    · exact h
    · exact (ha le_rfl).false.elim
  have hacc' : AcceptAt r y a B := ⟨haj.trans hjl, f, List.mem_of_getElem? hlog, hcut⟩
  have htime' : r.2.cutTime (a + 1) < q.time := hjt ▸ ha haj.le
  intro L A hEnv hObs C hC hpath
  obtain ⟨-, -, P, u', τ, hP, hPu, -, hτ, hτle⟩ :=
    full_line_observations hv hjl (Nat.succ_le_of_lt haj) hq (Family.accept_tree hv hacc')
      hEnv hObs hC hpath
  exact ⟨P, ⟨u', hPu⟩, hP, τ, hτle.trans_lt htime', hτ⟩

/-- **The Sleepy supplier of `DeadlineCastWitness`**, from the membership family. -/
theorem deadlineCastWitness_sleepy (mem : SleepyDeadlineFamily ep V DeadlineCastMem) :
    SleepyDeadlineFamily ep V DeadlineCastWitness := by
  refine sleepyDeadlineFamily_iff.mpr fun r hrun hsvc hfr i B hB hready hhold => ?_
  have hm := deadlineCastMem_iff.mp (sleepyDeadlineFamily_iff.mp mem r hrun hsvc hfr hB hready
    hhold)
  have hHP : HonestProposal r i B := by
    refine ⟨hB, ?_⟩
    change r.2.point.HonestAt _ (4 * r.1.ΔAC * B.slot + r.1.ΔAC)
    rw [← Proposed.evtTime_eq hB]
    exact hhold
  refine deadlineCastWitness_iff.mpr fun y j q h hq hh hsl ht hy hc => ?_
  have hMem := hm y j q h hq hh hsl ht hy hc
  exact castWitness_of_ready hrun.1.1 hHP hq hh hsl ht hy hMem
    (deadline_full_line_ready_sleepy hrun hsvc hfr hB hready hhold hq hh hsl ht hy hc hMem)

end Consensus.EpbsGoldilocks

end
