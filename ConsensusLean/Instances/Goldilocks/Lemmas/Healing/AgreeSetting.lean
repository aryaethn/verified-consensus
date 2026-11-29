module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.Service
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Settle
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Agree
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Geo
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks Healing: honest proposals of the AC projection -/

namespace Consensus.Goldilocks.Healing

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp}

/-- An actual honest proposal is made by the tick's `ac_proposal` call and accepted at once.
No global support-heldness or healing premise is needed. -/
theorem honestProposalRun_of_proposesAt {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr)
    {p : Fin sp.n} {kP s : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hp : p ∈ H) (hpp : p = proposer s) (hP : tr.ProposesAt p kP P)
    (hPs : P.slot = s) : HonestProposalRun tr H proposer s P := by
  have h := hrun.toLocalRun
  subst p
  obtain ⟨⟨⟨acc, hc⟩, hpos⟩, -, htk⟩ := hP
  refine ⟨hp, ?_⟩
  rcases Compose.blockCall_cases h hp hc with hg |
    ⟨j, x, fgDue, rfl, hg, hpr, d, pay, hdp, hB, -, -, -, -⟩
  · exact absurd (by simpa using (hg.2.1 0 (List.length_pos_iff.2 hg.1)).2.2.2.1) hpos
  have hreq : ({ goldilocksNode sp with initial := ini (proposer s) } :
      NodeAC sp.toParams).Requirements :=
    Compose.requirements_from sp (hrun.vstart (proposer s))
  obtain ⟨hc1, ht1, hst1⟩ := tick_proposal_call h hp hg hpr
  obtain ⟨hacc, ht2⟩ := own_block_accepted h hreq hrun.genesis_root_ok hnc hp hg hpr hdp
  obtain ⟨hacc3, ht3, -⟩ := ac_block_after h hp hacc
  have hts : tr.time (j + 2) = sp.ts s := by
    rw [htk, sp.slotTime_eq, hPs]; rfl
  subst hB
  refine ⟨j + 1, ⟨.proposal, Node.frame
    (Node.tickStep proposer dg _ (tr.state _ j) (tr.time (j + 2)) x .acTick).1, []⟩,
    d, pay, Compose.projAC_callAt.2 hc1, rfl, ?_, ht1.trans hts, rfl, hPs, rfl,
    rfl, j + 3, by omega, hacc3, ht3.trans (ht2.trans hts)⟩
  have ht1' : tr.projAC.time (j + 1) = tr.time (j + 2) := ht1
  rw [Compose.projAC_state h hp, hst1, ht1']
  exact hdp

end Consensus.Goldilocks.Healing

end
