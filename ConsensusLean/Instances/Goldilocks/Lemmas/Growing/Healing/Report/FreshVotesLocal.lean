module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowLocal
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC

public section

/-! # Local warm-vote walk geometry

These facts inspect one cast before its voter is compromised. Retaining that node's
execution through the cast suffices; no common honest cohort or frame invariant is used.
-/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- A cast anchored at its slot's proposal has no later eligible child, independently of the
node's frame implementation. -/
theorem vote_head_eq_of_anchor_eq_atWith {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    {y : Fin sp.n} {i : Nat}
    (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e)
    {P : AC.Blk sp.n (List (FG.Att sp.n))} (hPs : P.slot = e.msg.slot)
    (hPt : P ∈ ell.frame.tree)
    (haP : AC.getAnchor sp e.readPoint ell.frame (tr.time i) = P) :
    e.msg.head = P.root := by
  have hr := (hac.upTo (hac.localRun.time_nonneg i)).localRun
  have hc' : AC.CastAt (tr.projAC.upTo (tr.time i)) y i ell e :=
    ⟨(Trace.upTo_callAt _).mpr ⟨le_rfl, hc.1⟩, hc.2⟩
  have hPhi := (AC.frameIn_of_callAt hr hy hc'.1).1
  have hslot := AC.frame_slot_leU sp hr.toU hy hc'.1
  have hs := (AC.castAt_specU hr.toU hy hc').2.1
  have hstop : ¬ ∃ C, AC.IsBest sp
      (AC.headScore sp ell.frame (AC.mergedVoteView sp e.readPoint ell.frame e.msg.slot)
        ((e.msg.slot : Int) - 1))
      (AC.eligibleChildren
        (ell.frame.viableTree (AC.voteDomain sp e.readPoint ell.frame e.msg.slot))
        (AC.headEligible sp ell.frame (tr.time i)
          (AC.mergedVoteView sp e.readPoint ell.frame e.msg.slot) ((e.msg.slot : Int) - 1)) P)
      C := by
    rintro ⟨C, ⟨⟨hC, hCP, -⟩, -⟩⟩
    have hlt := hPhi.coherent.2 P hPt C (AC.voteDomain_subset_tree hC.1) hCP
    have hle := hslot C (AC.voteDomain_subset_tree hC.1)
    omega
  have heq : AC.getHead sp e.readPoint ell.frame (tr.time i)
      (ell.frame.viableTree (AC.voteDomain sp e.readPoint ell.frame e.msg.slot))
      (AC.mergedVoteView sp e.readPoint ell.frame e.msg.slot) ((e.msg.slot : Int) - 1) = P := by
    rw [AC.getHead_eq_ghost]
    rw [haP]
    exact AC.ghost_fuel_stable (Nat.zero_le _) hstop
  exact (AC.castAt_specU hr.toU hy hc').2.2.2.trans (congrArg Block.root heq)

/-- The stock run supplies native AC anchor geometry without changing the stock claim. -/
theorem vote_head_eq_of_anchor_eq_at
    (rc : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {y : Fin sp.n} {i : Nat}
    (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e)
    {P : AC.Blk sp.n (List (FG.Att sp.n))} (hPs : P.slot = e.msg.slot)
    (hPt : P ∈ ell.frame.tree)
    (haP : AC.getAnchor sp e.readPoint ell.frame (tr.time i) = P) :
    e.msg.head = P.root :=
  vote_head_eq_of_anchor_eq_atWith (Compose.Growing.goldilocks_ac_projection_from rc hnc)
    hy hc hPs hPt haP

/-- Frozen viability is closed along the path from the cast anchor to a frozen viable block. -/
theorem frozen_viable_of_anchor_path_atWith {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    {y : Fin sp.n} {i : Nat}
    (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e)
    {X P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hP : P ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot))
    (haX : Anc (tr.HonestBlocksAt H) (AC.getAnchor sp e.readPoint ell.frame (tr.time i)) X)
    (hXP : Anc (tr.HonestBlocksAt H) X P) :
    X ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot) := by
  have hr := (hac.upTo (hac.localRun.time_nonneg i)).localRun
  have hc' : AC.CastAt (tr.projAC.upTo (tr.time i)) y i ell e :=
    ⟨(Trace.upTo_callAt _).mpr ⟨le_rfl, hc.1⟩, hc.2⟩
  have hPhi := AC.frameIn_of_callAt hr hy hc'.1
  have hPd := Frame.viableTree_subset hP
  have hrootX := (Anc.mono hPhi.2
    (AC.finalized_anc_getAnchor hPhi.1 e.readPoint (tr.time i))).trans haX
  have hU := hac.localRun.coherent
  have hFX := hrootX
  have hXt := AC.frame_mem_of_between sp hU hPhi.1 hPhi.2 hPd.1 hXP hFX
  have hXPf := ProtocolBlocks.Frame.anc_tree_of_anc_U hU hPhi.1 hPhi.2 hXt hXP hPd.1
  have hrootXf := ProtocolBlocks.Frame.anc_tree_of_anc_U hU hPhi.1 hPhi.2 hPhi.1.rooted.1 hrootX hXt
  obtain ⟨Y, hY, hvY, hPY⟩ := Frame.viableTree_witness hP
  exact Frame.mem_viableTree_iff.mpr
    ⟨AC.voterBlockTree_ancU hr.toU hac.vstart hy hc' P hPd X hXPf, hrootXf,
      Y, hY, hvY, hXPf.trans hPY⟩

/-- The stock projection instantiates native frozen-path closure. -/
theorem frozen_viable_of_anchor_path_at
    (rc : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {y : Fin sp.n} {i : Nat}
    (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e)
    {X P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hP : P ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot))
    (haX : Anc (tr.HonestBlocksAt H) (AC.getAnchor sp e.readPoint ell.frame (tr.time i)) X)
    (hXP : Anc (tr.HonestBlocksAt H) X P) :
    X ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot) :=
  frozen_viable_of_anchor_path_atWith (Compose.Growing.goldilocks_ac_projection_from rc hnc)
    hy hc hP haX hXP

/-- The proposal's duty head is the end of its finite walk in the call frame. -/
theorem proposal_walk_end_atWith {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    {z : Fin sp.n} {ip : Nat}
    (hz : z ∈ H (tr.time ip))
    {ellp : ACLabel (goldilocksNode sp)} (hcp : tr.projAC.CallAt z ip ellp)
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hp : (AC.acProposal sp (tr.projAC.state z ip) ellp.frame (tr.time ip)).2 =
      some (d, pay)) :
    d.start ∈ ellp.frame.tree ∧
      ellp.frame.Anc ellp.frame.F d.start ∧
      AC.WalkEnd (sp := sp) (ellp.frame.viableTree ellp.frame.tree)
        (AC.headScore sp ellp.frame (AC.View.ofLists pay) ((sp.slot (tr.time ip) : Int) - 1))
        (AC.headEligible sp ellp.frame (tr.time ip) (AC.View.ofLists pay)
          ((sp.slot (tr.time ip) : Int) - 1)) d.start d.head := by
  have hr := (hac.upTo (hac.localRun.time_nonneg ip)).localRun
  have hPhi := (AC.frameIn_of_callAt hr hz
    ((Trace.upTo_callAt _).mpr ⟨le_rfl, hcp⟩)).1
  have key (A : AC.ACState sp.n) (V : AC.View sp.n) (σ : Int) :
      AC.getAnchor sp A ellp.frame (tr.time ip) ∈ ellp.frame.tree ∧
      ellp.frame.Anc ellp.frame.F (AC.getAnchor sp A ellp.frame (tr.time ip)) ∧
      AC.WalkEnd (sp := sp) (ellp.frame.viableTree ellp.frame.tree)
        (AC.headScore sp ellp.frame V σ)
        (AC.headEligible sp ellp.frame (tr.time ip) V σ)
        (AC.getAnchor sp A ellp.frame (tr.time ip))
        (AC.getHead sp A ellp.frame (tr.time ip) (ellp.frame.viableTree ellp.frame.tree) V σ) := by
    have hroot := AC.fcRoot_anc_getAnchor hPhi A (tr.time ip)
    have hstart : AC.getAnchor sp A ellp.frame (tr.time ip) ∈ ellp.frame.tree := by
      rcases eq_or_ne ellp.frame.F (AC.getAnchor sp A ellp.frame (tr.time ip)) with he | he
      · exact he ▸ hPhi.rooted.1
      · exact (Anc.mem hroot he).2
    refine ⟨hstart, hroot, ?_⟩
    exact AC.walkEnd_ghost hPhi.coherent (fun X hX => hX.1)
      (hPhi.finite.subset fun X hX => hX.1)
      (Set.ncard_le_ncard (fun X hX => hX.1) hPhi.finite) _
  obtain ⟨rfl, rfl⟩ := AC.acProposal_data hp
  exact key _ _ _

/-- The stock projection instantiates the native finite proposal walk. -/
theorem proposal_walk_end_at
    (rc : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {z : Fin sp.n} {ip : Nat}
    (hz : z ∈ H (tr.time ip))
    {ellp : ACLabel (goldilocksNode sp)} (hcp : tr.projAC.CallAt z ip ellp)
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hp : (AC.acProposal sp (tr.projAC.state z ip) ellp.frame (tr.time ip)).2 =
      some (d, pay)) :
    d.start ∈ ellp.frame.tree ∧
      ellp.frame.Anc ellp.frame.F d.start ∧
      AC.WalkEnd (sp := sp) (ellp.frame.viableTree ellp.frame.tree)
        (AC.headScore sp ellp.frame (AC.View.ofLists pay) ((sp.slot (tr.time ip) : Int) - 1))
        (AC.headEligible sp ellp.frame (tr.time ip) (AC.View.ofLists pay)
          ((sp.slot (tr.time ip) : Int) - 1)) d.start d.head :=
  proposal_walk_end_atWith (Compose.Growing.goldilocks_ac_projection_from rc hnc) hz hcp hp

end Consensus.Goldilocks.Healing.Growing

end
