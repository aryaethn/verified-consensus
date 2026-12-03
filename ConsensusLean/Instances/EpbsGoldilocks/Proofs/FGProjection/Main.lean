module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Engine
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Apply
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Coherent
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Unforgeable
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.AttestOrder
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.OwnFirst
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.TreeFrom
import ConsensusLean.Lemmas.Model.View

public section

/-! # The ePBS growing FG projection

For every valid ePBS run without an observed hash collision, the FG projection of its run trace
is an FG local run (`Growing.FGLocalRun`) at the honesty horizon of the run's validators, over
the blocks the honest nodes hold: each field is proved directly from the L1 run, call by call. -/

namespace Consensus.EpbsGoldilocks.FGProjection.RunCuts

open Goldilocks Model Consensus.EpbsGoldilocks.Family Calls

/-- The signed backing of a held attestation is in the reader's view at that very cut. -/
theorem attestation_in_view {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}
    (rho : Model.Run (epbsFamily ep) E) (hn : 0 < (pubOf E).n) (v : V) (i : Nat)
    {B : Beacon (Fintype.card V)} (hB : B ∈ (rho.stateBefore i v).st.node.fg.tree)
    {a : FG.Att (Fintype.card V)} (ha : a ∈ B.fgPayload) :
    ∃ x ∈ rho.ViewIdx v i, rho.signerOf x = some (rho.key a.val) ∧ x.msg = .data (.fg a) := by
  have hprov := (treeFrom_stateBefore rho (hn' := hn) i v).prov hB
  obtain ⟨o, ho, x, hx, hs, hm⟩ := hprov.attestation ha
  have H := allParts_iff.mp ((held_iff.mp (held_stateBefore rho i v)).1 o ho) x hx
  have hm' : x ∈ rho.ViewIdx v i := by
    apply (rho.mem_viewIdx_iff).mpr
    rcases (src_iff rho).mp H with ⟨j, hj, O, t, he, hp⟩ | ⟨j, hj, t, he, hp⟩
    · exact ⟨j, O, hj, Or.inr ⟨t, he⟩, hp⟩
    · exact ⟨j, x, hj, Or.inl ⟨t, he, hp⟩, Obj.Contains.refl x⟩
  refine ⟨x, hm', ?_, hm⟩
  obtain ⟨auth, msg, carried⟩ := x
  change auth = _ at hs
  subst auth
  rfl

/-- **The FG projection of an ePBS run.** -/
theorem fgLocalRun {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    (r : (epbsSystem ep V).Run) (hn : 0 < (pubOf r.1).n) (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) :
    Growing.FGLocalRun (epbsAC (sp ep r.1 hn)).genesisPayload (honestAt r.2)
      ((runTrace r.2 hn).HonestBlocksAt (honestAt r.2)) (runTrace r.2 hn).projFG where
  antitone := honestAt_antitone r.2
  coherent := fg_coherent r hn hv hnc
  init y _ := fg_init r.2 hn y
  exec i ℓ hl _ := fg_exec r.2 hn i ℓ hl
  tree_subset y i t ht hk hy := fg_tree_subset r.2 hn y i t ht hk hy
  time_nonneg := fg_time_nonneg r.2 hn hv
  time_mono := fg_time_mono r.2 hn hv
  attest_public y i src signed _ h := fg_attest_public r.2 hn y i src signed h
  own_first y i B hy h hp hs := fg_own_first r.2 hn hv y i B hy h hp hs
  attest_order y j src signed _ hj i ℓ hij hi ht :=
    fg_attest_order r.2 hn hv y j src signed hj i ℓ hij hi ht
  own_payload y i B hy h hp hs := fg_own_payload r.2 hn hv y i B hy h hp hs
  unforgeable y i a _ hp ha := fg_unforgeable r.2 hn hv y i a hp ha

end Consensus.EpbsGoldilocks.FGProjection.RunCuts

end
