module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.OwnPlacement
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FullFrameWitness
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run

public section

/-! # The window witness of an actual native own proposal -/

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape Blocks
open Consensus.Model (pubOf protoOf)
open Consensus.Goldilocks.Dynasty.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

/-- Selected cache geometry supplies the full-frame witness; native placement
then transfers its window floor and top-case ancestry to the accepted child. -/
theorem ownProposalAt_window_witness
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    {law : OnBlockLaw (S.params (pubOf E) hn).toParams (AC.Payload (Fintype.card V))}
    {labels : RunTrace.EventLabels (goldilocksNode (S.params (pubOf E) hn))}
    {proposer : Nat → Fin (Fintype.card V)} {ini acini}
    {ownOrigin : Fin (Fintype.card V) → Nat → Blk (S.params (pubOf E) hn) → Prop}
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S P rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}))
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Growing.GoldilocksRunWith law labels proposer
      (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (fun t => {y | rho.key y ∉ rho.faultyAt t})
      (projectedTrace S P rho hn) ini ownOrigin)
    (hac : AC.Growing.ACRun proposer (projectedTrace S P rho hn).projAC
      (fun t => {y | rho.key y ∉ rho.faultyAt t})
      ((projectedTrace S P rho hn).HonestBlocksAt
        (fun t => {y | rho.key y ∉ rho.faultyAt t})) acini)
    (hinput : ∀ v j src a,
      rho.key v ∉ rho.faultyAt ((projectedTrace S P rho hn).time j) →
      (projectedTrace S P rho hn).CallAt v j (.fg (.attest src (some a))) →
      let σ := ((projectedTrace S P rho hn).state v j).fg.σ
        (((projectedTrace S P rho hn).state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    {y : Fin (Fintype.card V)} {q k : Nat} {lo hi : Time}
    {M : Nat} {isTop : Prop} {J B : Blk (S.params (pubOf E) hn)}
    (hwin : Generic.FrameWindow (projectedTrace S P rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}) lo hi M isTop J)
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S P rho hn) y q k B)
    (hh : rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time k))
    (hslot : (projectedTrace S P rho hn).time k = (S.params (pubOf E) hn).ts B.slot)
    (hlo : lo ≤ (projectedTrace S P rho hn).time k)
    (hhi : (projectedTrace S P rho hn).time k ≤ hi)
    (hbudget : ∀ cfg Q root j, facts.Counted y q cfg Q root j →
      facts.LiveBudget cfg ((projectedTrace S P rho hn).time q))
    (hF : ((projectedTrace S P rho hn).state y q).fg.F ∈
      ((projectedTrace S P rho hn).state y q).fg.tree)
    (hcarrier : ∃ X ∈ ((projectedTrace S P rho hn).state y q).fg.tree,
      (((projectedTrace S P rho hn).state y q).fg.σ X.root).F =
        ((projectedTrace S P rho hn).state y q).fg.F.root ∧
      (((projectedTrace S P rho hn).state y q).fg.σ X.root).hF ≤
        ((projectedTrace S P rho hn).state y q).fg.hj)
    (hj : ((projectedTrace S P rho hn).state y q).fg.hj <
      ((projectedTrace S P rho hn).state y q).fg.hmax)
    (hmax : ∃ Q ∈ ((projectedTrace S P rho hn).state y q).fg.tree,
      (((projectedTrace S P rho hn).state y q).fg.σ Q.root).h =
        ((projectedTrace S P rho hn).state y q).fg.hmax) :
    M - 1 ≤ (((projectedTrace S P rho hn).state y (k + 1)).fg.σ B.root).h ∧
      (isTop → (((projectedTrace S P rho hn).state y (k + 1)).fg.σ B.root).h = M - 1 →
        Anc ((projectedTrace S P rho hn).HonestBlocksAt
          (fun t => {y | rho.key y ∉ rho.faultyAt t})) J B) := by
  obtain ⟨_, _, _, _, _, _, htime, _⟩ :=
    (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho
  have hhon : rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time q) := htime ▸ hh
  have hcall := ((Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho).choose_spec.1
  have hawake := hrun.toLocalRun.awake_of_call y q hhon ⟨_, hcall⟩
  rw [projectedTrace_awake, nativeTrace_awake_iff] at hawake
  have hqh : ∀ horizon ∈ (projectedTrace S P rho hn).observationHorizon,
      (projectedTrace S P rho hn).time q ≤ horizon := by
    intro horizon hhorizon
    have hproj := congrArg (fun t => t.observationHorizon) (projectedTrace_projAC S P rho hn)
    change (projectedTrace S P rho hn).observationHorizon = _ at hproj
    rw [hproj, nativeACTrace_observationHorizon_eq] at hhorizon
    have he : rho.horizon = horizon := Option.some.inj (Option.mem_def.mp hhorizon)
    subst horizon
    exact hawake.2.2
  have hfull := Healing.Growing.full_frame_viable_witness_atWith facts crossing hrun
    hinput hac.localRun.coherent hhon hqh hbudget hF hcarrier hj hmax
  exact Healing.Growing.proposal_window_witness_of_placement hrun.time_mono hwin
    (ownProposalAt_window_placement S P rho hn hv hcol hac ho hh hslot hlo hhi hfull)
    hrun.time_nonneg

/-- The native window witness is already held at its actual paired AC receipt.
The receipt shares the proposal clock, so it is an early relay source without
an assumed acceptance event. -/
theorem ownProposalAt_accepted_window_witness
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    {law : OnBlockLaw (S.params (pubOf E) hn).toParams (AC.Payload (Fintype.card V))}
    {labels : RunTrace.EventLabels (goldilocksNode (S.params (pubOf E) hn))}
    {proposer : Nat → Fin (Fintype.card V)} {ini acini}
    {ownOrigin : Fin (Fintype.card V) → Nat → Blk (S.params (pubOf E) hn) → Prop}
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S P rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}))
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Growing.GoldilocksRunWith law labels proposer
      (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (fun t => {y | rho.key y ∉ rho.faultyAt t})
      (projectedTrace S P rho hn) ini ownOrigin)
    (hac : AC.Growing.ACRun proposer (projectedTrace S P rho hn).projAC
      (fun t => {y | rho.key y ∉ rho.faultyAt t})
      ((projectedTrace S P rho hn).HonestBlocksAt
        (fun t => {y | rho.key y ∉ rho.faultyAt t})) acini)
    (hinput : ∀ v j src a,
      rho.key v ∉ rho.faultyAt ((projectedTrace S P rho hn).time j) →
      (projectedTrace S P rho hn).CallAt v j (.fg (.attest src (some a))) →
      let σ := ((projectedTrace S P rho hn).state v j).fg.σ
        (((projectedTrace S P rho hn).state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    {y : Fin (Fintype.card V)} {q k : Nat} {lo hi : Time}
    {M : Nat} {isTop : Prop} {J B : Blk (S.params (pubOf E) hn)}
    (hwin : Generic.FrameWindow (projectedTrace S P rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}) lo hi M isTop J)
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S P rho hn) y q k B)
    (hh : rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time k))
    (hslot : (projectedTrace S P rho hn).time k = (S.params (pubOf E) hn).ts B.slot)
    (hlo : lo ≤ (projectedTrace S P rho hn).time k)
    (hhi : (projectedTrace S P rho hn).time k ≤ hi)
    (hbudget : ∀ cfg Q root j, facts.Counted y q cfg Q root j →
      facts.LiveBudget cfg ((projectedTrace S P rho hn).time q))
    (hF : ((projectedTrace S P rho hn).state y q).fg.F ∈
      ((projectedTrace S P rho hn).state y q).fg.tree)
    (hcarrier : ∃ X ∈ ((projectedTrace S P rho hn).state y q).fg.tree,
      (((projectedTrace S P rho hn).state y q).fg.σ X.root).F =
        ((projectedTrace S P rho hn).state y q).fg.F.root ∧
      (((projectedTrace S P rho hn).state y q).fg.σ X.root).hF ≤
        ((projectedTrace S P rho hn).state y q).fg.hj)
    (hj : ((projectedTrace S P rho hn).state y q).fg.hj <
      ((projectedTrace S P rho hn).state y q).fg.hmax)
    (hmax : ∃ Q ∈ ((projectedTrace S P rho hn).state y q).fg.tree,
      (((projectedTrace S P rho hn).state y q).fg.σ Q.root).h =
        ((projectedTrace S P rho hn).state y q).fg.hmax) :
    ∃ ell, (projectedTrace S P rho hn).projAC.CallAt y (k + 1) ell ∧
      ell.call = .block B ∧ B ∈ ell.frame.tree ∧
      (projectedTrace S P rho hn).time (k + 1) =
        (projectedTrace S P rho hn).time k ∧
      M - 1 ≤ (((projectedTrace S P rho hn).state y (k + 1)).fg.σ B.root).h ∧
      (isTop → (((projectedTrace S P rho hn).state y (k + 1)).fg.σ B.root).h = M - 1 →
        Anc ((projectedTrace S P rho hn).HonestBlocksAt
          (fun t => {y | rho.key y ∉ rho.faultyAt t})) J B) := by
  have bound := ownProposalAt_window_witness S P rho hn hv hcol facts crossing hrun hac
    hinput hwin ho hh hslot hlo hhi hbudget hF hcarrier hj hmax
  obtain ⟨_, _, _, _, _, hc, _, _⟩ :=
    (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho
  obtain ⟨ha, ht⟩ := projected_accept_ac_next S P rho hn hc
  obtain ⟨ell, he, hb⟩ := ha
  have hr := hac.upTo (d := (projectedTrace S P rho hn).time (k + 1))
    (hac.localRun.time_nonneg (k + 1))
  have hy : y ∈ {y | rho.key y ∉ rho.faultyAt
      ((projectedTrace S P rho hn).time (k + 1))} := ht ▸ hh
  have he' := (Trace.upTo_callAt _).mpr ⟨le_rfl, he⟩
  exact ⟨ell, he, hb, (AC.accept_new (S.params (pubOf E) hn) hr.localRun hy
    ⟨ell, he', hb⟩).1 ell he', ht, bound⟩

end Consensus.Goldilocks.Dynasty
end
