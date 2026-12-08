module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.OwnPlacement
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FullFrameWitness
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.ReceivingWitness
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HeldStoreGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProposalLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDriven
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.ReportFollow
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowReportOrigin
import ConsensusLean.Lemmas.Tactic.Linarith

-- The lock-origin kernels share the window wrappers' private callback contract, and
-- toFG_later_proposal_head_of_window delegates to them, so they stay in this module.
set_option linter.style.longFile 1600

public section

/-! # The window witness of an actual native own proposal -/

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape Blocks
open Consensus.Model (pubOf protoOf)
open Consensus.Goldilocks.Dynasty.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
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
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S epochOf rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}))
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Growing.GoldilocksRunWith law labels proposer
      (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (fun t => {y | rho.key y ∉ rho.faultyAt t})
      (projectedTrace S epochOf rho hn) ini ownOrigin)
    (hac : AC.Growing.ACRun proposer (projectedTrace S epochOf rho hn).projAC
      (fun t => {y | rho.key y ∉ rho.faultyAt t})
      ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {y | rho.key y ∉ rho.faultyAt t})) acini)
    (hinput : ∀ v j src a,
      rho.key v ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).CallAt v j (.fg (.attest src (some a))) →
      let σ := ((projectedTrace S epochOf rho hn).state v j).fg.σ
        (((projectedTrace S epochOf rho hn).state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    {y : Fin (Fintype.card V)} {q k : Nat} {lo hi : Time}
    {M : Nat} {isTop : Prop} {J B : Blk (S.params (pubOf E) hn)}
    (hwin : Generic.FrameWindow (projectedTrace S epochOf rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}) lo hi M isTop J)
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S epochOf rho hn) y q k B)
    (hh : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    (hslot : (projectedTrace S epochOf rho hn).time k = (S.params (pubOf E) hn).ts B.slot)
    (hlo : lo ≤ (projectedTrace S epochOf rho hn).time k)
    (hhi : (projectedTrace S epochOf rho hn).time k ≤ hi)
    (hbudget : ∀ cfg Q root j, facts.Counted y q cfg Q root j →
      facts.LiveBudget cfg ((projectedTrace S epochOf rho hn).time q))
    (hF : ((projectedTrace S epochOf rho hn).state y q).fg.F ∈
      ((projectedTrace S epochOf rho hn).state y q).fg.tree)
    (hcarrier : ∃ X ∈ ((projectedTrace S epochOf rho hn).state y q).fg.tree,
      (((projectedTrace S epochOf rho hn).state y q).fg.σ X.root).F =
        ((projectedTrace S epochOf rho hn).state y q).fg.F.root ∧
      (((projectedTrace S epochOf rho hn).state y q).fg.σ X.root).hF ≤
        ((projectedTrace S epochOf rho hn).state y q).fg.hj)
    (hj : ((projectedTrace S epochOf rho hn).state y q).fg.hj <
      ((projectedTrace S epochOf rho hn).state y q).fg.hmax)
    (hmax : ∃ Q ∈ ((projectedTrace S epochOf rho hn).state y q).fg.tree,
      (((projectedTrace S epochOf rho hn).state y q).fg.σ Q.root).h =
        ((projectedTrace S epochOf rho hn).state y q).fg.hmax) :
    M - 1 ≤ (((projectedTrace S epochOf rho hn).state y (k + 1)).fg.σ B.root).h ∧
      (isTop → (((projectedTrace S epochOf rho hn).state y (k + 1)).fg.σ B.root).h = M - 1 →
        Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {y | rho.key y ∉ rho.faultyAt t})) J B) := by
  obtain ⟨_, _, _, _, _, _, htime, _⟩ :=
    (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho
  have hhon : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time q) := htime ▸ hh
  have hcall := ((Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho).choose_spec.1
  have hawake := hrun.toLocalRun.awake_of_call y q hhon ⟨_, hcall⟩
  rw [projectedTrace_awake, nativeTrace_awake_iff] at hawake
  have hqh : ∀ horizon ∈ (projectedTrace S epochOf rho hn).observationHorizon,
      (projectedTrace S epochOf rho hn).time q ≤ horizon := by
    intro horizon hhorizon
    have hproj := congrArg (fun t => t.observationHorizon) (projectedTrace_projAC S epochOf rho hn)
    change (projectedTrace S epochOf rho hn).observationHorizon = _ at hproj
    rw [hproj, nativeACTrace_observationHorizon_eq] at hhorizon
    have he : rho.horizon = horizon := Option.some.inj (Option.mem_def.mp hhorizon)
    subst horizon
    exact hawake.2.2
  have hfull := Healing.Growing.full_frame_viable_witness_atWith facts crossing hrun
    hinput hac.localRun.coherent hhon hqh hbudget hF hcarrier hj hmax
  exact Healing.Growing.proposal_window_witness_of_placement hrun.time_mono hwin
    (ownProposalAt_window_placement S epochOf rho hn hv hcol hac ho hh hslot hlo hhi hfull)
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
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S epochOf rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}))
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Growing.GoldilocksRunWith law labels proposer
      (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (fun t => {y | rho.key y ∉ rho.faultyAt t})
      (projectedTrace S epochOf rho hn) ini ownOrigin)
    (hac : AC.Growing.ACRun proposer (projectedTrace S epochOf rho hn).projAC
      (fun t => {y | rho.key y ∉ rho.faultyAt t})
      ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {y | rho.key y ∉ rho.faultyAt t})) acini)
    (hinput : ∀ v j src a,
      rho.key v ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).CallAt v j (.fg (.attest src (some a))) →
      let σ := ((projectedTrace S epochOf rho hn).state v j).fg.σ
        (((projectedTrace S epochOf rho hn).state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    {y : Fin (Fintype.card V)} {q k : Nat} {lo hi : Time}
    {M : Nat} {isTop : Prop} {J B : Blk (S.params (pubOf E) hn)}
    (hwin : Generic.FrameWindow (projectedTrace S epochOf rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}) lo hi M isTop J)
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S epochOf rho hn) y q k B)
    (hh : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    (hslot : (projectedTrace S epochOf rho hn).time k = (S.params (pubOf E) hn).ts B.slot)
    (hlo : lo ≤ (projectedTrace S epochOf rho hn).time k)
    (hhi : (projectedTrace S epochOf rho hn).time k ≤ hi)
    (hbudget : ∀ cfg Q root j, facts.Counted y q cfg Q root j →
      facts.LiveBudget cfg ((projectedTrace S epochOf rho hn).time q))
    (hF : ((projectedTrace S epochOf rho hn).state y q).fg.F ∈
      ((projectedTrace S epochOf rho hn).state y q).fg.tree)
    (hcarrier : ∃ X ∈ ((projectedTrace S epochOf rho hn).state y q).fg.tree,
      (((projectedTrace S epochOf rho hn).state y q).fg.σ X.root).F =
        ((projectedTrace S epochOf rho hn).state y q).fg.F.root ∧
      (((projectedTrace S epochOf rho hn).state y q).fg.σ X.root).hF ≤
        ((projectedTrace S epochOf rho hn).state y q).fg.hj)
    (hj : ((projectedTrace S epochOf rho hn).state y q).fg.hj <
      ((projectedTrace S epochOf rho hn).state y q).fg.hmax)
    (hmax : ∃ Q ∈ ((projectedTrace S epochOf rho hn).state y q).fg.tree,
      (((projectedTrace S epochOf rho hn).state y q).fg.σ Q.root).h =
        ((projectedTrace S epochOf rho hn).state y q).fg.hmax) :
    ∃ ell, (projectedTrace S epochOf rho hn).projAC.CallAt y (k + 1) ell ∧
      ell.call = .block B ∧ B ∈ ell.frame.tree ∧
      (projectedTrace S epochOf rho hn).time (k + 1) =
        (projectedTrace S epochOf rho hn).time k ∧
      M - 1 ≤ (((projectedTrace S epochOf rho hn).state y (k + 1)).fg.σ B.root).h ∧
      (isTop → (((projectedTrace S epochOf rho hn).state y (k + 1)).fg.σ B.root).h = M - 1 →
        Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {y | rho.key y ∉ rho.faultyAt t})) J B) := by
  have bound := ownProposalAt_window_witness S epochOf rho hn hv hcol facts crossing hrun hac
    hinput hwin ho hh hslot hlo hhi hbudget hF hcarrier hj hmax
  obtain ⟨_, _, _, _, _, hc, _, _⟩ :=
    (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho
  obtain ⟨ha, ht⟩ := projected_accept_ac_next S epochOf rho hn hc
  obtain ⟨ell, he, hb⟩ := ha
  have hr := hac.upTo (d := (projectedTrace S epochOf rho hn).time (k + 1))
    (hac.localRun.time_nonneg (k + 1))
  have hy : y ∈ {y | rho.key y ∉ rho.faultyAt
      ((projectedTrace S epochOf rho hn).time (k + 1))} := ht ▸ hh
  have he' := (Trace.upTo_callAt _).mpr ⟨le_rfl, he⟩
  exact ⟨ell, he, hb, (AC.accept_new (S.params (pubOf E) hn) hr.localRun hy
    ⟨ell, he', hb⟩).1 ell he', ht, bound⟩

/-- Native proposal chronology discharges the first optimistic transfer's
no-newer-lock input at the receiving proposal, not as an endpoint assumption. -/
theorem optimistic_next_proposal_of_early_call
    (hv : rho.ExecutionValid)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    {law : OnBlockLaw (S.params (pubOf E) hn).toParams (AC.Payload (Fintype.card V))}
    {labels : RunTrace.EventLabels (goldilocksNode (S.params (pubOf E) hn))}
    {proposer : Nat → Fin (Fintype.card V)} {ini acini}
    {ownOrigin : Fin (Fintype.card V) → Nat → Blk (S.params (pubOf E) hn) → Prop}
    {H : Time → Set (Fin (Fintype.card V))}
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S epochOf rho hn) H)
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Growing.GoldilocksRunWith law labels proposer
      (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot) H
      (projectedTrace S epochOf rho hn) ini ownOrigin)
    {CK : AC.CommitteeDict (Fintype.card V)}
    (hac : AC.Growing.ACRun proposer (projectedTrace S epochOf rho hn).projAC H
      ((projectedTrace S epochOf rho hn).HonestBlocksAt H) acini)
    (hPK : AC.CommitteePAt CK (projectedTrace S epochOf rho hn).projAC H)
    (hsize : ∀ s, (CK.committee s).ncard = (S.params (pubOf E) hn).committeeSize)
    (hinput : ∀ v j src a, v ∈ H ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).CallAt v j (.fg (.attest src (some a))) →
      let σ := ((projectedTrace S epochOf rho hn).state v j).fg.σ
        (((projectedTrace S epochOf rho hn).state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    {lo hi g : Time} {M s : Nat} {isTop : Prop} {J : Blk (S.params (pubOf E) hn)}
    (hframe : Generic.FrameWindow (projectedTrace S epochOf rho hn) H lo hi M isTop J)
    (geometry : Generic.HeldStoreGeometry hi (projectedTrace S epochOf rho hn) H)
    (hhorizon : ∀ horizon ∈ (projectedTrace S epochOf rho hn).observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, y ∈ H ((projectedTrace S epochOf rho hn).time j) →
      lo ≤ (projectedTrace S epochOf rho hn).time j → (projectedTrace S epochOf rho
          hn).time j ≤ hi →
      ∀ cfg Q root k, facts.Counted y j cfg Q root k → facts.LiveBudget cfg hi)
    (hsync : SyncACAt (goldilocksNode (S.params (pubOf E) hn)) H
      ((projectedTrace S epochOf rho hn).HonestBlocksAt H)
      g ((S.params (pubOf E) hn).ts s + 2 * (S.params (pubOf E) hn).Δ)
      (projectedTrace S epochOf rho hn).projAC)
    (hcatch : ∀ w kw B, w ∈ H ((projectedTrace S epochOf rho hn).time kw) →
      (projectedTrace S epochOf rho hn).projAC.AcceptAt w kw B →
      (projectedTrace S epochOf rho hn).time kw < AC.gbar g → ∀ y i ell,
      y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      (projectedTrace S epochOf rho hn).projAC.CallAt y i ell →
      AC.gbar g + 2 * (S.params (pubOf E) hn).Δ ≤ (projectedTrace S epochOf rho hn).time i →
      Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, (projectedTrace S epochOf rho hn).projAC.AcceptAt y k B ∧
        (projectedTrace S epochOf rho hn).time k < AC.gbar g + 2 * (S.params (pubOf E) hn).Δ)
    (hg : AC.gbar g ≤ (S.params (pubOf E) hn).ts s)
    {X Q D : Blk (S.params (pubOf E) hn)} {x : Fin (Fintype.card V)} {c : Nat}
    (hx : x ∈ H ((projectedTrace S epochOf rho hn).time c)) {CV : Set (AC.Vote (Fintype.card V))}
    (hopt : AC.OptimisticLockAt (projectedTrace S epochOf rho hn).projAC x c s D CV)
    (hXD : Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) X D)
    (hXQ : Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) X Q)
    {w : Fin (Fintype.card V)} {a : Nat} (hw : w ∈ H ((projectedTrace S epochOf rho hn).time a))
    (halo : lo ≤ (projectedTrace S epochOf rho hn).time a)
    (hahi : (projectedTrace S epochOf rho hn).time a ≤ hi)
    {ellw : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (ha : (projectedTrace S epochOf rho hn).projAC.CallAt w a ellw)
    (hat : (projectedTrace S epochOf rho hn).time a <
      (S.params (pubOf E) hn).ts s + 2 * (S.params (pubOf E) hn).Δ)
    (hvi : Q ∈ ellw.frame.viableHeads)
    {y : Fin (Fintype.card V)} {i : Nat} (hy : y ∈ H ((projectedTrace S epochOf rho hn).time i))
    (hilo : lo ≤ (projectedTrace S epochOf rho hn).time i)
    (hihi : (projectedTrace S epochOf rho hn).time i ≤ hi)
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (projectedTrace S epochOf rho hn).projAC.CallAt y i ell)
    (hcall : ell.call = .proposal)
    (hti : (projectedTrace S epochOf rho hn).time i = (S.params (pubOf E) hn).ts (s + 1 : Nat))
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)}
    (hd : (AC.acProposal (S.params (pubOf E) hn)
      ((projectedTrace S epochOf rho hn).projAC.state y i) ell.frame
      ((projectedTrace S epochOf rho hn).time i)).2 = some (d, pay))
    (hf : ∀ r ∈ ({s, s + 1} : Finset Nat),
      2 * (CK.committee r ∩ (H ((projectedTrace S epochOf rho hn).time i))ᶜ).ncard <
        (S.params (pubOf E) hn).committeeSize) :
    Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) X d.head := by
  apply Healing.Growing.optimistic_next_proposal_of_early_call_atWith facts crossing hrun hac
    hPK hsize hinput hac.localRun.coherent hframe geometry hhorizon hbudget hsync hcatch hg
    hx hopt hXD hXQ hw halo hahi ha hat hvi hy hilo hihi hc hcall hti hd
  · intro k hki C CV
    exact projected_proposal_no_optimistic S epochOf rho hn hv proposer
      (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot) hac hPK hc hcall hti
      (hf (s + 1) (by simp)) y k
      (hac.localRun.antitone (hac.localRun.time_mono hki.le) hy) hki C CV
  · exact hf s (by simp)

/-- Later native proposal chronology supplies the no-newer-lock input of
early-call propagation. Committee budgets are read at each receiving proposal. -/
theorem later_heads_of_early_call
    (hv : rho.ExecutionValid)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    {law : OnBlockLaw (S.params (pubOf E) hn).toParams (AC.Payload (Fintype.card V))}
    {labels : RunTrace.EventLabels (goldilocksNode (S.params (pubOf E) hn))}
    {proposer : Nat → Fin (Fintype.card V)} {ini acini}
    {ownOrigin : Fin (Fintype.card V) → Nat → Blk (S.params (pubOf E) hn) → Prop}
    {H : Time → Set (Fin (Fintype.card V))}
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S epochOf rho hn) H)
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Growing.GoldilocksRunWith law labels proposer
      (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot) H
      (projectedTrace S epochOf rho hn) ini ownOrigin)
    {CK : AC.CommitteeDict (Fintype.card V)}
    (hac : AC.Growing.ACRun proposer (projectedTrace S epochOf rho hn).projAC H
      ((projectedTrace S epochOf rho hn).HonestBlocksAt H) acini)
    (hPK : AC.CommitteePAt CK (projectedTrace S epochOf rho hn).projAC H)
    (hTK : AC.CommitteeTAt CK (projectedTrace S epochOf rho hn).projAC H)
    (hsize : ∀ s, (CK.committee s).ncard = (S.params (pubOf E) hn).committeeSize)
    (hinput : ∀ v j src a, v ∈ H ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).CallAt v j (.fg (.attest src (some a))) →
      let σ := ((projectedTrace S epochOf rho hn).state v j).fg.σ
        (((projectedTrace S epochOf rho hn).state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    {lo hi g : Time} {M s N : Nat} {isTop : Prop} {J : Blk (S.params (pubOf E) hn)}
    (hframe : Generic.FrameWindow (projectedTrace S epochOf rho hn) H lo hi M isTop J)
    (geometry : Generic.HeldStoreGeometry hi (projectedTrace S epochOf rho hn) H)
    (hhorizon : ∀ horizon ∈ (projectedTrace S epochOf rho hn).observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, y ∈ H ((projectedTrace S epochOf rho hn).time j) →
      lo ≤ (projectedTrace S epochOf rho hn).time j → (projectedTrace S epochOf rho
          hn).time j ≤ hi →
      ∀ cfg Q root k, facts.Counted y j cfg Q root k → facts.LiveBudget cfg hi)
    (hsync : ∀ m, s + 1 ≤ m → m + 1 ≤ N →
      SyncACAt (goldilocksNode (S.params (pubOf E) hn)) H
        ((projectedTrace S epochOf rho hn).HonestBlocksAt H)
        g ((S.params (pubOf E) hn).ts m + 2 * (S.params (pubOf E) hn).Δ)
        (projectedTrace S epochOf rho hn).projAC)
    (hcatch : ∀ w kw B, w ∈ H ((projectedTrace S epochOf rho hn).time kw) →
      (projectedTrace S epochOf rho hn).projAC.AcceptAt w kw B →
      (projectedTrace S epochOf rho hn).time kw < AC.gbar g → ∀ y i ell,
      y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      (projectedTrace S epochOf rho hn).projAC.CallAt y i ell →
      AC.gbar g + 2 * (S.params (pubOf E) hn).Δ ≤ (projectedTrace S epochOf rho hn).time i →
      Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, (projectedTrace S epochOf rho hn).projAC.AcceptAt y k B ∧
        (projectedTrace S epochOf rho hn).time k < AC.gbar g + 2 * (S.params (pubOf E) hn).Δ)
    (hg : AC.gbar g ≤ (S.params (pubOf E) hn).ts s)
    (hlo : lo ≤ (S.params (pubOf E) hn).ts (s + 1 : Nat))
    {X Q : Blk (S.params (pubOf E) hn)}
    (hXQ : Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) X Q)
    {w : Fin (Fintype.card V)} {a : Nat} (hw : w ∈ H ((projectedTrace S epochOf rho hn).time a))
    (halo : lo ≤ (projectedTrace S epochOf rho hn).time a)
    (hahi : (projectedTrace S epochOf rho hn).time a ≤ hi)
    {ellw : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (ha : (projectedTrace S epochOf rho hn).projAC.CallAt w a ellw)
    (hat : (projectedTrace S epochOf rho hn).time a <
      (S.params (pubOf E) hn).ts s + 2 * (S.params (pubOf E) hn).Δ)
    (hvi : Q ∈ ellw.frame.viableHeads)
    (hbase : ∀ y i e, y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      AC.VoteAt (projectedTrace S epochOf rho hn).projAC y i e →
      (projectedTrace S epochOf rho hn).time i ≤ hi → e.msg.slot = s + 1 →
      AC.VoteExtends ((projectedTrace S epochOf rho hn).HonestBlocksAt H) e.msg X)
    (hbatch : ∀ m, s + 1 ≤ m → m + 1 ≤ N → ∀ y i ell e,
      y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      AC.CastAt (projectedTrace S epochOf rho hn).projAC y i ell e → e.msg.slot = m + 1 →
      (projectedTrace S epochOf rho hn).time i ≤ hi →
      (∀ x ∈ CK.committee m ∩ H ((projectedTrace S epochOf rho hn).time i), ∃ q e',
        AC.VoteAt (projectedTrace S epochOf rho hn).projAC x q e' ∧ e'.msg.slot = m ∧
        (projectedTrace S epochOf rho hn).time q ≤
          (S.params (pubOf E) hn).ts m + (S.params (pubOf E) hn).Δ) ∧
      AC.FaultBoundK CK m (projectedTrace S epochOf rho hn).projAC
        (H ((projectedTrace S epochOf rho hn).time i)) ((projectedTrace S epochOf rho hn).time i) ∧
      2 * (CK.committee (m + 1) ∩ (H ((projectedTrace S epochOf rho hn).time i))ᶜ).ncard <
        (S.params (pubOf E) hn).committeeSize)
    (hproposal : ∀ m, s + 1 ≤ m → m + 1 ≤ N → ∀ y i ell,
      y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      (projectedTrace S epochOf rho hn).projAC.CallAt y i ell → ell.call = .proposal →
      (projectedTrace S epochOf rho hn).time i = (S.params (pubOf E) hn).ts (m + 1 : Nat) →
      (projectedTrace S epochOf rho hn).time i ≤ hi →
      (∀ r ∈ ({m, m + 1} : Finset Nat),
        2 * (CK.committee r ∩ (H ((projectedTrace S epochOf rho hn).time i))ᶜ).ncard <
          (S.params (pubOf E) hn).committeeSize) ∧
      (S.params (pubOf E) hn).committeeSize ≤
        2 * {x | x ∈ H ((projectedTrace S epochOf rho hn).time i) ∧ ∃ j e,
          AC.VoteAt ((projectedTrace S epochOf rho hn).projAC.upTo
            ((projectedTrace S epochOf rho hn).time i)) x j e ∧ e.msg.slot = m}.ncard ∧
      (∀ v ∈ ((projectedTrace S epochOf rho hn).projAC.state y i).pool m, v.val ∈ CK.committee m) ∧
      (∀ d pay,
        (AC.acProposal (S.params (pubOf E) hn) ((projectedTrace S epochOf rho hn).projAC.state y i)
          ell.frame ((projectedTrace S epochOf rho hn).time i)).2 = some (d, pay) →
        ∀ x ∈ H ((projectedTrace S epochOf rho hn).time i), ∀ j e,
        AC.VoteAt (projectedTrace S epochOf rho hn).projAC x j e →
        (projectedTrace S epochOf rho hn).time j ≤ (projectedTrace S epochOf rho hn).time i →
        e.msg.slot = m →
        ∀ head ∈ (projectedTrace S epochOf rho hn).HonestBlocksAt H, head.root = e.msg.head →
        Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) ell.frame.F head →
        AC.HeldAtProposal ((projectedTrace S epochOf rho hn).projAC.state y i)
          ell.frame m e.msg)) :
    ∀ r, s + 1 ≤ r → r ≤ N →
      (∀ y i e, y ∈ H ((projectedTrace S epochOf rho hn).time i) →
        AC.VoteAt (projectedTrace S epochOf rho hn).projAC y i e →
        (projectedTrace S epochOf rho hn).time i ≤ hi → e.msg.slot = r →
        AC.VoteExtends ((projectedTrace S epochOf rho hn).HonestBlocksAt H) e.msg X) ∧
      (s + 2 ≤ r → ∀ y i ell, y ∈ H ((projectedTrace S epochOf rho hn).time i) →
        (projectedTrace S epochOf rho hn).projAC.CallAt y i ell → ell.call = .proposal →
        (projectedTrace S epochOf rho hn).time i = (S.params (pubOf E) hn).ts r →
        (projectedTrace S epochOf rho hn).time i ≤ hi → ∀ d pay,
        (AC.acProposal (S.params (pubOf E) hn) ((projectedTrace S epochOf rho hn).projAC.state y i)
          ell.frame ((projectedTrace S epochOf rho hn).time i)).2 = some (d, pay) →
          Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) X d.head) := by
  apply Healing.Growing.later_heads_of_early_call_atWith facts crossing hrun hac hPK hTK hsize
    hinput hframe geometry hhorizon hbudget hsync hcatch hg hlo hXQ hw halo hahi ha hat hvi
    hbase hbatch
  intro m hsm hmN y i ell hy hc hcall hti hib
  obtain ⟨hf, hhalf, hpool, hP⟩ := hproposal m hsm hmN y i ell hy hc hcall hti hib
  refine ⟨?_, hf m (by simp), hhalf, hpool, hP⟩
  intro k hki C CV
  exact projected_proposal_no_optimistic S epochOf rho hn hv proposer
    (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot) hac hPK hc hcall hti
    (hf (m + 1) (by simp)) y k
    (hac.localRun.antitone (hac.localRun.time_mono hki.le) hy) hki C CV

/-- An actual optimistic write supplies the first votes and proposal; native
later propagation then retains the same prefix at every subsequent slot. -/
theorem optimistic_later_heads_of_early_call
    (hv : rho.ExecutionValid)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    {law : OnBlockLaw (S.params (pubOf E) hn).toParams (AC.Payload (Fintype.card V))}
    {labels : RunTrace.EventLabels (goldilocksNode (S.params (pubOf E) hn))}
    {proposer : Nat → Fin (Fintype.card V)} {ini acini}
    {ownOrigin : Fin (Fintype.card V) → Nat → Blk (S.params (pubOf E) hn) → Prop}
    {H : Time → Set (Fin (Fintype.card V))}
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S epochOf rho hn) H)
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Growing.GoldilocksRunWith law labels proposer
      (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot) H
      (projectedTrace S epochOf rho hn) ini ownOrigin)
    {CK : AC.CommitteeDict (Fintype.card V)}
    (hac : AC.Growing.ACRun proposer (projectedTrace S epochOf rho hn).projAC H
      ((projectedTrace S epochOf rho hn).HonestBlocksAt H) acini)
    (hPK : AC.CommitteePAt CK (projectedTrace S epochOf rho hn).projAC H)
    (hTK : AC.CommitteeTAt CK (projectedTrace S epochOf rho hn).projAC H)
    (hsize : ∀ s, (CK.committee s).ncard = (S.params (pubOf E) hn).committeeSize)
    (hinput : ∀ v j src a, v ∈ H ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).CallAt v j (.fg (.attest src (some a))) →
      let σ := ((projectedTrace S epochOf rho hn).state v j).fg.σ
        (((projectedTrace S epochOf rho hn).state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    {lo hi g : Time} {M s N : Nat} {isTop : Prop} {J : Blk (S.params (pubOf E) hn)}
    (hframe : Generic.FrameWindow (projectedTrace S epochOf rho hn) H lo hi M isTop J)
    (geometry : Generic.HeldStoreGeometry hi (projectedTrace S epochOf rho hn) H)
    (hhorizon : ∀ horizon ∈ (projectedTrace S epochOf rho hn).observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, y ∈ H ((projectedTrace S epochOf rho hn).time j) →
      lo ≤ (projectedTrace S epochOf rho hn).time j → (projectedTrace S epochOf rho
          hn).time j ≤ hi →
      ∀ cfg Q root k, facts.Counted y j cfg Q root k → facts.LiveBudget cfg hi)
    (hsync : ∀ m, s ≤ m → m + 1 ≤ N →
      SyncACAt (goldilocksNode (S.params (pubOf E) hn)) H
        ((projectedTrace S epochOf rho hn).HonestBlocksAt H)
        g ((S.params (pubOf E) hn).ts m + 2 * (S.params (pubOf E) hn).Δ)
        (projectedTrace S epochOf rho hn).projAC)
    (hcatch : ∀ w kw B, w ∈ H ((projectedTrace S epochOf rho hn).time kw) →
      (projectedTrace S epochOf rho hn).projAC.AcceptAt w kw B →
      (projectedTrace S epochOf rho hn).time kw < AC.gbar g → ∀ y i ell,
      y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      (projectedTrace S epochOf rho hn).projAC.CallAt y i ell →
      AC.gbar g + 2 * (S.params (pubOf E) hn).Δ ≤ (projectedTrace S epochOf rho hn).time i →
      Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, (projectedTrace S epochOf rho hn).projAC.AcceptAt y k B ∧
        (projectedTrace S epochOf rho hn).time k < AC.gbar g + 2 * (S.params (pubOf E) hn).Δ)
    (hg : AC.gbar g ≤ (S.params (pubOf E) hn).ts s)
    (hlo : lo ≤ (S.params (pubOf E) hn).ts (s + 1 : Nat))
    {X Q D : Blk (S.params (pubOf E) hn)} {x : Fin (Fintype.card V)} {c : Nat}
    (hx : x ∈ H ((projectedTrace S epochOf rho hn).time c)) {CV : Set (AC.Vote (Fintype.card V))}
    (hopt : AC.OptimisticLockAt (projectedTrace S epochOf rho hn).projAC x c s D CV)
    (hXD : Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) X D)
    (hXQ : Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) X Q)
    {w : Fin (Fintype.card V)} {a : Nat} (hw : w ∈ H ((projectedTrace S epochOf rho hn).time a))
    (halo : lo ≤ (projectedTrace S epochOf rho hn).time a)
    (hahi : (projectedTrace S epochOf rho hn).time a ≤ hi)
    {ellw : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (ha : (projectedTrace S epochOf rho hn).projAC.CallAt w a ellw)
    (hat : (projectedTrace S epochOf rho hn).time a <
      (S.params (pubOf E) hn).ts s + 2 * (S.params (pubOf E) hn).Δ)
    (hvi : Q ∈ ellw.frame.viableHeads)
    (hfirst : ∀ y i ell e, y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      AC.CastAt (projectedTrace S epochOf rho hn).projAC y i ell e → e.msg.slot = s + 1 →
      (projectedTrace S epochOf rho hn).time i ≤ hi →
      2 * (CK.committee s ∩ (H ((projectedTrace S epochOf rho hn).time i))ᶜ).ncard <
        (S.params (pubOf E) hn).committeeSize ∧
      2 * (CK.committee (s + 1) ∩ (H ((projectedTrace S epochOf rho hn).time i))ᶜ).ncard <
        (S.params (pubOf E) hn).committeeSize)
    (hbatch : ∀ m, s + 1 ≤ m → m + 1 ≤ N → ∀ y i ell e,
      y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      AC.CastAt (projectedTrace S epochOf rho hn).projAC y i ell e → e.msg.slot = m + 1 →
      (projectedTrace S epochOf rho hn).time i ≤ hi →
      (∀ x ∈ CK.committee m ∩ H ((projectedTrace S epochOf rho hn).time i), ∃ q e',
        AC.VoteAt (projectedTrace S epochOf rho hn).projAC x q e' ∧ e'.msg.slot = m ∧
        (projectedTrace S epochOf rho hn).time q ≤
          (S.params (pubOf E) hn).ts m + (S.params (pubOf E) hn).Δ) ∧
      AC.FaultBoundK CK m (projectedTrace S epochOf rho hn).projAC
        (H ((projectedTrace S epochOf rho hn).time i)) ((projectedTrace S epochOf rho hn).time i) ∧
      2 * (CK.committee (m + 1) ∩ (H ((projectedTrace S epochOf rho hn).time i))ᶜ).ncard <
        (S.params (pubOf E) hn).committeeSize)
    (hproposal : ∀ m, s ≤ m → m + 1 ≤ N → ∀ y i ell,
      y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      (projectedTrace S epochOf rho hn).projAC.CallAt y i ell → ell.call = .proposal →
      (projectedTrace S epochOf rho hn).time i = (S.params (pubOf E) hn).ts (m + 1 : Nat) →
      (projectedTrace S epochOf rho hn).time i ≤ hi →
      (∀ r ∈ ({m, m + 1} : Finset Nat),
        2 * (CK.committee r ∩ (H ((projectedTrace S epochOf rho hn).time i))ᶜ).ncard <
          (S.params (pubOf E) hn).committeeSize) ∧
      (S.params (pubOf E) hn).committeeSize ≤
        2 * {x | x ∈ H ((projectedTrace S epochOf rho hn).time i) ∧ ∃ j e,
          AC.VoteAt ((projectedTrace S epochOf rho hn).projAC.upTo
            ((projectedTrace S epochOf rho hn).time i)) x j e ∧ e.msg.slot = m}.ncard ∧
      (∀ v ∈ ((projectedTrace S epochOf rho hn).projAC.state y i).pool m, v.val ∈ CK.committee m) ∧
      (∀ d pay,
        (AC.acProposal (S.params (pubOf E) hn) ((projectedTrace S epochOf rho hn).projAC.state y i)
          ell.frame ((projectedTrace S epochOf rho hn).time i)).2 = some (d, pay) →
        ∀ x ∈ H ((projectedTrace S epochOf rho hn).time i), ∀ j e,
        AC.VoteAt (projectedTrace S epochOf rho hn).projAC x j e →
        (projectedTrace S epochOf rho hn).time j ≤ (projectedTrace S epochOf rho hn).time i →
        e.msg.slot = m →
        ∀ head ∈ (projectedTrace S epochOf rho hn).HonestBlocksAt H, head.root = e.msg.head →
        Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) ell.frame.F head →
        AC.HeldAtProposal ((projectedTrace S epochOf rho hn).projAC.state y i)
          ell.frame m e.msg)) :
    ∀ r, s + 1 ≤ r → r ≤ N →
      (∀ y i e, y ∈ H ((projectedTrace S epochOf rho hn).time i) →
        AC.VoteAt (projectedTrace S epochOf rho hn).projAC y i e →
        (projectedTrace S epochOf rho hn).time i ≤ hi → e.msg.slot = r →
        AC.VoteExtends ((projectedTrace S epochOf rho hn).HonestBlocksAt H) e.msg X) ∧
      (∀ y i ell, y ∈ H ((projectedTrace S epochOf rho hn).time i) →
        (projectedTrace S epochOf rho hn).projAC.CallAt y i ell → ell.call = .proposal →
        (projectedTrace S epochOf rho hn).time i = (S.params (pubOf E) hn).ts r →
        (projectedTrace S epochOf rho hn).time i ≤ hi → ∀ d pay,
        (AC.acProposal (S.params (pubOf E) hn) ((projectedTrace S epochOf rho hn).projAC.state y i)
          ell.frame ((projectedTrace S epochOf rho hn).time i)).2 = some (d, pay) →
          Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) X d.head) := by
  intro r hr hrN
  have hsync0 := hsync s le_rfl (hr.trans hrN)
  have hbase := Healing.Growing.optimistic_next_votes_of_early_call_atWith facts crossing
    hrun hac hPK hTK hsize hinput hac.localRun.coherent hframe geometry hhorizon hbudget
    hsync0 hcatch hg hlo hx hopt hXD hXQ hw halo hahi ha hat hvi hfirst
  obtain ⟨hvotes, hprops⟩ := later_heads_of_early_call S epochOf rho hn hv facts crossing hrun hac
    hPK hTK hsize hinput hframe geometry hhorizon hbudget
    (fun m hsm hmN => hsync m (by omega) hmN) hcatch hg hlo hXQ hw halo hahi ha hat hvi
    hbase hbatch (fun m hsm hmN y i ell hy hc hcall hti hib => by
      obtain ⟨hf, hh, hp, hheld⟩ := hproposal m (by omega) hmN y i ell hy hc hcall hti hib
      exact ⟨hf, hh, hp, hheld⟩) r hr hrN
  refine ⟨hvotes, ?_⟩
  by_cases heq : r = s + 1
  · subst r
    intro y i ell hy hc hcall hti hib d pay hd
    exact optimistic_next_proposal_of_early_call S epochOf rho hn hv facts crossing hrun hac hPK
      hsize hinput hframe geometry hhorizon hbudget hsync0 hcatch hg hx hopt hXD hXQ
      hw halo hahi ha hat hvi hy (hti ▸ hlo) hib hc hcall hti hd
      (hproposal s le_rfl hrN y i ell hy hc hcall hti hib).1
  · exact hprops (by omega)

/-- Native proposal chronology discharges regular propagation's exclusion of
earlier optimistic writers, with both budgets checked at the receiving cut. -/
theorem regular_later_heads_of_early_call
    (hv : rho.ExecutionValid)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    {law : OnBlockLaw (S.params (pubOf E) hn).toParams (AC.Payload (Fintype.card V))}
    {labels : RunTrace.EventLabels (goldilocksNode (S.params (pubOf E) hn))}
    {proposer : Nat → Fin (Fintype.card V)} {ini acini}
    {ownOrigin : Fin (Fintype.card V) → Nat → Blk (S.params (pubOf E) hn) → Prop}
    {H : Time → Set (Fin (Fintype.card V))}
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S epochOf rho hn) H)
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Growing.GoldilocksRunWith law labels proposer
      (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot) H
      (projectedTrace S epochOf rho hn) ini ownOrigin)
    {CK : AC.CommitteeDict (Fintype.card V)}
    (hac : AC.Growing.ACRun proposer (projectedTrace S epochOf rho hn).projAC H
      ((projectedTrace S epochOf rho hn).HonestBlocksAt H) acini)
    (hPK : AC.CommitteePAt CK (projectedTrace S epochOf rho hn).projAC H)
    (hTK : AC.CommitteeTAt CK (projectedTrace S epochOf rho hn).projAC H)
    (hsize : ∀ s, (CK.committee s).ncard = (S.params (pubOf E) hn).committeeSize)
    (hinput : ∀ v j src a, v ∈ H ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).CallAt v j (.fg (.attest src (some a))) →
      let σ := ((projectedTrace S epochOf rho hn).state v j).fg.σ
        (((projectedTrace S epochOf rho hn).state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    {lo hi g : Time} {M s N : Nat} {isTop : Prop} {J : Blk (S.params (pubOf E) hn)}
    (hframe : Generic.FrameWindow (projectedTrace S epochOf rho hn) H lo hi M isTop J)
    (geometry : Generic.HeldStoreGeometry hi (projectedTrace S epochOf rho hn) H)
    (hhorizon : ∀ horizon ∈ (projectedTrace S epochOf rho hn).observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, y ∈ H ((projectedTrace S epochOf rho hn).time j) →
      lo ≤ (projectedTrace S epochOf rho hn).time j → (projectedTrace S epochOf rho
          hn).time j ≤ hi →
      ∀ cfg Q root k, facts.Counted y j cfg Q root k → facts.LiveBudget cfg hi)
    (hsync : ∀ a b, g ≤ a → b ≤ hi →
      SyncACAt (goldilocksNode (S.params (pubOf E) hn)) H
        ((projectedTrace S epochOf rho hn).HonestBlocksAt H) a b
        (projectedTrace S epochOf rho hn).projAC)
    (hcatch : ∀ w kw B, w ∈ H ((projectedTrace S epochOf rho hn).time kw) →
      (projectedTrace S epochOf rho hn).projAC.AcceptAt w kw B →
      (projectedTrace S epochOf rho hn).time kw < AC.gbar g → ∀ y i ell,
      y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      (projectedTrace S epochOf rho hn).projAC.CallAt y i ell →
      AC.gbar g + 2 * (S.params (pubOf E) hn).Δ ≤ (projectedTrace S epochOf rho hn).time i →
      Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, (projectedTrace S epochOf rho hn).projAC.AcceptAt y k B ∧
        (projectedTrace S epochOf rho hn).time k < AC.gbar g + 2 * (S.params (pubOf E) hn).Δ)
    (hg : AC.gbar g ≤ (S.params (pubOf E) hn).ts s)
    (hslow : AC.gbar g ≤ (S.params (pubOf E) hn).ts
      ((s : Int) - (S.params (pubOf E) hn).k + 1))
    (hlo : lo ≤ (S.params (pubOf E) hn).ts (s + 1 : Nat))
    (hN : (S.params (pubOf E) hn).ts N + (S.params (pubOf E) hn).Δ ≤ hi)
    {D Q : Blk (S.params (pubOf E) hn)} {x : Fin (Fintype.card V)} {c : Nat}
    (hx : x ∈ H ((projectedTrace S epochOf rho hn).time c))
    (horigin : (∃ CV, AC.FastUpdateAt (projectedTrace S epochOf rho hn).projAC x c s D CV) ∨
      AC.SlowLockAt (projectedTrace S epochOf rho hn).projAC x c s D)
    (hchi : (projectedTrace S epochOf rho hn).time c ≤ hi)
    (hDQ : Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) D Q)
    {w : Fin (Fintype.card V)} {a : Nat} (hw : w ∈ H ((projectedTrace S epochOf rho hn).time a))
    (halo : lo ≤ (projectedTrace S epochOf rho hn).time a)
    (hahi : (projectedTrace S epochOf rho hn).time a ≤ hi)
    {ellw : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (ha : (projectedTrace S epochOf rho hn).projAC.CallAt w a ellw)
    (hat : (projectedTrace S epochOf rho hn).time a <
      (S.params (pubOf E) hn).ts s + 2 * (S.params (pubOf E) hn).Δ)
    (hvi : Q ∈ ellw.frame.viableHeads)
    (hfirst : ∀ y i ell e, y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      AC.CastAt (projectedTrace S epochOf rho hn).projAC y i ell e → e.msg.slot = s + 1 →
      (projectedTrace S epochOf rho hn).time i ≤ hi →
      AC.FaultBoundK CK s (projectedTrace S epochOf rho hn).projAC
        (H ((projectedTrace S epochOf rho hn).time i)) ((projectedTrace S epochOf rho hn).time i) ∧
      2 * (CK.committee (s + 1) ∩ (H ((projectedTrace S epochOf rho hn).time i))ᶜ).ncard <
        (S.params (pubOf E) hn).committeeSize)
    (hbatch : ∀ m, s + 1 ≤ m → m + 1 ≤ N → ∀ y i ell e,
      y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      AC.CastAt (projectedTrace S epochOf rho hn).projAC y i ell e → e.msg.slot = m + 1 →
      (projectedTrace S epochOf rho hn).time i ≤ hi →
      (∀ x ∈ CK.committee m ∩ H ((projectedTrace S epochOf rho hn).time i), ∃ q e',
        AC.VoteAt (projectedTrace S epochOf rho hn).projAC x q e' ∧ e'.msg.slot = m ∧
        (projectedTrace S epochOf rho hn).time q ≤
          (S.params (pubOf E) hn).ts m + (S.params (pubOf E) hn).Δ) ∧
      AC.FaultBoundK CK m (projectedTrace S epochOf rho hn).projAC
        (H ((projectedTrace S epochOf rho hn).time i)) ((projectedTrace S epochOf rho hn).time i) ∧
      2 * (CK.committee (m + 1) ∩ (H ((projectedTrace S epochOf rho hn).time i))ᶜ).ncard <
        (S.params (pubOf E) hn).committeeSize)
    (hproposal : ∀ m, s + 1 ≤ m → m + 1 ≤ N → ∀ y i ell,
      y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      (projectedTrace S epochOf rho hn).projAC.CallAt y i ell → ell.call = .proposal →
      (projectedTrace S epochOf rho hn).time i = (S.params (pubOf E) hn).ts (m + 1 : Nat) →
      (projectedTrace S epochOf rho hn).time i ≤ hi →
      (∀ r ∈ ({m, m + 1} : Finset Nat),
        2 * (CK.committee r ∩ (H ((projectedTrace S epochOf rho hn).time i))ᶜ).ncard <
          (S.params (pubOf E) hn).committeeSize) ∧
      (S.params (pubOf E) hn).committeeSize ≤
        2 * {x | x ∈ H ((projectedTrace S epochOf rho hn).time i) ∧ ∃ j e,
          AC.VoteAt ((projectedTrace S epochOf rho hn).projAC.upTo
            ((projectedTrace S epochOf rho hn).time i)) x j e ∧ e.msg.slot = m}.ncard ∧
      (∀ v ∈ ((projectedTrace S epochOf rho hn).projAC.state y i).pool m, v.val ∈ CK.committee m) ∧
      (∀ d pay,
        (AC.acProposal (S.params (pubOf E) hn) ((projectedTrace S epochOf rho hn).projAC.state y i)
          ell.frame ((projectedTrace S epochOf rho hn).time i)).2 = some (d, pay) →
        ∀ x ∈ H ((projectedTrace S epochOf rho hn).time i), ∀ j e,
        AC.VoteAt (projectedTrace S epochOf rho hn).projAC x j e →
        (projectedTrace S epochOf rho hn).time j ≤ (projectedTrace S epochOf rho hn).time i →
        e.msg.slot = m →
        ∀ head ∈ (projectedTrace S epochOf rho hn).HonestBlocksAt H, head.root = e.msg.head →
        Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) ell.frame.F head →
        AC.HeldAtProposal ((projectedTrace S epochOf rho hn).projAC.state y i)
          ell.frame m e.msg)) :
    ∀ r, s + 1 ≤ r → r ≤ N →
      (∀ y i e, y ∈ H ((projectedTrace S epochOf rho hn).time i) →
        AC.VoteAt (projectedTrace S epochOf rho hn).projAC y i e →
        (projectedTrace S epochOf rho hn).time i ≤ hi → e.msg.slot = r →
        AC.VoteExtends ((projectedTrace S epochOf rho hn).HonestBlocksAt H) e.msg D) ∧
      (s + 2 ≤ r → ∀ y i ell, y ∈ H ((projectedTrace S epochOf rho hn).time i) →
        (projectedTrace S epochOf rho hn).projAC.CallAt y i ell → ell.call = .proposal →
        (projectedTrace S epochOf rho hn).time i = (S.params (pubOf E) hn).ts r →
        (projectedTrace S epochOf rho hn).time i ≤ hi → ∀ d pay,
        (AC.acProposal (S.params (pubOf E) hn) ((projectedTrace S epochOf rho hn).projAC.state y i)
          ell.frame ((projectedTrace S epochOf rho hn).time i)).2 = some (d, pay) →
          Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) D d.head) := by
  apply Healing.Growing.regular_later_heads_of_early_call_atWith facts crossing hrun hac
    hPK hTK hsize hinput hframe geometry hhorizon hbudget hsync hcatch hg hslow hlo hN
    hx horigin hchi hDQ hw halo hahi ha hat hvi hfirst hbatch
  intro m hsm hmN y i ell hy hc hcall hti hib
  obtain ⟨hf, hhalf, hpool, hP⟩ := hproposal m hsm hmN y i ell hy hc hcall hti hib
  refine ⟨?_, hf m (by simp), hhalf, hpool,
    hP⟩
  intro k hki C CV
  exact projected_proposal_no_optimistic S epochOf rho hn hv proposer
    (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot) hac hPK hc hcall hti
    (hf (m + 1) (by simp)) y k
    (hac.localRun.antitone (hac.localRun.time_mono hki.le) hy) hki C CV

/-- Native tick totality supplies the pre-freeze call in result classification.
No additional scheduling or early-viability assumption is needed. -/
theorem regular_result_classification_of_window
    (hv : rho.ExecutionValid)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    {law : OnBlockLaw (S.params (pubOf E) hn).toParams (AC.Payload (Fintype.card V))}
    {labels : RunTrace.EventLabels (goldilocksNode (S.params (pubOf E) hn))}
    {proposer : Nat → Fin (Fintype.card V)} {ini acini}
    {ownOrigin : Fin (Fintype.card V) → Nat → Blk (S.params (pubOf E) hn) → Prop}
    {H : Time → Set (Fin (Fintype.card V))}
    (hH : ∀ y t, y ∈ H t → rho.key y ∉ rho.faultyAt t)
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S epochOf rho hn) H)
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Growing.GoldilocksRunWith law labels proposer
      (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot) H
      (projectedTrace S epochOf rho hn) ini ownOrigin)
    {CK : AC.CommitteeDict (Fintype.card V)}
    (hac : AC.Growing.ACRun proposer (projectedTrace S epochOf rho hn).projAC H
      ((projectedTrace S epochOf rho hn).HonestBlocksAt H) acini)
    (hinput : ∀ v j src a, v ∈ H ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).CallAt v j (.fg (.attest src (some a))) →
      let σ := ((projectedTrace S epochOf rho hn).state v j).fg.σ
        (((projectedTrace S epochOf rho hn).state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    {s₀ s : Nat} {hi g : Time} {M : Nat} {isTop : Prop}
    {J : Blk (S.params (pubOf E) hn)}
    (hframe : Generic.FrameWindow (projectedTrace S epochOf rho hn) H
      ((S.params (pubOf E) hn).ts s₀) hi M isTop J)
    (geometry : Generic.HeldStoreGeometry hi (projectedTrace S epochOf rho hn) H)
    (hhorizon : ∀ horizon ∈ (projectedTrace S epochOf rho hn).observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, y ∈ H ((projectedTrace S epochOf rho hn).time j) →
      (S.params (pubOf E) hn).ts s₀ ≤ (projectedTrace S epochOf rho hn).time j →
      (projectedTrace S epochOf rho hn).time j ≤ hi →
      ∀ cfg Q root k, facts.Counted y j cfg Q root k → facts.LiveBudget cfg hi)
    (hsync : SyncACAt (goldilocksNode (S.params (pubOf E) hn)) H
      ((projectedTrace S epochOf rho hn).HonestBlocksAt H)
      g ((S.params (pubOf E) hn).ts s + (S.params (pubOf E) hn).Δ)
      (projectedTrace S epochOf rho hn).projAC)
    (hm : AC.gbar g + 4 * (S.params (pubOf E) hn).Δ ≤
      (S.params (pubOf E) hn).ts ((s - 1 : Nat) : Int))
    (hwarm : s₀ + (S.params (pubOf E) hn).k ≤ s) (hpos : 0 < s) (hs₀ : s₀ ≤ s - 1)
    (hawake : ∀ y t, y ∈ H t → AC.gbar g ≤ t → t ≤ hi →
      (projectedTrace S epochOf rho hn).awake y t)
    (hnr : ∀ y j, y ∈ H ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).projAC.RestartAt y j →
      (projectedTrace S epochOf rho hn).time j ≤ hi → (projectedTrace S epochOf rho
          hn).time j ≤ AC.gbar g)
    {x : Fin (Fintype.card V)} {c : Nat}
    (hx : x ∈ H ((projectedTrace S epochOf rho hn).time c))
    {C : Blk (S.params (pubOf E) hn)} {CV : Set (AC.Vote (Fintype.card V))}
    (hres : AC.ResultAt (projectedTrace S epochOf rho hn).projAC x c s C CV)
    (hchi : (projectedTrace S epochOf rho hn).time c ≤ hi)
    (hbatch : ∀ y ∈ CK.committee s ∩ H ((projectedTrace S epochOf rho hn).time c), ∃ q e,
      AC.VoteAt (projectedTrace S epochOf rho hn).projAC y q e ∧ e.msg.slot = s ∧
      (projectedTrace S epochOf rho hn).time q ≤
        (S.params (pubOf E) hn).ts s + (S.params (pubOf E) hn).Δ)
    (hpool : ∀ v ∈ ((projectedTrace S epochOf rho hn).projAC.state x c).pool s,
      v.val ∈ CK.committee s)
    (hf : 2 * (CK.committee s ∩ (H ((projectedTrace S epochOf rho hn).time c))ᶜ).ncard <
      (CK.committee s).ncard) :
    ∃ z q ell e Hd, z ∈ H ((projectedTrace S epochOf rho hn).time q) ∧ q < c ∧
      AC.CastAt (projectedTrace S epochOf rho hn).projAC z q ell e ∧ e.msg ∈ CV ∧
      e.msg.slot = s ∧ Hd ∈ ell.frame.tree ∧ Hd.root = e.msg.head ∧
      Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) C Hd ∧
      ((Hd ∈ AC.voteDomain (S.params (pubOf E) hn) e.readPoint ell.frame s ∧
        Hd ∈ ell.frame.viableHeads) ∨
      (Hd = AC.getAnchor (S.params (pubOf E) hn) e.readPoint ell.frame
          ((projectedTrace S epochOf rho hn).time q) ∧
        ∃ l ∈ e.readPoint.locks, l.slot = s ∧
        ∃ a ≤ q, ∃ D CV', z ∈ H ((projectedTrace S epochOf rho hn).time a) ∧
          AC.OptimisticLockAt (projectedTrace S epochOf rho hn).projAC z a s D CV' ∧
          (S.params (pubOf E) hn).ts s ≤ (projectedTrace S epochOf rho hn).time a ∧
          ∃ L ∈ (projectedTrace S epochOf rho hn).HonestBlocksAt H, L.root = l.block ∧
            ell.frame.Anc Hd L ∧ Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
                H) L D)) := by
  apply Healing.PU.regular_result_classification_of_window_atWith facts crossing hrun hac
    hinput hframe geometry hhorizon hbudget hsync hm hwarm hpos hs₀ ?_ hawake hnr
    hx hres hchi hbatch hpool hf
  intro y t hy _ hp hw
  have hw' : (nativeACTrace S epochOf rho hn).awake y t := by
    rw [nativeACTrace_awake_iff]
    exact (projectedTrace_awake S epochOf rho hn y t).mp hw
  obtain ⟨a, ell, ha, _, ht⟩ :=
    nativeACTrace_tick_of_awake S epochOf rho hn hv (hH y t hy) hp hw'
  refine ⟨a, ell, (projectedTrace_projAC_callAt S epochOf rho hn y a ell).mpr ha, ?_⟩
  simpa only [nativeACTrace_time_eq, projectedTrace_time] using ht

/-- Native scheduling and proposal chronology discharge the regular propagation
services; the actual result supplies the early viable witness internally. -/
theorem regular_later_heads_of_window
    (hv : rho.ExecutionValid)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    {law : OnBlockLaw (S.params (pubOf E) hn).toParams (AC.Payload (Fintype.card V))}
    {labels : RunTrace.EventLabels (goldilocksNode (S.params (pubOf E) hn))}
    {proposer : Nat → Fin (Fintype.card V)} {ini acini}
    {ownOrigin : Fin (Fintype.card V) → Nat → Blk (S.params (pubOf E) hn) → Prop}
    {H : Time → Set (Fin (Fintype.card V))}
    (hH : ∀ y t, y ∈ H t → rho.key y ∉ rho.faultyAt t)
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S epochOf rho hn) H)
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Growing.GoldilocksRunWith law labels proposer
      (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot) H
      (projectedTrace S epochOf rho hn) ini ownOrigin)
    {CK : AC.CommitteeDict (Fintype.card V)}
    (hac : AC.Growing.ACRun proposer (projectedTrace S epochOf rho hn).projAC H
      ((projectedTrace S epochOf rho hn).HonestBlocksAt H) acini)
    (hPK : AC.CommitteePAt CK (projectedTrace S epochOf rho hn).projAC H)
    (hTK : AC.CommitteeTAt CK (projectedTrace S epochOf rho hn).projAC H)
    (hsize : ∀ s, (CK.committee s).ncard = (S.params (pubOf E) hn).committeeSize)
    (hinput : ∀ v j src a, v ∈ H ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).CallAt v j (.fg (.attest src (some a))) →
      let σ := ((projectedTrace S epochOf rho hn).state v j).fg.σ
        (((projectedTrace S epochOf rho hn).state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    {s₀ s N : Nat} {hi g : Time} {M : Nat} {isTop : Prop}
    {J : Blk (S.params (pubOf E) hn)}
    (hframe : Generic.FrameWindow (projectedTrace S epochOf rho hn) H
      ((S.params (pubOf E) hn).ts s₀) hi M isTop J)
    (geometry : Generic.HeldStoreGeometry hi (projectedTrace S epochOf rho hn) H)
    (hhorizon : ∀ horizon ∈ (projectedTrace S epochOf rho hn).observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, y ∈ H ((projectedTrace S epochOf rho hn).time j) →
      (S.params (pubOf E) hn).ts s₀ ≤ (projectedTrace S epochOf rho hn).time j →
      (projectedTrace S epochOf rho hn).time j ≤ hi →
      ∀ cfg Q root k, facts.Counted y j cfg Q root k → facts.LiveBudget cfg hi)
    (hsync : ∀ a b, g ≤ a → b ≤ hi →
      SyncACAt (goldilocksNode (S.params (pubOf E) hn)) H
        ((projectedTrace S epochOf rho hn).HonestBlocksAt H) a b
        (projectedTrace S epochOf rho hn).projAC)
    (hcatch : ∀ w kw B, w ∈ H ((projectedTrace S epochOf rho hn).time kw) →
      (projectedTrace S epochOf rho hn).projAC.AcceptAt w kw B →
      (projectedTrace S epochOf rho hn).time kw < AC.gbar g → ∀ y i ell,
      y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      (projectedTrace S epochOf rho hn).projAC.CallAt y i ell →
      AC.gbar g + 2 * (S.params (pubOf E) hn).Δ ≤ (projectedTrace S epochOf rho hn).time i →
      Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, (projectedTrace S epochOf rho hn).projAC.AcceptAt y k B ∧
        (projectedTrace S epochOf rho hn).time k < AC.gbar g + 2 * (S.params (pubOf E) hn).Δ)
    (hm : AC.gbar g + 4 * (S.params (pubOf E) hn).Δ ≤
      (S.params (pubOf E) hn).ts ((s - 1 : Nat) : Int))
    (hwarm : s₀ + (S.params (pubOf E) hn).k ≤ s) (hpos : 0 < s) (hs₀ : s₀ ≤ s - 1)
    (hslow : AC.gbar g ≤ (S.params (pubOf E) hn).ts
      ((s : Int) - (S.params (pubOf E) hn).k + 1))
    (hN : (S.params (pubOf E) hn).ts N + (S.params (pubOf E) hn).Δ ≤ hi) (hsN : s ≤ N)
    (hawake : ∀ y t, y ∈ H t → AC.gbar g ≤ t → t ≤ hi →
      (projectedTrace S epochOf rho hn).awake y t)
    (hnr : ∀ y j, y ∈ H ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).projAC.RestartAt y j →
      (projectedTrace S epochOf rho hn).time j ≤ hi → (projectedTrace S epochOf rho
          hn).time j ≤ AC.gbar g)
    {D : Blk (S.params (pubOf E) hn)} {x : Fin (Fintype.card V)} {c : Nat}
    (hx : x ∈ H ((projectedTrace S epochOf rho hn).time c))
    (horigin : (∃ CV, AC.FastUpdateAt (projectedTrace S epochOf rho hn).projAC x c s D CV) ∨
      AC.SlowLockAt (projectedTrace S epochOf rho hn).projAC x c s D)
    (hchi : (projectedTrace S epochOf rho hn).time c ≤ hi)
    (hresultBatch : ∀ y ∈ CK.committee s ∩ H ((projectedTrace S epochOf rho hn).time c), ∃ q e,
      AC.VoteAt (projectedTrace S epochOf rho hn).projAC y q e ∧ e.msg.slot = s ∧
      (projectedTrace S epochOf rho hn).time q ≤
        (S.params (pubOf E) hn).ts s + (S.params (pubOf E) hn).Δ)
    (hresultPool : ∀ v ∈ ((projectedTrace S epochOf rho hn).projAC.state x c).pool s,
      v.val ∈ CK.committee s)
    (hresultHalf : 2 * (CK.committee s ∩ (H ((projectedTrace S epochOf rho hn).time c))ᶜ).ncard <
      (CK.committee s).ncard)
    (hfirst : ∀ y i ell e, y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      AC.CastAt (projectedTrace S epochOf rho hn).projAC y i ell e → e.msg.slot = s + 1 →
      (projectedTrace S epochOf rho hn).time i ≤ hi →
      AC.FaultBoundK CK s (projectedTrace S epochOf rho hn).projAC
        (H ((projectedTrace S epochOf rho hn).time i)) ((projectedTrace S epochOf rho hn).time i) ∧
      2 * (CK.committee (s + 1) ∩ (H ((projectedTrace S epochOf rho hn).time i))ᶜ).ncard <
        (S.params (pubOf E) hn).committeeSize)
    (hbatch : ∀ m, s + 1 ≤ m → m + 1 ≤ N → ∀ y i ell e,
      y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      AC.CastAt (projectedTrace S epochOf rho hn).projAC y i ell e → e.msg.slot = m + 1 →
      (projectedTrace S epochOf rho hn).time i ≤ hi →
      (∀ x ∈ CK.committee m ∩ H ((projectedTrace S epochOf rho hn).time i), ∃ q e',
        AC.VoteAt (projectedTrace S epochOf rho hn).projAC x q e' ∧ e'.msg.slot = m ∧
        (projectedTrace S epochOf rho hn).time q ≤
          (S.params (pubOf E) hn).ts m + (S.params (pubOf E) hn).Δ) ∧
      AC.FaultBoundK CK m (projectedTrace S epochOf rho hn).projAC
        (H ((projectedTrace S epochOf rho hn).time i)) ((projectedTrace S epochOf rho hn).time i) ∧
      2 * (CK.committee (m + 1) ∩ (H ((projectedTrace S epochOf rho hn).time i))ᶜ).ncard <
        (S.params (pubOf E) hn).committeeSize)
    (hproposal : ∀ m, s + 1 ≤ m → m + 1 ≤ N → ∀ y i ell,
      y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      (projectedTrace S epochOf rho hn).projAC.CallAt y i ell → ell.call = .proposal →
      (projectedTrace S epochOf rho hn).time i = (S.params (pubOf E) hn).ts (m + 1 : Nat) →
      (projectedTrace S epochOf rho hn).time i ≤ hi →
      (∀ r ∈ ({m, m + 1} : Finset Nat),
        2 * (CK.committee r ∩ (H ((projectedTrace S epochOf rho hn).time i))ᶜ).ncard <
          (S.params (pubOf E) hn).committeeSize) ∧
      (S.params (pubOf E) hn).committeeSize ≤
        2 * {x | x ∈ H ((projectedTrace S epochOf rho hn).time i) ∧ ∃ j e,
          AC.VoteAt ((projectedTrace S epochOf rho hn).projAC.upTo
            ((projectedTrace S epochOf rho hn).time i)) x j e ∧ e.msg.slot = m}.ncard ∧
      (∀ v ∈ ((projectedTrace S epochOf rho hn).projAC.state y i).pool m, v.val ∈ CK.committee m) ∧
      (∀ d pay,
        (AC.acProposal (S.params (pubOf E) hn) ((projectedTrace S epochOf rho hn).projAC.state y i)
          ell.frame ((projectedTrace S epochOf rho hn).time i)).2 = some (d, pay) →
        ∀ x ∈ H ((projectedTrace S epochOf rho hn).time i), ∀ j e,
        AC.VoteAt (projectedTrace S epochOf rho hn).projAC x j e →
        (projectedTrace S epochOf rho hn).time j ≤ (projectedTrace S epochOf rho hn).time i →
        e.msg.slot = m →
        ∀ head ∈ (projectedTrace S epochOf rho hn).HonestBlocksAt H, head.root = e.msg.head →
        Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) ell.frame.F head →
        AC.HeldAtProposal ((projectedTrace S epochOf rho hn).projAC.state y i)
          ell.frame m e.msg)) :
    ∀ r, s + 1 ≤ r → r ≤ N →
      (∀ y i e, y ∈ H ((projectedTrace S epochOf rho hn).time i) →
        AC.VoteAt (projectedTrace S epochOf rho hn).projAC y i e →
        (projectedTrace S epochOf rho hn).time i ≤ hi → e.msg.slot = r →
        AC.VoteExtends ((projectedTrace S epochOf rho hn).HonestBlocksAt H) e.msg D) ∧
      (s + 2 ≤ r → ∀ y i ell, y ∈ H ((projectedTrace S epochOf rho hn).time i) →
        (projectedTrace S epochOf rho hn).projAC.CallAt y i ell → ell.call = .proposal →
        (projectedTrace S epochOf rho hn).time i = (S.params (pubOf E) hn).ts r →
        (projectedTrace S epochOf rho hn).time i ≤ hi → ∀ d pay,
        (AC.acProposal (S.params (pubOf E) hn) ((projectedTrace S epochOf rho hn).projAC.state y i)
          ell.frame ((projectedTrace S epochOf rho hn).time i)).2 = some (d, pay) →
          Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) D d.head) := by
  apply Healing.Growing.regular_later_heads_of_window_atWith facts crossing hrun hac
    hPK hTK hsize hinput hframe geometry hhorizon hbudget hsync hcatch hm hwarm hpos hs₀
    hslow hN hsN ?_ hawake hnr hx horigin hchi hresultBatch hresultPool hresultHalf hfirst
    hbatch
  rotate_left
  · intro y t hy _ hp hw
    have hw' : (nativeACTrace S epochOf rho hn).awake y t := by
      rw [nativeACTrace_awake_iff]
      exact (projectedTrace_awake S epochOf rho hn y t).mp hw
    obtain ⟨a, ell, ha, _, ht⟩ :=
      nativeACTrace_tick_of_awake S epochOf rho hn hv (hH y t hy) hp hw'
    refine ⟨a, ell, (projectedTrace_projAC_callAt S epochOf rho hn y a ell).mpr ha, ?_⟩
    simpa only [nativeACTrace_time_eq, projectedTrace_time] using ht
  · intro m hsm hmN y i ell hy hc hcall hti hib
    obtain ⟨hf, hhalf, hpool, hP⟩ := hproposal m hsm hmN y i ell hy hc hcall hti hib
    refine ⟨?_, hf m (by simp), hhalf, hpool,
      hP⟩
    intro k hki C CV
    exact projected_proposal_no_optimistic S epochOf rho hn hv proposer
      (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot) hac hPK hc hcall hti
      (hf (m + 1) (by simp)) y k
      (hac.localRun.antitone (hac.localRun.time_mono hki.le) hy) hki C CV

/-- A regular lock written by an honest validator in the warm window is extended
by every later honest vote and proposal head up to the window top. -/
theorem regular_later_heads_of_lock_origin_window
    (hv : rho.ExecutionValid)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    {law : OnBlockLaw (S.params (pubOf E) hn).toParams (AC.Payload (Fintype.card V))}
    {labels : RunTrace.EventLabels (goldilocksNode (S.params (pubOf E) hn))}
    {proposer : Nat → Fin (Fintype.card V)} {ini acini}
    {ownOrigin : Fin (Fintype.card V) → Nat → Blk (S.params (pubOf E) hn) → Prop}
    {H : Time → Set (Fin (Fintype.card V))}
    (hH : ∀ y t, y ∈ H t → rho.key y ∉ rho.faultyAt t)
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S epochOf rho hn) H)
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Growing.GoldilocksRunWith law labels proposer
      (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot) H
      (projectedTrace S epochOf rho hn) ini ownOrigin)
    {CK : AC.CommitteeDict (Fintype.card V)}
    (hac : AC.Growing.ACRun proposer (projectedTrace S epochOf rho hn).projAC H
      ((projectedTrace S epochOf rho hn).HonestBlocksAt H) acini)
    (hPK : AC.CommitteePAt CK (projectedTrace S epochOf rho hn).projAC H)
    (hTK : AC.CommitteeTAt CK (projectedTrace S epochOf rho hn).projAC H)
    (hsize : ∀ s, (CK.committee s).ncard = (S.params (pubOf E) hn).committeeSize)
    (hinput : ∀ v j src a, v ∈ H ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).CallAt v j (.fg (.attest src (some a))) →
      let σ := ((projectedTrace S epochOf rho hn).state v j).fg.σ
        (((projectedTrace S epochOf rho hn).state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    {s₀ N : Nat} {hi g : Time} {M : Nat} {isTop : Prop}
    {J : Blk (S.params (pubOf E) hn)}
    (hframe : Generic.FrameWindow (projectedTrace S epochOf rho hn) H
      ((S.params (pubOf E) hn).ts s₀) hi M isTop J)
    (geometry : Generic.HeldStoreGeometry hi (projectedTrace S epochOf rho hn) H)
    (hhorizon : ∀ horizon ∈ (projectedTrace S epochOf rho hn).observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, y ∈ H ((projectedTrace S epochOf rho hn).time j) →
      (S.params (pubOf E) hn).ts s₀ ≤ (projectedTrace S epochOf rho hn).time j →
      (projectedTrace S epochOf rho hn).time j ≤ hi →
      ∀ cfg Q root k, facts.Counted y j cfg Q root k → facts.LiveBudget cfg hi)
    (hsync : ∀ a b, g ≤ a → b ≤ hi →
      SyncACAt (goldilocksNode (S.params (pubOf E) hn)) H
        ((projectedTrace S epochOf rho hn).HonestBlocksAt H) a b
        (projectedTrace S epochOf rho hn).projAC)
    (hcatch : ∀ w kw B, w ∈ H ((projectedTrace S epochOf rho hn).time kw) →
      (projectedTrace S epochOf rho hn).projAC.AcceptAt w kw B →
      (projectedTrace S epochOf rho hn).time kw < AC.gbar g → ∀ y i ell,
      y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      (projectedTrace S epochOf rho hn).projAC.CallAt y i ell →
      AC.gbar g + 2 * (S.params (pubOf E) hn).Δ ≤ (projectedTrace S epochOf rho hn).time i →
      Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, (projectedTrace S epochOf rho hn).projAC.AcceptAt y k B ∧
        (projectedTrace S epochOf rho hn).time k < AC.gbar g + 2 * (S.params (pubOf E) hn).Δ)
    (hm : AC.gbar g + 4 * (S.params (pubOf E) hn).Δ ≤ (S.params (pubOf E) hn).ts s₀)
    (hN : (S.params (pubOf E) hn).ts N + (S.params (pubOf E) hn).Δ ≤ hi)
    (hawake : ∀ y t, y ∈ H t → AC.gbar g ≤ t → t ≤ hi →
      (projectedTrace S epochOf rho hn).awake y t)
    (hnr : ∀ y j, y ∈ H ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).projAC.RestartAt y j →
      (projectedTrace S epochOf rho hn).time j ≤ hi → (projectedTrace S epochOf rho
          hn).time j ≤ AC.gbar g)
    (hhalf : ∀ s, s₀ ≤ s → s ≤ N → ∀ y i, y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      (projectedTrace S epochOf rho hn).time i ≤ hi →
      2 * (CK.committee s ∩ (H ((projectedTrace S epochOf rho hn).time i))ᶜ).ncard <
        (S.params (pubOf E) hn).committeeSize)
    (hCS : ∀ s, s₀ ≤ s → s ≤ N → ∀ y i, y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      (S.params (pubOf E) hn).ts (s + 1 : Nat) ≤ (projectedTrace S epochOf rho hn).time i →
      (projectedTrace S epochOf rho hn).time i ≤ hi →
      AC.FaultBoundK CK s (projectedTrace S epochOf rho hn).projAC
        (H ((projectedTrace S epochOf rho hn).time i)) ((projectedTrace S epochOf rho hn).time i))
    (hbatch : ∀ s, s₀ ≤ s → s ≤ N → ∀ y i, y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      (S.params (pubOf E) hn).ts (s + 1 : Nat) ≤ (projectedTrace S epochOf rho hn).time i →
      (projectedTrace S epochOf rho hn).time i ≤ hi →
      ∀ x ∈ CK.committee s ∩ H ((projectedTrace S epochOf rho hn).time i), ∃ q e,
        AC.VoteAt (projectedTrace S epochOf rho hn).projAC x q e ∧ e.msg.slot = s ∧
        (projectedTrace S epochOf rho hn).time q ≤
          (S.params (pubOf E) hn).ts s + (S.params (pubOf E) hn).Δ)
    (hproposal : ∀ m, s₀ ≤ m → m + 1 ≤ N → ∀ y i ell,
      y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      (projectedTrace S epochOf rho hn).projAC.CallAt y i ell → ell.call = .proposal →
      (projectedTrace S epochOf rho hn).time i = (S.params (pubOf E) hn).ts (m + 1 : Nat) →
      (projectedTrace S epochOf rho hn).time i ≤ hi →
      (S.params (pubOf E) hn).committeeSize ≤
        2 * {x | x ∈ H ((projectedTrace S epochOf rho hn).time i) ∧ ∃ j e,
          AC.VoteAt ((projectedTrace S epochOf rho hn).projAC.upTo
            ((projectedTrace S epochOf rho hn).time i)) x j e ∧ e.msg.slot = m}.ncard ∧
      (∀ v ∈ ((projectedTrace S epochOf rho hn).projAC.state y i).pool m, v.val ∈ CK.committee m) ∧
      (∀ d pay,
        (AC.acProposal (S.params (pubOf E) hn) ((projectedTrace S epochOf rho hn).projAC.state y i)
          ell.frame ((projectedTrace S epochOf rho hn).time i)).2 = some (d, pay) →
        ∀ x ∈ H ((projectedTrace S epochOf rho hn).time i), ∀ j e,
        AC.VoteAt (projectedTrace S epochOf rho hn).projAC x j e →
        (projectedTrace S epochOf rho hn).time j ≤ (projectedTrace S epochOf rho hn).time i →
        e.msg.slot = m →
        ∀ head ∈ (projectedTrace S epochOf rho hn).HonestBlocksAt H, head.root = e.msg.head →
        Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) ell.frame.F head →
        AC.HeldAtProposal ((projectedTrace S epochOf rho hn).projAC.state y i)
          ell.frame m e.msg))
    {x : Fin (Fintype.card V)} {a j : Nat} {D : Blk (S.params (pubOf E) hn)}
    (hxa : x ∈ H ((projectedTrace S epochOf rho hn).time a))
    (hahi : (projectedTrace S epochOf rho hn).time a ≤ hi)
    (horigin : (∃ CV, AC.FastUpdateAt (projectedTrace S epochOf rho hn).projAC x a j D CV) ∨
      AC.SlowLockAt (projectedTrace S epochOf rho hn).projAC x a j D)
    (hjwarm : s₀ + (S.params (pubOf E) hn).k ≤ j) (hjN : j + 1 ≤ N) :
    ∀ r, j + 1 ≤ r → r ≤ N →
      (∀ y i e, y ∈ H ((projectedTrace S epochOf rho hn).time i) →
        AC.VoteAt (projectedTrace S epochOf rho hn).projAC y i e →
        (projectedTrace S epochOf rho hn).time i ≤ hi → e.msg.slot = r →
        AC.VoteExtends ((projectedTrace S epochOf rho hn).HonestBlocksAt H) e.msg D) ∧
      (j + 2 ≤ r → ∀ y i ell, y ∈ H ((projectedTrace S epochOf rho hn).time i) →
        (projectedTrace S epochOf rho hn).projAC.CallAt y i ell → ell.call = .proposal →
        (projectedTrace S epochOf rho hn).time i = (S.params (pubOf E) hn).ts r →
        (projectedTrace S epochOf rho hn).time i ≤ hi → ∀ d pay,
        (AC.acProposal (S.params (pubOf E) hn) ((projectedTrace S epochOf rho hn).projAC.state y i)
          ell.frame ((projectedTrace S epochOf rho hn).time i)).2 = some (d, pay) →
          Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) D d.head) := by
  let sp := S.params (pubOf E) hn
  let tr := projectedTrace S epochOf rho hn
  have hΔ := sp.toParams.hΔ
  have hk := sp.two_le_k
  have hts {p q : Nat} (hpq : p ≤ q) : sp.ts p ≤ sp.ts q :=
    (AC.ts_le_iff sp).mpr (by exact_mod_cast hpq)
  have hcastTime {w q ellq m} {e : AC.Em sp (List (FG.Att (Fintype.card V)))}
      (hw : w ∈ H (tr.time q)) (hc : AC.CastAt tr.projAC w q ellq e)
      (hs : e.msg.slot = m + 1) : sp.ts (m + 1 : Nat) ≤ tr.time q := by
    have hslot := (AC.castAt_specU (hac.upTo (hrun.time_nonneg q)).localRun.toU hw
      (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)).2.1.symm.trans hs
    change sp.slot (tr.time q) = m + 1 at hslot
    apply (AC.ts_le_iff_le_slot sp (hrun.time_nonneg q) _).mpr
    change (m + 1 : Int) ≤ (sp.slot (tr.time q) : Int)
    rw [hslot]
    omega
  change s₀ + sp.k ≤ j at hjwarm
  have hslow : AC.gbar g ≤ sp.ts ((j : Int) - sp.k + 1) := by
    have h := (AC.ts_le_iff sp).mpr (show (s₀ : Int) ≤ (j : Int) - sp.k + 1 by omega)
    linarith
  have hpool := hPK.1 (tr.time a) x hxa a (fun k hka => hrun.time_mono hka.le) j
  have hh := hhalf j (by omega) (by omega) x a hxa hahi
  rw [← hsize j] at hh
  have hat : sp.ts (j + 1 : Nat) ≤ tr.time a := by
    have hwrite : tr.time a = sp.ts j + 6 * sp.Δ := by
      rcases horigin with ⟨_, _, _, hu, _, _, _⟩ | ⟨_, _, hu, _, _⟩
      all_goals exact hu.2.2.1
    rw [AC.ts_succ]
    linarith
  have hjs₀ : s₀ ≤ j - 1 := by omega
  apply regular_later_heads_of_window S epochOf rho hn hv hH facts crossing hrun hac
    hPK hTK hsize hinput hframe geometry hhorizon hbudget hsync hcatch
    (hm.trans (hts hjs₀)) hjwarm (by omega) hjs₀ hslow hN (by omega) hawake hnr hxa horigin
    hahi (hbatch j (by omega) (by omega) x a hxa hat hahi) hpool hh
  · intro w q ellq e hw hc hs hqhi
    exact ⟨hCS j (by omega) (by omega) w q hw (hcastTime hw hc hs) hqhi,
      hhalf (j + 1) (by omega) hjN w q hw hqhi⟩
  · intro m hjm hmN w q ellq e hw hc hs hqhi
    have htq := hcastTime hw hc hs
    exact ⟨hbatch m (by omega) (by omega) w q hw htq hqhi,
      hCS m (by omega) (by omega) w q hw htq hqhi,
      hhalf (m + 1) (by omega) hmN w q hw hqhi⟩
  · intro m hjm hmN w q ellq hw hc hcall htq hqhi
    exact ⟨fun v hv => hhalf v
      (by simp only [Finset.mem_insert, Finset.mem_singleton] at hv; omega)
      (by simp only [Finset.mem_insert, Finset.mem_singleton] at hv; omega) w q hw hqhi,
      hproposal m (by omega) hmN w q ellq hw hc hcall htq hqhi⟩

/-- An optimistic lock written by an honest validator in the warm window, with an
actual early viable witness above `X`, is extended by every later honest vote and
proposal head up to the window top. -/
theorem optimistic_later_heads_of_lock_origin_window
    (hv : rho.ExecutionValid)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    {law : OnBlockLaw (S.params (pubOf E) hn).toParams (AC.Payload (Fintype.card V))}
    {labels : RunTrace.EventLabels (goldilocksNode (S.params (pubOf E) hn))}
    {proposer : Nat → Fin (Fintype.card V)} {ini acini}
    {ownOrigin : Fin (Fintype.card V) → Nat → Blk (S.params (pubOf E) hn) → Prop}
    {H : Time → Set (Fin (Fintype.card V))}
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S epochOf rho hn) H)
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Growing.GoldilocksRunWith law labels proposer
      (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot) H
      (projectedTrace S epochOf rho hn) ini ownOrigin)
    {CK : AC.CommitteeDict (Fintype.card V)}
    (hac : AC.Growing.ACRun proposer (projectedTrace S epochOf rho hn).projAC H
      ((projectedTrace S epochOf rho hn).HonestBlocksAt H) acini)
    (hPK : AC.CommitteePAt CK (projectedTrace S epochOf rho hn).projAC H)
    (hTK : AC.CommitteeTAt CK (projectedTrace S epochOf rho hn).projAC H)
    (hsize : ∀ s, (CK.committee s).ncard = (S.params (pubOf E) hn).committeeSize)
    (hinput : ∀ v j src a, v ∈ H ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).CallAt v j (.fg (.attest src (some a))) →
      let σ := ((projectedTrace S epochOf rho hn).state v j).fg.σ
        (((projectedTrace S epochOf rho hn).state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    {s₀ N : Nat} {hi g : Time} {M : Nat} {isTop : Prop}
    {J : Blk (S.params (pubOf E) hn)}
    (hframe : Generic.FrameWindow (projectedTrace S epochOf rho hn) H
      ((S.params (pubOf E) hn).ts s₀) hi M isTop J)
    (geometry : Generic.HeldStoreGeometry hi (projectedTrace S epochOf rho hn) H)
    (hhorizon : ∀ horizon ∈ (projectedTrace S epochOf rho hn).observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, y ∈ H ((projectedTrace S epochOf rho hn).time j) →
      (S.params (pubOf E) hn).ts s₀ ≤ (projectedTrace S epochOf rho hn).time j →
      (projectedTrace S epochOf rho hn).time j ≤ hi →
      ∀ cfg Q root k, facts.Counted y j cfg Q root k → facts.LiveBudget cfg hi)
    (hsync : ∀ a b, g ≤ a → b ≤ hi →
      SyncACAt (goldilocksNode (S.params (pubOf E) hn)) H
        ((projectedTrace S epochOf rho hn).HonestBlocksAt H) a b
        (projectedTrace S epochOf rho hn).projAC)
    (hcatch : ∀ w kw B, w ∈ H ((projectedTrace S epochOf rho hn).time kw) →
      (projectedTrace S epochOf rho hn).projAC.AcceptAt w kw B →
      (projectedTrace S epochOf rho hn).time kw < AC.gbar g → ∀ y i ell,
      y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      (projectedTrace S epochOf rho hn).projAC.CallAt y i ell →
      AC.gbar g + 2 * (S.params (pubOf E) hn).Δ ≤ (projectedTrace S epochOf rho hn).time i →
      Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, (projectedTrace S epochOf rho hn).projAC.AcceptAt y k B ∧
        (projectedTrace S epochOf rho hn).time k < AC.gbar g + 2 * (S.params (pubOf E) hn).Δ)
    (hm : AC.gbar g + 4 * (S.params (pubOf E) hn).Δ ≤ (S.params (pubOf E) hn).ts s₀)
    (hN : (S.params (pubOf E) hn).ts N + (S.params (pubOf E) hn).Δ ≤ hi)
    (hhalf : ∀ s, s₀ ≤ s → s ≤ N → ∀ y i, y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      (projectedTrace S epochOf rho hn).time i ≤ hi →
      2 * (CK.committee s ∩ (H ((projectedTrace S epochOf rho hn).time i))ᶜ).ncard <
        (S.params (pubOf E) hn).committeeSize)
    (hCS : ∀ s, s₀ ≤ s → s ≤ N → ∀ y i, y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      (S.params (pubOf E) hn).ts (s + 1 : Nat) ≤ (projectedTrace S epochOf rho hn).time i →
      (projectedTrace S epochOf rho hn).time i ≤ hi →
      AC.FaultBoundK CK s (projectedTrace S epochOf rho hn).projAC
        (H ((projectedTrace S epochOf rho hn).time i)) ((projectedTrace S epochOf rho hn).time i))
    (hbatch : ∀ s, s₀ ≤ s → s ≤ N → ∀ y i, y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      (S.params (pubOf E) hn).ts (s + 1 : Nat) ≤ (projectedTrace S epochOf rho hn).time i →
      (projectedTrace S epochOf rho hn).time i ≤ hi →
      ∀ x ∈ CK.committee s ∩ H ((projectedTrace S epochOf rho hn).time i), ∃ q e,
        AC.VoteAt (projectedTrace S epochOf rho hn).projAC x q e ∧ e.msg.slot = s ∧
        (projectedTrace S epochOf rho hn).time q ≤
          (S.params (pubOf E) hn).ts s + (S.params (pubOf E) hn).Δ)
    (hproposal : ∀ m, s₀ ≤ m → m + 1 ≤ N → ∀ y i ell,
      y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      (projectedTrace S epochOf rho hn).projAC.CallAt y i ell → ell.call = .proposal →
      (projectedTrace S epochOf rho hn).time i = (S.params (pubOf E) hn).ts (m + 1 : Nat) →
      (projectedTrace S epochOf rho hn).time i ≤ hi →
      (S.params (pubOf E) hn).committeeSize ≤
        2 * {x | x ∈ H ((projectedTrace S epochOf rho hn).time i) ∧ ∃ j e,
          AC.VoteAt ((projectedTrace S epochOf rho hn).projAC.upTo
            ((projectedTrace S epochOf rho hn).time i)) x j e ∧ e.msg.slot = m}.ncard ∧
      (∀ v ∈ ((projectedTrace S epochOf rho hn).projAC.state y i).pool m, v.val ∈ CK.committee m) ∧
      (∀ d pay,
        (AC.acProposal (S.params (pubOf E) hn) ((projectedTrace S epochOf rho hn).projAC.state y i)
          ell.frame ((projectedTrace S epochOf rho hn).time i)).2 = some (d, pay) →
        ∀ x ∈ H ((projectedTrace S epochOf rho hn).time i), ∀ j e,
        AC.VoteAt (projectedTrace S epochOf rho hn).projAC x j e →
        (projectedTrace S epochOf rho hn).time j ≤ (projectedTrace S epochOf rho hn).time i →
        e.msg.slot = m →
        ∀ head ∈ (projectedTrace S epochOf rho hn).HonestBlocksAt H, head.root = e.msg.head →
        Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) ell.frame.F head →
        AC.HeldAtProposal ((projectedTrace S epochOf rho hn).projAC.state y i)
          ell.frame m e.msg))
    {x : Fin (Fintype.card V)} {c j : Nat} {X D Q : Blk (S.params (pubOf E) hn)}
    {CV : Set (AC.Vote (Fintype.card V))}
    (hx : x ∈ H ((projectedTrace S epochOf rho hn).time c))
    (hopt : AC.OptimisticLockAt (projectedTrace S epochOf rho hn).projAC x c j D CV)
    (hXD : Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) X D)
    (hXQ : Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) X Q)
    (hjwarm : s₀ ≤ j) (hjN : j + 1 ≤ N)
    {w : Fin (Fintype.card V)} {a : Nat} (hw : w ∈ H ((projectedTrace S epochOf rho hn).time a))
    (halo : (S.params (pubOf E) hn).ts s₀ ≤ (projectedTrace S epochOf rho hn).time a)
    (hahi : (projectedTrace S epochOf rho hn).time a ≤ hi)
    {ellw : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (ha : (projectedTrace S epochOf rho hn).projAC.CallAt w a ellw)
    (hat : (projectedTrace S epochOf rho hn).time a <
      (S.params (pubOf E) hn).ts j + 2 * (S.params (pubOf E) hn).Δ)
    (hvi : Q ∈ ellw.frame.viableHeads) :
    ∀ r, j + 1 ≤ r → r ≤ N →
      (∀ y i e, y ∈ H ((projectedTrace S epochOf rho hn).time i) →
        AC.VoteAt (projectedTrace S epochOf rho hn).projAC y i e →
        (projectedTrace S epochOf rho hn).time i ≤ hi → e.msg.slot = r →
        AC.VoteExtends ((projectedTrace S epochOf rho hn).HonestBlocksAt H) e.msg X) ∧
      (∀ y i ell, y ∈ H ((projectedTrace S epochOf rho hn).time i) →
        (projectedTrace S epochOf rho hn).projAC.CallAt y i ell → ell.call = .proposal →
        (projectedTrace S epochOf rho hn).time i = (S.params (pubOf E) hn).ts r →
        (projectedTrace S epochOf rho hn).time i ≤ hi → ∀ d pay,
        (AC.acProposal (S.params (pubOf E) hn) ((projectedTrace S epochOf rho hn).projAC.state y i)
          ell.frame ((projectedTrace S epochOf rho hn).time i)).2 = some (d, pay) →
          Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) X d.head) := by
  let sp := S.params (pubOf E) hn
  let tr := projectedTrace S epochOf rho hn
  have hΔ := sp.toParams.hΔ
  have hk := sp.two_le_k
  have hts {p q : Nat} (hpq : p ≤ q) : sp.ts p ≤ sp.ts q :=
    (AC.ts_le_iff sp).mpr (by exact_mod_cast hpq)
  have hcastTime {w q ellq m} {e : AC.Em sp (List (FG.Att (Fintype.card V)))}
      (hw : w ∈ H (tr.time q)) (hc : AC.CastAt tr.projAC w q ellq e)
      (hs : e.msg.slot = m + 1) : sp.ts (m + 1 : Nat) ≤ tr.time q := by
    have hslot := (AC.castAt_specU (hac.upTo (hrun.time_nonneg q)).localRun.toU hw
      (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)).2.1.symm.trans hs
    change sp.slot (tr.time q) = m + 1 at hslot
    apply (AC.ts_le_iff_le_slot sp (hrun.time_nonneg q) _).mpr
    change (m + 1 : Int) ≤ (sp.slot (tr.time q) : Int)
    rw [hslot]
    omega
  apply optimistic_later_heads_of_early_call S epochOf rho hn hv facts crossing hrun hac
    hPK hTK hsize hinput hframe geometry hhorizon hbudget
    (fun m hjm hmN => hsync g _ le_rfl (by
      have h := hts hmN
      have hs := AC.ts_succ m (sp := sp)
      linarith)) hcatch (by linarith [hts hjwarm])
    (hts (by omega)) hx hopt hXD hXQ hw halo hahi ha hat hvi
  · intro y i ell e hy hc hs hib
    exact ⟨hhalf j hjwarm (by omega) y i hy hib, hhalf (j + 1) (by omega) hjN y i hy hib⟩
  · intro m hjm hmN w q ellq e hw hc hs hqhi
    have htq := hcastTime hw hc hs
    exact ⟨hbatch m (by omega) (by omega) w q hw htq hqhi,
      hCS m (by omega) (by omega) w q hw htq hqhi,
      hhalf (m + 1) (by omega) hmN w q hw hqhi⟩
  · intro m hjm hmN w q ellq hw hc hcall htq hqhi
    exact ⟨fun v hv => hhalf v
      (by simp only [Finset.mem_insert, Finset.mem_singleton] at hv; omega)
      (by simp only [Finset.mem_insert, Finset.mem_singleton] at hv; omega) w q hw hqhi,
      hproposal m (by omega) hmN w q ellq hw hc hcall htq hqhi⟩

/-- An honest regular or optimistic lock written in the warm window, or a block
below an honest call's finality, lies below every later honest proposal head. -/
theorem later_proposal_head_of_lock_origin_window
    (hv : rho.ExecutionValid)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    {law : OnBlockLaw (S.params (pubOf E) hn).toParams (AC.Payload (Fintype.card V))}
    {labels : RunTrace.EventLabels (goldilocksNode (S.params (pubOf E) hn))}
    {proposer : Nat → Fin (Fintype.card V)} {ini acini}
    {ownOrigin : Fin (Fintype.card V) → Nat → Blk (S.params (pubOf E) hn) → Prop}
    {H : Time → Set (Fin (Fintype.card V))}
    (hH : ∀ y t, y ∈ H t → rho.key y ∉ rho.faultyAt t)
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S epochOf rho hn) H)
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Growing.GoldilocksRunWith law labels proposer
      (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot) H
      (projectedTrace S epochOf rho hn) ini ownOrigin)
    {CK : AC.CommitteeDict (Fintype.card V)}
    (hac : AC.Growing.ACRun proposer (projectedTrace S epochOf rho hn).projAC H
      ((projectedTrace S epochOf rho hn).HonestBlocksAt H) acini)
    (hPK : AC.CommitteePAt CK (projectedTrace S epochOf rho hn).projAC H)
    (hTK : AC.CommitteeTAt CK (projectedTrace S epochOf rho hn).projAC H)
    (hsize : ∀ s, (CK.committee s).ncard = (S.params (pubOf E) hn).committeeSize)
    (hinput : ∀ v j src a, v ∈ H ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).CallAt v j (.fg (.attest src (some a))) →
      let σ := ((projectedTrace S epochOf rho hn).state v j).fg.σ
        (((projectedTrace S epochOf rho hn).state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    {s₀ N r : Nat} {hi g : Time} {M : Nat} {isTop : Prop}
    {J : Blk (S.params (pubOf E) hn)}
    (hframe : Generic.FrameWindow (projectedTrace S epochOf rho hn) H
      ((S.params (pubOf E) hn).ts s₀) hi M isTop J)
    (geometry : Generic.HeldStoreGeometry hi (projectedTrace S epochOf rho hn) H)
    (hhorizon : ∀ horizon ∈ (projectedTrace S epochOf rho hn).observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, y ∈ H ((projectedTrace S epochOf rho hn).time j) →
      (S.params (pubOf E) hn).ts s₀ ≤ (projectedTrace S epochOf rho hn).time j →
      (projectedTrace S epochOf rho hn).time j ≤ hi →
      ∀ cfg Q root k, facts.Counted y j cfg Q root k → facts.LiveBudget cfg hi)
    (hsync : ∀ a b, g ≤ a → b ≤ hi →
      SyncACAt (goldilocksNode (S.params (pubOf E) hn)) H
        ((projectedTrace S epochOf rho hn).HonestBlocksAt H) a b
        (projectedTrace S epochOf rho hn).projAC)
    (hcatch : ∀ w kw B, w ∈ H ((projectedTrace S epochOf rho hn).time kw) →
      (projectedTrace S epochOf rho hn).projAC.AcceptAt w kw B →
      (projectedTrace S epochOf rho hn).time kw < AC.gbar g → ∀ y i ell,
      y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      (projectedTrace S epochOf rho hn).projAC.CallAt y i ell →
      AC.gbar g + 2 * (S.params (pubOf E) hn).Δ ≤ (projectedTrace S epochOf rho hn).time i →
      Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, (projectedTrace S epochOf rho hn).projAC.AcceptAt y k B ∧
        (projectedTrace S epochOf rho hn).time k < AC.gbar g + 2 * (S.params (pubOf E) hn).Δ)
    (hm : AC.gbar g + 4 * (S.params (pubOf E) hn).Δ ≤ (S.params (pubOf E) hn).ts s₀)
    (hN : (S.params (pubOf E) hn).ts N + (S.params (pubOf E) hn).Δ ≤ hi)
    (hawake : ∀ y t, y ∈ H t → AC.gbar g ≤ t → t ≤ hi →
      (projectedTrace S epochOf rho hn).awake y t)
    (hnr : ∀ y j, y ∈ H ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).projAC.RestartAt y j →
      (projectedTrace S epochOf rho hn).time j ≤ hi → (projectedTrace S epochOf rho
          hn).time j ≤ AC.gbar g)
    (hhalf : ∀ s, s₀ ≤ s → s ≤ N → ∀ y i, y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      (projectedTrace S epochOf rho hn).time i ≤ hi →
      2 * (CK.committee s ∩ (H ((projectedTrace S epochOf rho hn).time i))ᶜ).ncard <
        (S.params (pubOf E) hn).committeeSize)
    (hCS : ∀ s, s₀ ≤ s → s ≤ N → ∀ y i, y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      (S.params (pubOf E) hn).ts (s + 1 : Nat) ≤ (projectedTrace S epochOf rho hn).time i →
      (projectedTrace S epochOf rho hn).time i ≤ hi →
      AC.FaultBoundK CK s (projectedTrace S epochOf rho hn).projAC
        (H ((projectedTrace S epochOf rho hn).time i)) ((projectedTrace S epochOf rho hn).time i))
    (hbatch : ∀ s, s₀ ≤ s → s ≤ N → ∀ y i, y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      (S.params (pubOf E) hn).ts (s + 1 : Nat) ≤ (projectedTrace S epochOf rho hn).time i →
      (projectedTrace S epochOf rho hn).time i ≤ hi →
      ∀ x ∈ CK.committee s ∩ H ((projectedTrace S epochOf rho hn).time i), ∃ q e,
        AC.VoteAt (projectedTrace S epochOf rho hn).projAC x q e ∧ e.msg.slot = s ∧
        (projectedTrace S epochOf rho hn).time q ≤
          (S.params (pubOf E) hn).ts s + (S.params (pubOf E) hn).Δ)
    (hproposal : ∀ m, s₀ ≤ m → m + 1 ≤ N → ∀ y i ell,
      y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      (projectedTrace S epochOf rho hn).projAC.CallAt y i ell → ell.call = .proposal →
      (projectedTrace S epochOf rho hn).time i = (S.params (pubOf E) hn).ts (m + 1 : Nat) →
      (projectedTrace S epochOf rho hn).time i ≤ hi →
      (S.params (pubOf E) hn).committeeSize ≤
        2 * {x | x ∈ H ((projectedTrace S epochOf rho hn).time i) ∧ ∃ j e,
          AC.VoteAt ((projectedTrace S epochOf rho hn).projAC.upTo
            ((projectedTrace S epochOf rho hn).time i)) x j e ∧ e.msg.slot = m}.ncard ∧
      (∀ v ∈ ((projectedTrace S epochOf rho hn).projAC.state y i).pool m, v.val ∈ CK.committee m) ∧
      (∀ d pay,
        (AC.acProposal (S.params (pubOf E) hn) ((projectedTrace S epochOf rho hn).projAC.state y i)
          ell.frame ((projectedTrace S epochOf rho hn).time i)).2 = some (d, pay) →
        ∀ x ∈ H ((projectedTrace S epochOf rho hn).time i), ∀ j e,
        AC.VoteAt (projectedTrace S epochOf rho hn).projAC x j e →
        (projectedTrace S epochOf rho hn).time j ≤ (projectedTrace S epochOf rho hn).time i →
        e.msg.slot = m →
        ∀ head ∈ (projectedTrace S epochOf rho hn).HonestBlocksAt H, head.root = e.msg.head →
        Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) ell.frame.F head →
        AC.HeldAtProposal ((projectedTrace S epochOf rho hn).projAC.state y i)
          ell.frame m e.msg))
    {x : Fin (Fintype.card V)} {a j : Nat} {X D : Blk (S.params (pubOf E) hn)}
    (hxa : x ∈ H ((projectedTrace S epochOf rho hn).time a))
    (hahi : (projectedTrace S epochOf rho hn).time a ≤ hi)
    (hat : (projectedTrace S epochOf rho hn).time a < (S.params (pubOf E) hn).ts r) (hrN : r ≤ N)
    (horigin : (((∃ CV, AC.FastUpdateAt (projectedTrace S epochOf rho hn).projAC x a j D CV) ∨
        AC.SlowLockAt (projectedTrace S epochOf rho hn).projAC x a j D) ∧
        s₀ + (S.params (pubOf E) hn).k ≤ j ∧
        Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) X D) ∨
      (∃ ellw CV, (projectedTrace S epochOf rho hn).projAC.CallAt x a ellw ∧ D ∈ ellw.frame.tree ∧
        AC.OptimisticLockAt (projectedTrace S epochOf rho hn).projAC x a j D CV ∧
        s₀ + (S.params (pubOf E) hn).k ≤ j ∧
        Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) X (ellw.frame.viableAncestor D)) ∨
      (∃ ellx, (projectedTrace S epochOf rho hn).projAC.CallAt x a ellx ∧
        (S.params (pubOf E) hn).ts s₀ ≤ (projectedTrace S epochOf rho hn).time a ∧
        Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) X ellx.frame.F))
    {z : Fin (Fintype.card V)} {c : Nat} (hz : z ∈ H ((projectedTrace S epochOf rho hn).time c))
    {ellp : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hcp : (projectedTrace S epochOf rho hn).projAC.CallAt z c ellp) (hcall : ellp.call = .proposal)
    (hti : (projectedTrace S epochOf rho hn).time c = (S.params (pubOf E) hn).ts r)
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V))}
    {pay : AC.Payload (Fintype.card V)}
    (hd :
        (AC.acProposal (S.params (pubOf E) hn) ((projectedTrace S epochOf rho hn).projAC.state z c)
      ellp.frame ((projectedTrace S epochOf rho hn).time c)).2 = some (d, pay)) :
    Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) X d.head := by
  let sp := S.params (pubOf E) hn
  let tr := projectedTrace S epochOf rho hn
  have hΔ := sp.toParams.hΔ
  have hk := sp.two_le_k
  have hts {p q : Nat} (hpq : p ≤ q) : sp.ts p ≤ sp.ts q :=
    (AC.ts_le_iff sp).mpr (by exact_mod_cast hpq)
  have hchi : tr.time c ≤ hi := by
    change tr.time c = sp.ts r at hti
    rw [hti]; linarith [hts hrN]
  have hfinal (ellx) (ha : tr.projAC.CallAt x a ellx) (halo : sp.ts s₀ ≤ tr.time a)
      (hRF : Anc (tr.HonestBlocksAt H) X ellx.frame.F) :
      Anc (tr.HonestBlocksAt H) X d.head := by
    have hclo : sp.ts s₀ ≤ tr.time c := by rw [hti]; exact halo.trans hat.le
    have hfr := (hrun.cutLaw x a _ (Compose.projAC_callAt.mp ha) hxa).1
    rw [hfr, Node.frame_eq, Store.toFrame_F] at hRF
    exact hRF.trans (Shadow.PU.Growing.F_anc_proposal_head_atWith facts crossing hrun hac
      hinput hac.localRun.coherent hframe geometry hhorizon hbudget hxa hz
      halo hahi hclo hchi hcp hcall hti hd)
  rcases horigin with ⟨hregular, hjw, hXD⟩ | ⟨ellw, CV, ha, hD, hopt, hjw, hRA⟩ |
      ⟨ellx, ha, halo, hXF⟩
  · change s₀ + sp.k ≤ j at hjw
    have hjr2 : j + 2 ≤ r := by
      have hwrite : tr.time a = sp.ts j + 6 * sp.Δ := by
        rcases hregular with ⟨_, _, _, hu, _, _, _⟩ | ⟨_, _, hu, _, _⟩
        all_goals exact hu.2.2.1
      have hstep := AC.ts_succ j (sp := sp)
      by_contra hn
      have hlo := hts (show r ≤ j + 1 by omega)
      push_cast at hstep hlo
      change tr.time a < sp.ts r at hat
      linarith
    exact hXD.trans ((regular_later_heads_of_lock_origin_window S epochOf rho hn hv hH facts
      crossing hrun hac hPK hTK hsize hinput hframe geometry hhorizon hbudget hsync hcatch hm hN
      hawake hnr hhalf hCS hbatch hproposal hxa hahi hregular hjw (by omega) r (by omega)
      hrN).2 hjr2 z c ellp hz hcp hcall hti hchi d pay hd)
  · have hya := hxa
    have hW := AC.frameIn_of_callAt (hac.upTo (hrun.time_nonneg a)).localRun hya
      ((Trace.upTo_callAt _).mpr ⟨le_rfl, ha⟩)
    change s₀ + sp.k ≤ j at hjw
    have hRD := hRA.trans ((AC.viableAncestor_anc hW.1 hD).2.mono hW.2)
    have hjr : j < r := by
      obtain ⟨_, _, _, hs, _, _⟩ := hopt
      have hs' : sp.slot (tr.time a) = j := hs
      have hlow : sp.ts j ≤ tr.time a :=
        (AC.ts_le_iff_le_slot sp (hrun.time_nonneg a) _).mpr (by rw [hs'])
      have h := (AC.ts_lt_iff sp).mp (lt_of_le_of_lt hlow hat)
      exact_mod_cast h
    have hslot : sp.slot (tr.time a) = j := by
      obtain ⟨_, _, _, hs, _, _⟩ := hopt
      exact hs
    have halo : sp.ts s₀ ≤ tr.time a := (hts (by omega : s₀ ≤ j)).trans
      ((AC.ts_le_iff_le_slot sp (hrun.time_nonneg a) _).mpr (by rw [hslot]))
    rcases Frame.ancestorCandidate_iff.mp
      (Frame.isViableAncestor_iff.mp (AC.viableAncestor_spec hW.1 hD)).2.1 with hAF | hAv
    · exact hfinal ellw ha halo (hRA.trans (hAF.mono hW.2))
    obtain ⟨Q, _, hvQ, hAQ⟩ := Frame.viableTree_witness hAv
    have hRQT := hRA.trans (hAQ.mono hW.2)
    have hat : tr.time a < sp.ts j + 2 * sp.Δ :=
      (AC.optimisticLockAt_spec (hac.upTo (hrun.time_nonneg a)) hya
        ((AC.upTo_optimisticLockAt hrun.time_mono).mpr ⟨le_rfl, hopt⟩)
        (AC.CommitteeDict.full sp.n) (fun _ _ _ => AC.mem_full _ _)).1
    exact (optimistic_later_heads_of_lock_origin_window S epochOf rho hn hv facts crossing hrun
      hac hPK hTK hsize hinput hframe geometry hhorizon hbudget hsync hcatch hm hN
      hhalf hCS hbatch hproposal hya hopt hRD hRQT (by omega) (by omega) hya halo hahi ha hat hvQ
      r (by omega) hrN).2 z c ellp hz hcp hcall hti hchi d pay hd
  · exact hfinal ellx ha halo hXF


/-- Warm report provenance assembles finalized, regular and optimistic branches
without an early-head or propagated-ancestry premise. -/
theorem toFG_later_proposal_head_of_window
    (hv : rho.ExecutionValid)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    {law : OnBlockLaw (S.params (pubOf E) hn).toParams (AC.Payload (Fintype.card V))}
    {labels : RunTrace.EventLabels (goldilocksNode (S.params (pubOf E) hn))}
    {proposer : Nat → Fin (Fintype.card V)} {ini acini}
    {ownOrigin : Fin (Fintype.card V) → Nat → Blk (S.params (pubOf E) hn) → Prop}
    {H : Time → Set (Fin (Fintype.card V))}
    (hH : ∀ y t, y ∈ H t → rho.key y ∉ rho.faultyAt t)
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S epochOf rho hn) H)
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Growing.GoldilocksRunWith law labels proposer
      (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot) H
      (projectedTrace S epochOf rho hn) ini ownOrigin)
    {CK : AC.CommitteeDict (Fintype.card V)}
    (hac : AC.Growing.ACRun proposer (projectedTrace S epochOf rho hn).projAC H
      ((projectedTrace S epochOf rho hn).HonestBlocksAt H) acini)
    (hPK : AC.CommitteePAt CK (projectedTrace S epochOf rho hn).projAC H)
    (hTK : AC.CommitteeTAt CK (projectedTrace S epochOf rho hn).projAC H)
    (hsize : ∀ s, (CK.committee s).ncard = (S.params (pubOf E) hn).committeeSize)
    (hinput : ∀ v j src a, v ∈ H ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).CallAt v j (.fg (.attest src (some a))) →
      let σ := ((projectedTrace S epochOf rho hn).state v j).fg.σ
        (((projectedTrace S epochOf rho hn).state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    {s₀ u N r : Nat} {hi g : Time} {M : Nat} {isTop : Prop}
    {J : Blk (S.params (pubOf E) hn)}
    (hframe : Generic.FrameWindow (projectedTrace S epochOf rho hn) H
      ((S.params (pubOf E) hn).ts s₀) hi M isTop J)
    (geometry : Generic.HeldStoreGeometry hi (projectedTrace S epochOf rho hn) H)
    (hhorizon : ∀ horizon ∈ (projectedTrace S epochOf rho hn).observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, y ∈ H ((projectedTrace S epochOf rho hn).time j) →
      (S.params (pubOf E) hn).ts s₀ ≤ (projectedTrace S epochOf rho hn).time j →
      (projectedTrace S epochOf rho hn).time j ≤ hi →
      ∀ cfg Q root k, facts.Counted y j cfg Q root k → facts.LiveBudget cfg hi)
    (hsync : ∀ a b, g ≤ a → b ≤ hi →
      SyncACAt (goldilocksNode (S.params (pubOf E) hn)) H
        ((projectedTrace S epochOf rho hn).HonestBlocksAt H) a b
        (projectedTrace S epochOf rho hn).projAC)
    (hcatch : ∀ w kw B, w ∈ H ((projectedTrace S epochOf rho hn).time kw) →
      (projectedTrace S epochOf rho hn).projAC.AcceptAt w kw B →
      (projectedTrace S epochOf rho hn).time kw < AC.gbar g → ∀ y i ell,
      y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      (projectedTrace S epochOf rho hn).projAC.CallAt y i ell →
      AC.gbar g + 2 * (S.params (pubOf E) hn).Δ ≤ (projectedTrace S epochOf rho hn).time i →
      Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, (projectedTrace S epochOf rho hn).projAC.AcceptAt y k B ∧
        (projectedTrace S epochOf rho hn).time k < AC.gbar g + 2 * (S.params (pubOf E) hn).Δ)
    (hm : AC.gbar g + 4 * (S.params (pubOf E) hn).Δ ≤ (S.params (pubOf E) hn).ts s₀)
    (hwarm : s₀ + 2 * (S.params (pubOf E) hn).k ≤ u)
    (hN : (S.params (pubOf E) hn).ts N + (S.params (pubOf E) hn).Δ ≤ hi)
    (hawake : ∀ y t, y ∈ H t → AC.gbar g ≤ t → t ≤ hi →
      (projectedTrace S epochOf rho hn).awake y t)
    (hnr : ∀ y j, y ∈ H ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).projAC.RestartAt y j →
      (projectedTrace S epochOf rho hn).time j ≤ hi → (projectedTrace S epochOf rho
          hn).time j ≤ AC.gbar g)
    (hhalf : ∀ s, s₀ ≤ s → s ≤ N → ∀ y i, y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      (projectedTrace S epochOf rho hn).time i ≤ hi →
      2 * (CK.committee s ∩ (H ((projectedTrace S epochOf rho hn).time i))ᶜ).ncard <
        (S.params (pubOf E) hn).committeeSize)
    (hCS : ∀ s, s₀ ≤ s → s ≤ N → ∀ y i, y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      (S.params (pubOf E) hn).ts (s + 1 : Nat) ≤ (projectedTrace S epochOf rho hn).time i →
      (projectedTrace S epochOf rho hn).time i ≤ hi →
      AC.FaultBoundK CK s (projectedTrace S epochOf rho hn).projAC
        (H ((projectedTrace S epochOf rho hn).time i)) ((projectedTrace S epochOf rho hn).time i))
    (hbatch : ∀ s, s₀ ≤ s → s ≤ N → ∀ y i, y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      (S.params (pubOf E) hn).ts (s + 1 : Nat) ≤ (projectedTrace S epochOf rho hn).time i →
      (projectedTrace S epochOf rho hn).time i ≤ hi →
      ∀ x ∈ CK.committee s ∩ H ((projectedTrace S epochOf rho hn).time i), ∃ q e,
        AC.VoteAt (projectedTrace S epochOf rho hn).projAC x q e ∧ e.msg.slot = s ∧
        (projectedTrace S epochOf rho hn).time q ≤
          (S.params (pubOf E) hn).ts s + (S.params (pubOf E) hn).Δ)
    (hproposal : ∀ m, s₀ ≤ m → m + 1 ≤ N → ∀ y i ell,
      y ∈ H ((projectedTrace S epochOf rho hn).time i) →
      (projectedTrace S epochOf rho hn).projAC.CallAt y i ell → ell.call = .proposal →
      (projectedTrace S epochOf rho hn).time i = (S.params (pubOf E) hn).ts (m + 1 : Nat) →
      (projectedTrace S epochOf rho hn).time i ≤ hi →
      (S.params (pubOf E) hn).committeeSize ≤
        2 * {x | x ∈ H ((projectedTrace S epochOf rho hn).time i) ∧ ∃ j e,
          AC.VoteAt ((projectedTrace S epochOf rho hn).projAC.upTo
            ((projectedTrace S epochOf rho hn).time i)) x j e ∧ e.msg.slot = m}.ncard ∧
      (∀ v ∈ ((projectedTrace S epochOf rho hn).projAC.state y i).pool m, v.val ∈ CK.committee m) ∧
      (∀ d pay,
        (AC.acProposal (S.params (pubOf E) hn) ((projectedTrace S epochOf rho hn).projAC.state y i)
          ell.frame ((projectedTrace S epochOf rho hn).time i)).2 = some (d, pay) →
        ∀ x ∈ H ((projectedTrace S epochOf rho hn).time i), ∀ j e,
        AC.VoteAt (projectedTrace S epochOf rho hn).projAC x j e →
        (projectedTrace S epochOf rho hn).time j ≤ (projectedTrace S epochOf rho hn).time i →
        e.msg.slot = m →
        ∀ head ∈ (projectedTrace S epochOf rho hn).HonestBlocksAt H, head.root = e.msg.head →
        Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) ell.frame.F head →
        AC.HeldAtProposal ((projectedTrace S epochOf rho hn).projAC.state y i)
          ell.frame m e.msg))
    {y : Fin (Fintype.card V)} {i : Nat} (hy : y ∈ H ((projectedTrace S epochOf rho hn).time i))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {B R : Blk (S.params (pubOf E) hn)}
    (hto : AC.ToFGAt (projectedTrace S epochOf rho hn).projAC y i ell R) (hBs : B.slot = u)
    (hBR : Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) B R)
    (hihi : (projectedTrace S epochOf rho hn).time i ≤ hi)
    (ht : (projectedTrace S epochOf rho hn).time i < (S.params (pubOf E) hn).ts r) (hrN : r ≤ N)
    {z : Fin (Fintype.card V)} {c : Nat} (hz : z ∈ H ((projectedTrace S epochOf rho hn).time c))
    {ellp : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hcp : (projectedTrace S epochOf rho hn).projAC.CallAt z c ellp) (hcall : ellp.call = .proposal)
    (hti : (projectedTrace S epochOf rho hn).time c = (S.params (pubOf E) hn).ts r)
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V))}
    {pay : AC.Payload (Fintype.card V)}
    (hd :
        (AC.acProposal (S.params (pubOf E) hn) ((projectedTrace S epochOf rho hn).projAC.state z c)
      ellp.frame ((projectedTrace S epochOf rho hn).time c)).2 = some (d, pay)) :
    Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt H) R d.head := by
  let sp := S.params (pubOf E) hn
  let tr := projectedTrace S epochOf rho hn
  have hk := sp.two_le_k
  change s₀ + 2 * sp.k ≤ u at hwarm
  have hilo : sp.ts s₀ ≤ tr.time i := by
    have hRs := AC.frame_slot_leU sp (hac.upTo (hrun.time_nonneg i)).localRun.toU hy
      ((Trace.upTo_callAt _).mpr ⟨le_rfl, hto.1⟩) R (AC.toFG_mem_frame hto.2.2)
    have hBRs := (Anc.slot_le hac.localRun.coherent hBR).1
    change R.slot ≤ sp.slot (tr.time i) at hRs
    apply (AC.ts_le_iff_le_slot sp (hrun.time_nonneg i) _).mpr
    change (s₀ : Int) ≤ (sp.slot (tr.time i) : Int)
    omega
  have hkernel {a j D} (hya : y ∈ H (tr.time a)) (hahi : tr.time a ≤ hi)
      (hat : tr.time a < sp.ts r) := fun horigin =>
    later_proposal_head_of_lock_origin_window S epochOf rho hn hv hH facts crossing hrun hac hPK hTK
      hsize hinput hframe geometry hhorizon hbudget hsync hcatch hm hN hawake hnr hhalf
      hCS hbatch hproposal
      (x := y) (a := a) (j := j) (X := R) (D := D) hya hahi hat hrN horigin
      hz hcp hcall hti hd
  obtain ⟨a, hai, j, ellw, D, CV, hya, ha, hD, hfast, huj, hjr, hRA⟩ | hRF | hslow :=
    Healing.Growing.toFG_warm_origin_atWith hac hy hto hBs hBR hwarm ht
  · rcases hfast with hregular | hopt
    · have hW := AC.frameIn_of_callAt (hac.upTo (hrun.time_nonneg a)).localRun hya
        ((Trace.upTo_callAt _).mpr ⟨le_rfl, ha⟩)
      exact hkernel hya ((hrun.time_mono hai.le).trans hihi)
        ((hrun.time_mono hai.le).trans_lt ht)
        (Or.inl ⟨Or.inl ⟨CV, hregular⟩, by change s₀ + sp.k ≤ j; omega,
          hRA.trans ((AC.viableAncestor_anc hW.1 hD).2.mono hW.2)⟩)
    · exact hkernel hya ((hrun.time_mono hai.le).trans hihi)
        ((hrun.time_mono hai.le).trans_lt ht) (Or.inr (Or.inl ⟨ellw, CV, ha, hD, hopt,
      by change s₀ + sp.k ≤ j; omega, hRA⟩))
  · exact hkernel (j := 0) (D := R) hy hihi ht (Or.inr (Or.inr ⟨ell, hto.1, hilo, hRF⟩))
  · obtain ⟨a, hai, j, D, hya, hs, hjwarm, _, _, _, hRD⟩ := hslow
    exact hkernel hya ((hrun.time_mono hai.le).trans hihi)
        ((hrun.time_mono hai.le).trans_lt ht) (Or.inl ⟨Or.inr hs, hjwarm, hRD⟩)

end Consensus.Goldilocks.Dynasty
end
