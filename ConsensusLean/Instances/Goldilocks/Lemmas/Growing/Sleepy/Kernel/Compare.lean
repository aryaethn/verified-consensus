module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.WriterCompatible
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.Growing.Run

/-! # Result origins compared through native AC service

The writer's own result supplies its restart bound. Both stock and selected
consumers use the existing windowed AC comparison proofs.
-/

public section
namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

variable {sp : AC.ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
  {proposer : Nat → Fin sp.n} {acIni : Fin sp.n → AC.ACState sp.n}

theorem result_result_compatible_at
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {a b : Time} {s : Nat}
    (hsvc : AC.Growing.ServiceWindowBefore H (tr.HonestBlocksAt H) a b tr.projAC)
    (ha : a ≤ sp.ts s)
    {x y : Fin sp.n} {r q : Nat} (hx : x ∈ H (tr.time r)) (hy : y ∈ H (tr.time q))
    {C D : AC.Blk sp.n (List (FG.Att sp.n))} {CV DV : Set (AC.Vote sp.n)}
    (hC : AC.ResultAt tr.projAC x r s C CV) (hD : AC.ResultAt tr.projAC y q s D DV)
    (hrb : tr.time r ≤ b) (hqb : tr.time q ≤ b) :
    Compatible (tr.HonestBlocksAt H) C D := by
  obtain ⟨_, _, _, _, hreset, _⟩ := AC.Growing.result_side hac hx hC
  obtain ⟨_, _, _, _, hreset', _⟩ := AC.Growing.result_side hac hy hD
  exact AC.Growing.result_result_compatible_window_before_at hac hsvc ha hx hy
    hC hD hrb hqb hreset hreset'

theorem result_optimistic_compatible_at
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {K : AC.CommitteeDict sp.n} (hP : AC.CommitteePAt K tr.projAC H)
    (hsize : ∀ s, (K.committee s).ncard = sp.committeeSize)
    {a b : Time} {s : Nat}
    (hsvc : AC.Growing.ServiceWindowBefore H (tr.HonestBlocksAt H) a b tr.projAC)
    (ha : a ≤ sp.ts s)
    {x y : Fin sp.n} {r q : Nat} (hx : x ∈ H (tr.time r)) (hy : y ∈ H (tr.time q))
    {C D : AC.Blk sp.n (List (FG.Att sp.n))} {CV DV : Set (AC.Vote sp.n)}
    (hC : AC.ResultAt tr.projAC x r s C CV) (hD : AC.OptimisticLockAt tr.projAC y q s D DV)
    (hrb : tr.time r ≤ b) :
    Compatible (tr.HonestBlocksAt H) C D := by
  obtain ⟨_, _, _, _, hreset, _⟩ := AC.Growing.result_side hac hx hC
  exact AC.Growing.result_optimistic_compatible_window_at hac hsvc ha hx hy hC hD hrb hreset
    (fun v hv => hP.1 _ x hx r (fun _ hi => hac.localRun.time_mono hi.le) s v hv) (hsize s)

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
