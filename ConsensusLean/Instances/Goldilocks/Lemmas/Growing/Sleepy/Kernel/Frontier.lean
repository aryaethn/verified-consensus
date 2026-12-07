module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.VotesBelow
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.FrontierCompare
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare

public section

/-! # Finite healed frontiers over selected execution facts -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)}

/-- Every finite healed frontier follows from the seed and the two successor steps. -/
theorem frontier_at {ini}
    (hrun : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (calendar : TickCalendar labels)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (coherent : Coherent (tr.HonestBlocksAt H)) {b : Time}
    (store : Generic.HeldStoreGeometry b tr H)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {a κ : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b) {σ₀ : Nat}
    (hBK : CommitteeBoundsFrom tr H K σ₀ b) {g : Time} {rL rO s₀ : Nat} (hσ₀ : σ₀ ≤ s₀)
    (hrO : rO ≤ s₀) (hsa : a + κ ≤ sp.ts s₀)
    (hlive : ∀ s, s₀ ≤ s → ∀ y i ℓ e, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ℓ e →
      e.msg.slot = s + 1 → tr.time i ≤ b →
      ∀ l ∈ AC.liveLocks sp e.readPoint.locks ℓ.frame (tr.time i), l.slot ≤ s → rL ≤ l.slot)
    (hframe : ∀ s, s₀ ≤ s → HealedOriginsBelow tr H g rL rO (s + 1) b →
      ∀ y i ℓ e, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ℓ e → e.msg.slot = s + 1 →
      tr.time i ≤ b → ∀ B j, HealedOrigin tr H g rL rO B j b → j ≤ s →
      (∃ x k e', HVoteAt tr H x k e' ∧ e'.msg.slot = s ∧
        AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B) →
      B ∈ ℓ.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1)) ∨
        Anc (tr.HonestBlocksAt H) B ℓ.frame.F)
    (hseed : HealedOriginsBelow tr H g rL rO s₀ b ∧ HealedVotesBelow tr H g rL rO s₀ b) :
    ∀ s, HealedOriginsBelow tr H g rL rO s b ∧ HealedVotesBelow tr H g rL rO s b := by
  have ha : a ≤ sp.ts s₀ := (le_add_of_nonneg_right hsync.kappa).trans hsa
  have step : ∀ n, HealedOriginsBelow tr H g rL rO (s₀ + n) b ∧
      HealedVotesBelow tr H g rL rO (s₀ + n) b := by
    intro n
    induction n with
    | zero => exact hseed
    | succ n ih =>
      have hs : s₀ ≤ s₀ + n := Nat.le_add_right _ _
      have hts := ts_le_ts (sp := sp) hs
      have hP := origins_below_succ_at hrun calendar hac coherent hKB hsync hBK
        (hσ₀.trans hs) (ha.trans hts) ih.1 ih.2
      exact ⟨hP, votes_below_succ_at hrun calendar hac coherent store hKB hsync hBK
        (hσ₀.trans hs) (hrO.trans hs) (hsa.trans hts) (hlive _ hs) (hframe _ hs hP) hP ih.2⟩
  intro s
  rcases le_total s s₀ with h | h
  · exact ⟨hseed.1.of_le h, hseed.2.of_le h⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    exact step n

end Consensus.Goldilocks.Compose.Growing.SleepyKernel

end
