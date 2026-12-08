module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedPremises
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Requirements

public section

/-! # Outage lock invariants with bounded selected-law observations

Votes and sources refer to real calls. Stored locks, caches and viability are
observed only through the declared horizon, not at padded trace cuts.
-/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload Vote)

variable {sp : ACParams} {ι : Type} {Kfg : QuorumFamily ι sp.n}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {horizon : Time}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- Vote conclusions refer to historical honest casts, not later observations. -/
structure OutageVoteInvWith
    (D : OutageLockPremisesWith Kfg law labels horizon tr H proposer dg ini) (i : Nat) : Prop where
  votes : ∀ x k, k < i → ∀ e, HVoteAt tr H x k e → D.σ < e.msg.slot →
    e.msg.slot ≤ D.j₀ + sp.k → (tr.time k ≤ D.b₀ ∨ x ∈ D.A₀) →
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg D.P
  late : ∀ x k, k < i → ∀ e, HVoteAt tr H x k e → D.j₀ + sp.k < e.msg.slot →
    VoteCompat (tr.HonestBlocksAt H) e.msg D.P

/-- The selected outage induction keeps every state observation within the horizon. -/
structure OutageLockInvWith
    (D : OutageLockPremisesWith Kfg law labels horizon tr H proposer dg ini) (i : Nat) : Prop
    extends OutageVoteInvWith D i where
  results : ∀ y k, k < i → y ∈ H (tr.time k) → ∀ m C CV,
    AC.ResultAt tr.projAC y k m C CV → (m ≤ D.j₀ ∨ D.r ≤ m) →
    Compatible (tr.HonestBlocksAt H) C D.P
  locks : ∀ y k t, k ≤ i → 0 ≤ t → t ≤ horizon →
    (∀ k' < k, tr.time k' ≤ t) → y ∈ H t →
    ∀ l ∈ (tr.state y k).ac.locks,
      ∃ L ∈ (tr.state y k).fg.tree, L.root = l.block ∧ Compatible (tr.HonestBlocksAt H) L D.P
  sources : ∀ y k, k < i → y ∈ H (tr.time k) → ∀ ℓ C,
    AC.ToFGAt tr.projAC y k ℓ C → Compatible (tr.HonestBlocksAt H) C D.P
  caches : ∀ y k t, k ≤ i → 0 ≤ t → t ≤ horizon →
    (∀ k' < k, tr.time k' ≤ t) → y ∈ H t →
    Compatible (tr.HonestBlocksAt H) (tr.state y k).fg.F D.P ∧
      Compatible (tr.HonestBlocksAt H) (tr.state y k).fg.J D.P
  viable : ∀ y k t, k ≤ i → 0 ≤ t → t ≤ horizon →
    (∀ k' < k, tr.time k' ≤ t) → y ∈ H t →
    D.P ∈ (Node.frame (tr.state y k)).tree →
      (Node.frame (tr.state y k)).AncestorCandidate D.P
  protPrev : ∀ x ∈ D.A₀, ∀ c ℓ, AC.UpdateAt tr.projAC x c (D.j₀ - 1) ℓ →
    PrevBaseAt tr H D.P (D.j₀ - 1) x c ℓ →
    ∀ k, c < k → k ≤ i → tr.time k ≤ horizon → x ∈ H (tr.time k) →
    sp.slot (tr.time (k - 1)) ≤ D.j₀ - 1 + sp.k →
    FloorAt tr x k D.P (D.j₀ - 1) (D.j₀ - 1 + sp.k) ∨
      Anc (tr.HonestBlocksAt H) D.P (tr.state x k).fg.F
  protCover : ∀ x ∈ D.A₀, ∀ c ℓ, AC.UpdateAt tr.projAC x c D.j₀ ℓ →
    CoverBaseAt tr H D.P D.j₀ x c ℓ →
    ∀ k, c < k → k ≤ i → tr.time k ≤ horizon → x ∈ H (tr.time k) →
    sp.slot (tr.time (k - 1)) ≤ D.j₀ + sp.k →
    FloorAt tr x k D.P D.j₀ (D.j₀ + sp.k) ∨
      Anc (tr.HonestBlocksAt H) D.P (tr.state x k).fg.F

namespace OutageLockInvWith

variable {D : OutageLockPremisesWith Kfg law labels horizon tr H proposer dg ini} {i : Nat}

/-- A call supplies the horizon bound when reading the caches at its own cut. -/
theorem caches_at_call (hinv : OutageLockInvWith D i) {y : Fin sp.n} {k : Nat}
    (hk : k ≤ i) (hy : y ∈ H (tr.time k)) (hc : tr.IsCall y k) :
    Compatible (tr.HonestBlocksAt H) (tr.state y k).fg.F D.P ∧
      Compatible (tr.HonestBlocksAt H) (tr.state y k).fg.J D.P :=
  hinv.caches y k (tr.time k) hk (D.hrun.time_nonneg k) (D.call_le_horizon y k hc)
    (fun _ hk' => D.hrun.time_mono hk'.le) hy

/-- A lock is read at a real call, never at an unlabelled padded cut. -/
theorem locks_at_call (hinv : OutageLockInvWith D i) {y : Fin sp.n} {k : Nat}
    (hk : k ≤ i) (hy : y ∈ H (tr.time k)) (hc : tr.IsCall y k) :
    ∀ l ∈ (tr.state y k).ac.locks,
      ∃ L ∈ (tr.state y k).fg.tree, L.root = l.block ∧ Compatible (tr.HonestBlocksAt H) L D.P :=
  hinv.locks y k (tr.time k) hk (D.hrun.time_nonneg k) (D.call_le_horizon y k hc)
    (fun _ hk' => D.hrun.time_mono hk'.le) hy

/-- At a bounded reader, every live lock block is compatible with the protected prefix. -/
theorem liveLockBlocks_compatible_with (hinv : OutageLockInvWith D i)
    {y : Fin sp.n} {m : Nat} {t : Time} (hm : m ≤ i)
    (ht0 : 0 ≤ t) (hth : t ≤ horizon) (ht : ∀ k < m, tr.time k ≤ t) (hy : y ∈ H t)
    (τ : Time) {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hBP : Anc (tr.HonestBlocksAt H) B D.P) :
    ∀ X ∈ AC.liveLockBlocks sp (tr.state y m).ac.locks (Node.frame (tr.state y m)) τ,
      Compatible (tr.HonestBlocksAt H) X B := by
  intro X hX
  have hΦ := D.geometry.frameOK y m t ht0 hth ht hy
  have hsub : (Node.frame (tr.state y m)).tree ⊆ tr.HonestBlocksAt H :=
    fun Z hZ => ⟨y, m, t, ht0, ht, hy, hZ.1⟩
  obtain ⟨l, hl, L, hL, hLr, _, rfl⟩ := AC.mem_liveLockBlocks hΦ hX
  obtain ⟨L', hL', hL'r, hLP⟩ := hinv.locks y m t hm ht0 hth ht hy l hl
  have hL'U : L' ∈ tr.HonestBlocksAt H := ⟨y, m, t, ht0, ht, hy, hL'⟩
  obtain rfl : L = L' := D.coherent.1 (hsub hL) hL'U (hLr.trans hL'r.symm)
  have hVL := ((AC.viableAncestor_anc hΦ hL).2).mono hsub
  have hVP : Compatible (tr.HonestBlocksAt H)
      ((Node.frame (tr.state y m)).viableAncestor L) D.P := by
    rcases hLP with h | h
    · exact Or.inl (hVL.trans h)
    · exact Anc.total D.coherent hVL h
  rcases hVP with h | h
  · exact Anc.total D.coherent h hBP
  · exact Or.inr (hBP.trans h)

end OutageLockInvWith

end Consensus.Goldilocks.Compose.Growing

end
