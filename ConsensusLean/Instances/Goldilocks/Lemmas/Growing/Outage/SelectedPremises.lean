module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SelectedQuorum
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HeldStoreGeometry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SelectedEventLaws
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.GrowingPremises

public section

/-! # Selected execution inputs to the outage lock argument

The arming and pre-outage invariant remain inputs. Store replay, cache geometry,
event adjacency and selected budgets replace stock-handler reachability; none
of these fields assumes the lock invariant or the protected reader conclusion.
AC slot committees and FG quorum configurations are separate parameters.
-/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload Vote)
open Consensus.ProtocolBlocks

variable {sp : ACParams} {ι : Type} (Kfg : QuorumFamily ι sp.n)

/-- The outage data and primitive selected-run suppliers. Cache and crossing certificates are
named by rows signed while honest (`cacheSigned`, `crossing`): honesty is read at each row's
signing time, never at the later read. -/
structure OutageLockPremisesWith (law : OnBlockLaw sp.toParams (Payload sp.n))
    (labels : RunTrace.EventLabels (goldilocksNode sp))
    (horizon : Time)
    (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n))
    (proposer : Nat → Fin sp.n) (dg : Digest (List (FG.Att sp.n)) (Payload sp.n))
    (ini : Fin sp.n → (goldilocksNode sp).State) where
  b₀ : Time
  b₁ : Time
  a : Time
  z : Time
  P : AC.Blk sp.n (List (FG.Att sp.n))
  σ : Nat
  j₀ : Nat
  r : Nat
  A₀ : Set (Fin sp.n)
  W : Set (Fin sp.n)
  hrun : Consensus.Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini
  call_le_horizon : ∀ y i, tr.IsCall y i → tr.time i ≤ horizon
  K : AC.CommitteeDict sp.n
  facts : CommitteeFacts tr H K
  hj₀ : sp.ts j₀ + 2 * sp.Δ ≤ b₀ ∧ b₀ < sp.ts (j₀ + 1 : Nat) + 2 * sp.Δ
  hr : b₁ ≤ sp.ts r + sp.Δ ∧ ∀ s : Nat, b₁ ≤ sp.ts s + sp.Δ → r ≤ s
  hσ : σ + sp.k < j₀
  hrk : j₀ + 1 ≤ r ∧ r ≤ j₀ + sp.k
  hgap : b₁ - b₀ ≤ (4 * (sp.k : Time) - 5) * sp.Δ
  hb₀ : b₀ ≤ b₁
  hP : P ∈ tr.HonestBlocksAt H ∧ (P.root = sp.genesisRoot ∨ OriginWithin tr H P σ b₀)
  hpre : SleepyInvariantUpTo tr H b₀
  hpreSvc : SleepyServiceBefore tr H sp.Δ b₀
  hB : ∀ b, (∃ x i, x ∈ H (tr.time i) ∧ tr.IsCall x i ∧ b ≤ tr.time i) → SleepyBoundsFrom tr H 0 b
  hBK : ∀ b, (∃ x i, x ∈ H (tr.time i) ∧ tr.IsCall x i ∧ b ≤ tr.time i) →
    CommitteeBoundsFrom tr H K 0 b
  hA₀ : A₀ ⊆ H z
  hW : W ⊆ H z ∧ Disjoint A₀ W
  hopponentsK : ∀ m, j₀ ≤ m → m ≤ j₀ + sp.k →
    (∃ x i, x ∈ H (tr.time i) ∧ tr.IsCall x i ∧ sp.ts m ≤ tr.time i) →
    (K.committee m ∩ ((H z)ᶜ ∪ W)).ncard < (K.committee m ∩ A₀).ncard
  hawake : ∀ x t, a ≤ t → t ≤ z → x ∈ H z → tr.awake x t → x ∈ A₀ ∪ W
  hA₀awake : ∀ x ∈ A₀, ∀ t, a ≤ t → t ≤ z → tr.awake x t
  hA₀join : ∀ x ∈ A₀, ∀ k, tr.RestartAt x k → tr.time k ≤ z → tr.time k ≤ a + sp.Δ
  ha : a + sp.Δ ≤ sp.ts j₀
  hzc : ∀ t, t ≤ sp.ts (j₀ + sp.k : Nat) + 6 * sp.Δ →
    (∃ x i, x ∈ H (tr.time i) ∧ tr.IsCall x i ∧ t ≤ tr.time i) → t ≤ z
  lockPrev : ∀ x ∈ A₀, P.root ≠ sp.genesisRoot →
    (∃ y i, y ∈ H (tr.time i) ∧ tr.IsCall y i ∧ sp.ts j₀ + 2 * sp.Δ ≤ tr.time i) →
    ∃ c ℓ, AC.UpdateAt tr.projAC x c (j₀ - 1) ℓ ∧ PrevBaseAt tr H P (j₀ - 1) x c ℓ
  lockCover : ∀ x ∈ A₀, P.root ≠ sp.genesisRoot →
    (∃ y i, y ∈ H (tr.time i) ∧ tr.IsCall y i ∧ sp.ts j₀ + 6 * sp.Δ ≤ tr.time i) →
    ∃ c ℓ, AC.UpdateAt tr.projAC x c j₀ ℓ ∧
    (∀ k < c, ∀ ℓ', ¬ AC.UpdateAt tr.projAC x k j₀ ℓ') ∧
    (Compatible (tr.HonestBlocksAt H) (tr.state x c).fg.F P →
     (Anc (tr.HonestBlocksAt H) (tr.state x c).fg.F P → ℓ.frame.AncestorCandidate P) →
     (∀ y ∈ A₀, ∀ j e, HVoteAt tr H y j e → e.msg.slot = j₀ + 1 → j < c →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg P) →
     CoverBaseAt tr H P j₀ x c ℓ)
  PG : ∀ w c m ℓ, w ∈ H (tr.time c) → AC.UpdateAt tr.projAC w c m ℓ → r ≤ m →
    ∀ x i e, HVoteAt tr H x i e → e.msg.slot = m → e.msg ∈ (tr.state w c).ac.pool m ∨
      e.msg.val ∈ AC.equivocators {v | v ∈ (tr.state w c).ac.pool m}
  coherent : Coherent (tr.HonestBlocksAt H)
  geometry : Generic.HeldStoreGeometry horizon tr H
  acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini
  pairing : Compose.EventPairing labels
  calendar : Compose.TickCalendar labels
  eventLaws : Compose.SelectedEventLaws tr H labels
  signingSources : ∀ d, 0 ≤ d → Compose.AttestSources (H d) (tr.upTo d)
  factsFG : Generic.SelectedQuorumFacts Kfg tr H
  cacheSigned : ∀ y i t, 0 ≤ t → t ≤ horizon → (∀ k < i, tr.time k ≤ t) → y ∈ H t →
    ∀ X ∈ ({(tr.state y i).fg.J, (tr.state y i).fg.F} : Set (AC.Blk sp.n (List (FG.Att sp.n)))),
      X.root = sp.genesisRoot ∨ ∃ Z ∈ (tr.state y i).fg.tree, ∃ a ∈ Z.fgPayload,
        a.T = X.root ∧ ∃ k < i, tr.SignAt a.val k a ∧ a.val ∈ H (tr.time k)
  crossing : ∀ y i t, 0 ≤ t → t ≤ horizon → (∀ k < i, tr.time k ≤ t) → y ∈ H t →
    let st := (tr.state y i).fg
    ∀ W ∈ st.tree, ∀ j, 1 ≤ j → j < (st.σ W.root).h →
      ∃ E ∈ st.tree, st.Anc E W ∧ (st.σ E.root).h = j ∧ (st.σ E.root).Th = E.root ∧
        ∃ X ∈ st.tree, ∃ a ∈ X.fgPayload, a.T = E.root ∧
          ∃ k < i, tr.SignAt a.val k a ∧ a.val ∈ H (tr.time k)

end Consensus.Goldilocks.Compose.Growing

end
