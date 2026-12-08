module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.HistoricalFacts
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Regimes.Sleepy
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Regimes.Outputs
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Chains

public section

/-! # Native reads are held, and held ancestry is header-chain prefix order -/

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape Compose.Growing Blocks

set_option backward.isDefEq.respectTransparency false in
/-- A native confirmed read of an honest bounded observation is a held block, over any
bounded held-store geometry of the native trace. -/
theorem native_read_mem_tree_of {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V)
    (store : Generic.HeldStoreGeometry run.2.horizon
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}))
    {y : Fin (Fintype.card V)} {j : Nat} {t : Time} (ht : 0 ≤ t)
    (hj : ∀ k < j, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k ≤ t)
    (htb : t ≤ run.2.horizon) (hy : run.2.key y ∉ run.2.faultyAt t) :
    Regimes.readAfter (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) y j t ∈
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y j).fg.tree :=
  (Regimes.ac_tips (A := ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y j).ac)
    (store.frameOK y j t ht htb hj hy) t).1.1

set_option backward.isDefEq.respectTransparency false in
/-- A native confirmed read of an honest bounded observation is a held block. -/
theorem native_read_mem_tree {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hcol : ¬ run.2.HashCollision) (ahead : Time) (hahead : 0 ≤ ahead)
    (hb : Valset.PairBudget _ (AsChainShape.interface S P) ahead run)
    {y : Fin (Fintype.card V)} {j : Nat} {t : Time} (ht : 0 ≤ t)
    (hj : ∀ k < j, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k ≤ t)
    (htb : t ≤ run.2.horizon) (hy : run.2.key y ∉ run.2.faultyAt t) :
    Regimes.readAfter (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) y j t ∈
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y j).fg.tree :=
  native_read_mem_tree_of S P run hn
    (native_sleepy_historicalFacts S P run hn hv hcol ahead hahead hb).store ht hj htb hy

set_option backward.isDefEq.respectTransparency false in
/-- Ancestry between held blocks of two honest bounded observations is prefix order
of their header chains, whatever the two stores hold beyond them, over any bounded
held-store geometry and coherent held universe of the native trace. -/
theorem native_chain_prefix_of {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V)
    (store : Generic.HeldStoreGeometry run.2.horizon
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}))
    (hU : Coherent ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})))
    {y₁ y₂ : Fin (Fintype.card V)} {j₁ j₂ : Nat} {t₁ t₂ : Time}
    (ht₁ : 0 ≤ t₁)
    (hj₁ : ∀ k < j₁, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k ≤ t₁)
    (htb₁ : t₁ ≤ run.2.horizon) (hy₁ : run.2.key y₁ ∉ run.2.faultyAt t₁)
    (ht₂ : 0 ≤ t₂)
    (hj₂ : ∀ k < j₂, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k ≤ t₂)
    (htb₂ : t₂ ≤ run.2.horizon) (hy₂ : run.2.key y₂ ∉ run.2.faultyAt t₂)
    {C₁ C₂ : Blk (S.params (Model.pubOf run.1) hn)}
    (hC₁ : C₁ ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y₁ j₁).fg.tree)
    (hC₂ : C₂ ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y₂ j₂).fg.tree)
    (hanc : Anc ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
      (fun u => {x | run.2.key x ∉ run.2.faultyAt u})) C₁ C₂) :
    (chainTo ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y₁ j₁).fg.blocks
        (C₁.slot + 1) C₁).IsPrefix
      (chainTo ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y₂ j₂).fg.blocks
        (C₂.slot + 1) C₂) := by
  let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
  have hsub₁ : (tr.state y₁ j₁).fg.tree ⊆
      tr.HonestBlocksAt (fun u => {x | run.2.key x ∉ run.2.faultyAt u}) :=
    fun X hX => ⟨y₁, j₁, t₁, ht₁, hj₁, hy₁, hX⟩
  have hsub₂ : (tr.state y₂ j₂).fg.tree ⊆
      tr.HonestBlocksAt (fun u => {x | run.2.key x ∉ run.2.faultyAt u}) :=
    fun X hX => ⟨y₂, j₂, t₂, ht₂, hj₂, hy₂, hX⟩
  have gen₁ := store.genesis y₁ j₁ t₁ ht₁ htb₁ hj₁ hy₁
  have gen₂ := store.genesis y₂ j₂ t₂ ht₂ htb₂ hj₂ hy₂
  have hcoh₂ : Coherent (tr.state y₂ j₂).fg.tree :=
    ⟨hU.1.mono hsub₂, fun X hX Z hZ => hU.2 X (hsub₂ hX) Z (hsub₂ hZ)⟩
  have hanc₂ := store.lift_anc y₂ j₂ t₂ ht₂ htb₂ hj₂ hy₂ C₁ C₂ hanc hC₂
  have hC₁₂ : C₁ ∈ (tr.state y₂ j₂).fg.tree := by
    by_cases he : C₁ = C₂
    · exact he ▸ hC₂
    · exact (Goldilocks.Anc.mem hanc₂ he).1
  rw [Simulation.chainTo_congr hU hsub₁ hsub₂ gen₁.2.2.2.2 gen₂.2.2.2.2 hC₁ hC₁₂]
  exact Simulation.chainTo_prefix hcoh₂ gen₂.1 gen₂.2.2.2.2 hanc₂

set_option backward.isDefEq.respectTransparency false in
/-- Ancestry between held blocks of two honest bounded observations is prefix order
of their header chains, whatever the two stores hold beyond them. -/
theorem native_chain_prefix {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hcol : ¬ run.2.HashCollision) (ahead : Time) (hahead : 0 ≤ ahead)
    (hb : Valset.PairBudget _ (AsChainShape.interface S P) ahead run)
    {y₁ y₂ : Fin (Fintype.card V)} {j₁ j₂ : Nat} {t₁ t₂ : Time}
    (ht₁ : 0 ≤ t₁)
    (hj₁ : ∀ k < j₁, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k ≤ t₁)
    (htb₁ : t₁ ≤ run.2.horizon) (hy₁ : run.2.key y₁ ∉ run.2.faultyAt t₁)
    (ht₂ : 0 ≤ t₂)
    (hj₂ : ∀ k < j₂, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k ≤ t₂)
    (htb₂ : t₂ ≤ run.2.horizon) (hy₂ : run.2.key y₂ ∉ run.2.faultyAt t₂)
    {C₁ C₂ : Blk (S.params (Model.pubOf run.1) hn)}
    (hC₁ : C₁ ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y₁ j₁).fg.tree)
    (hC₂ : C₂ ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y₂ j₂).fg.tree)
    (hanc : Anc ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
      (fun u => {x | run.2.key x ∉ run.2.faultyAt u})) C₁ C₂) :
    (chainTo ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y₁ j₁).fg.blocks
        (C₁.slot + 1) C₁).IsPrefix
      (chainTo ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y₂ j₂).fg.blocks
        (C₂.slot + 1) C₂) :=
  native_chain_prefix_of S P run hn
    (native_sleepy_historicalFacts S P run hn hv hcol ahead hahead hb).store
    (native_sleepy_historicalFacts S P run hn hv hcol ahead hahead hb).coherent
    ht₁ hj₁ htb₁ hy₁ ht₂ hj₂ htb₂ hy₂ hC₁ hC₂ hanc

end Consensus.Goldilocks.Dynasty

end
