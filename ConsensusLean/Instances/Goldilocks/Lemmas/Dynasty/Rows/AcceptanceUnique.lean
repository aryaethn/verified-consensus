module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTraceFrames
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Acceptance
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries

public section

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)
open Consensus.Goldilocks.Dynasty.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

private theorem native_tree_mono (y : Fin (Fintype.card V)) {a b : Nat} (hab : a ≤ b) :
    ((nativeTrace S epochOf rho hn).state y a).fg.tree ⊆
      ((nativeTrace S epochOf rho hn).state y b).fg.tree := by
  suffices hs : ∀ k, ((nativeTrace S epochOf rho hn).state y k).fg.tree ⊆
      ((nativeTrace S epochOf rho hn).state y (k + 1)).fg.tree by
    induction hab with
    | refl => exact Set.Subset.rfl
    | @step b hab ih => exact Set.Subset.trans ih (hs b)
  intro k
  by_cases hc : ∃ c, (nativeTrace S epochOf rho hn).CallAt y k c
  · obtain ⟨c, hc⟩ := hc
    obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hc.2
    have ht := nativeTrace_at S epochOf rho hn he hg
    rw [Trace.state, ite_eq_left ⟨hc.1, by rw [hc.2]; simp⟩,
      ← hc.1, hnode, hk, nativeTrace_state_at S epochOf rho hn he
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hg).1), ht.2.2.2.2.2]
    exact timedMicroState_tree_mono S epochOf rho hn e.node i (Nat.le_succ j)
  · have hs : ¬ ((nativeTrace S epochOf rho hn).node k = y ∧
        (nativeTrace S epochOf rho hn).label k ≠ none) := by
      rintro ⟨hy, hl⟩
      obtain ⟨c, hc'⟩ := Option.ne_none_iff_exists'.mp hl
      exact hc ⟨c, hy, hc'⟩
    rw [Trace.state, ite_eq_right hs]

private theorem native_accept_fresh {y : Fin (Fintype.card V)} {k : Nat}
    {B : Blk (S.params (pubOf E) hn)}
    (hc : (nativeTrace S epochOf rho hn).CallAt y k (.fg (.block B true))) :
    ((nativeTrace S epochOf rho hn).state y k).fg.blocks B.root = none := by
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hc.2
  obtain ⟨next, ha, _, _⟩ := timedMicroState_accept_next S epochOf rho hn e.node i j _ B hg
  rw [← hc.1, hnode, hk, nativeTrace_state_at S epochOf rho hn he
    (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hg).1)]
  exact (Store.onBlock_eq_some ha).choose_spec.choose_spec.2.1

private theorem native_accept_mem {y : Fin (Fintype.card V)} {k : Nat}
    {B : Blk (S.params (pubOf E) hn)}
    (hc : (nativeTrace S epochOf rho hn).CallAt y k (.fg (.block B true))) :
    B ∈ ((nativeTrace S epochOf rho hn).state y (k + 1)).fg.tree := by
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hc.2
  have ht := nativeTrace_at S epochOf rho hn he hg
  obtain ⟨next, ha, _, _⟩ := timedMicroState_accept_next S epochOf rho hn e.node i j _ B hg
  rw [Trace.state, ite_eq_left ⟨hc.1, by rw [hc.2]; simp⟩, hk, ht.2.2.2.2.2,
    timedMicroState_succ S epochOf rho hn e.node i j hg, Node.cutPost_fg_store]
  simp only [ha, Option.getD_some]
  obtain ⟨_, _, _, _, _, _, hb, _, _⟩ :=
    Goldilocks.Store.onBlock_fieldsWith (OnBlockLaw.dynasty_accept ha)
  change next.blocks B.root = some B
  rw [hb, Function.update_self]

/-- Freshness at admission and monotonic held trees rule out a second acceptance. -/
theorem native_accept_unique {y : Fin (Fintype.card V)} {a b : Nat}
    {B : Blk (S.params (pubOf E) hn)}
    (ha : (nativeTrace S epochOf rho hn).CallAt y a (.fg (.block B true)))
    (hb : (nativeTrace S epochOf rho hn).CallAt y b (.fg (.block B true))) : a = b := by
  suffices h : ∀ a b, (nativeTrace S epochOf rho hn).CallAt y a (.fg (.block B true)) →
      (nativeTrace S epochOf rho hn).CallAt y b (.fg (.block B true)) → ¬ a < b by
    have := h a b ha hb
    have := h b a hb ha
    omega
  intro a b ha hb hab
  have hm := native_tree_mono S epochOf rho hn y (Nat.succ_le_of_lt hab)
    (native_accept_mem S epochOf rho hn ha)
  change ((nativeTrace S epochOf rho hn).state y b).fg.blocks B.root = some B at hm
  rw [native_accept_fresh S epochOf rho hn hb] at hm
  cases hm

end Consensus.Goldilocks.Dynasty

end
