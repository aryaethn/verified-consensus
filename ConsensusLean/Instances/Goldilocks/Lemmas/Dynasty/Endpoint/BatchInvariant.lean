module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Endpoint.BatchHistory
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Tree

public section
namespace Consensus.Goldilocks.Dynasty.AsChainShape
open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

private theorem receipt_tip (st : State sp R binding) (B : Blk sp)
    {r : Receipt sp R} (hr : r ∈ receipts st B) :
    r.candidate.getLast? = some (Store.blockView encodeAC B) := by
  rw [(mem_receipts st B hr).1, List.getLast?_concat]

/-- Consumed candidates end at held blocks, and batch histories are append-only. -/
theorem batch_history_invariant
    {a b : Store sp.toParams (AC.Payload sp.n) R × List (Receipt sp R)}
    (h : Relation.ReflTransGen (BatchStep (binding := binding)) a b)
    (ha : Store.Reachable encodeAC (goldilocksNode sp).genesisPayload a.1)
    (hm : ∀ r ∈ a.2, ∃ B ∈ a.1.toStore.tree,
      r.candidate.getLast? = some (Store.blockView encodeAC B)) :
    Store.Reachable encodeAC (goldilocksNode sp).genesisPayload b.1 ∧
      a.2.IsPrefix b.2 ∧
      ∀ r ∈ b.2, ∃ B ∈ b.1.toStore.tree,
        r.candidate.getLast? = some (Store.blockView encodeAC B) := by
  induction h with
  | refl => exact ⟨ha, List.prefix_refl _, hm⟩
  | @tail x y hx step ih =>
    rcases (batchStep_iff x y).mp step with ⟨st, B, hs, hc, _, had, hy⟩ | ⟨att, hs, hc⟩
    · have htree := Store.onBlock_tree had
      have reach : Store.Reachable encodeAC (goldilocksNode sp).genesisPayload st.fg :=
        hs ▸ ih.1
      refine ⟨reach.tail (Or.inl ⟨B, had⟩), ?_, ?_⟩
      · rw [hy]; exact ih.2.1.trans (List.prefix_append _ _)
      · intro r hr
        rw [hy] at hr
        rcases List.mem_append.mp hr with hr | hr
        · obtain ⟨X, hX, he⟩ := ih.2.2 r hr
          refine ⟨X, ?_, he⟩
          rw [htree, hs]
          exact Set.mem_insert_of_mem _ hX
        · exact ⟨B, htree ▸ Set.mem_insert _ _, receipt_tip st B hr⟩
    · have reach := ih.1.tail (Or.inr ⟨att, rfl⟩)
      rw [← hs] at reach
      refine ⟨reach, hc ▸ ih.2.1, ?_⟩
      obtain ⟨atts, he⟩ := Goldilocks.Store.onAttestation_eq x.1.toStore att
      intro r hr
      rw [hc] at hr
      obtain ⟨B, hB, hb⟩ := ih.2.2 r hr
      refine ⟨B, ?_, hb⟩
      rw [hs]
      change B ∈ (x.1.toStore.onAttestation att).tree
      rw [he]
      exact hB

private theorem admitted_old_chain {st next : Store sp.toParams (AC.Payload sp.n) R}
    {B X : Blk sp} (hb : B ∈ st.toStore.tree)
    (ha : Store.onBlock encodeAC st X = some next) : next.chains B.root = st.chains B.root := by
  classical
  obtain ⟨pr, t, _, fresh, _, _, _, he⟩ := Store.onBlock_eq_some ha
  have ne : B.root ≠ X.root := by
    intro eq
    change st.blocks B.root = some B at hb
    rw [eq, fresh] at hb
    cases hb
  rw [he]
  exact Function.update_of_ne ne _ _

theorem batch_history_old_chain
    {a b : Store sp.toParams (AC.Payload sp.n) R × List (Receipt sp R)}
    (h : Relation.ReflTransGen (BatchStep (binding := binding)) a b)
    {B : Blk sp} (hb : B ∈ a.1.toStore.tree) :
    B ∈ b.1.toStore.tree ∧ b.1.chains B.root = a.1.chains B.root := by
  induction h with
  | refl => exact ⟨hb, rfl⟩
  | @tail x y hx step ih =>
    rcases (batchStep_iff x y).mp step with ⟨st, X, hs, _, _, had, _⟩ | ⟨att, hs, _⟩
    · refine ⟨?_, (admitted_old_chain (hs ▸ ih.1) had).trans (hs ▸ ih.2)⟩
      rw [Store.onBlock_tree had, hs]
      exact Set.mem_insert_of_mem _ ih.1
    · obtain ⟨atts, he⟩ := Goldilocks.Store.onAttestation_eq x.1.toStore att
      refine ⟨?_, by rw [hs]; exact ih.2⟩
      rw [hs]
      change B ∈ (x.1.toStore.onAttestation att).tree
      rw [he]
      exact ih.1

/-- A newly held block comes from one complete contiguous admission batch.
Every receipt before that batch ends at a different root. -/
theorem batch_history_new_block
    {a b : Store sp.toParams (AC.Payload sp.n) R × List (Receipt sp R)}
    (h : Relation.ReflTransGen (BatchStep (binding := binding)) a b)
    (ha : Store.Reachable encodeAC (goldilocksNode sp).genesisPayload a.1)
    (hm : ∀ r ∈ a.2, ∃ X ∈ a.1.toStore.tree,
      r.candidate.getLast? = some (Store.blockView encodeAC X))
    (B : Blk sp) (hb : B ∈ b.1.toStore.tree) (hn : B ∉ a.1.toStore.tree) :
    ∃ (st : State sp R binding) (next : Store sp.toParams (AC.Payload sp.n) R)
      (pre post : List (Receipt sp R)),
      Store.Reachable encodeAC (goldilocksNode sp).genesisPayload st.fg ∧
      ¬ sp.toParams.slotOf st.envelope.now < B.slot ∧
      Store.onBlock encodeAC st.fg B = some next ∧
      b.2 = a.2 ++ pre ++ receipts st B ++ post ∧
      (∀ r ∈ pre, (r.candidate.getLast?.map (·.root)) ≠ some B.root) ∧
      b.1.chains B.root = st.fg.chains (B.parent.getD sp.genesisRoot) ++ [B] := by
  induction h with
  | refl => exact (hn hb).elim
  | @tail x y hx step ih =>
    have inv := batch_history_invariant hx ha hm
    rcases (batchStep_iff x y).mp step with ⟨st, X, hs, hc, timely, had, hy⟩ | ⟨att, hs, hc⟩
    · have htree := Store.onBlock_tree had
      have reach : Store.Reachable encodeAC (goldilocksNode sp).genesisPayload st.fg := hs ▸ inv.1
      by_cases old : B ∈ x.1.toStore.tree
      · obtain ⟨s, next, pre, post, hr, ht, had', he, missing, chain⟩ := ih old
        refine ⟨s, next, pre, post ++ receipts st X, hr, ht, had', ?_, missing, ?_⟩
        · rw [hy, he]; simp only [List.append_assoc]
        · rw [admitted_old_chain (hs ▸ old) had, hs, chain]
      · have eq : B = X := by
          rw [htree, hs] at hb
          exact (Set.mem_insert_iff.mp hb).resolve_right old
        subst X
        obtain ⟨pre, hpre⟩ := inv.2.1
        obtain ⟨pr, t, hp, fresh, _, _, _, he⟩ := Store.onBlock_eq_some had
        refine ⟨st, y.1, pre, [], reach, timely, had, ?_, ?_, ?_⟩
        · rw [hy, ← hpre]; simp only [List.append_nil]
        · intro r hr eq
          obtain ⟨Y, hY, htip⟩ := inv.2.2 r (hpre ▸ List.mem_append_right _ hr)
          rw [htip, Option.map_some] at eq
          have roots : Y.root = B.root := Option.some.inj eq
          change x.1.blocks Y.root = some Y at hY
          rw [← hs, roots, fresh] at hY
          cases hY
        · rw [he]
          dsimp only [Params.fg]
          rw [Function.update_self, hp, Option.getD_some]
    · obtain ⟨atts, he⟩ := Goldilocks.Store.onAttestation_eq x.1.toStore att
      have old : B ∈ x.1.toStore.tree := by
        rw [hs] at hb
        change B ∈ (x.1.toStore.onAttestation att).tree at hb
        rwa [he] at hb
      obtain ⟨st, next, pre, post, hr, ht, had, eq, missing, chain⟩ := ih old
      exact ⟨st, next, pre, post, hr, ht, had, hc.trans eq, missing, by rw [hs]; exact chain⟩

end Consensus.Goldilocks.Dynasty.AsChainShape
end
