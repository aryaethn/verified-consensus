module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Endpoint.ReceiptOrigins
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Endpoint.CountedReceipts

public section
namespace Consensus.Goldilocks.Dynasty

private theorem tests_pair (gp : FGParams) {s : ChainState gp.n gp.registry.App}
    {B : FGBlock gp.n} {test : QuorumTest gp.n}
    (ht : test ∈ transitionTests gp s B) :
    test.previous = s.cfg.previous ∧ test.current = s.cfg.current := by
  unfold transitionTests at ht
  split at ht
  · simp only [List.mem_append, List.mem_singleton, List.mem_map] at ht
    rcases ht with (⟨p, _, rfl⟩ | rfl) | ht
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · split at ht
      · cases ht
      · simp only [List.mem_singleton] at ht
        subst test
        exact ⟨rfl, rfl⟩
  · cases ht

private theorem replay_positive (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hr : replay gp c = some s) :
    ∀ B ∈ c, 0 < B.slot := by
  apply replay_induction gp (P := fun c _ => ∀ B ∈ c, 0 < B.slot) ?_ ?_ hr
  · simp
  · intro pre u b t _ ih ht B hB
    rcases List.mem_append.mp hB with hB | hB
    · exact ih B hB
    · have he := List.mem_singleton.mp hB
      have h := (Store.stateTransition_slot ht).2.2
      subst B
      omega

private theorem replay_roots_nodup (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hr : replay gp c = some s)
    (hi : ∀ B ∈ c, ∀ C ∈ c, B.root = C.root → B = C) :
    (c.map (·.root)).Nodup := by
  suffices (∀ B ∈ c, ∀ C ∈ c, B.root = C.root → B = C) →
      (c.map (·.root)).Nodup from this hi
  apply replay_induction gp (P := fun c _ =>
    (∀ B ∈ c, ∀ C ∈ c, B.root = C.root → B = C) → (c.map (·.root)).Nodup) ?_ ?_ hr
  · simp
  · intro pre u B t hp ih ht auth
    rw [List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨ih (fun X hX Y hY => auth X (List.mem_append_left _ hX)
      Y (List.mem_append_left _ hY)), by simp, ?_⟩
    intro root hroot other hB he
    have hBroot : other = B.root := List.mem_singleton.mp hB
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hroot
    have eq := auth X (List.mem_append_left _ hX) B (by simp)
      (he.trans hBroot)
    have bound := (replay_slots gp hp).1 X hX
    have advance := (Store.stateTransition_slot ht).2.2
    rw [eq] at bound
    omega

namespace AsChainShape
open Goldilocks.AsChainShape

/-- Failed and passing receipts have the same exact replay and snapshot provenance. -/
theorem receipt_origin_facts {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}
    {r : Receipt sp R} (ho : ReceiptOrigin (binding := binding) r) :
    ParentLinked sp.genesisRoot r.candidate ∧
    replay { sp.toParams.fg with registry := R } r.candidate.dropLast = some r.preState ∧
    (∃ t, replay { sp.toParams.fg with registry := R } r.candidate = some t) ∧
    r.test.previous = r.preState.cfg.previous ∧
    r.test.current = r.preState.cfg.current ∧
    Captured { sp.toParams.fg with registry := R } r.candidate r.test.previous ∧
    Captured { sp.toParams.fg with registry := R } r.candidate r.test.current ∧
    (r.candidate.map (·.root)).Nodup ∧
    (∀ b ∈ r.candidate, b.root ≠ sp.genesisRoot) := by
  obtain ⟨st, B, hs, hr⟩ := (receiptOrigin_iff r).mp ho
  obtain ⟨hcan, hpre, htest⟩ := mem_receipts st B hr
  obtain ⟨next, hn⟩ := test_admission st B htest
  obtain ⟨pr, t, hp, _, _, _, ht, hnext⟩ := Store.onBlock_eq_some hn
  have hrnext := hs.tail (Or.inl ⟨B, hn⟩)
  have hcandidate : r.candidate = (next.chains B.root).map (Store.blockView encodeAC) := by
    rw [hnext]
    dsimp only [Params.fg]
    rw [Function.update_self]
    simpa only [hp, Option.getD_some, List.map_append, List.map_singleton] using hcan
  have hlinked := Store.parentLinked_of_linked encodeAC (Store.chains_linked hrnext B.root)
  have hreplay := Store.chains_replay hrnext B.root
  have hdrop : r.candidate.dropLast = (st.fg.chains pr).map (Store.blockView encodeAC) := by
    rw [hcan, hp, Option.getD_some, List.dropLast_concat]
  have hpr : r.preState = st.fg.chainState pr := by
    simpa only [hp, Option.getD_some] using hpre
  have htimely : ¬ sp.toParams.slotOf st.envelope.now < B.slot := by
    intro h
    unfold Node.blockTests at htest
    rw [ite_eq_left h] at htest
    cases htest
  have hpair := tests_pair _ (by
    rw [blockTests_of_admitted st.node st.envelope.now B htimely hn, hp] at htest
    exact htest)
  have hcaps := replay_captured _ (Store.chains_replay hs pr)
  have mem : ∀ b ∈ r.candidate, ∃ X ∈ next.toStore.tree, Store.blockView encodeAC X = b := by
    intro b hb
    rw [hcandidate] at hb
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hb
    exact ⟨X, Store.chains_mem hrnext B.root X hX, rfl⟩
  have coherent := (Store.tree_coherent hrnext).2.1
  have unique : ∀ b ∈ r.candidate, ∀ c ∈ r.candidate, b.root = c.root → b = c := by
    intro b hb c hc he
    obtain ⟨X, hX, rfl⟩ := mem b hb
    obtain ⟨Y, hY, rfl⟩ := mem c hc
    exact congrArg (Store.blockView encodeAC) (coherent.1 hX hY he)
  have hrep : replay { sp.toParams.fg with registry := R } r.candidate =
      some (next.chainState B.root) := hcandidate ▸ hreplay
  refine ⟨hcandidate ▸ hlinked, ?_, ⟨_, hrep⟩, ?_, ?_, ?_, ?_,
    replay_roots_nodup _ hrep unique, ?_⟩
  · rw [hdrop, hpr]; exact Store.chains_replay hs pr
  · exact hpair.1.trans (congrArg (·.cfg.previous) hpr.symm)
  · exact hpair.2.trans (congrArg (·.cfg.current) hpr.symm)
  · rw [hpair.1, hcan, hp, Option.getD_some]
    exact captured_append _ hcaps.1 _
  · rw [hpair.2, hcan, hp, Option.getD_some]
    exact captured_append _ hcaps.2.1 _
  · intro b hb he
    obtain ⟨X, hX, hx⟩ := mem b hb
    have eq := coherent.1 hX (Store.tree_coherent hrnext).2.2
      (show X.root = sp.genesisRoot from (congrArg (·.root) hx).trans he)
    have positive := replay_positive _ hrep b hb
    have zero : b.slot = 0 := by rw [← hx, eq]; rfl
    omega

/-- Event pre-state is the committed log of the exact candidate predecessor,
also for tests whose quorum verdict is false. -/
theorem receipt_origin_preState {sp : AC.ACParams} {P : Valset.FGPolicy sp.n}
    {binding : VoteBinding} {r : Receipt sp (policyRegistry P)}
    (ho : ReceiptOrigin (binding := binding) r) :
    r.preState.cfg.app.log = committedLog sp.toParams.fg P r.candidate.dropLast := by
  have hr := (receipt_origin_facts ho).2.1
  unfold committedLog
  dsimp only [Params.fg, policyRegistry] at hr ⊢
  rw [hr]
  rfl

end AsChainShape
end Consensus.Goldilocks.Dynasty
end
