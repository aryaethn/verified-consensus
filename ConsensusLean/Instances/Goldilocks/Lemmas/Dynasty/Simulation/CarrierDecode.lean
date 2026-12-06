module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierSources
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.ForwardingInvariant
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.PublicationDecode

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape Goldilocks.Simulation

variable {sp : AC.ACParams} {binding : VoteBinding}

/-- The engine digest expression specialized to a wire, without a protocol
parameter. This abbreviation is notation only and exports no new operation. -/
abbrev digestsOf (hash : Blocks.Header Info → Nat) (o : Wire sp.n binding) :=
  List.map (fun h => (h, hash h)) (List.filterMap Model.Obj.item? (Model.Obj.parts o))

/-- Recursive parsing uses the same engine header hashes in a carrier and in
any enclosing receipt. This is a wire fact, not a stock execution assumption. -/
theorem decodeForward_digests_iff (hash : Blocks.Header Info → Nat)
    {receipt o : Wire sp.n binding} {x : Fin sp.n} {t : Time}
    {p : Option (Wire sp.n binding)} {B : Blk sp}
    (hc : Model.Obj.Contains receipt o) :
    decodeForward sp (digestsOf hash receipt) o = some (x, t, p, B) ↔
      decodeForward sp (digestsOf hash o) o = some (x, t, p, B) := by
  have roots (C : Blk sp) (hC : Model.Obj.Contains o (blockObj sp C)) :
      rootOf (digestsOf hash o) (headerOf sp C) =
        rootOf (digestsOf hash receipt) (headerOf sp C) := by
    exact (find?_map_pair hash _ _ (List.mem_filterMap.mpr ⟨_, hC, rfl⟩)).trans
      (find?_map_pair hash _ _ (List.mem_filterMap.mpr ⟨_, hc.trans hC, rfl⟩)).symm
  exact ⟨fun hd => decodeForward_transport B o x t p hd roots,
    fun hd => decodeForward_transport B o x t p hd (fun C hC => (roots C hC).symm)⟩

/-- The shared publisher can extend a recursively decoded parent using any
engine hash function. Native callers supply acceptance and parent slot order;
no stock FG run is introduced to obtain the digest transport. -/
theorem wrappersDecoded_enqueue (hash : Blocks.Header Info → Nat)
    (st : Goldilocks.AsChainShape.State sp binding)
    (h : WrappersDecoded (digestsOf hash) st) (B : Blk sp)
    (root : Nat) (p : Option (Wire sp.n binding)) (hr : B.parent = some root)
    (hp : (if root = sp.genesisRoot then some none else
      (st.wrappers root).map some) = some p)
    (hb : decodeBlock sp (binding := binding)
      (digestsOf (binding := binding) hash (blockObj sp B)) (blockObj sp B) = some B)
    (ht : 0 ≤ st.now) (hs : sp.toParams.slotTime B.slot ≤ st.now)
    (hslot : ∀ parent pt pp A, st.wrappers root = some parent →
      decodeForward sp (digestsOf hash parent) parent = some (st.self, pt, pp, A) →
        A.slot < B.slot) :
    WrappersDecoded (digestsOf hash) (queueAccepted st B) := by
  apply h.enqueue B root p hr hp
  have hc : Model.Obj.Contains (forwardObj sp st.self st.now p B) (blockObj sp B) :=
    Model.Obj.Contains.step (List.mem_append_right _ (List.mem_singleton_self _))
      (Model.Obj.Contains.refl _)
  have hb' := decodeBlock_transport hb (show
      rootOf (digestsOf hash (forwardObj sp st.self st.now p B)) (headerOf sp B) =
        rootOf (digestsOf hash (blockObj sp B)) (headerOf sp B) by
    exact (find?_map_pair hash _ _ (List.mem_filterMap.mpr ⟨_, hc, rfl⟩)).trans
      (find?_map_pair hash _ _
        (List.mem_filterMap.mpr ⟨_, Model.Obj.Contains.refl _, rfl⟩)).symm)
  by_cases hg : root = sp.genesisRoot
  · simp only [hg, ↓reduceIte, Option.some.injEq] at hp
    subst p
    exact decodeForward_genesis _ _ _ B hb' (hr.trans (congrArg some hg)) ht hs
  · simp only [hg, ↓reduceIte, Option.map_eq_some_iff] at hp
    obtain ⟨parent, hparent, rfl⟩ := hp
    obtain ⟨pt, pp, A, hd, hroot, htime⟩ := h.stored root parent hparent
    have hcontains : Model.Obj.Contains (forwardObj sp st.self st.now (some parent) B)
        parent := Model.Obj.Contains.step (by simp [forwardObj, Model.Obj.carried])
      (Model.Obj.Contains.refl _)
    exact decodeForward_parent _ st.self st.now pt B A parent pp hb'
      ((decodeForward_digests_iff hash hcontains).mpr hd)
      (hr.trans (congrArg some hroot.symm)) (hroot ▸ hg)
      (hslot parent pt pp A hparent hd) htime ht hs

variable {R : Registry sp.n}

/-- Native admission supplies parent slot order from its registry-indexed
reachable tree. A decoded wrapper's held witness identifies that exact parent;
no projected stock onBlock transition is used. -/
theorem wrappersDecoded_onBlock (hash : Blocks.Header Info → Nat)
    (st : AsChainShape.State sp R binding) (B : Blk sp)
    (h : WrappersDecoded (digestsOf hash) st.envelope)
    (hcover : WrappersCover st)
    (hr : Store.Reachable AsChainShape.encodeAC (goldilocksNode sp).genesisPayload st.fg)
    (hb : B.slot ≤ sp.toParams.slotOf st.envelope.now →
      ∀ next, st.fg.onBlock AsChainShape.encodeAC B = some next →
      decodeBlock sp (binding := binding)
        (digestsOf (binding := binding) hash (blockObj sp B)) (blockObj sp B) = some B)
    (hsource : ∀ root parent pt pp A, st.envelope.wrappers root = some parent →
      decodeForward sp (digestsOf hash parent) parent =
        some (st.envelope.self, pt, pp, A) → A ∈ st.fg.tree)
    (ht : 0 ≤ st.envelope.now) :
    WrappersDecoded (digestsOf hash)
      (AsChainShape.apply st none
        (Node.onBlock AsChainShape.encodeAC st.envelope.self st.node
          st.envelope.now B)).envelope := by
  classical
  unfold Node.onBlock
  split
  · exact h.mono rfl rfl rfl le_rfl
  · rename_i htime
    split
    · exact h.mono rfl rfl rfl le_rfl
    · rename_i next ha
      obtain ⟨root, _, hp, _, hparent, _, _, _⟩ := Store.onBlock_eq_some ha
      have hpar : ∃ p : Option (Wire sp.n binding),
          (if root = sp.genesisRoot then some none else
            (st.envelope.wrappers root).map some) = some p := by
        by_cases hg : root = sp.genesisRoot
        · exact ⟨none, ite_eq_left hg⟩
        · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp
            ((wrappersCover_iff st).mp hcover root hg hparent)
          exact ⟨some p, by simp only [hg, ↓reduceIte, hp, Option.map_some]⟩
      obtain ⟨p, hpar⟩ := hpar
      have hs : sp.toParams.slotTime B.slot ≤ st.envelope.now :=
        (sp.toParams.slotTime_strictMono.monotone (Nat.le_of_not_gt htime)).trans
          (Nat.findGreatest_spec (P := fun s => sp.toParams.slotTime s ≤ st.envelope.now)
            (Nat.zero_le _) (by rw [sp.toParams.slotTime_zero]; exact ht))
      have hnew := wrappersDecoded_enqueue hash st.envelope h B root p hp hpar
        (hb (Nat.le_of_not_gt htime) next ha) ht hs
        (by
          intro parent pt pp A ho hd
          have hA := hsource root parent pt pp A ho hd
          have hroot := (h.stored root parent ho)
          obtain ⟨u, q, C, hC, hc, _⟩ := hroot
          have he : C = A := by
            have he := Option.some.inj (hC.symm.trans hd)
            exact congrArg (fun q => q.2.2.2) he
          subst C
          have hrnext := hr.tail (Or.inl ⟨B, ha⟩)
          have hB : B ∈ next.tree := by
            rw [Store.onBlock_tree ha]
            exact Set.mem_insert _ _
          have hAnext := onBlock_tree_mono ha hA
          exact (Store.tree_coherent hrnext).2.1.2 A hAnext B hB
            (hp.trans (congrArg some hc.symm)))
      have hself : (queueAccepted st.envelope B).self = st.envelope.self := by
        unfold queueAccepted
        simp only [hp, hpar]
      apply hnew.mono
      · simpa only [Node.acCall, AsChainShape.apply, Goldilocks.AsChainShape.apply,
          AsChainShape.State.node, List.foldl_cons, List.foldl_nil] using hself.symm
      · rfl
      · rfl
      · exact le_of_eq (queueAccepted_now st.envelope B)

end Consensus.Goldilocks.Dynasty.Simulation
