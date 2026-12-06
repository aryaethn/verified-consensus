module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Execution
public section
namespace Consensus.Goldilocks.Dynasty.Binding
open Consensus

theorem transition_app_fields (gp : FG.FGParams) (P : Valset.FGPolicy gp.n)
    {s t : ChainState gp.n (PolicyApp P)} {B : FGBlock gp.n}
    (ht : stateTransition ⟨gp, policyRegistry P⟩ s B = some t) :
    t.cfg.app.epoch = P.epochOf B.slot ∧
      t.cfg.app.finalizedEpoch = P.epochOf (t.cfg.app.slots t.F) ∧
      t.cfg.app.slots = Function.update s.cfg.app.slots B.root B.slot := by
  obtain ⟨_, rfl⟩ := (stateTransition_eq_some _).mp ht
  dsimp only
  unfold rotate
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem replay_app_slots (gp : FG.FGParams) (P : Valset.FGPolicy gp.n)
    {chain : List (FGBlock gp.n)} {s : ChainState gp.n (PolicyApp P)}
    (hr : replay ⟨gp, policyRegistry P⟩ chain = some s)
    (unique : ∀ B ∈ chain, ∀ C ∈ chain, B.root = C.root → B = C)
    (ng : ∀ B ∈ chain, B.root ≠ gp.genesis) :
    s.cfg.app.slots gp.genesis = 0 ∧
      ∀ B ∈ chain, s.cfg.app.slots B.root = B.slot := by
  apply replay_induction ⟨gp, policyRegistry P⟩ (P := fun c s =>
    (∀ B ∈ c, ∀ C ∈ c, B.root = C.root → B = C) →
      (∀ B ∈ c, B.root ≠ gp.genesis) →
      s.cfg.app.slots gp.genesis = 0 ∧
        ∀ B ∈ c, s.cfg.app.slots B.root = B.slot) ?_ ?_ hr unique ng
  · intro _ _
    exact ⟨rfl, by simp⟩
  · intro pre u B t hp ih ht hu hn
    have old := ih (fun X hX Y hY =>
      hu X (List.mem_append_left _ hX) Y (List.mem_append_left _ hY))
      (fun X hX => hn X (List.mem_append_left _ hX))
    rw [(transition_app_fields gp P ht).2.2]
    refine ⟨?_, ?_⟩
    · rw [Function.update_of_ne (Ne.symm (hn B (by simp)))]
      exact old.1
    · intro X hX
      rcases List.mem_append.mp hX with hx | hx
      · by_cases eq : X.root = B.root
        · have xb := hu X (List.mem_append_left _ hx) B (by simp) eq
          subst X
          exact Function.update_self _ _ _
        · rw [Function.update_of_ne eq]
          exact old.2 X hx
      · have xb := List.mem_singleton.mp hx
        subst X
        exact Function.update_self _ _ _

set_option backward.isDefEq.respectTransparency false in
theorem replay_app_epoch (gp : FG.FGParams) (P : Valset.FGPolicy gp.n)
    {pre : List (FGBlock gp.n)} {B : FGBlock gp.n}
    {s : ChainState gp.n (PolicyApp P)}
    (hr : replay ⟨gp, policyRegistry P⟩ (pre ++ [B]) = some s) :
    s.cfg.app.epoch = P.epochOf B.slot ∧
      s.cfg.app.finalizedEpoch = P.epochOf (s.cfg.app.slots s.F) := by
  rw [replay_append, Option.bind_eq_some_iff] at hr
  obtain ⟨t, _, ht⟩ := hr
  exact ⟨(transition_app_fields gp P ht).1, (transition_app_fields gp P ht).2.1⟩

def RootLinked (parent : Nat → Nat) : Nat → List Nat → Prop
  | _, [] => True
  | p, x :: xs => parent x = p ∧ RootLinked parent x xs

theorem rootLinked_eq (parent slot : Nat → Nat) (genesis : Nat)
    (c d : List Nat) (hc : RootLinked parent genesis c)
    (hd : RootLinked parent genesis d)
    (hng : ∀ x ∈ c ++ d, x ≠ genesis)
    (inc : ∀ x ∈ c ++ d, slot (parent x) < slot x)
    (last : c.getLastD genesis = d.getLastD genesis) : c = d := by
  induction c using List.reverseRecOn generalizing d with
  | nil =>
    cases d using List.reverseRecOn with
    | nil => rfl
    | append_singleton ds x _ =>
      have he : genesis = x := by simpa using last
      exact False.elim (hng x (by simp) he.symm)
  | append_singleton cs x ih =>
    cases d using List.reverseRecOn with
    | nil =>
      have he : x = genesis := by simpa using last
      exact False.elim (hng x (by simp) he)
    | append_singleton ds y _ =>
      have xy : x = y := by simpa using last
      subst y
      have split : ∀ l p z, RootLinked parent p (l ++ [z]) ↔
          RootLinked parent p l ∧ parent z = l.getLastD p := by
        intro l
        induction l with
        | nil => simp [RootLinked]
        | cons a l ih =>
          intro p z
          cases l with
          | nil => simp [RootLinked]
          | cons b l =>
            simpa [RootLinked, and_assoc, List.getLastD] using
              and_congr_right (fun _ : parent a = p => ih a z)
      obtain ⟨hc, hcx⟩ := (split cs genesis x).mp hc
      obtain ⟨hd, hdx⟩ := (split ds genesis x).mp hd
      have sub : ∀ z ∈ cs ++ ds, z ∈ (cs ++ [x]) ++ (ds ++ [x]) := by
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact List.mem_append_left _ (List.mem_append_left _ hz)
        · exact List.mem_append_right _ (List.mem_append_left _ hz)
      have eq := ih ds hc hd (fun z hz => hng z (sub z hz))
        (fun z hz => inc z (sub z hz)) (hcx.symm.trans hdx)
      rw [eq]

theorem rootLinked_of_zip (parent : Nat → Nat) (genesis : Nat) (c : List Nat)
    (head : c.head?.map parent = some genesis)
    (pairs : ∀ p ∈ c.zip c.tail, parent p.2 = p.1) : RootLinked parent genesis c := by
  induction c generalizing genesis with
  | nil => simp at head
  | cons x xs ih =>
    refine ⟨Option.some.inj head, ?_⟩
    cases xs with
    | nil => trivial
    | cons y ys =>
      apply ih
      · exact congrArg some (pairs (x, y) (by simp))
      · intro p hp
        exact pairs p (List.mem_cons_of_mem _ hp)

theorem rootLinked_map {n : Nat} (parent : Nat → Nat) (genesis : Nat)
    (c : List (FGBlock n)) (hc : ParentLinked genesis c)
    (hp : ∀ b ∈ c, parent b.root = b.parent) :
    RootLinked parent genesis (c.map (·.root)) := by
  induction c generalizing genesis with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨(hp x (by simp)).trans hc.1,
      ih x.root hc.2 (fun b hb => hp b (List.mem_cons_of_mem _ hb))⟩

set_option backward.isDefEq.respectTransparency false in
theorem actual_chain_exact {V : Type} [Fintype V] [DecidableEq V]
    (S : Goldilocks.AsChainShape.Setup) (cfg : AsChainShape.AdapterConfig V)
    (M : Valset.Policy (Valset.Slot V))
    (r : (Shape.Sys (AsChainShape.goldilocks S
      (fun n => (cfg.policies M n).toFGPolicy)) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision) (root : Nat)
    (hb : (AsChainShape.execution S cfg M).actualBlock r root)
    (candidate : List Nat) (hlast : candidate.getLast? = some root)
    (ha : ∀ b ∈ candidate, (AsChainShape.execution S cfg M).actualBlock r b)
    (hp : ∀ p ∈ candidate.zip candidate.tail,
      (AsChainShape.decoder S (cfg.policies M) r).parent p.2 = p.1)
    (hg : candidate.head?.map (AsChainShape.decoder S (cfg.policies M) r).parent =
      some S.genesisRoot) :
    ∃ hn ik, AsChainShape.firstHolder S (fun n => (cfg.policies M n).toFGPolicy)
        r hn root = some ik ∧
      candidate = (((r.2.stateBefore ik.1 (r.2.key ik.2)).st.1 hn).fg.chains root).map
        (·.root) := by
  classical
  obtain ⟨hn, hb, hng⟩ := hb
  let P := fun n => (cfg.policies M n).toFGPolicy
  obtain ⟨B, he⟩ := Option.isSome_iff_exists.mp hb
  have hex : (AsChainShape.firstHolder S P r hn root).isSome := by
    unfold AsChainShape.heldBlock at he
    change (AsChainShape.firstHolder S P r hn root).bind _ = some B at he
    cases hf : AsChainShape.firstHolder S P r hn root with
    | none => simp [hf] at he
    | some ik => rfl
  obtain ⟨ik, hik⟩ := Option.isSome_iff_exists.mp hex
  obtain ⟨hi, hh, held⟩ := firstHolder_facts S P r hn root ik hik
  obtain ⟨C, hc⟩ := Option.isSome_iff_exists.mp held
  have hs := Simulation.engine_reachable S P r.2 hn (r.2.key ik.2) ik.1
  have hcr := Store.root_eq_key hs hc
  have hm : C ∈ ((r.2.stateBefore ik.1 (r.2.key ik.2)).st.1 hn).fg.toStore.tree := by
    change _ = _
    rwa [hcr]
  have cg : C ≠ (S.params (Model.pubOf r.1) hn).toParams.genesisBlock
      (goldilocksNode (S.params (Model.pubOf r.1) hn)).genesisPayload := by
    intro eq
    exact hng (hcr.symm.trans (congrArg (·.root) eq))
  have last := Store.chains_last hs hm
  have nonempty : (((r.2.stateBefore ik.1 (r.2.key ik.2)).st.1 hn).fg.chains root) ≠ [] := by
    intro eq
    rw [hcr, eq] at last
    exact cg last.symm
  have last' : (((r.2.stateBefore ik.1 (r.2.key ik.2)).st.1 hn).fg.chains root).getLast? =
      some C := by
    cases heq : (((r.2.stateBefore ik.1 (r.2.key ik.2)).st.1 hn).fg.chains root).getLast? with
    | none => exact (nonempty (List.getLast?_eq_none_iff.mp heq)).elim
    | some X =>
      rw [hcr, heq] at last
      exact congrArg some last
  refine ⟨hn, ik, hik, ?_⟩
  let chain := (((r.2.stateBefore ik.1 (r.2.key ik.2)).st.1 hn).fg.chains root).map
    (Store.blockView AsChainShape.encodeAC)
  have fields : ∀ b ∈ chain,
      (AsChainShape.decoder S (cfg.policies M) r).parent b.root = b.parent := by
    intro b hb
    obtain ⟨X, hx, rfl⟩ := List.mem_map.mp hb
    have mem := Store.chains_mem hs root X hx
    have df := decoder_fields S (cfg.policies M) r hn hv hcol _ _ hi hh mem
    exact df.2.2
  have linked := rootLinked_map _ S.genesisRoot chain
    (Store.parentLinked_of_linked AsChainShape.encodeAC (Store.chains_linked hs root)) fields
  have roots : chain.map (·.root) =
      (((r.2.stateBefore ik.1 (r.2.key ik.2)).st.1 hn).fg.chains root).map (·.root) :=
    List.map_map
  rw [← roots]
  apply rootLinked_eq (AsChainShape.decoder S (cfg.policies M) r).parent
    (AsChainShape.decoder S (cfg.policies M) r).slot S.genesisRoot candidate
    (chain.map (·.root)) (rootLinked_of_zip _ _ _ hg hp) linked
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (ha x hx).choose_spec.2
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      exact held_chain_non_genesis hs root b hb
  · intro x hx
    apply parent_slot_clean S cfg M r hv hcol x
    rcases List.mem_append.mp hx with hx | hx
    · exact ha x hx
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      change b ∈ List.map (Store.blockView AsChainShape.encodeAC)
        (((r.2.stateBefore ik.1 (r.2.key ik.2)).st.1 hn).fg.chains root) at hb
      obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hb
      have he := heldBlock_chain S P r hn hv hcol _ _ hi root hX
      exact ⟨hn, by
        change (AsChainShape.heldBlock S P r hn X.root).isSome
        rw [he]; trivial,
        held_chain_non_genesis hs root _ (List.mem_map.mpr ⟨X, hX, rfl⟩)⟩
  · have lc : candidate.getLastD S.genesisRoot = root := by
      rw [List.getLastD_eq_getLast?, hlast]; rfl
    rw [lc, roots, List.getLastD_eq_getLast?, List.getLast?_map, last']
    exact hcr.symm

set_option backward.isDefEq.respectTransparency false in
theorem finalized_prefix_exact {V : Type} [Fintype V] [DecidableEq V]
    (S : Goldilocks.AsChainShape.Setup) (cfg : AsChainShape.AdapterConfig V)
    (M : Valset.Policy (Valset.Slot V))
    (r : (Shape.Sys (AsChainShape.goldilocks S
      (fun n => (cfg.policies M n).toFGPolicy)) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision) (root : Nat)
    (hb : (AsChainShape.execution S cfg M).actualBlock r root)
    (candidate : List Nat) (hlast : candidate.getLast? = some root)
    (ha : ∀ b ∈ candidate, (AsChainShape.execution S cfg M).actualBlock r b)
    (hp : ∀ p ∈ candidate.zip candidate.tail,
      (AsChainShape.decoder S (cfg.policies M) r).parent p.2 = p.1)
    (hg : candidate.head?.map (AsChainShape.decoder S (cfg.policies M) r).parent =
      some S.genesisRoot) :
    (AsChainShape.execution S cfg M).finalizedPrefix r root <+: candidate := by
  obtain ⟨hn, ik, hik, rfl⟩ := actual_chain_exact S cfg M r hv hcol root hb
    candidate hlast ha hp hg
  let P := fun n => (cfg.policies M n).toFGPolicy
  change AsChainShape.finalizedPrefix S P r root <+: _
  have hik' : AsChainShape.firstHolder S P r hn root = some ik := hik
  simp only [AsChainShape.finalizedPrefix, dite_eq_left hn, hik']
  have aux : ∀ (c : List (FGBlock (Fintype.card V)))
      (o : Option (ChainState (Fintype.card V) (PolicyApp (P (Fintype.card V))))),
      ((o.map fun s => (AsChainShape.prefixThrough S.genesisRoot s.F c).map
        (·.root)).getD []) <+: c.map (·.root) := by
    intro c o
    cases o with
    | none => exact List.nil_prefix
    | some s => exact (prefixThrough_prefix _ _ _).map (·.root)
  have result := aux
    ((((r.2.stateBefore ik.1 (r.2.key ik.2)).st.1 hn).fg.chains root).map
      (Store.blockView AsChainShape.encodeAC))
    (replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (P (Fintype.card V)) }
      ((((r.2.stateBefore ik.1 (r.2.key ik.2)).st.1 hn).fg.chains root).map
        (Store.blockView AsChainShape.encodeAC)))
  have roots : ∀ c : List (NodeBlock (S.params (Model.pubOf r.1) hn).toParams
      (AC.Payload (Fintype.card V))),
      (c.map (Store.blockView (AsChainShape.encodeAC
        (sp := S.params (Model.pubOf r.1) hn)))).map (fun b => b.root) =
        c.map (fun b => b.root) := by
    intro c
    exact List.map_map
  rw [roots] at result
  exact result

end Consensus.Goldilocks.Dynasty.Binding
end
