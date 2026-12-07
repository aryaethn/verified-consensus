module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Execution
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.ReadAcceptance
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
    (r : (Shape.WSys (AsChainShape.goldilocks S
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
    (r : (Shape.WSys (AsChainShape.goldilocks S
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

private theorem prefixThrough_last {n : Nat} (genesis root : Nat)
    (chain : List (FGBlock n)) (hu : (chain.map (·.root)).Nodup)
    (hr : root ∈ genesis :: chain.map (·.root)) :
    ((AsChainShape.prefixThrough genesis root chain).map (·.root)).getLastD genesis = root := by
  by_cases hg : root = genesis
  · subst root
    simp [AsChainShape.prefixThrough]
  · obtain ⟨B, hb, he⟩ := List.mem_map.mp ((List.mem_cons.mp hr).resolve_left hg)
    obtain ⟨pre, suf, rfl⟩ := List.mem_iff_append.mp hb
    have hpre : ∀ X ∈ pre, X.root ≠ B.root := by
      rw [List.map_append, List.map_cons, List.nodup_append] at hu
      intro X hx eq
      exact hu.2.2 X.root (List.mem_map.mpr ⟨X, hx, rfl⟩) B.root
        List.mem_cons_self eq
    rw [← he, prefixThrough_capture genesis pre B suf (he ▸ hg) hpre]
    simp [he]

set_option backward.isDefEq.respectTransparency false in
theorem stamp_exact {V : Type} [Fintype V] [DecidableEq V]
    (S : Goldilocks.AsChainShape.Setup) (cfg : AsChainShape.AdapterConfig V)
    (M : Valset.Policy (Valset.Slot V))
    (r : (Shape.WSys (AsChainShape.goldilocks S
      (fun n => (cfg.policies M n).toFGPolicy)) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision) (root : Nat)
    (hb : (AsChainShape.execution S cfg M).actualBlock r root)
    (h f : Nat) (marker : (AsChainShape.decoder S (cfg.policies M) r).marker root = some (h, f)) :
    h = (cfg.policies M (Fintype.card V)).epochOf
        ((AsChainShape.decoder S (cfg.policies M) r).slot root) ∧
      f = (cfg.policies M (Fintype.card V)).epochOf
        ((AsChainShape.execution S cfg M).finalizedSlot r root) := by
  classical
  obtain ⟨hn, held, ng⟩ := hb
  let P := cfg.policies M
  let Q := fun n => (P n).toFGPolicy
  change (AsChainShape.heldBlock S Q r hn root).isSome at held
  unfold AsChainShape.heldBlock at held
  cases he : AsChainShape.firstHolder S Q r hn root with
  | none => simp [he] at held
  | some ik =>
    obtain ⟨hi, hh, held⟩ := firstHolder_facts S Q r hn root ik he
    obtain ⟨B, hB⟩ := Option.isSome_iff_exists.mp held
    let st := ((r.2.stateBefore ik.1 (r.2.key ik.2)).st.1 hn).fg
    have hs := Simulation.engine_reachable S Q r.2 hn (r.2.key ik.2) ik.1
    have br := Store.root_eq_key hs hB
    have bm : B ∈ st.toStore.tree := by change _ = _; rwa [br]
    let chain := (st.chains root).map (Store.blockView AsChainShape.encodeAC)
    have rep := Store.chains_replay hs root
    change replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } chain = some (st.chainState root) at rep
    have nonempty : st.chains root ≠ [] := by
      intro empty
      have last := Store.chains_last hs bm
      rw [br, empty] at last
      exact ng (br.symm.trans (congrArg (·.root) last.symm))
    have chainend : ∃ pre, chain = pre ++ [Store.blockView AsChainShape.encodeAC B] := by
      cases hc : st.chains root using List.reverseRecOn with
      | nil => exact (nonempty hc).elim
      | append_singleton pre X _ =>
        have last := Store.chains_last hs bm
        rw [br] at last
        change (st.chains root).getLast?.getD _ = B at last
        have eq : X = B := by simpa only [hc, List.getLast?_concat, Option.getD_some] using last
        exact ⟨pre.map (Store.blockView AsChainShape.encodeAC), by
          simp only [chain, hc, List.map_append, List.map_singleton, eq]⟩
    obtain ⟨pre, endeq⟩ := chainend
    have fields := decoder_fields S P r hn hv hcol _ _ hi hh bm
    have epochs := replay_app_epoch (S.params (Model.pubOf r.1) hn).toParams.fg
      (P _).toFGPolicy (by rw [← endeq]; exact rep)
    simp only [AsChainShape.decoder, dite_eq_left hn] at marker
    dsimp only [Params.fg] at marker rep epochs ⊢
    dsimp only [Q, P] at he
    rw [he, Option.bind_some] at marker
    dsimp only [chain, st, P] at rep
    rw [rep] at marker
    cases hp : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
        registry := policyRegistry (P _).toFGPolicy } chain.dropLast with
    | none =>
      dsimp only [Params.fg, chain, st, P] at hp
      simp only [hp] at marker
      cases marker
    | some a =>
      dsimp only [Params.fg, chain, st, P] at hp
      rw [hp] at marker
      dsimp only at marker
      split at marker
      · have pair := Option.some.inj marker
        have rootid : B.root = root := br
        refine ⟨(congrArg Prod.fst pair).symm.trans (epochs.1.trans ?_), ?_⟩
        · rw [← rootid, fields.2.1]; rfl
        · have unique : ∀ X ∈ chain, ∀ Y ∈ chain, X.root = Y.root → X = Y := by
            intro X hx Y hy eq
            obtain ⟨U, hu, rfl⟩ := List.mem_map.mp hx
            obtain ⟨W, hw, rfl⟩ := List.mem_map.mp hy
            exact congrArg (Store.blockView AsChainShape.encodeAC)
              ((Store.tree_coherent hs).2.1.1 (Store.chains_mem hs root U hu)
                (Store.chains_mem hs root W hw) eq)
          have nodup : (chain.map (·.root)).Nodup := by
            apply replay_induction _ (P := fun c _ =>
              (∀ X ∈ c, ∀ Y ∈ c, X.root = Y.root → X = Y) → (c.map (·.root)).Nodup)
              (by simp) ?_ rep unique
            intro pre u X t hp ih ht auth
            rw [List.map_append, List.map_singleton, List.nodup_append]
            refine ⟨ih (fun U hu W hw => auth U (List.mem_append_left _ hu)
              W (List.mem_append_left _ hw)), by simp, ?_⟩
            intro root hr other ho eq
            obtain ⟨Y, hy, rfl⟩ := List.mem_map.mp hr
            have same := auth Y (List.mem_append_left _ hy) X (by simp)
              (eq.trans (List.mem_singleton.mp ho))
            have bound := (replay_slots _ hp).1 Y hy
            have advance := (Store.stateTransition_slot ht).2.2
            rw [same] at bound
            omega
          have roots := (Store.replay_roots rep).2.2.1
          have last := prefixThrough_last S.genesisRoot (st.chainState root).F chain
            nodup roots
          have clocks := replay_app_slots (S.params (Model.pubOf r.1) hn).toParams.fg
            (P _).toFGPolicy rep unique
            (held_chain_non_genesis hs root)
          have slot : (AsChainShape.decoder S P r).slot (st.chainState root).F =
              (st.chainState root).cfg.app.slots (st.chainState root).F := by
            rcases List.mem_cons.mp roots with hz | hm
            · have gen := decoder_fields S P r hn hv hcol _ _ hi hh (Store.tree_coherent hs).2.2
              rw [hz]
              have zero : (st.chainState root).cfg.app.slots S.genesisRoot = 0 := clocks.1
              change (AsChainShape.decoder S P r).slot S.genesisRoot = _
              rw [zero]
              exact gen.2.1
            · obtain ⟨X, hx, eq⟩ := List.mem_map.mp hm
              obtain ⟨Y, hy, rfl⟩ := List.mem_map.mp hx
              rw [← eq]
              change (AsChainShape.decoder S P r).slot Y.root = _
              rw [(decoder_fields S P r hn hv hcol _ _ hi hh
                (Store.chains_mem hs root Y hy)).2.1]
              exact (clocks.2 _ (List.mem_map.mpr ⟨Y, hy, rfl⟩)).symm
          change f = (P _).epochOf ((AsChainShape.decoder S P r).slot
            ((AsChainShape.finalizedPrefix S Q r root).getLastD S.genesisRoot))
          simp only [AsChainShape.finalizedPrefix, dite_eq_left hn]
          dsimp only [Q, P, Params.fg]
          rw [he]
          dsimp only
          rw [rep]
          change f = (P _).epochOf ((AsChainShape.decoder S P r).slot
            (((AsChainShape.prefixThrough S.genesisRoot (st.chainState root).F chain).map
              (·.root)).getLastD S.genesisRoot))
          rw [last, slot]
          exact (congrArg Prod.snd pair).symm.trans epochs.2
      · cases marker

end Consensus.Goldilocks.Dynasty.Binding
end
