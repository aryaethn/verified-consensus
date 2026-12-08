module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Coherence
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Endpoint.ReceiptFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Entry

public section
namespace Consensus.Goldilocks.Dynasty.Binding
open Consensus Shape Goldilocks.AsChainShape

theorem firstHolder_facts (S : Setup) (epochOf : Nat → Nat)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run) (hn : 1 ≤ Fintype.card V)
    (root : Nat) (ik : Nat × Fin (Fintype.card V))
    (he : AsChainShape.firstHolder S epochOf r hn root = some ik) :
    ik.1 ≤ r.2.events.length ∧
      r.2.point.HonestAt (r.2.key ik.2) (r.2.cutTime ik.1) ∧
      (((r.2.stateBefore ik.1 (r.2.key ik.2)).st.1 hn).fg.blocks root).isSome := by
  classical
  unfold AsChainShape.firstHolder at he
  have hm := List.mem_of_find?_eq_some he
  have hp := List.find?_some he
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_finRange,
    true_and] at hm
  obtain ⟨i, hi, k, hk⟩ := hm
  cases hk
  exact ⟨by omega, by simpa only [Bool.and_eq_true, decide_eq_true_eq] using hp⟩

theorem firstHolder_exists (S : Setup) (epochOf : Nat → Nat)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run) (hn : 1 ≤ Fintype.card V)
    (root : Nat) (v : V) (i : Nat) (hi : i ≤ r.2.events.length)
    (hh : r.2.point.HonestAt v (r.2.cutTime i))
    (hb : (((r.2.stateBefore i v).st.1 hn).fg.blocks root).isSome) :
    (AsChainShape.firstHolder S epochOf r hn root).isSome := by
  classical
  cases he : AsChainShape.firstHolder S epochOf r hn root with
  | some ik => rfl
  | none =>
    unfold AsChainShape.firstHolder at he
    have bad := List.find?_eq_none.mp he (i, r.2.key.symm v)
      (by simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_finRange,
            true_and]; exact ⟨i, by omega, r.2.key.symm v, rfl⟩)
    simp only [Equiv.apply_symm_apply, hh, decide_true, Bool.true_and, hb,
      not_true_eq_false] at bad

theorem heldBlock_eq (S : Setup) (epochOf : Nat → Nat)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run) (hn : 1 ≤ Fintype.card V)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length)
    (hh : r.2.point.HonestAt v (r.2.cutTime i))
    {B : Blk (S.params (Model.pubOf r.1) hn)}
    (hb : ((r.2.stateBefore i v).st.1 hn).fg.blocks B.root = some B) :
    AsChainShape.heldBlock S epochOf r hn B.root = some B := by
  classical
  obtain ⟨ik, he⟩ := Option.isSome_iff_exists.mp
    (firstHolder_exists S epochOf r hn B.root v i hi hh (by rw [hb]; rfl))
  obtain ⟨hj, hw, held⟩ := firstHolder_facts S epochOf r hn B.root ik he
  obtain ⟨C, hc⟩ := Option.isSome_iff_exists.mp held
  have hr := Store.root_eq_key (Simulation.engine_reachable S epochOf r.2 hn _ _) hc
  have eq := Simulation.held_root_injective S epochOf r.2 hn hv hcol (r.2.key ik.2) v
    ik.1 i hj hi hw hh (by change _ = _; rwa [hr]) hb hr
  simp only [AsChainShape.heldBlock, he, Option.bind_some, hc, eq]

theorem decoder_fields (S : Setup) (epochOf : Nat → Nat)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hn : 1 ≤ Fintype.card V)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length)
    (hh : r.2.point.HonestAt v (r.2.cutTime i))
    {B : Blk (S.params (Model.pubOf r.1) hn)}
    (hb : ((r.2.stateBefore i v).st.1 hn).fg.blocks B.root = some B) :
    (AsChainShape.decoder S epochOf r).input B.root = B.input ∧
      (AsChainShape.decoder S epochOf r).slot B.root = B.slot ∧
      (AsChainShape.decoder S epochOf r).parent B.root = B.parent.getD S.genesisRoot := by
  have he := heldBlock_eq S epochOf r hn hv hcol v i hi hh hb
  simp only [AsChainShape.decoder, dite_eq_left hn, he, Option.map_some,
    Option.getD_some, Option.bind_some]
  exact ⟨True.intro, True.intro, True.intro⟩

theorem transition_log (gp : FG.FGParams) (epochOf : Nat → Nat)
    {s t : ChainState gp.n (PolicyApp P)} {B : FGBlock gp.n}
    (ht : stateTransition ⟨gp, canonicalRegistry _ epochOf⟩ s B = some t) :
    t.cfg.app.log = s.cfg.app.log ++
      (P.decode B.input).map (fun x => Valset.Entry.request x (P.epochOf B.slot)) ++
      ((if s.cfg.dynasty < t.cfg.dynasty then
        some (t.cfg.app.epoch, t.cfg.app.finalizedEpoch) else none).toList.map
        (fun hf => Valset.Entry.handoff hf.1 hf.2)) := by
  classical
  obtain ⟨_, rfl⟩ := (stateTransition_eq_some _).mp ht
  dsimp only
  unfold rotate
  split <;> simp [policyRegistry]

theorem replay_log (gp : FG.FGParams) (epochOf : Nat → Nat)
    (D : Valset.Decoder) {chain : List (FGBlock gp.n)} {s : ChainState gp.n (PolicyApp P)}
    (hr : replay ⟨gp, canonicalRegistry _ epochOf⟩ chain = some s)
    (hinput : ∀ B ∈ chain, D.input B.root = B.input)
    (hslot : ∀ B ∈ chain, D.slot B.root = B.slot)
    (hepoch : D.epochOf = P.epochOf) (hdecode : D.decode = P.decode)
    (hmarker : ∀ pre B suf u t, chain = pre ++ B :: suf →
      replay ⟨gp, canonicalRegistry _ epochOf⟩ pre = some u →
      stateTransition ⟨gp, canonicalRegistry _ epochOf⟩ u B = some t →
      D.marker B.root = if u.cfg.dynasty < t.cfg.dynasty then
        some (t.cfg.app.epoch, t.cfg.app.finalizedEpoch) else none) :
    s.cfg.app.log = (chain.map (·.root)).flatMap D.entries := by
  have step : ∀ pre u, replay ⟨gp, canonicalRegistry _ epochOf⟩ pre = some u →
      pre <+: chain → u.cfg.app.log = (pre.map (·.root)).flatMap D.entries := by
    intro pre u hp
    apply replay_induction ⟨gp, canonicalRegistry _ epochOf⟩
      (P := fun pre u => pre <+: chain →
        u.cfg.app.log = (pre.map (·.root)).flatMap D.entries) ?_ ?_ hp
    · intro _; rfl
    · intro pre u B t hpre ih ht hprefix
      obtain ⟨suf, he⟩ := hprefix
      have hB : B ∈ chain := by rw [← he]; simp
      have hpp : pre <+: chain := ⟨B :: suf, by simpa [List.append_assoc] using he⟩
      rw [transition_log gp P ht, ih hpp]
      simp only [List.map_append, List.map_singleton, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, Valset.Decoder.entries,
        hinput B hB, hslot B hB, hepoch, hdecode]
      rw [hmarker pre B suf u t (by simpa [List.append_assoc] using he.symm) hpre ht,
        List.append_assoc]
  exact step chain s hr List.prefix_rfl

theorem held_chains_auth (S : Setup) (epochOf : Nat → Nat)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run) (hn : 1 ≤ Fintype.card V)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v w : V) (i j : Nat) (hi : i ≤ r.2.events.length) (hj : j ≤ r.2.events.length)
    (hh : r.2.point.HonestAt v (r.2.cutTime i))
    (hw : r.2.point.HonestAt w (r.2.cutTime j))
    {c d : List (FGBlock (Fintype.card V))}
    (hc : ParentLinked S.genesisRoot c) (hd : ParentLinked S.genesisRoot d)
    (hng : ∀ b ∈ c ++ d, b.root ≠ S.genesisRoot)
    (hm : ∀ b ∈ c, ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
      Store.blockView AsChainShape.encodeAC B = b)
    (hm' : ∀ b ∈ d, ∃ B ∈ ((r.2.stateBefore j w).st.1 hn).fg.toStore.tree,
      Store.blockView AsChainShape.encodeAC B = b) :
    OuterAuthenticated { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := canonicalRegistry _ epochOf } c d := by
  refine ⟨hc, hd, hng, ?_⟩
  have mem : ∀ b ∈ c ++ d, ∃ B, B ∈ Simulation.HonestBlocks S epochOf r.2 hn ∧
      Store.blockView AsChainShape.encodeAC B = b := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨B, hB, he⟩ := hm b hb
      exact ⟨B, (Simulation.honestBlocks_iff S epochOf r.2 hn).mpr ⟨v, i, hi, hh, hB⟩, he⟩
    · obtain ⟨B, hB, he⟩ := hm' b hb
      exact ⟨B, (Simulation.honestBlocks_iff S epochOf r.2 hn).mpr ⟨w, j, hj, hw, hB⟩, he⟩
  intro b hb d hd he
  obtain ⟨B, hB, rfl⟩ := mem b hb
  obtain ⟨D, hD, rfl⟩ := mem d hd
  exact congrArg (Store.blockView AsChainShape.encodeAC)
    (Simulation.honest_blocks_root_injective S epochOf r.2 hn hv hcol hB hD he)

theorem held_chain_non_genesis {sp : AC.ACParams} {R : Registry sp.n}
    {st : Store sp.toParams (AC.Payload sp.n) R}
    (hs : Store.Reachable AsChainShape.encodeAC (goldilocksNode sp).genesisPayload st)
    (root : Nat) :
    ∀ b ∈ (st.chains root).map (Store.blockView AsChainShape.encodeAC),
      b.root ≠ sp.genesisRoot := by
  have hr := Store.chains_replay hs root
  have pos : ∀ {c : List (FGBlock sp.n)} {s : ChainState sp.n R.App},
      replay { sp.toParams.fg with registry := R } c = some s →
      ∀ b ∈ c, 0 < b.slot := by
    intro c s hc
    apply replay_induction _ (P := fun c _ => ∀ b ∈ c, 0 < b.slot) ?_ ?_ hc
    · simp
    · intro pre u b t hp ih ht B hB
      rcases List.mem_append.mp hB with hB | hB
      · exact ih B hB
      · have he := List.mem_singleton.mp hB
        subst B
        have h := (Store.stateTransition_slot ht).2.2
        omega
  intro b hb he
  obtain ⟨B, hB, hview⟩ := List.mem_map.mp hb
  have held := Store.chains_mem hs root B hB
  have eq := (Store.tree_coherent hs).2.1.1 held (Store.tree_coherent hs).2.2
    (show B.root = sp.genesisRoot from (congrArg (·.root) hview).trans he)
  have positive := pos hr b hb
  have hz : b.slot = 0 := by rw [← hview, eq]; rfl
  omega

theorem held_chain_latest {sp : AC.ACParams} {R : Registry sp.n}
    {st : Store sp.toParams (AC.Payload sp.n) R}
    (hs : Store.Reachable AsChainShape.encodeAC (goldilocksNode sp).genesisPayload st)
    {B : Blk sp} (hb : B ∈ st.toStore.tree) (hg : B.root ≠ sp.genesisRoot) :
    (st.chainState B.root).L = B.root := by
  have hlocal := (Store.chain_local hs hb).2.2.1
  rcases hlocal with ⟨_, he⟩ | he
  · exact (hg (congrArg (·.root) he)).elim
  · have hr := Store.chains_replay hs B.root
    cases hc : st.chains B.root using List.reverseRecOn with
    | nil => simp [hc] at he
    | append_singleton pre C ih =>
      have hCB : C = B := by simpa [hc] using he
      dsimp only [Params.fg] at hr
      rw [hc, List.map_append, List.map_singleton, replay_append,
        Option.bind_eq_some_iff] at hr
      obtain ⟨s, _, ht⟩ := hr
      exact (Store.stateTransition_slot ht).2.1.trans (by rw [hCB]; rfl)

/-- The first honest holder of a held chain's tip stores exactly that chain, so every
root-indexed decoder field of the tip reads this chain and its replay. -/
theorem firstHolder_chain (S : Setup) (epochOf : Nat → Nat)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length)
    (hh : r.2.point.HonestAt v (r.2.cutTime i))
    {pre : List (FGBlock (Fintype.card V))} {b : FGBlock (Fintype.card V)}
    {t : ChainState (Fintype.card V) (PolicyApp (P _))}
    (ht : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := canonicalRegistry _ epochOf } (pre ++ [b]) = some t)
    (hl : ParentLinked S.genesisRoot (pre ++ [b]))
    (hg : ∀ B ∈ pre ++ [b], B.root ≠ S.genesisRoot)
    (hm : ∀ x ∈ pre ++ [b], ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
      Store.blockView AsChainShape.encodeAC B = x) :
    ∃ ik, AsChainShape.firstHolder S epochOf r hn b.root = some ik ∧
      (((r.2.stateBefore ik.1 (r.2.key ik.2)).st.1 hn).fg.chains b.root).map
        (Store.blockView AsChainShape.encodeAC) = pre ++ [b] := by
  classical
  obtain ⟨B, hB, hview⟩ := hm b (by simp)
  have hroot : B.root = b.root := congrArg (·.root) hview
  have hb : ((r.2.stateBefore i v).st.1 hn).fg.blocks b.root = some B := by
    rwa [← hroot]
  obtain ⟨ik, he⟩ := Option.isSome_iff_exists.mp
    (firstHolder_exists S epochOf r hn b.root v i hi hh (by rw [hb]; rfl))
  obtain ⟨hj, hw, held⟩ := firstHolder_facts S epochOf r hn b.root ik he
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp held
  have hCr := Store.root_eq_key (Simulation.engine_reachable S epochOf r.2 hn _ _) hC
  have eq := Simulation.held_root_injective S epochOf r.2 hn hv hcol
    (r.2.key ik.2) v ik.1 i hj hi hw hh (by change _ = _; rwa [hCr]) hB
    (hCr.trans hroot.symm)
  have hheld : ((r.2.stateBefore ik.1 (r.2.key ik.2)).st.1 hn).fg.blocks b.root = some B :=
    eq ▸ hC
  refine ⟨ik, he, ?_⟩
  let w := r.2.key ik.2
  let j := ik.1
  let st := ((r.2.stateBefore j w).st.1 hn).fg
  have hr := Simulation.engine_reachable S epochOf r.2 hn w j
  have hrep := Store.chains_replay hr b.root
  have hlinked := Store.parentLinked_of_linked AsChainShape.encodeAC
    (Store.chains_linked hr b.root)
  have hng := held_chain_non_genesis hr b.root
  have hauth := held_chains_auth S epochOf r hn hv hcol
    v w i j hi hj hh hw hl hlinked
    (fun X hX => (List.mem_append.mp hX).elim (hg X) (hng X)) hm
    (fun x hx => by
      obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hx
      exact ⟨X, Store.chains_mem hr b.root X hX, rfl⟩)
  have htip : (st.chainState b.root).L = b.root := by
    rw [← hroot]
    exact held_chain_latest hr (by change _ = _; rwa [hroot])
      (hroot ▸ hg b (by simp))
  have hlast := ht
  dsimp only [Params.fg] at hlast
  rw [replay_append] at hlast
  obtain ⟨s, -, hst⟩ := Option.bind_eq_some_iff.mp hlast
  exact (replay_same_tip _ ht hrep hauth
    ((Store.stateTransition_slot hst).2.1.trans htip.symm)).1.symm

theorem decoder_marker (S : Setup) (epochOf : Nat → Nat)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length)
    (hh : r.2.point.HonestAt v (r.2.cutTime i))
    {pre : List (FGBlock (Fintype.card V))} {b : FGBlock (Fintype.card V)}
    {s t : ChainState (Fintype.card V) (PolicyApp epochOf)}
    (hs : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := canonicalRegistry _ epochOf } pre = some s)
    (ht : stateTransition { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := canonicalRegistry _ epochOf } s b = some t)
    (hl : ParentLinked S.genesisRoot (pre ++ [b]))
    (hg : ∀ B ∈ pre ++ [b], B.root ≠ S.genesisRoot)
    (hm : ∀ x ∈ pre ++ [b], ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
      Store.blockView AsChainShape.encodeAC B = x) :
    (AsChainShape.decoder S epochOf r).marker b.root =
      if s.cfg.dynasty < t.cfg.dynasty then
        some (t.cfg.app.epoch, t.cfg.app.finalizedEpoch) else none := by
  classical
  have hfull : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := canonicalRegistry _ epochOf } (pre ++ [b]) = some t := by
    dsimp only [Params.fg] at hs ht ⊢
    rw [replay_append, hs]; exact ht
  obtain ⟨ik, he, hc⟩ := firstHolder_chain S epochOf r hn hv hcol v i hi hh
    hfull hl hg hm
  simp only [AsChainShape.decoder, dite_eq_left hn, he, Option.bind_some]
  dsimp only [Params.fg] at hc hs hfull ⊢
  rw [hc, List.dropLast_concat, hs, hfull]
theorem held_replay_log (S : Setup) (epochOf : Nat → Nat)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length)
    (hh : r.2.point.HonestAt v (r.2.cutTime i))
    {chain : List (FGBlock (Fintype.card V))}
    {s : ChainState (Fintype.card V) (PolicyApp epochOf)}
    (hr : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := canonicalRegistry _ epochOf } chain = some s)
    (hl : ParentLinked S.genesisRoot chain)
    (hg : ∀ b ∈ chain, b.root ≠ S.genesisRoot)
    (hm : ∀ x ∈ chain, ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
      Store.blockView AsChainShape.encodeAC B = x) :
    s.cfg.app.log = (chain.map (·.root)).flatMap (AsChainShape.decoder S epochOf r).entries := by
  let gp : FG.FGParams := ⟨Fintype.card V, hn, S.δt, S.genesisRoot⟩
  apply replay_log gp epochOf _ hr
  · intro b hb
    obtain ⟨B, hB, he⟩ := hm b hb
    have hf := (decoder_fields S epochOf r hn hv hcol v i hi hh hB).1
    rw [← he]; exact hf
  · intro b hb
    obtain ⟨B, hB, he⟩ := hm b hb
    have hf := (decoder_fields S epochOf r hn hv hcol v i hi hh hB).2.1
    rw [← he]; exact hf
  · rfl
  · rfl
  · intro pre b suf u t he hu ht
    dsimp only [Params.fg] at hu ht
    have hp : pre ++ [b] <+: chain := ⟨suf, by simp [he, List.append_assoc]⟩
    have hlinked : ParentLinked S.genesisRoot (pre ++ [b]) := by
      apply (parentLinked_append S.genesisRoot (pre ++ [b]) suf).mp _ |>.1
      rw [he] at hl
      rw [List.append_assoc]
      exact hl
    exact decoder_marker S epochOf r hn hv hcol v i hi hh hu ht
      hlinked
      (fun B hB => hg B (hp.subset hB)) (fun B hB => hm B (hp.subset hB))

end Consensus.Goldilocks.Dynasty.Binding
end
