module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedFrames
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.History
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.NodeInventorySchedule

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- A shared held block has the same complete ancestry in two reachable native
stores whose held roots agree. This includes the registry input history. -/
theorem chains_eq_of_shared {src dst : Store sp.toParams (AC.Payload sp.n) R}
    {acp₀ : AC.Payload sp.n}
    (hs : Store.Reachable AsChainShape.encodeAC acp₀ src)
    (hd : Store.Reachable AsChainShape.encodeAC acp₀ dst)
    (hc : ∀ X ∈ src.tree, ∀ Y ∈ dst.tree, X.root = Y.root → X = Y)
    {B : Blk sp} (hb : B ∈ src.tree) (hb' : B ∈ dst.tree) :
    src.chains B.root = dst.chains B.root := by
  have go : ∀ s, ∀ B : Blk sp, B.slot = s → B ∈ src.tree → B ∈ dst.tree →
      src.chains B.root = dst.chains B.root := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro B hslot hb hb'
      rcases Store.block_origin hs hb with ⟨rfl, _⟩ | ⟨pr, hp, hpr, hchain, _⟩
      · exact (Store.genesis_tables hs).1.trans (Store.genesis_tables hd).1.symm
      · rcases Store.block_origin hd hb' with ⟨hg, _⟩ | ⟨pr', hp', hpr', hchain', _⟩
        · rw [hg] at hp
          cases hp
        · have he : pr' = pr := Option.some.inj (hp'.symm.trans hp)
          subst pr'
          obtain ⟨X, hx⟩ := Option.isSome_iff_exists.mp hpr
          obtain ⟨Y, hy⟩ := Option.isSome_iff_exists.mp hpr'
          have hxr := Store.root_eq_key hs hx
          have hyr := Store.root_eq_key hd hy
          have hxt : X ∈ src.tree := by change src.blocks X.root = some X; rwa [hxr]
          have hyt : Y ∈ dst.tree := by change dst.blocks Y.root = some Y; rwa [hyr]
          have hxy := hc X hxt Y hyt (hxr.trans hyr.symm)
          subst Y
          have hlt : X.slot < s := hslot ▸ (Store.tree_coherent hs).2.1.2 X hxt B hb
            (hp.trans (congrArg some hxr.symm))
          rw [hchain, hchain', ← hxr, ih X.slot hlt X rfl hxt hyt]
  exact go B.slot B rfl hb hb'

/-- Registry-local replay is identical at a shared parent. No equality of the
stores' current installed configurations or finality caches is required. -/
theorem chainState_eq_of_shared {src dst : Store sp.toParams (AC.Payload sp.n) R}
    {acp₀ : AC.Payload sp.n}
    (hs : Store.Reachable AsChainShape.encodeAC acp₀ src)
    (hd : Store.Reachable AsChainShape.encodeAC acp₀ dst)
    (hc : ∀ X ∈ src.tree, ∀ Y ∈ dst.tree, X.root = Y.root → X = Y)
    {B : Blk sp} (hb : B ∈ src.tree) (hb' : B ∈ dst.tree) :
    src.chainState B.root = dst.chainState B.root := by
  have he := Store.chains_replay hs B.root
  rw [chains_eq_of_shared hs hd hc hb hb', Store.chains_replay hd B.root] at he
  exact (Option.some.inj he).symm

/-- The native handler admits a fresh block exactly when its existing parent,
finalized ancestry and registry-local replay checks succeed. -/
theorem onBlock_of_ready (st : Store sp.toParams (AC.Payload sp.n) R) (b : Blk sp)
    (pr : Nat) (hp : b.parent = some pr) (hn : st.blocks b.root = none)
    (hpr : (st.blocks pr).isSome)
    (ha : Goldilocks.Anc (insert b st.toStore.tree) st.F b)
    (next : ChainState sp.n R.App)
    (ht : stateTransition { sp.toParams.fg with registry := R } (st.chainState pr)
      (Store.blockView AsChainShape.encodeAC b) = some next) :
    ∃ post, st.onBlock AsChainShape.encodeAC b = some post := by
  classical
  have hnone : (st.blocks pr).isNone = false := by
    cases he : st.blocks pr with
    | none => simp only [he, Option.isSome_none, Bool.false_eq_true] at hpr
    | some c => rfl
  unfold Store.onBlock
  rw [hp, hn]
  simp only [Option.isSome_none, hnone, Bool.false_eq_true, false_or, ha, ht]
  exact ⟨_, rfl⟩

/-- A source-held block is already held or admitted at a coherent reachable
target once traversal has supplied its parent below the target finalized tip.
The target's registry-transition check is derived from the source replay. -/
theorem onBlock_of_held {src dst : Store sp.toParams (AC.Payload sp.n) R}
    {acp₀ : AC.Payload sp.n}
    (hs : Store.Reachable AsChainShape.encodeAC acp₀ src)
    (hd : Store.Reachable AsChainShape.encodeAC acp₀ dst)
    (hc : ∀ X ∈ src.tree, ∀ Y ∈ dst.tree, X.root = Y.root → X = Y)
    {B H : Blk sp} (hb : B ∈ src.tree) (hp : B.parent = some H.root)
    (hH : H ∈ dst.tree) (hF : Goldilocks.Anc (insert B dst.tree) dst.F B) :
    B ∈ dst.tree ∨ ∃ post, dst.onBlock AsChainShape.encodeAC B = some post := by
  classical
  cases he : dst.blocks B.root with
  | some X =>
    have hxr := Store.root_eq_key hd he
    have hx : X ∈ dst.tree := by change dst.blocks X.root = some X; rwa [hxr]
    have hBX := hc B hb X hx hxr.symm
    exact Or.inl (hBX ▸ hx)
  | none =>
    right
    rcases Store.block_origin hs hb with ⟨hg, _⟩ | ⟨pr, hpar, hpr, hchain, _⟩
    · rw [hg] at hp
      cases hp
    · have hroot : pr = H.root := Option.some.inj (hpar.symm.trans hp)
      subst pr
      obtain ⟨X, hx⟩ := Option.isSome_iff_exists.mp hpr
      have hxr := Store.root_eq_key hs hx
      have hxt : X ∈ src.tree := by change src.blocks X.root = some X; rwa [hxr]
      have hXH := hc X hxt H hH hxr
      subst X
      have hstates := chainState_eq_of_shared hs hd hc hxt hH
      have hr := Store.chains_replay hs B.root
      rw (config := { transparency := .default })
        [hchain, List.map_append, List.map_singleton] at hr
      have happ : replay { sp.toParams.fg with registry := R }
          ((src.chains H.root).map (Store.blockView AsChainShape.encodeAC) ++
            [Store.blockView AsChainShape.encodeAC B]) =
          (replay { sp.toParams.fg with registry := R }
            ((src.chains H.root).map (Store.blockView AsChainShape.encodeAC))).bind
            (fun s => stateTransition { sp.toParams.fg with registry := R } s
              (Store.blockView AsChainShape.encodeAC B)) := by
        simp only [replay]
        rw (config := { transparency := .default })
          [List.foldl_append, List.foldl_cons, List.foldl_nil]
        rfl
      rw (config := { transparency := .default })
        [happ, Store.chains_replay hs H.root, Option.bind_some, hstates] at hr
      exact onBlock_of_ready dst B H.root hp he
        (Option.isSome_iff_exists.mpr ⟨H, hH⟩) hF _ hr

/-- Native admission preserves every held block. The abstract law exposes the
actual handler's writes without replacing its registry-indexed transition. -/
theorem onBlock_tree_mono {st next : Store sp.toParams (AC.Payload sp.n) R}
    {b : Blk sp} (ha : st.onBlock AsChainShape.encodeAC b = some next) :
    st.tree ⊆ next.tree := by
  obtain ⟨_, _, hn, _, _, _, hb, _, _⟩ :=
    Goldilocks.Store.onBlock_fieldsWith (OnBlockLaw.dynasty_accept ha)
  intro c hc
  change next.blocks c.root = some c
  rw [hb, Function.update_of_ne]
  · exact hc
  · intro he
    change st.blocks c.root = some c at hc
    rw [he, hn] at hc
    cases hc

/-- Tree membership survives every native micro-cut, including refused calls. -/
theorem cutPost_tree_mono (self : Fin sp.n) (t : Time)
    (st : NodeState (goldilocksNode sp) R) (c : Cut (goldilocksNode sp)) :
    st.fg.tree ⊆ (Node.cutPost AsChainShape.encodeAC self t st c).fg.tree := by
  classical
  cases c with
  | ac l => rw [Node.cutPost_ac]
  | fg l =>
    rw [Node.cutPost_fg_store]
    cases l with
    | block b accepted =>
      cases accepted with
      | false => exact fun _ h => h
      | true =>
        cases he : st.fg.onBlock AsChainShape.encodeAC b with
        | none => simpa only [he, Option.getD_none] using Set.Subset.refl st.fg.tree
        | some next =>
          simpa only [he, Option.getD_some] using onBlock_tree_mono he
    | attestation a =>
      intro b hb
      change (st.fg.toStore.onAttestation a).blocks b.root = some b
      rwa [(Goldilocks.Store.onAttestation_fields _ _).1]
    | attest b a => cases a <;> exact fun _ h => h

theorem timedFold_tree_mono (self : Fin sp.n)
    (st : NodeState (goldilocksNode sp) R) (cs : List (Time × Cut (goldilocksNode sp))) :
    st.fg.tree ⊆ (cs.foldl
      (fun st tc => Node.cutPost AsChainShape.encodeAC self tc.1 st tc.2) st).fg.tree := by
  induction cs generalizing st with
  | nil => exact fun _ h => h
  | cons tc cs ih => exact (cutPost_tree_mono self tc.1 st tc.2).trans (ih _)

/-- A decodable, timely block admitted by the actual target handler creates
the first cut of the native receipt traversal, before its carried objects. -/
theorem visitCuts_accept_head (st : AsChainShape.State sp R binding)
    (hs : List (Blocks.Header Info × Nat)) (o : Wire sp.n binding) (b : Blk sp)
    (hd : Goldilocks.NodeAsChainShape.canonEvent
      (wireCodec sp binding st.envelope.voteIO) hs o = some (.block b))
    (ht : b.slot ≤ sp.toParams.slotOf st.envelope.now)
    {next : Store sp.toParams (AC.Payload sp.n) R}
    (ha : st.fg.onBlock AsChainShape.encodeAC b = some next) :
    (visitCuts st.envelope.voteIO hs st o)[0]? = some (.fg (.block b true)) := by
  classical
  have hp : (processOneCuts st.envelope.voteIO hs st o)[0]? =
      some (.fg (.block b true)) := by
    rw [processOneCuts_block _ _ _ _ _ hd]
    unfold Node.onBlock
    rw [ite_eq_right (not_lt.mpr ht)]
    have ha' : st.node.fg.onBlock AsChainShape.encodeAC b = some next := ha
    rw [ha']
    rfl
  cases o with
  | mk a m cs =>
    rw [visitCuts_mk]
    dsimp only
    split
    · exact hp
    · rw [List.getElem?_append_left (by
        have h := (List.getElem?_eq_some_iff.mp hp).1
        exact h)]
      exact hp

open Shape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Native tree growth inside one actual engine event. -/
theorem timedMicroState_tree_mono (v : V) (i : Nat) {a b : Nat} (hab : a ≤ b) :
    (timedMicroState S epochOf rho hn v i a).fg.tree ⊆
      (timedMicroState S epochOf rho hn v i b).fg.tree := by
  rw [timedMicroState_eq, timedMicroState_eq,
    ← List.take_append_drop a ((timedCutsAt S epochOf rho hn v i).take b), List.foldl_append,
    List.take_take, Nat.min_eq_left hab]
  exact timedFold_tree_mono _ _ _

/-- A real accepted native cut puts its block in the actual event post-store.
It is not enough for the network to hold the block: the indexed cut must be
the acceptance produced by the actual traversal. -/
theorem accepted_mem_stateAt (v : V) (i k : Nat) (t : Time)
    (b : Blk (S.params (pubOf E) hn))
    (hc : (timedCutsAt S epochOf rho hn v i)[k]? = some (t, .fg (.block b true))) :
    b ∈ (stateAt S epochOf rho hn v (i + 1)).fg.tree := by
  obtain ⟨next, ha, _, _⟩ := timedMicroState_accept_next S epochOf rho hn v i k t b hc
  have hb : b ∈ (timedMicroState S epochOf rho hn v i (k + 1)).fg.tree := by
    rw [timedMicroState_succ S epochOf rho hn v i k hc, Node.cutPost_fg_store]
    simp only [ha, Option.getD_some]
    obtain ⟨_, _, _, _, _, _, hblocks, _, _⟩ :=
      Goldilocks.Store.onBlock_fieldsWith (OnBlockLaw.dynasty_accept ha)
    change next.blocks b.root = some b
    rw [hblocks, Function.update_self]
  have hk := (List.getElem?_eq_some_iff.mp hc).1
  have hm := timedMicroState_tree_mono S epochOf rho hn v i (Nat.succ_le_of_lt hk) hb
  rwa [timedMicroState_end] at hm

/-- Actual engine stores retain every block across arbitrary later events. -/
theorem stateAt_tree_mono (v : V) {i j : Nat} (hij : i ≤ j) :
    (stateAt S epochOf rho hn v i).fg.tree ⊆ (stateAt S epochOf rho hn v j).fg.tree := by
  intro b hb
  apply cuts_keep S epochOf rho hn (fun st => b ∈ st.tree) ?_ ?_ v hij hb
  · intro st next c hb ha
    exact onBlock_tree_mono ha hb
  · intro st a hb
    change (st.toStore.onAttestation a).blocks b.root = some b
    rwa [(Goldilocks.Store.onAttestation_fields _ _).1]

/-- The native handler witness at a real receipt yields actual post-store
membership, not merely network holdings or an abstract processing call. -/
theorem received_mem_stateAt {v : V} {i : Nat} {t : Time}
    {o : Wire (Fintype.card V) S.vote}
    (he : rho.events[i]? = some (.deliver v o t))
    (b : Blk (S.params (pubOf E) hn))
    (hd : Goldilocks.NodeAsChainShape.canonEvent
      (wireCodec (S.params (pubOf E) hn) S.vote
        (stateAt S epochOf rho hn v i).envelope.voteIO)
      (Model.digests rho.hash o) o = some (.block b))
    (ht : b.slot ≤ (S.params (pubOf E) hn).toParams.slotOf
      (stateAt S epochOf rho hn v i).envelope.now)
    {next : Store (S.params (pubOf E) hn).toParams (AC.Payload (Fintype.card V))
      (canonicalRegistry (Fintype.card V) epochOf)}
    (ha : (stateAt S epochOf rho hn v i).fg.onBlock AsChainShape.encodeAC b = some next) :
    b ∈ (stateAt S epochOf rho hn v (i + 1)).fg.tree := by
  have hhead := visitCuts_accept_head (stateAt S epochOf rho hn v i)
    (Model.digests rho.hash o) o b hd ht ha
  apply accepted_mem_stateAt S epochOf rho hn v i 0
    (stateAt S epochOf rho hn v i).envelope.now b
  rw [timedCutsAt_deliver S epochOf rho hn v i t o he]
  simp only [List.getElem?_map]
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hhead).1]
  exact congrArg (Option.map fun c =>
    ((stateAt S epochOf rho hn v i).envelope.now, c)) hhead

/-- Bounded causal receipt plus the target's actual admission checks put the
decoded block in its store before a strictly later observation event. The
transition is the target's registry-local replay, not an abstract stock check. -/
theorem delivered_ready_at (hv : rho.ExecutionValid) {v : V} {i j : Nat} {t : Time}
    {o : Wire (Fintype.card V) S.vote}
    (he : rho.events[i]? = some (.deliver v o t))
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (hj : rho.events[j]? = some e) (hbound : t < e.time)
    (b : Blk (S.params (pubOf E) hn))
    (hd : Goldilocks.NodeAsChainShape.canonEvent
      (wireCodec (S.params (pubOf E) hn) S.vote
        (stateAt S epochOf rho hn v i).envelope.voteIO)
      (Model.digests rho.hash o) o = some (.block b))
    (ht : b.slot ≤ (S.params (pubOf E) hn).toParams.slotOf
      (stateAt S epochOf rho hn v i).envelope.now)
    (pr : Nat) (hp : b.parent = some pr)
    (hnew : (stateAt S epochOf rho hn v i).fg.blocks b.root = none)
    (hparent : ((stateAt S epochOf rho hn v i).fg.blocks pr).isSome)
    (hanc : Goldilocks.Anc (insert b (stateAt S epochOf rho hn v i).fg.toStore.tree)
      (stateAt S epochOf rho hn v i).fg.F b)
    (next : ChainState (Fintype.card V) (canonicalRegistry (Fintype.card V) epochOf).App)
    (htransition : stateTransition
      { (S.params (pubOf E) hn).toParams.fg with
          registry := canonicalRegistry (Fintype.card V) epochOf }
      ((stateAt S epochOf rho hn v i).fg.chainState pr)
      (Store.blockView AsChainShape.encodeAC b) = some next) :
    b ∈ (stateAt S epochOf rho hn v j).fg.tree := by
  have hij : i < j := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hij
    · rw [he] at hj
      cases hj
      exact (lt_irrefl _ hbound).elim
    · have horder := Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt rho hv hj he hji
      have hle : e.time ≤ t := horder.elim le_of_lt (fun h => h.1.le)
      exact (not_lt_of_ge hle hbound).elim
  obtain ⟨post, ha⟩ := onBlock_of_ready (stateAt S epochOf rho hn v i).fg b pr hp hnew
    hparent hanc next htransition
  exact stateAt_tree_mono S epochOf rho hn v (Nat.succ_le_of_lt hij)
    (received_mem_stateAt S epochOf rho hn he b hd ht ha)

/-- Once actual native traversal accepts a block it remains in every later
engine store; no honesty or collision assumption is used. -/
theorem accepted_mem_later_stateAt (v : V) (i k : Nat) (t : Time)
    (b : Blk (S.params (pubOf E) hn))
    (hc : (timedCutsAt S epochOf rho hn v i)[k]? = some (t, .fg (.block b true)))
    {j : Nat} (hij : i + 1 ≤ j) : b ∈ (stateAt S epochOf rho hn v j).fg.tree := by
  exact stateAt_tree_mono S epochOf rho hn v hij
      (accepted_mem_stateAt S epochOf rho hn v i k t b hc)

end Consensus.Goldilocks.Dynasty.Simulation

end
