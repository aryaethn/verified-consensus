module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Decoder
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Chains
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ReadAuth
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Requirements

public section
namespace Consensus.Goldilocks.Dynasty.Binding
open Consensus Shape Goldilocks.AsChainShape

/-- No event mutates a compromised participant. Every bounded local state is
initial or is exactly a state at a bounded cut where its participant was honest. -/
theorem state_at_honest_cut {O : OutputSchema} {F : Model.ProtocolFamily O}
    {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (rho : Model.Run F E) (hv : rho.ExecutionValid) (v : V) (i : Nat)
    (hi : i ≤ rho.events.length) :
    rho.stateBefore i v = rho.stateBefore 0 v ∨
      ∃ j, j ≤ i ∧ rho.point.HonestAt v (rho.cutTime j) ∧
        rho.stateBefore i v = rho.stateBefore j v := by
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    have hil : i < rho.events.length := by omega
    let e := rho.events[i]
    have he : rho.events[i]? = some e := List.getElem?_eq_getElem hil
    by_cases hn : e.node = v
    · refine Or.inr ⟨i + 1, le_rfl, ?_, rfl⟩
      change v ∉ rho.faultyAt (rho.cutTime (i + 1))
      simp only [Model.Run.cutTime, he]
      rw [← hn]
      exact hv.honest_only e (List.getElem_mem hil)
    · have hstate : rho.stateBefore (i + 1) v = rho.stateBefore i v := by
        rw [rho.stateBefore_succ he]
        cases hevent : e <;>
          simp only [hevent, Model.Event.node] at hn <;>
          simp only [Model.Run.step, Function.update_of_ne (Ne.symm hn)]
      rw [hstate]
      rcases ih (by omega) with hz | ⟨j, hj, hh, hs⟩
      · exact Or.inl hz
      · exact Or.inr ⟨j, by omega, hh, hs⟩

/-- The node's parent walk is exactly the archived ancestry, not merely a
same-tip reconstruction. Fuel above the held tip's slot is sufficient. -/
theorem chainTo_stored {sp : AC.ACParams} {R : Registry sp.n}
    {st : Store sp.toParams (AC.Payload sp.n) R}
    (hs : Store.Reachable AsChainShape.encodeAC (goldilocksNode sp).genesisPayload st)
    (fuel : Nat) (B : Blk sp) (hb : B ∈ st.toStore.tree) (hf : B.slot < fuel) :
    chainTo st.blocks fuel B = (st.chains B.root).map (headerOf sp) := by
  induction fuel generalizing B with
  | zero => omega
  | succ fuel ih =>
    rw [chainTo_succ_eq]
    by_cases hg : B.root = sp.genesisRoot
    · rw [ite_eq_left hg, hg, (Store.genesis_tables hs).1]
      rfl
    · rw [ite_eq_right hg]
      rcases Store.block_origin hs hb with ⟨he, _⟩ | ⟨pr, hp, hpr, hc, _⟩
      · exact (hg (he ▸ rfl)).elim
      · obtain ⟨parent, hparent⟩ := Option.isSome_iff_exists.mp hpr
        have hr := Store.root_eq_key hs hparent
        have hmem : parent ∈ st.toStore.tree := by
          change st.blocks parent.root = some parent
          rwa [hr]
        have hlt := (Store.tree_coherent hs).2.1.2 parent hmem B hb
          (hp.trans (congrArg some hr.symm))
        rw [hp, Option.bind_some, hparent]
        dsimp only
        rw [ih parent hmem (by omega), hc,
          List.map_append, List.map_singleton, hr]

/-- Both actual node outputs use the archived ancestry of their actual held tip.
This equality needs neither validity nor collision freedom. -/
theorem read_stored (S : Setup) (P : ∀ n, Valset.FGPolicy n)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (Sys (AsChainShape.goldilocks S P) V).Run)
    (hn : 1 ≤ Fintype.card V) (g : Out) (v : V) (i : Nat) :
    ∃ B ∈ (Simulation.stateAt S P r.2 hn v i).fg.toStore.tree,
      (chainTrace r.2).read g v i =
        ((Simulation.stateAt S P r.2 hn v i).fg.chains B.root).map
          (headerOf (S.params (Model.pubOf r.1) hn)) ∧
      AsChainShape.readChain S P r g v i =
        ((Simulation.stateAt S P r.2 hn v i).fg.chains B.root).map (·.root) := by
  have hs := Simulation.engine_reachable S P r.2 hn v i
  have hf := (Store.cache_invariants hs).1
  have hc := (AC.acConfirmed_lower (Store.frame_ok hs)
    (Simulation.stateAt S P r.2 hn v i).envelope.node.ac
    (Simulation.stateAt S P r.2 hn v i).envelope.now).1.1
  rw [Simulation.read_eq_out S P r.2 hn]
  cases g with
  | finalized =>
    refine ⟨_, hf, chainTo_stored hs _ _ hf (Nat.lt_succ_self _), ?_⟩
    simp only [AsChainShape.readChain, dite_eq_left hn]
  | confirmed =>
    refine ⟨_, hc, chainTo_stored hs _ _ hc (Nat.lt_succ_self _), ?_⟩
    simp only [AsChainShape.readChain, dite_eq_left hn]

/-- At an honest bounded cut without a hash collision, decoder transactions
agree with the payload projection of every held archived chain. -/
theorem held_transactions (S : Setup) (P : ∀ n, PolicyConfig n)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length)
    (hh : r.2.point.HonestAt v (r.2.cutTime i)) (root : Nat) :
    Blocks.ledgerOf
        ((((r.2.stateBefore i v).st.1 hn).fg.chains root).map
          (headerOf (S.params (Model.pubOf r.1) hn))) =
      ((AsChainShape.interface S P).transactions r
        ((((r.2.stateBefore i v).st.1 hn).fg.chains root).map (·.root))).eraseDups := by
  have hs := Simulation.engine_reachable S (fun n => (P n).toFGPolicy) r.2 hn v i
  unfold Blocks.ledgerOf
  dsimp only [AsChainShape.interface]
  rw [List.flatMap_map, List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro B hB
  have hb := Store.chains_mem hs root B hB
  have he := (decoder_fields S P r hn hv hcol v i hi hh hb).1
  dsimp only [Function.comp_def]
  rw [headerOf_eq, he]
  exact ((AsChainShape.decoder S P r).approved B.input).symm

/-- The concrete ledger read agrees with the fixed decoder at a bounded honest
cut in a valid collision-free execution. -/
theorem read_transactions (S : Setup) (P : ∀ n, PolicyConfig n)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (g : Out) (v : V) (i : Nat) (hi : i ≤ r.2.events.length)
    (hh : r.2.point.HonestAt v (r.2.cutTime i)) :
    ((Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).trace r).read g v i =
      ((AsChainShape.interface S P).transactions r
        ((AsChainShape.interface S P).readChain r g v i)).eraseDups := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  obtain ⟨B, _, hread, hroots⟩ :=
    read_stored S (fun n => (P n).toFGPolicy) r hn g v i
  change Blocks.ledgerOf ((chainTrace r.2).read g v i) = _
  rw [hread]
  change _ = ((AsChainShape.interface S P).transactions r
    (AsChainShape.readChain S (fun n => (P n).toFGPolicy) r g v i)).eraseDups
  rw [hroots]
  exact held_transactions S P r hn hv hcol v i hi hh B.root

/-- The two read-binding fields at an honest cut, retaining the hypotheses
needed to authenticate the root-indexed decoder. -/
theorem read_binding_at (S : Setup) (P : ∀ n, PolicyConfig n)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (g : Out) (v : V) (i : Nat) (hi : i ≤ r.2.events.length)
    (hh : r.2.point.HonestAt v (r.2.cutTime i)) :
    (AsChainShape.interface S P).finalLog r g v i =
        (AsChainShape.interface S P).commitLog r
          ((AsChainShape.interface S P).readChain r g v i) ∧
      ((Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).trace r).read g v i =
        ((AsChainShape.interface S P).transactions r
          ((AsChainShape.interface S P).readChain r g v i)).eraseDups :=
  ⟨rfl, read_transactions S P r hv hcol g v i hi hh⟩

/-- Resolving an honest store's archived roots returns those exact blocks. -/
theorem resolve_stored (S : Setup) (P : ∀ n, PolicyConfig n)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length)
    (hh : r.2.point.HonestAt v (r.2.cutTime i)) (root : Nat) :
    AsChainShape.resolveChain S (fun n => (P n).toFGPolicy) r hn
        ((((r.2.stateBefore i v).st.1 hn).fg.chains root).map (·.root)) =
      some ((((r.2.stateBefore i v).st.1 hn).fg.chains root).map
        (Store.blockView AsChainShape.encodeAC)) := by
  have hs := Simulation.engine_reachable S (fun n => (P n).toFGPolicy) r.2 hn v i
  have aux : ∀ chain : List (Blk (S.params (Model.pubOf r.1) hn)),
      (∀ B ∈ chain, B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree) →
      AsChainShape.resolveChain S (fun n => (P n).toFGPolicy) r hn
        (chain.map (·.root)) = some (chain.map (Store.blockView AsChainShape.encodeAC)) := by
    intro chain hm
    induction chain with
    | nil => rfl
    | cons B rest ih =>
      have he := heldBlock_eq S (fun n => (P n).toFGPolicy) r hn hv hcol v i hi hh
        (hm B (by simp))
      have ht := ih (fun X hX => hm X (by simp [hX]))
      simp only [AsChainShape.resolveChain, List.map_cons, List.mapM_cons,
        he, Option.map_some]
      change (do
        let bs ← AsChainShape.resolveChain S (fun n => (P n).toFGPolicy) r hn
          (rest.map (fun B : Blk (S.params (Model.pubOf r.1) hn) => B.root))
        pure (Store.blockView AsChainShape.encodeAC B :: bs)) = _
      rw [ht]
      rfl
  exact aux _ (Store.chains_mem hs root)

/-- Every archived block of any reader has an honest holder, even after that
reader is compromised. Initial states have no archived non-genesis chain. -/
theorem heldBlock_chain (S : Setup) (P : ∀ n, Valset.FGPolicy n)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (Sys (AsChainShape.goldilocks S P) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length) (root : Nat)
    {B : Blk (S.params (Model.pubOf r.1) hn)}
    (hb : B ∈ ((r.2.stateBefore i v).st.1 hn).fg.chains root) :
    AsChainShape.heldBlock S P r hn B.root = some B := by
  rcases state_at_honest_cut r.2 hv v i hi with hz | ⟨j, hj, hh, he⟩
  · rw [hz] at hb
    change B ∈ ([] : List (Blk (S.params (Model.pubOf r.1) hn))) at hb
    cases hb
  · have hs := Simulation.engine_reachable S P r.2 hn v j
    rw [he] at hb
    exact heldBlock_eq S P r hn hv hcol v j (by omega) hh (Store.chains_mem hs root B hb)

/-- The decoder transaction equality holds for all readers, not only readers
still honest at the cut. Execution validity supplies the earlier honest holder. -/
theorem read_transactions_all (S : Setup) (P : ∀ n, PolicyConfig n)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (g : Out) (v : V) (i : Nat) (hi : i ≤ r.2.events.length) :
    ((Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).trace r).read g v i =
      ((AsChainShape.interface S P).transactions r
        ((AsChainShape.interface S P).readChain r g v i)).eraseDups := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  obtain ⟨B, _, hread, hroots⟩ :=
    read_stored S (fun n => (P n).toFGPolicy) r hn g v i
  change Blocks.ledgerOf ((chainTrace r.2).read g v i) = _
  rw [hread]
  change _ = ((AsChainShape.interface S P).transactions r
    (AsChainShape.readChain S (fun n => (P n).toFGPolicy) r g v i)).eraseDups
  rw [hroots]
  unfold Blocks.ledgerOf
  dsimp only [AsChainShape.interface]
  rw [List.flatMap_map, List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro X hX
  have he := heldBlock_chain S (fun n => (P n).toFGPolicy) r hn hv hcol v i hi B.root hX
  dsimp only [Function.comp_def]
  rw [headerOf_eq]
  simp only [AsChainShape.decoder, dite_eq_left hn, he, Option.map_some, Option.getD_some]
  exact (P _).decode_approved X.input |>.symm

/-- The unmodified read-binding text is true on all valid unexcused runs. -/
theorem read_binding_clean (S : Setup) (P : ∀ n, PolicyConfig n)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision) :
    Valset.ReadBinding (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V)
      (AsChainShape.interface S P) r := by
  intro g v i hi
  exact ⟨rfl, read_transactions_all S P r hv hcol g v i hi⟩

/-- All-reader resolution retains the exact stored candidate, not just roots. -/
theorem resolve_stored_all (S : Setup) (P : ∀ n, PolicyConfig n)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length) (root : Nat) :
    AsChainShape.resolveChain S (fun n => (P n).toFGPolicy) r hn
        ((((r.2.stateBefore i v).st.1 hn).fg.chains root).map (·.root)) =
      some ((((r.2.stateBefore i v).st.1 hn).fg.chains root).map
        (Store.blockView AsChainShape.encodeAC)) := by
  have aux : ∀ chain : List (Blk (S.params (Model.pubOf r.1) hn)),
      (∀ B ∈ chain, AsChainShape.heldBlock S _ r hn B.root = some B) →
      AsChainShape.resolveChain S (fun n => (P n).toFGPolicy) r hn
        (chain.map (·.root)) = some (chain.map (Store.blockView AsChainShape.encodeAC)) := by
    intro chain hm
    induction chain with
    | nil => rfl
    | cons B rest ih =>
      have he := hm B (by simp)
      have ht := ih (fun X hX => hm X (by simp [hX]))
      simp only [AsChainShape.resolveChain, List.map_cons, List.mapM_cons,
        he, Option.map_some]
      change (do
        let bs ← AsChainShape.resolveChain S (fun n => (P n).toFGPolicy) r hn
          (rest.map (fun B : Blk (S.params (Model.pubOf r.1) hn) => B.root))
        pure (Store.blockView AsChainShape.encodeAC B :: bs)) = _
      rw [ht]
      rfl
  exact aux _ (fun B hb => heldBlock_chain S _ r hn hv hcol v i hi root hb)

set_option backward.isDefEq.respectTransparency false in
/-- On clean valid runs, path provenance uses the exact local read history. -/
theorem path_binding_clean (S : Setup) (P : ∀ n, PolicyConfig n)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision) :
    Valset.PathBinding (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V)
      (AsChainShape.interface S P) r := by
  intro g v i hi
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hresolve := resolve_stored_all S P r hn hv hcol v i hi
  change ((if h : 1 ≤ Fintype.card V then AsChainShape.observe
    (sp := S.params (Model.pubOf r.1) h) i
    ((r.2.stateBefore (i - 1) v).st.1 h) ((r.2.stateBefore i v).st.1 h)
    else ({ readSnapshots := fun _ => ∅, uses := ∅ } : Observations (Fin (Fintype.card V)) Out)
    ).reindex r.2.key.symm).readSnapshots g = _ ∧ _
  rw [dite_eq_left hn]
  dsimp only [AsChainShape.interface, AsChainShape.onReadPath]
  simp only [dite_eq_left hn]
  cases g <;>
    simp only [AsChainShape.readChain, dite_eq_left hn] at *
  all_goals
    simp only [hresolve]
    simp only [Option.some.injEq, exists_eq_left']
    constructor
    · ext p
      simp only [Observations.reindex, AsChainShape.observe, AsChainShape.readSnapshots,
        Set.mem_image, Set.mem_ofPred_eq, AsChainShape.reindexSource, AsChainShape.source]
      aesop
    · intro s hs
      obtain ⟨p, rfl, _⟩ := hs
      dsimp only [AsChainShape.reindexSource, AsChainShape.source]
      simp only [List.map_map, Function.comp_def, Store.blockView, Block.fgView]

/-- Every read root is an actual non-genesis block with an honest holder, for
all readers on valid clean runs. -/
theorem read_actual_blocks {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (cfg : AsChainShape.AdapterConfig V)
    (M : Valset.Policy (Valset.Slot V))
    (r : (Sys (AsChainShape.goldilocks S
      (fun n => (cfg.policies M n).toFGPolicy)) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (g : Out) (v : V) (i : Nat) (hi : i ≤ r.2.events.length) :
    ∀ root ∈ (AsChainShape.interface S (cfg.policies M)).readChain r g v i,
      (AsChainShape.execution S cfg M).actualBlock r root := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  let P := fun n => (cfg.policies M n).toFGPolicy
  obtain ⟨B, _, _, hroots⟩ := read_stored S P r hn g v i
  change ∀ root ∈ AsChainShape.readChain S P r g v i, _
  rw [hroots]
  intro root hroot
  obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hroot
  have he := heldBlock_chain S P r hn hv hcol v i hi B.root hX
  have hg := held_chain_non_genesis (Simulation.engine_reachable S P r.2 hn v i) B.root
    (Store.blockView AsChainShape.encodeAC X) (List.mem_map.mpr ⟨X, hX, rfl⟩)
  exact ⟨hn, by rw [he]; trivial, hg⟩

/-- Adjacent read roots retain the exact parent relation in the decoder. -/
theorem read_parent_links (S : Setup) (P : ∀ n, PolicyConfig n)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (g : Out) (v : V) (i : Nat) (hi : i ≤ r.2.events.length) :
    ∀ pair ∈ ((AsChainShape.interface S P).readChain r g v i).zip
        ((AsChainShape.interface S P).readChain r g v i).tail,
      (AsChainShape.decoder S P r).parent pair.2 = pair.1 := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  let Q := fun n => (P n).toFGPolicy
  obtain ⟨B, _, _, hroots⟩ := read_stored S Q r hn g v i
  have hs := Simulation.engine_reachable S Q r.2 hn v i
  have hl := Store.parentLinked_of_linked AsChainShape.encodeAC (Store.chains_linked hs B.root)
  let chain := (((r.2.stateBefore i v).st.1 hn).fg.chains B.root).map
    (Store.blockView AsChainShape.encodeAC)
  have hp : ∀ b ∈ chain, (AsChainShape.decoder S P r).parent b.root = b.parent := by
    intro b hb
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hb
    have he := heldBlock_chain S Q r hn hv hcol v i hi B.root hX
    dsimp only [Q] at he
    simp only [AsChainShape.decoder, dite_eq_left hn, Store.blockView, Block.fgView,
      he, Option.bind_some]
  have aux : ∀ (c : List (FGBlock (Fintype.card V))) (root : Nat),
      ParentLinked root c →
      (∀ b ∈ c, (AsChainShape.decoder S P r).parent b.root = b.parent) →
      ∀ pair ∈ (c.map (·.root)).zip (c.map (·.root)).tail,
        (AsChainShape.decoder S P r).parent pair.2 = pair.1 := by
    intro c
    induction c with
    | nil => simp
    | cons X rest ih =>
      intro root hl hp pair hpair
      cases rest with
      | nil => simp at hpair
      | cons Y tail =>
        simp only [List.map_cons, List.tail_cons, List.zip_cons_cons, List.mem_cons] at hpair
        rcases hpair with rfl | hm
        · exact (hp Y (by simp)).trans hl.2.1
        · exact ih X.root hl.2 (fun b hb => hp b (by simp [hb])) pair hm
  change ∀ pair ∈ (AsChainShape.readChain S Q r g v i).zip
    (AsChainShape.readChain S Q r g v i).tail, _
  rw [hroots]
  have he : chain.map (·.root) =
      (((r.2.stateBefore i v).st.1 hn).fg.chains B.root).map (·.root) := by
    simp only [chain, List.map_map, Function.comp_def, Store.blockView, Block.fgView]
  rw [← he]
  exact aux chain S.genesisRoot hl hp

end Consensus.Goldilocks.Dynasty.Binding
end
