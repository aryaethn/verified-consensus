module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Reads
public import ConsensusLean.Lemmas.Model.Truncate
public section
namespace Consensus.Goldilocks.Dynasty.Binding
open Consensus Shape Goldilocks.AsChainShape
variable {V : Type} [Fintype V] [DecidableEq V]

/-- A block in a bounded local store has a bounded honest holder. This does
not identify same-root blocks and therefore needs no collision-free premise. -/
theorem firstHolder_of_chain (S : Setup) (epochOf : Nat → Nat)
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run) (hn : 1 ≤ Fintype.card V)
    (hv : r.2.ExecutionValid) (v : V) (i : Nat) (hi : i ≤ r.2.events.length)
    (root : Nat) {B : Blk (S.params (Model.pubOf r.1) hn)}
    (hb : B ∈ ((r.2.stateBefore i v).st.1 hn).fg.chains root) :
    (AsChainShape.firstHolder S epochOf r hn B.root).isSome := by
  rcases state_at_honest_cut r.2 hv v i hi with hz | ⟨j, hj, hh, he⟩
  · rw [hz] at hb
    change B ∈ ([] : List (Blk (S.params (Model.pubOf r.1) hn))) at hb
    cases hb
  · rw [he] at hb
    have held := Store.chains_mem (Simulation.engine_reachable S epochOf r.2 hn v j) root B hb
    exact firstHolder_exists S epochOf r hn B.root v j (by omega) hh
      (by change _ = some B at held
          rw [held]; rfl)

/-- Every read root is already visible to the first-holder search in this run. -/
theorem read_firstHolder (S : Setup) (epochOf : Nat → Nat)
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run) (hn : 1 ≤ Fintype.card V)
    (hv : r.2.ExecutionValid) (g : Out) (v : V) (i : Nat)
    (hi : i ≤ r.2.events.length) (root : Nat)
    (hr : root ∈ AsChainShape.readChain S epochOf r g v i) :
    (AsChainShape.firstHolder S epochOf r hn root).isSome := by
  obtain ⟨B, _, _, read⟩ := read_stored S epochOf r hn g v i
  rw [read] at hr
  obtain ⟨X, hx, rfl⟩ := List.mem_map.mp hr
  exact firstHolder_of_chain S epochOf r hn hv v i hi B.root hx

/-- Failed and successful tests expose only roots already held by the honest
consumer at the test cut. -/
theorem event_firstHolder (S : Setup) (epochOf : Nat → Nat)
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid)
    (v : V) (i : Nat) (e : Valset.TestEvent V)
    (he : e ∈ (AsChainShape.interface S epochOf).events r v i)
    (root : Nat) (hr : root ∈ e.candidate ∨ root ∈ e.previous.chain ∨ root ∈ e.current.chain) :
    (AsChainShape.firstHolder S epochOf r hn root).isSome := by
  classical
  change e ∈ (AsChainShape.engineReadouts S
    epochOf V).consumed r v i at he
  cases i with
  | zero => cases he
  | succ i =>
    simp only [Valset.EngineReadouts.consumed] at he
    split at he
    · cases he
    · rename_i event hevent
      split at he
      · rename_i hnode
        simp only [AsChainShape.engineReadouts, dite_eq_left hn] at he
        obtain ⟨receipt, hm, rfl⟩ := he
        have hr : root ∈ receipt.candidate.map (·.root) := by
          rcases hr with hr | hr | hr <;> exact hr
        have hi : i + 1 ≤ r.2.events.length := by
          have := (List.getElem?_eq_some_iff.mp hevent).1
          omega
        have hh : r.2.point.HonestAt v (r.2.cutTime (i + 1)) := by
          have h := hv.honest_only event (List.mem_of_getElem? hevent)
          change v ∉ r.2.faultyAt _
          simpa only [Model.Run.cutTime, hevent, hnode] using h
        obtain ⟨B, hb, rfl⟩ := List.mem_map.mp hr
        obtain ⟨X, hx, hX⟩ := Simulation.consumed_candidate_held S
          epochOf r.2 hn v (i + 1) receipt
          (List.mem_of_mem_drop hm) B hb
        have rootEq : X.root = B.root := congrArg (·.root) hX
        rw [← rootEq]
        exact firstHolder_exists S _ r hn X.root v (i + 1) hi hh
          (by change _ = some X at hx; rw [hx]; rfl)
      · cases he

theorem find_prefix_stable {α : Type} (p q : α → Bool) (xs ys : List α)
    (he : ∀ a ∈ xs, p a = q a) (hn : (xs.find? p).isSome) :
    (xs ++ ys).find? q = xs.find? p := by
  have eq : xs.find? q = xs.find? p := by
    clear hn
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.find?_cons, he a List.mem_cons_self]
      split
      · rfl
      · exact ih (fun x hx => he x (List.mem_cons_of_mem _ hx))
  rw [List.find?_append, eq]
  cases h : xs.find? p with
  | none => simp [h] at hn
  | some a => rfl

set_option backward.isDefEq.respectTransparency false in
theorem firstHolder_truncate (S : Setup) (epochOf : Nat → Nat)
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run) (hn : 1 ≤ Fintype.card V)
    (hv : r.2.ExecutionValid) (b : Time) (root : Nat)
    (hex : (AsChainShape.firstHolder S epochOf ⟨r.1, r.2.truncate b⟩ hn root).isSome) :
    AsChainShape.firstHolder S epochOf r hn root =
      AsChainShape.firstHolder S epochOf ⟨r.1, r.2.truncate b⟩ hn root := by
  classical
  obtain ⟨ys, split, _⟩ := r.2.truncate_split hv.sorted b
  have len : (r.2.truncate b).events.length ≤ r.2.events.length := by
    rw [split, List.length_append]
    omega
  have state (i : Nat) (hi : i ≤ (r.2.truncate b).events.length) :
      (r.2.truncate b).stateBefore i = r.2.stateBefore i := by
    simp only [Model.Run.stateBefore]
    have take : (r.2.truncate b).events.take i = r.2.events.take i := by
      rw [split, List.take_append_of_le_length hi]
    rw [take, Model.Run.truncate_eq]
    rfl
  unfold AsChainShape.firstHolder at hex ⊢
  let pre := ((List.range ((r.2.truncate b).events.length + 1)).flatMap fun i =>
    (List.finRange (Fintype.card V)).map (i, ·))
  have scan : ((List.range (r.2.events.length + 1)).flatMap fun i =>
      (List.finRange (Fintype.card V)).map (i, ·)) = pre ++
      ((List.range (r.2.events.length - (r.2.truncate b).events.length)).map
        (fun j => (r.2.truncate b).events.length + 1 + j)).flatMap
          (fun i => (List.finRange (Fintype.card V)).map (i, ·)) := by
    have ar : r.2.events.length + 1 = ((r.2.truncate b).events.length + 1) +
        (r.2.events.length - (r.2.truncate b).events.length) := by omega
    rw [ar, List.range_add, List.flatMap_append]
  rw [scan]
  apply find_prefix_stable _ _ _ _ ?_ hex
  intro ik hik
  have hi : ik.1 ≤ (r.2.truncate b).events.length := by
    obtain ⟨i, hi, hk⟩ := List.mem_flatMap.mp hik
    obtain ⟨k, _, hk⟩ := List.mem_map.mp hk
    cases hk
    simp only [List.mem_range] at hi
    omega
  have key : (r.2.truncate b).key = r.2.key := by rw [Model.Run.truncate_eq]
  try dsimp only
  rw [key]
  change (decide ((r.2.truncate b).point.HonestAt (r.2.key ik.2)
    ((r.2.truncate b).cutTime ik.1)) &&
      ((((r.2.truncate b).stateBefore ik.1 (r.2.key ik.2)).st.1 hn).fg.blocks root).isSome) = _
  rw [state ik.1 hi, Model.Run.truncate_cutTime split hi]
  rw [Model.Run.truncate_eq]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem truncate_state (S : Setup) (epochOf : Nat → Nat)
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run) (hv : r.2.ExecutionValid)
    (b : Time) (i : Nat) (hi : i ≤ (r.2.truncate b).events.length) :
    (r.2.truncate b).stateBefore i = r.2.stateBefore i := by
  obtain ⟨ys, split, _⟩ := r.2.truncate_split hv.sorted b
  simp only [Model.Run.stateBefore]
  have take : (r.2.truncate b).events.take i = r.2.events.take i := by
    rw [split, List.take_append_of_le_length hi]
  rw [take, Model.Run.truncate_eq]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem heldBlock_truncate (S : Setup) (epochOf : Nat → Nat)
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run) (hn : 1 ≤ Fintype.card V)
    (hv : r.2.ExecutionValid) (b : Time) (root : Nat)
    (hex : (AsChainShape.firstHolder S epochOf ⟨r.1, r.2.truncate b⟩ hn root).isSome) :
    AsChainShape.heldBlock S epochOf ⟨r.1, r.2.truncate b⟩ hn root =
      AsChainShape.heldBlock S epochOf r hn root := by
  have eq := firstHolder_truncate S epochOf r hn hv b root hex
  obtain ⟨ik, he⟩ := Option.isSome_iff_exists.mp hex
  have hi := (firstHolder_facts S epochOf ⟨r.1, r.2.truncate b⟩ hn root ik he).1
  simp only [AsChainShape.heldBlock, eq, he, Option.bind_some]
  have key : (r.2.truncate b).key = r.2.key := by rw [Model.Run.truncate_eq]
  rw [key, truncate_state S epochOf r hv b ik.1 hi]

set_option backward.isDefEq.respectTransparency false in
theorem decoder_truncate (S : Setup) (epochOf : Nat → Nat)
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid) (b : Time) (root : Nat)
    (hex : (AsChainShape.firstHolder S epochOf
      ⟨r.1, r.2.truncate b⟩ hn root).isSome) :
    let D' := AsChainShape.decoder S epochOf ⟨r.1, r.2.truncate b⟩
    let D := AsChainShape.decoder S epochOf r
    D'.input root = D.input root ∧ D'.slot root = D.slot root ∧
      D'.marker root = D.marker root := by
  have eq := firstHolder_truncate S epochOf r hn hv b root hex
  have block := heldBlock_truncate S epochOf r hn hv b root hex
  obtain ⟨ik, he⟩ := Option.isSome_iff_exists.mp hex
  have hi := (firstHolder_facts S epochOf ⟨r.1, r.2.truncate b⟩ hn root ik he).1
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [AsChainShape.decoder, dite_eq_left hn]
    rw [block]
  · simp only [AsChainShape.decoder, dite_eq_left hn]
    rw [block]
  · simp only [AsChainShape.decoder, dite_eq_left hn, eq, he, Option.bind_some]
    have key : (r.2.truncate b).key = r.2.key := by rw [Model.Run.truncate_eq]
    rw [key, truncate_state S epochOf r hv b ik.1 hi]

theorem commitLog_truncate (S : Setup) (epochOf : Nat → Nat)
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid) (b : Time) (L : List Nat)
    (hex : ∀ root ∈ L, (AsChainShape.firstHolder S epochOf
      ⟨r.1, r.2.truncate b⟩ hn root).isSome) :
    (AsChainShape.interface S epochOf).commitLog ⟨r.1, r.2.truncate b⟩ L =
      (AsChainShape.interface S epochOf).commitLog r L ∧
    (AsChainShape.interface S epochOf).transactions ⟨r.1, r.2.truncate b⟩ L =
      (AsChainShape.interface S epochOf).transactions r L := by
  have entries : ∀ root ∈ L,
      (AsChainShape.decoder S epochOf ⟨r.1, r.2.truncate b⟩).entries root =
        (AsChainShape.decoder S epochOf r).entries root := by
    intro root hr
    obtain ⟨hin, hslot, hmark⟩ := decoder_truncate S epochOf r hn hv b root (hex root hr)
    unfold Valset.Decoder.entries
    rw [hin, hslot, hmark]
    rfl
  constructor
  · exact List.flatMap_congr entries
  · apply List.flatMap_congr
    intro root hr
    have h := (decoder_truncate S epochOf r hn hv b root (hex root hr)).1
    rw [h]
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem finalizedPrefix_truncate (S : Setup) (epochOf : Nat → Nat)
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run) (hn : 1 ≤ Fintype.card V)
    (hv : r.2.ExecutionValid) (b : Time) (root : Nat)
    (hex : (AsChainShape.firstHolder S epochOf ⟨r.1, r.2.truncate b⟩ hn root).isSome) :
    AsChainShape.finalizedPrefix S epochOf ⟨r.1, r.2.truncate b⟩ root =
      AsChainShape.finalizedPrefix S epochOf r root := by
  have eq := firstHolder_truncate S epochOf r hn hv b root hex
  obtain ⟨ik, he⟩ := Option.isSome_iff_exists.mp hex
  have hi := (firstHolder_facts S epochOf ⟨r.1, r.2.truncate b⟩ hn root ik he).1
  simp only [AsChainShape.finalizedPrefix, dite_eq_left hn, eq, he]
  have key : (r.2.truncate b).key = r.2.key := by rw [Model.Run.truncate_eq]
  rw [key, truncate_state S epochOf r hv b ik.1 hi]

set_option backward.isDefEq.respectTransparency false in
theorem entryTime_truncate (S : Setup) (epochOf : Nat → Nat)
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid) (b : Time) (L : List Nat)
    (hex : ∀ root ∈ L, (AsChainShape.firstHolder S epochOf
      ⟨r.1, r.2.truncate b⟩ hn root).isSome)
    (j : Nat) (hj : j < ((AsChainShape.interface S epochOf).commitLog r L).length) :
    (AsChainShape.interface S epochOf).entryTime ⟨r.1, r.2.truncate b⟩ L j =
      (AsChainShape.interface S epochOf).entryTime r L j := by
  let D := AsChainShape.decoder S epochOf r
  let D' := AsChainShape.decoder S epochOf ⟨r.1, r.2.truncate b⟩
  have entries : ∀ root ∈ L, D'.entries root = D.entries root := by
    intro root hr
    obtain ⟨hin, hslot, hmark⟩ := decoder_truncate S epochOf r hn hv b root (hex root hr)
    unfold Valset.Decoder.entries
    rw [hin, hslot, hmark]
    rfl
  have owners : (L.flatMap fun root => List.replicate (D'.entries root).length root) =
      L.flatMap (fun root => List.replicate (D.entries root).length root) := by
    apply List.flatMap_congr
    intro root hr
    rw [entries root hr]
  have length : (L.flatMap fun root => List.replicate (D.entries root).length root).length =
      (L.flatMap D.entries).length := by simp only [List.length_flatMap, List.length_replicate]
  have member : AsChainShape.entryRoot D L j S.genesisRoot ∈ L := by
    unfold AsChainShape.entryRoot
    rw [← List.getElem_eq_getD _]
    · have mem := List.getElem_mem (by rw [length]; exact hj)
      obtain ⟨root, hr, hm⟩ := List.mem_flatMap.mp mem
      exact (List.eq_of_mem_replicate hm) ▸ hr
  have slot := (decoder_truncate S epochOf r hn hv b _ (hex _ member)).2.1
  change AsChainShape.blockTime S epochOf _ (AsChainShape.entryRoot D' L j S.genesisRoot) =
    AsChainShape.blockTime S epochOf r (AsChainShape.entryRoot D L j S.genesisRoot)
  have owner : AsChainShape.entryRoot D' L j S.genesisRoot =
      AsChainShape.entryRoot D L j S.genesisRoot := by unfold AsChainShape.entryRoot; rw [owners]
  rw [owner]
  simp only [AsChainShape.blockTime, dite_eq_left hn]
  rw [slot]

set_option backward.isDefEq.respectTransparency false in
/-- Reads retain both their exact chain and all occurrence-indexed entry clocks
under truncation, including on executions with hash collisions. -/
theorem read_metadata_truncate (S : Setup) (epochOf : Nat → Nat)
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hv : r.2.ExecutionValid) (b : Time) (hb : 0 ≤ b) (hbh : b ≤ r.2.horizon)
    (g : Out) (v : V) (i : Nat) (hi : i ≤ (r.2.truncate b).events.length) :
    let I := AsChainShape.interface S epochOf
    I.finalLog ⟨r.1, r.2.truncate b⟩ g v i = I.finalLog r g v i ∧
      I.readChain ⟨r.1, r.2.truncate b⟩ g v i = I.readChain r g v i ∧
      ∀ j, j < (I.finalLog r g v i).length →
        I.entryTime ⟨r.1, r.2.truncate b⟩ (I.readChain r g v i) j =
          I.entryTime r (I.readChain r g v i) j := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have state := truncate_state S epochOf r hv b i hi
  have chain : AsChainShape.readChain S epochOf ⟨r.1, r.2.truncate b⟩ g v i =
      AsChainShape.readChain S epochOf r g v i := by
    simp only [AsChainShape.readChain, dite_eq_left hn]
    rw [state]
  have hex : ∀ root ∈ AsChainShape.readChain S epochOf r g v i,
      (AsChainShape.firstHolder S epochOf ⟨r.1, r.2.truncate b⟩ hn root).isSome := by
    intro root hr
    exact read_firstHolder S epochOf ⟨r.1, r.2.truncate b⟩ hn (r.2.truncate_valid hv hb hbh)
      g v i hi root (chain ▸ hr)
  have logs := commitLog_truncate S epochOf r hn hv b _ hex
  refine ⟨?_, chain, ?_⟩
  · change (AsChainShape.interface S epochOf).commitLog ⟨r.1, r.2.truncate b⟩
      (AsChainShape.readChain S epochOf ⟨r.1, r.2.truncate b⟩ g v i) = _
    rw [chain]
    exact logs.1
  · exact entryTime_truncate S epochOf r hn hv b _ hex

theorem resolveChain_truncate (S : Setup) (epochOf : Nat → Nat)
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run) (hn : 1 ≤ Fintype.card V)
    (hv : r.2.ExecutionValid) (b : Time) (L : List Nat)
    (hex : ∀ root ∈ L,
      (AsChainShape.firstHolder S epochOf ⟨r.1, r.2.truncate b⟩ hn root).isSome) :
    AsChainShape.resolveChain S epochOf ⟨r.1, r.2.truncate b⟩ hn L =
      AsChainShape.resolveChain S epochOf r hn L := by
  unfold AsChainShape.resolveChain
  induction L with
  | nil => rfl
  | cons root rest ih =>
    simp only [List.mapM_cons]
    rw [heldBlock_truncate S epochOf r hn hv b root (hex root (by simp))]
    rw [ih (fun x hx => hex x (by simp [hx]))]

set_option backward.isDefEq.respectTransparency false in
theorem read_path_truncate (S : Setup) (epochOf : Nat → Nat)
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hv : r.2.ExecutionValid) (b : Time) (_hb : 0 ≤ b) (_hbh : b ≤ r.2.horizon)
    (g : Out) (v : V) (i : Nat) (hi : i ≤ (r.2.truncate b).events.length)
    (s : Valset.Source V) :
    (AsChainShape.interface S epochOf).onReadPath ⟨r.1, r.2.truncate b⟩ g v i s ↔
      (AsChainShape.interface S epochOf).onReadPath r g v i s := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  change AsChainShape.onReadPath S epochOf _ g v i s ↔ AsChainShape.onReadPath S epochOf _ g v i s
  simp only [AsChainShape.onReadPath, dite_eq_left hn]
  rw [truncate_state S epochOf r hv b i hi, Model.Run.truncate_eq]

set_option backward.isDefEq.respectTransparency false in
theorem events_truncate (S : Setup) (epochOf : Nat → Nat)
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hv : r.2.ExecutionValid) (b : Time) (v : V) (i : Nat)
    (hi : i ≤ (r.2.truncate b).events.length) :
    (AsChainShape.interface S epochOf).events ⟨r.1, r.2.truncate b⟩ v i =
      (AsChainShape.interface S epochOf).events r v i := by
  cases i with
  | zero => rfl
  | succ i =>
    obtain ⟨ys, split, _⟩ := r.2.truncate_split hv.sorted b
    have event := Model.Run.truncate_getElem? split (show i < _ by omega)
    dsimp only [AsChainShape.interface, Valset.EngineReadouts.consumed]
    rw [event]
    have s := truncate_state S epochOf r hv b i (by omega)
    have t := truncate_state S epochOf r hv b (i + 1) hi
    rw [s, t]
    have key : (r.2.truncate b).key = r.2.key := by rw [Model.Run.truncate_eq]
    rw [key]
    cases he : r.2.events[i]? with
    | none => rfl
    | some e =>
      by_cases hn : e.node = v
      · simp only [hn, ↓reduceIte, AsChainShape.engineReadouts]
      · simp only [hn, ↓reduceIte]

/-- Committed metadata is prefix-stable for precisely the read/test-root
prefixes required by adequacy, without excluding collisions or failed tests. -/
theorem observed_logs_truncate (S : Setup) (epochOf : Nat → Nat)
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hv : r.2.ExecutionValid) (b : Time) (hb : 0 ≤ b) (hbh : b ≤ r.2.horizon)
    (L : List Nat)
    (hL : (∃ g v i, i ≤ (r.2.truncate b).events.length ∧
      L <+: (AsChainShape.interface S epochOf).readChain r g v i) ∨
      (∃ v i a c, i ≤ (r.2.truncate b).events.length ∧
        (a, c) ∈ (AsChainShape.interface S epochOf).tests r v i ∧
        (L <+: a.chain ∨ L <+: c.chain))) :
    (AsChainShape.interface S epochOf).commitLog ⟨r.1, r.2.truncate b⟩ L =
      (AsChainShape.interface S epochOf).commitLog r L ∧
    (AsChainShape.interface S epochOf).transactions ⟨r.1, r.2.truncate b⟩ L =
      (AsChainShape.interface S epochOf).transactions r L := by
  rcases hL with ⟨g, v, i, hi, hL⟩ | ⟨v, i, a, c, hi, hac, hL⟩
  · have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    apply commitLog_truncate S epochOf r hn hv b L
    intro root hr
    have chain := (read_metadata_truncate S epochOf r hv b hb hbh g v i hi).2.1
    change AsChainShape.readChain S _ ⟨r.1, r.2.truncate b⟩ g v i =
      AsChainShape.readChain S _ r g v i at chain
    change L <+: AsChainShape.readChain S _ r g v i at hL
    exact read_firstHolder S _ _ hn (r.2.truncate_valid hv hb hbh) g v i hi root
      (chain ▸ hL.subset hr)
  · have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    change (a, c) ∈ (fun e => (e.previous, e.current)) ''
      (AsChainShape.interface S epochOf).events r v i at hac
    obtain ⟨e, he, heq⟩ := hac
    cases heq
    have ev := events_truncate S epochOf r hv b v i hi
    rw [← ev] at he
    apply commitLog_truncate S epochOf r hn hv b L
    intro root hr
    apply event_firstHolder S epochOf _ hn (r.2.truncate_valid hv hb hbh) v i e he root
    rcases hL with hL | hL
    · exact Or.inr (Or.inl (hL.subset hr))
    · exact Or.inr (Or.inr (hL.subset hr))

set_option backward.isDefEq.respectTransparency false in
theorem authentic_of_truncate (S : Setup) (epochOf : Nat → Nat)
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hv : r.2.ExecutionValid) (b : Time) (s : Valset.Source V)
    (ha : AsChainShape.authentic S epochOf ⟨r.1, r.2.truncate b⟩ s) :
    AsChainShape.authentic S epochOf r s := by
  classical
  unfold AsChainShape.authentic at ha ⊢
  split at ha
  · rename_i hn
    rw [dite_eq_left hn]
    obtain ⟨chain, ⟨v, i, hi, hh, held⟩, linked, replayed, p, captured, source⟩ := ha
    obtain ⟨ys, split, _⟩ := r.2.truncate_split hv.sorted b
    have len : (r.2.truncate b).events.length ≤ r.2.events.length := by
      rw [split, List.length_append]; omega
    have state := truncate_state S epochOf r hv b i hi
    rw [Model.Run.truncate_cutTime split hi, Model.Run.truncate_eq] at hh
    rw [state] at held
    rw [Model.Run.truncate_eq] at source
    exact ⟨chain, ⟨v, i, hi.trans len, hh, held⟩, linked, replayed, p, captured, source⟩
  · cases ha

/-- A reader honest at some cut of a valid execution is honest at time zero. -/
theorem honest_zero {S : Setup} {epochOf : Nat → Nat}
    {r : (WSys (AsChainShape.goldilocks S epochOf) V).Run} (hv : r.2.ExecutionValid)
    {v : V} {j : Nat} (hh : r.2.point.HonestAt v (r.2.cutTime j)) :
    r.2.point.HonestAt v 0 := by
  refine fun hw => hh (r.2.faultyAt_mono ?_ hw)
  cases j with
  | zero => rfl
  | succ j =>
    simp only [Model.Run.cutTime]
    cases he : r.2.events[j]? with
    | none => exact le_rfl
    | some e => exact (hv.in_horizon e (List.mem_of_getElem? he)).1

set_option backward.isDefEq.respectTransparency false in
theorem stored_authentic (S : Setup) (epochOf : Nat → Nat)
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run) (hn : 1 ≤ Fintype.card V)
    (hv : r.2.ExecutionValid) (w : V) (hw : r.2.point.HonestAt w 0)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length) (root : Nat)
    (p : Snapshot (Fin (Fintype.card V)))
    (hp : Captured { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := canonicalRegistry _ epochOf }
      ((((r.2.stateBefore i v).st.1 hn).fg.chains root).map
        (Store.blockView AsChainShape.encodeAC)) p) :
    AsChainShape.authentic S epochOf r (AsChainShape.reindexSource r.2.key
      (AsChainShape.source (S.params (Model.pubOf r.1) hn).toParams.fg epochOf
        ((((r.2.stateBefore i v).st.1 hn).fg.chains root).map
          (Store.blockView AsChainShape.encodeAC)) p)) := by
  classical
  simp only [AsChainShape.authentic, dite_eq_left hn]
  have hr := Store.chains_replay (Simulation.engine_reachable S epochOf r.2 hn v i) root
  have hl := Store.parentLinked_of_linked AsChainShape.encodeAC
    (Store.chains_linked (Simulation.engine_reachable S epochOf r.2 hn v i) root)
  dsimp only [Simulation.stateAt] at hr hl
  refine ⟨_, ?_, hl, Option.isSome_iff_exists.mpr ⟨_, hr⟩, p, hp, rfl⟩
  rcases state_at_honest_cut r.2 hv v i hi with hz | ⟨j, hj, hh, he⟩
  · refine ⟨w, 0, Nat.zero_le _, hw, Or.inl ⟨root, ?_⟩⟩
    rw [hz]
    rfl
  · exact ⟨v, j, hj.trans hi, hh, Or.inl ⟨root, by rw [he]⟩⟩

set_option backward.isDefEq.respectTransparency false in
theorem path_authentic_prefix (S : Setup) (epochOf : Nat → Nat)
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hv : r.2.ExecutionValid) (b : Time) (hb : 0 ≤ b) (hbh : b ≤ r.2.horizon)
    (g : Out) (v : V) (i : Nat) (hi : i ≤ (r.2.truncate b).events.length)
    (s : Valset.Source V)
    (hs : (AsChainShape.interface S epochOf).onReadPath r g v i s) :
    (AsChainShape.interface S epochOf).authentic ⟨r.1, r.2.truncate b⟩ s ↔
      (AsChainShape.interface S epochOf).authentic r s := by
  constructor
  · exact authentic_of_truncate S _ r hv b s
  · intro ha
    classical
    have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    have hs := (read_path_truncate S epochOf r hv b hb hbh g v i hi s).mpr hs
    simp only [AsChainShape.interface, AsChainShape.onReadPath, dite_eq_left hn] at hs
    obtain ⟨p, rfl, hp⟩ := hs
    have honest : ∃ w, r.2.point.HonestAt w 0 := by
      change AsChainShape.authentic S _ r _ at ha
      simp only [AsChainShape.authentic, dite_eq_left hn] at ha
      obtain ⟨_, ⟨w, j, _, hh, _⟩, _⟩ := ha
      exact ⟨w, honest_zero hv hh⟩
    obtain ⟨w, hw⟩ := honest
    apply stored_authentic S _ ⟨r.1, r.2.truncate b⟩ hn
      (r.2.truncate_valid hv hb hbh) w (by rw [Model.Run.truncate_eq]; exact hw) v i hi _ p
    rcases hp with seed | ⟨j, c, votes, candidate, counted, uses⟩
    · exact Or.inl (Or.inl seed)
    · have captures := countedAt_snapshots _ counted
      rcases uses with rfl | rfl
      · exact captures.2.2.1
      · exact captures.2.2.2.1

end Consensus.Goldilocks.Dynasty.Binding
end
