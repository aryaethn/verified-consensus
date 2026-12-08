module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Reads
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.RoleLogs
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Triggers
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.Execution
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.ReplayRoots

public section
namespace Consensus.Goldilocks.Dynasty.Binding
open Consensus Shape Goldilocks.AsChainShape

set_option backward.isDefEq.respectTransparency false in
/-- Every reader's archived application log agrees with the global decoder on
valid collision-free runs, including readers compromised after their last step. -/
theorem stored_log_clean (S : Setup) (epochOf : Nat → Nat)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length) (root : Nat) :
    (((r.2.stateBefore i v).st.1 hn).fg.cfg root).app.log =
      ((((r.2.stateBefore i v).st.1 hn).fg.chains root).map (·.root)).flatMap
        (AsChainShape.decoder S epochOf r).entries := by
  rcases state_at_honest_cut r.2 hv v i hi with hz | ⟨j, hj, hh, he⟩
  · rw [hz]
    rfl
  · rw [he]
    have hs := Simulation.engine_reachable S epochOf r.2 hn v j
    have hr := Store.chains_replay hs root
    have hl := Store.parentLinked_of_linked AsChainShape.encodeAC (Store.chains_linked hs root)
    have hg := held_chain_non_genesis hs root
    have hm : ∀ x ∈ (((r.2.stateBefore j v).st.1 hn).fg.chains root).map
        (Store.blockView AsChainShape.encodeAC),
        ∃ B ∈ ((r.2.stateBefore j v).st.1 hn).fg.toStore.tree,
          Store.blockView AsChainShape.encodeAC B = x := by
      intro x hx
      obtain ⟨B, hb, rfl⟩ := List.mem_map.mp hx
      exact ⟨B, Store.chains_mem hs root B hb, rfl⟩
    have result := held_replay_log S epochOf r hn hv hcol v j (by omega) hh hr hl hg hm
    simpa only [Store.chainState, List.map_map, Function.comp_def, Store.blockView,
      Block.fgView] using result

set_option backward.isDefEq.respectTransparency false in
/-- Stored installed roles are the dynasty marker pair at every bounded reader
on a valid collision-free run. -/
theorem stored_installed_logs_clean (S : Setup) (epochOf : Nat → Nat)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length) (root : Nat) :
    let st := ((r.2.stateBefore i v).st.1 hn).fg
    let sp := S.params (Model.pubOf r.1) hn
    let chain := (st.chains root).map (Store.blockView AsChainShape.encodeAC)
    let logs := Dynasty.markerPair
      ((AsChainShape.interface S epochOf).commitLog r ((st.chains root).map (·.root)))
    (AsChainShape.source sp.toParams.fg epochOf chain (st.cfg root).previous).log =
        logs.previous ∧
      (AsChainShape.source sp.toParams.fg epochOf chain (st.cfg root).current).log =
        logs.current := by
  have hs := Simulation.engine_reachable S epochOf r.2 hn v i
  have hr := Store.chains_replay hs root
  have hg := held_chain_non_genesis hs root
  have hu := replay_roots_nodup _ hr (by
    intro B hB C hC he
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hB
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hC
    exact congrArg (Store.blockView AsChainShape.encodeAC)
      ((Store.tree_coherent hs).2.1.1 (Store.chains_mem hs root X hX)
        (Store.chains_mem hs root Y hY) he))
  obtain ⟨hp, hc, _⟩ := replay_role_logs _ epochOf hr hg hu
  have hm := replay_markers _ epochOf hr
  have hlog := stored_log_clean S epochOf r hn hv hcol v i hi root
  dsimp only [Store.chainState] at hp hc hm
  dsimp only [AsChainShape.interface]
  rw [← hlog]
  exact ⟨hp.trans (by rw [Dynasty.markerPair, ← hm]),
    hc.trans (by rw [Dynasty.markerPair, ← hm])⟩

set_option backward.isDefEq.respectTransparency false in
/-- The image of governing logs is exactly the installed pair, with no
honesty restriction on the reader. Authentication needs a clean valid run. -/
theorem governing_logs_clean (S : Setup) (epochOf : Nat → Nat)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length) :
    let I := AsChainShape.interface S epochOf
    (fun s => s.log) '' I.governing r v i =
      {L | L ∈ (Dynasty.markerPair (I.commitLog r (I.adoptedChain r v i))).logs} := by
  classical
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  let node := ((r.2.stateBefore i v).st.1 hn)
  let sp := S.params (Model.pubOf r.1) hn
  let head := (goldilocksNode sp).head node.envelope.node.ac node.fg.toStore.toFrame
    node.envelope.now
  obtain ⟨hp, hc⟩ := stored_installed_logs_clean S epochOf r hn hv hcol v i hi head.root
  dsimp only [AsChainShape.interface, AsChainShape.engineReadouts, AsChainShape.governingAt]
  rw [dite_eq_left hn, dite_eq_left hn]
  ext L
  simp only [Set.mem_image, Set.mem_ofPred_eq,
    Dynasty.InstalledPair.logs, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨s, ⟨p, hp', rfl⟩, rfl⟩
    rcases hp' with rfl | rfl
    · exact Or.inl hp
    · exact Or.inr hc
  · rintro (rfl | rfl)
    · exact ⟨_, ⟨_, Or.inl rfl, rfl⟩, hp⟩
    · exact ⟨_, ⟨_, Or.inr rfl, rfl⟩, hc⟩

set_option backward.isDefEq.respectTransparency false in
/-- Cuts beyond the event list retain the final world, so governing exactness
needs no artificial cut bound. -/
theorem governing_logs_clean_all (S : Setup) (epochOf : Nat → Nat)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) :
    let I := AsChainShape.interface S epochOf
    (fun s => s.log) '' I.governing r v i =
      {L | L ∈ (Dynasty.markerPair (I.commitLog r (I.adoptedChain r v i))).logs} := by
  by_cases hi : i ≤ r.2.events.length
  · exact governing_logs_clean S epochOf r hv hcol v i hi
  · have hs : r.2.stateBefore i v = r.2.stateBefore r.2.events.length v := by
      simp only [Model.Run.stateBefore, List.take_of_length_le (by omega : r.2.events.length ≤ i),
        List.take_length]
    have result := governing_logs_clean S epochOf r hv hcol v r.2.events.length le_rfl
    dsimp only [AsChainShape.interface, AsChainShape.governingAt,
      AsChainShape.engineReadouts] at ⊢ result
    rw [hs]
    exact result

set_option backward.isDefEq.respectTransparency false in
/-- A root chain that resolves to a replaying block chain installs exactly that replay's
previous and current tables. -/
theorem governingOf_replay (S : Setup) (epochOf : Nat → Nat)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run) (hn : 1 ≤ Fintype.card V)
    (L : Ledger) {chain : List (FGBlock (Fintype.card V))}
    {st : ChainState (Fintype.card V) CanonApp}
    (hres : AsChainShape.resolveChain S epochOf r hn L = some chain)
    (hr : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := canonicalRegistry _ epochOf } chain = some st) :
    (AsChainShape.interface S epochOf).governingOf r L =
      {AsChainShape.reindexSource r.2.key (AsChainShape.source
          (S.params (Model.pubOf r.1) hn).toParams.fg epochOf chain st.cfg.previous),
        AsChainShape.reindexSource r.2.key (AsChainShape.source
          (S.params (Model.pubOf r.1) hn).toParams.fg epochOf chain st.cfg.current)} := by
  classical
  change AsChainShape.governingOf S epochOf r L = _
  unfold AsChainShape.governingOf
  rw [dite_eq_left hn]
  simp only [hres]
  dsimp only [Params.fg] at hr ⊢
  simp only [hr]
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Uses]
  constructor
  · rintro ⟨p, hp | hp, rfl⟩
    · exact Or.inl (by rw [hp])
    · exact Or.inr (by rw [hp])
  · rintro (rfl | rfl)
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr rfl, rfl⟩

/-- A resolving, replaying root chain has the dynasty roles of its replay: the marker pair
of its committed log, at indices `markers - 1` and `markers`. -/
theorem dynasty_roles_of_replay (S : Setup) (epochOf : Nat → Nat)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run) (hn : 1 ≤ Fintype.card V)
    (L : Ledger) {chain : List (FGBlock (Fintype.card V))}
    {st : ChainState (Fintype.card V) CanonApp}
    (hres : AsChainShape.resolveChain S epochOf r hn L = some chain)
    (hr : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := canonicalRegistry _ epochOf } chain = some st)
    (hg : ∀ b ∈ chain, b.root ≠ S.genesisRoot) (hu : (chain.map (·.root)).Nodup)
    (hlog : (AsChainShape.interface S epochOf).commitLog r L = st.cfg.app.log) :
    DynastyRoles (WSys (AsChainShape.goldilocks S epochOf) V)
      (AsChainShape.interface S epochOf) r L
      (AsChainShape.reindexSource r.2.key (AsChainShape.source
          (S.params (Model.pubOf r.1) hn).toParams.fg epochOf chain st.cfg.previous))
      (AsChainShape.reindexSource r.2.key (AsChainShape.source
          (S.params (Model.pubOf r.1) hn).toParams.fg epochOf chain st.cfg.current)) := by
  have hm := replay_markers _ epochOf hr
  obtain ⟨hp, hc, _⟩ := replay_role_logs _ epochOf hr hg hu
  obtain ⟨ip, ic, _⟩ := replay_indices _ hr
  refine ⟨governingOf_replay S epochOf r hn L hres hr, ?_, ?_, ?_, ?_⟩ <;> rw [hlog]
  · exact hp.trans (by rw [markerPair, ← hm])
  · exact hc.trans (by rw [markerPair, ← hm])
  · rw [← hm]
    exact ip
  · rw [← hm]
    exact ic

/-- Stored root chains have distinct roots. -/
theorem stored_chain_nodup (S : Setup) (epochOf : Nat → Nat)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hn : 1 ≤ Fintype.card V) (v : V) (i : Nat) (root : Nat) :
    (((((r.2.stateBefore i v).st.1 hn).fg.chains root).map
      (Store.blockView AsChainShape.encodeAC)).map (·.root)).Nodup := by
  have hs := Simulation.engine_reachable S epochOf r.2 hn v i
  exact replay_roots_nodup _ (Store.chains_replay hs root) (by
    intro B hB C hC he
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hB
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hC
    exact congrArg (Store.blockView AsChainShape.encodeAC)
      ((Store.tree_coherent hs).2.1.1 (Store.chains_mem hs root X hX)
        (Store.chains_mem hs root Y hY) he))

private theorem stateBefore_final {V : Type} [Fintype V] [DecidableEq V] (S : Setup)
    (epochOf : Nat → Nat) (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (v : V) (i : Nat) (hi : ¬ i ≤ r.2.events.length) :
    r.2.stateBefore i v = r.2.stateBefore r.2.events.length v := by
  simp only [Model.Run.stateBefore, List.take_of_length_le (by omega : r.2.events.length ≤ i),
    List.take_length]

set_option backward.isDefEq.respectTransparency false in
/-- At a bounded cut, a reader's governing tables are the tables its adopted chain
installs, and that chain has the dynasty roles of the reader's stored replay. -/
private theorem governing_roles_at (S : Setup) (epochOf : Nat → Nat)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length) :
    let I := AsChainShape.interface S epochOf
    I.governing r v i = I.governingOf r (I.adoptedChain r v i) ∧
      ∃ a b, DynastyRoles (WSys (AsChainShape.goldilocks S epochOf) V) I r
        (I.adoptedChain r v i) a b := by
  classical
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hs := Simulation.engine_reachable S epochOf r.2 hn v i
  let node := (r.2.stateBefore i v).st.1 hn
  let head := (goldilocksNode (S.params (Model.pubOf r.1) hn)).head node.envelope.node.ac
    node.fg.toStore.toFrame node.envelope.now
  have hadopt : (AsChainShape.interface S epochOf).adoptedChain r v i =
      (node.fg.chains head.root).map (·.root) := by
    dsimp only [AsChainShape.interface, AsChainShape.engineReadouts]
    rw [dite_eq_left hn]
  have hres := resolve_stored_all S epochOf r hn hv hcol v i hi head.root
  have hr := Store.chains_replay hs head.root
  dsimp only [Params.fg] at hr
  have hlog : (AsChainShape.interface S epochOf).commitLog r
      ((node.fg.chains head.root).map (·.root)) =
      (node.fg.chainState head.root).cfg.app.log :=
    (stored_log_clean S epochOf r hn hv hcol v i hi head.root).symm
  have roles := dynasty_roles_of_replay S epochOf r hn _ hres hr
    (held_chain_non_genesis hs head.root) (stored_chain_nodup S epochOf r hn v i head.root) hlog
  dsimp only
  rw [hadopt]
  refine ⟨?_, ⟨_, _, roles⟩⟩
  rw [roles.1]
  change AsChainShape.governingAt S epochOf r.1 r.2.key (r.2.stateBefore i v).st = _
  unfold AsChainShape.governingAt
  rw [dite_eq_left hn]
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Uses]
  constructor
  · rintro ⟨p, rfl | rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr rfl, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- On a valid collision-free run, every reader's governing tables at every cut are the
tables its adopted chain installs, and that chain has the dynasty roles. -/
theorem governing_roles (S : Setup) (epochOf : Nat → Nat)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision) (v : V) (i : Nat) :
    let I := AsChainShape.interface S epochOf
    I.governing r v i = I.governingOf r (I.adoptedChain r v i) ∧
      ∃ a b, DynastyRoles (WSys (AsChainShape.goldilocks S epochOf) V) I r
        (I.adoptedChain r v i) a b := by
  by_cases hi : i ≤ r.2.events.length
  · exact governing_roles_at S epochOf r hv hcol v i hi
  · have result := governing_roles_at S epochOf r hv hcol v r.2.events.length le_rfl
    have hs := stateBefore_final S epochOf r v i hi
    dsimp only [AsChainShape.interface, AsChainShape.engineReadouts] at result ⊢
    rw [hs]
    exact result

/-- Every governing table's log is a prefix of the adopted chain's committed log. -/
theorem governing_log_prefix (S : Setup) (epochOf : Nat → Nat)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision) (v : V) (i : Nat)
    (s : Valset.Source V) (hs : s ∈ (AsChainShape.interface S epochOf).governing r v i) :
    s.log <+: (AsChainShape.interface S epochOf).commitLog r
      ((AsChainShape.interface S epochOf).adoptedChain r v i) := by
  obtain ⟨heq, a, b, hset, ha, hb, _, _⟩ := governing_roles S epochOf r hv hcol v i
  rw [heq, hset] at hs
  rcases hs with rfl | rfl
  · rw [ha]
    exact markerCapture_prefix _ _
  · rw [hb]
    exact markerCapture_prefix _ _

end Consensus.Goldilocks.Dynasty.Binding
end
