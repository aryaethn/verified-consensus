module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Reads
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.RoleLogs
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Triggers
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.Execution

public section
namespace Consensus.Goldilocks.Dynasty.Binding
open Consensus Shape Goldilocks.AsChainShape

set_option backward.isDefEq.respectTransparency false in
/-- Every reader's archived application log agrees with the global decoder on
valid collision-free runs, including readers compromised after their last step. -/
theorem stored_log_clean (S : Setup) (P : ∀ n, PolicyConfig n)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length) (root : Nat) :
    (((r.2.stateBefore i v).st.1 hn).fg.cfg root).app.log =
      ((((r.2.stateBefore i v).st.1 hn).fg.chains root).map (·.root)).flatMap
        (AsChainShape.decoder S P r).entries := by
  rcases state_at_honest_cut r.2 hv v i hi with hz | ⟨j, hj, hh, he⟩
  · rw [hz]
    rfl
  · rw [he]
    have hs := Simulation.engine_reachable S (fun n => (P n).toFGPolicy) r.2 hn v j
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
    have result := held_replay_log S P r hn hv hcol v j (by omega) hh hr hl hg hm
    simpa only [Store.chainState, List.map_map, Function.comp_def, Store.blockView,
      Block.fgView] using result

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
    have eq := auth X (List.mem_append_left _ hX) B (by simp) (he.trans hBroot)
    have bound := (replay_slots gp hp).1 X hX
    have advance := (Store.stateTransition_slot ht).2.2
    rw [eq] at bound
    omega

set_option backward.isDefEq.respectTransparency false in
/-- Stored installed roles agree with policy replay at every bounded reader
on a valid collision-free run. -/
theorem stored_installed_logs_clean (S : Setup) (P : ∀ n, PolicyConfig n)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length) (root : Nat)
    (Q : (P (Fintype.card V)).policy.Serves) {Idx : Type} (D : Valset.Service Idx)
    (binding : Valset.ServiceBinding (P _).policy Q D) :
    let st := ((r.2.stateBefore i v).st.1 hn).fg
    let sp := S.params (Model.pubOf r.1) hn
    let chain := (st.chains root).map (Store.blockView AsChainShape.encodeAC)
    let logs := (P (Fintype.card V)).policy.installedPair
      ((AsChainShape.interface S P).commitLog r ((st.chains root).map (·.root)))
    (AsChainShape.source sp.toParams.fg (P _).toFGPolicy chain (st.cfg root).previous).log =
        logs.previous ∧
      (AsChainShape.source sp.toParams.fg (P _).toFGPolicy chain (st.cfg root).current).log =
        logs.current := by
  have hs := Simulation.engine_reachable S (fun n => (P n).toFGPolicy) r.2 hn v i
  have hr := Store.chains_replay hs root
  have hg := held_chain_non_genesis hs root
  have hu := replay_roots_nodup _ hr (by
    intro B hB C hC he
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hB
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hC
    exact congrArg (Store.blockView AsChainShape.encodeAC)
      ((Store.tree_coherent hs).2.1.1 (Store.chains_mem hs root X hX)
        (Store.chains_mem hs root Y hY) he))
  obtain ⟨hp, hc, _⟩ := replay_role_logs _ (P _).toFGPolicy hr hg hu
  have hm := replay_markers _ (P _).toFGPolicy hr
  have hlog := stored_log_clean S P r hn hv hcol v i hi root
  dsimp only [Store.chainState] at hp hc hm
  dsimp only [AsChainShape.interface]
  rw [← hlog, binding.installedPairExact]
  exact ⟨hp.trans (by rw [Valset.markerPair, ← hm]),
    hc.trans (by rw [Valset.markerPair, ← hm])⟩

set_option backward.isDefEq.respectTransparency false in
/-- The image of governing logs is exactly the installed pair, with no
honesty restriction on the reader. Authentication needs a clean valid run. -/
theorem governing_logs_clean (S : Setup) (P : ∀ n, PolicyConfig n)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (Q : (P (Fintype.card V)).policy.Serves) {Idx : Type} (D : Valset.Service Idx)
    (binding : Valset.ServiceBinding (P _).policy Q D)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length) :
    let I := AsChainShape.interface S P
    (fun s => s.log) '' I.governing r v i =
      {L | L ∈ (P (Fintype.card V)).policy.installed (I.commitLog r (I.adoptedChain r v i))} := by
  classical
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  let node := ((r.2.stateBefore i v).st.1 hn)
  let sp := S.params (Model.pubOf r.1) hn
  let head := (goldilocksNode sp).head node.envelope.node.ac node.fg.toStore.toFrame
    node.envelope.now
  obtain ⟨hp, hc⟩ := stored_installed_logs_clean S P r hn hv hcol v i hi head.root Q D binding
  dsimp only [AsChainShape.interface, AsChainShape.engineReadouts, AsChainShape.governing]
  rw [dite_eq_left hn, dite_eq_left hn]
  ext L
  simp only [Set.mem_image, Set.mem_ofPred_eq, Valset.Policy.installed,
    Valset.InstalledPair.logs, List.mem_cons, List.not_mem_nil, or_false]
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
theorem governing_logs_clean_all (S : Setup) (P : ∀ n, PolicyConfig n)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (Q : (P (Fintype.card V)).policy.Serves) {Idx : Type} (D : Valset.Service Idx)
    (binding : Valset.ServiceBinding (P _).policy Q D) (v : V) (i : Nat) :
    let I := AsChainShape.interface S P
    (fun s => s.log) '' I.governing r v i =
      {L | L ∈ (P (Fintype.card V)).policy.installed (I.commitLog r (I.adoptedChain r v i))} := by
  by_cases hi : i ≤ r.2.events.length
  · exact governing_logs_clean S P r hv hcol Q D binding v i hi
  · have hs : r.2.stateBefore i v = r.2.stateBefore r.2.events.length v := by
      simp only [Model.Run.stateBefore, List.take_of_length_le (by omega : r.2.events.length ≤ i),
        List.take_length]
    have result := governing_logs_clean S P r hv hcol Q D binding v r.2.events.length le_rfl
    dsimp only [AsChainShape.interface, AsChainShape.governing,
      AsChainShape.engineReadouts] at ⊢ result
    rw [hs]
    exact result

end Consensus.Goldilocks.Dynasty.Binding
end
