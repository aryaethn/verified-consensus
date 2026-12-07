module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Prefix
public import ConsensusLean.Lemmas.Model.Adequate
public section
namespace Consensus.Goldilocks.Dynasty.Binding
open Consensus Shape Goldilocks.AsChainShape
variable {V : Type} [Fintype V] [DecidableEq V]

set_option backward.isDefEq.respectTransparency false in
theorem cut_observations_truncate (S : Setup) (P : ∀ n, PolicyConfig n)
    (r : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hv : r.2.ExecutionValid) (b : Time) (v : V) (i : Nat)
    (hi : i ≤ (r.2.truncate b).events.length) :
    let sys := WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V
    let I := AsChainShape.interface S P
    sys.weights ⟨r.1, r.2.truncate b⟩ v i = sys.weights r v i ∧
      I.governing ⟨r.1, r.2.truncate b⟩ v i = I.governing r v i ∧
      I.tests ⟨r.1, r.2.truncate b⟩ v i = I.tests r v i := by
  have state := truncate_state S (fun n => (P n).toFGPolicy) r hv b i hi
  have prev := truncate_state S (fun n => (P n).toFGPolicy) r hv b (i - 1) (by omega)
  have key : (r.2.truncate b).key = r.2.key := by rw [Model.Run.truncate_eq]
  refine ⟨?_, ?_, ?_⟩
  · change (((compiled (Shape.unweighted (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy))))
      (Model.pubOf r.1)).weights.observe i
      ((r.2.truncate b).stateBefore (i - 1) v).st
      ((r.2.truncate b).stateBefore i v).st).reindex (r.2.truncate b).key.symm = _
    rw [state, prev, key]
    rfl
  · simp only [AsChainShape.interface, AsChainShape.governing]
    rw [state, key]
  · change (fun e => (e.previous, e.current)) ''
      (AsChainShape.interface S P).events ⟨r.1, r.2.truncate b⟩ v i = _
    rw [events_truncate S P r hv b v i hi]
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem governing_authentic (S : Setup) (P : ∀ n, PolicyConfig n)
    (r : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hv : r.2.ExecutionValid) (w : V) (hw : r.2.point.HonestAt w 0)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length) (s : Valset.Source V)
    (hs : s ∈ (AsChainShape.interface S P).governing r v i) :
    (AsChainShape.interface S P).authentic r s := by
  classical
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  simp only [AsChainShape.interface, AsChainShape.governing, dite_eq_left hn] at hs
  obtain ⟨p, hp, rfl⟩ := hs
  apply stored_authentic S _ r hn hv w hw v i hi _ p
  have hr := Store.chains_replay
    (Simulation.engine_reachable S (fun n => (P n).toFGPolicy) r.2 hn v i)
  rcases hp with rfl | rfl
  · exact (replay_captured _ (hr _)).1
  · exact (replay_captured _ (hr _)).2.1

set_option backward.isDefEq.respectTransparency false in
theorem event_authentic (S : Setup) (P : ∀ n, PolicyConfig n)
    (r : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hv : r.2.ExecutionValid) (v : V) (i : Nat) (e : Valset.TestEvent V)
    (he : e ∈ (AsChainShape.interface S P).events r v i) :
    (AsChainShape.interface S P).authentic r e.previous ∧
      (AsChainShape.interface S P).authentic r e.current := by
  classical
  change e ∈ (AsChainShape.engineReadouts S
    (fun n => (P n).toFGPolicy) V).consumed r v i at he
  cases i with
  | zero => cases he
  | succ i =>
    simp only [Valset.EngineReadouts.consumed] at he
    split at he
    · cases he
    · rename_i event hevent
      split at he
      · rename_i hnode
        dsimp only [AsChainShape.engineReadouts] at he
        split at he
        · rename_i hn
          obtain ⟨receipt, hr, rfl⟩ := he
          have hi : i + 1 ≤ r.2.events.length := by
            have := (List.getElem?_eq_some_iff.mp hevent).1
            omega
          have hh : r.2.point.HonestAt v (r.2.cutTime (i + 1)) := by
            have h := hv.honest_only event (List.mem_of_getElem? hevent)
            change v ∉ r.2.faultyAt _
            simpa only [Model.Run.cutTime, hevent, hnode] using h
          have mem := List.mem_of_mem_drop hr
          obtain ⟨hl, _, ⟨t, ht⟩, _, _, hp, hc, _, _⟩ :=
            AsChainShape.receipt_origin_facts (Simulation.consumed_origin S
              (fun n => (P n).toFGPolicy) r.2 hn v (i + 1) receipt mem)
          have auth : ∀ p, Captured
              { (S.params (Model.pubOf r.1) hn).toParams.fg with
                registry := policyRegistry (P _).toFGPolicy } receipt.candidate p →
              AsChainShape.authentic S (fun n => (P n).toFGPolicy) r
                (AsChainShape.reindexSource r.2.key
                  (AsChainShape.source (S.params (Model.pubOf r.1) hn).toParams.fg
                    (P _).toFGPolicy receipt.candidate p)) := by
            intro p hp
            simp only [AsChainShape.authentic, dite_eq_left hn]
            exact ⟨receipt.candidate, ⟨v, i + 1, hi, hh, Or.inr ⟨receipt, mem, rfl⟩⟩,
              hl, Option.isSome_iff_exists.mpr ⟨t, ht⟩, p, hp, rfl⟩
          exact ⟨auth _ hp, auth _ hc⟩
        · cases he
      · cases he

set_option backward.isDefEq.respectTransparency false in
theorem observed_authentic_prefix (S : Setup) (P : ∀ n, PolicyConfig n)
    (r : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hv : r.2.ExecutionValid) (b : Time) (hb : 0 ≤ b) (hbh : b ≤ r.2.horizon)
    (v : V) (i : Nat) (hi : i ≤ (r.2.truncate b).events.length) (s : Valset.Source V)
    (hs : s ∈ (AsChainShape.interface S P).governing r v i ∨
      (∃ g, (AsChainShape.interface S P).onReadPath r g v i s) ∨
      (∃ a c, (a, c) ∈ (AsChainShape.interface S P).tests r v i ∧ (s = a ∨ s = c))) :
    (AsChainShape.interface S P).authentic ⟨r.1, r.2.truncate b⟩ s ↔
      (AsChainShape.interface S P).authentic r s := by
  constructor
  · exact authentic_of_truncate S _ r hv b s
  · intro ha
    have hv' := r.2.truncate_valid hv hb hbh
    rcases hs with hs | ⟨g, hs⟩ | ⟨a, c, hac, hs⟩
    · have honest : ∃ w, r.2.point.HonestAt w 0 := by
        change AsChainShape.authentic S _ r s at ha
        unfold AsChainShape.authentic at ha
        split at ha
        · obtain ⟨_, ⟨w, j, _, hh, _⟩, _⟩ := ha
          refine ⟨w, fun hw => hh (r.2.faultyAt_mono ?_ hw)⟩
          cases j with
          | zero => rfl
          | succ j =>
            simp only [Model.Run.cutTime]
            cases he : r.2.events[j]? with
            | none => exact le_rfl
            | some e => exact (hv.in_horizon e (List.mem_of_getElem? he)).1
        · cases ha
      obtain ⟨w, hw⟩ := honest
      apply governing_authentic S P _ hv' w (by rw [Model.Run.truncate_eq]; exact hw) v i hi s
      rw [(cut_observations_truncate S P r hv b v i hi).2.1]
      exact hs
    · exact (path_authentic_prefix S P r hv b hb hbh g v i hi s hs).mpr ha
    · rw [← (cut_observations_truncate S P r hv b v i hi).2.2] at hac
      obtain ⟨e, he, heq⟩ := hac
      cases heq
      rcases hs with rfl | rfl
      · exact (event_authentic S P _ hv' v i e he).1
      · exact (event_authentic S P _ hv' v i e he).2

set_option backward.isDefEq.respectTransparency false in
theorem adequate (S : Setup) (P : ∀ n, PolicyConfig n) :
    Valset.Adequate (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V)
      (shapeProgress (Shape.unweighted (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy))) V)
      (AsChainShape.interface S P) := by
  refine ⟨Model.sysOf_adequate _ rfl, ?_⟩
  intro r hv b hb hbh
  obtain ⟨hp, hview, hlog, hexc⟩ := r.2.truncate_prefix hv b
  refine ⟨⟨r.1, r.2.truncate b⟩, r.2.truncate_valid hv hb hbh, hp, ?_, ?_,
    observed_logs_truncate S P r hv b hb hbh, hlog, hexc, ?_, ?_⟩
  · change (r.2.truncate b).key = r.2.key
    rw [Model.Run.truncate_eq]
  · intro v i hi
    obtain ⟨hw, hg, ht⟩ := cut_observations_truncate S P r hv b v i hi
    exact ⟨hview v i hi, hw, hg, ht,
      fun g => read_metadata_truncate S P r hv b hb hbh g v i hi,
      fun g s => read_path_truncate S P r hv b hb hbh g v i hi s,
      fun s hs => observed_authentic_prefix S P r hv b hb hbh v i hi s hs⟩
  · intro π c s t _ h
    rw [Model.Run.truncate_eq]
    exact (shapeProgress (Shape.unweighted (AsChainShape.goldilocks S
      (fun n => (P n).toFGPolicy))) V).shrink hbh h
  · intro t
    rw [Model.Run.truncate_eq]
    rfl

end Consensus.Goldilocks.Dynasty.Binding
end
