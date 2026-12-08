module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedFrames
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSegments
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Growing
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Trace
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.NodeInventorySchedule

public section
namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Addresses of native micro-cuts in engine order, retaining the engine
event and local position rather than replaying a stock FG handler. -/
noncomputable def nativeEventAddresses (i : Nat) : List (Nat × Nat) :=
  match rho.events[i]? with
  | none => []
  | some e => (List.range (timedCutsAt S epochOf rho hn e.node i).length).map (i, ·)

theorem nativeEventAddresses_length {i : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some e) :
    (nativeEventAddresses S epochOf rho hn i).length =
      (timedCutsAt S epochOf rho hn e.node i).length := by
  simp only [nativeEventAddresses, he, List.length_map, List.length_range]

noncomputable def nativeAddresses (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap (nativeEventAddresses S epochOf rho hn)

noncomputable def nativeCutMap (i : Nat) : Nat :=
  (nativeAddresses S epochOf rho hn i).length

theorem nativeCutMap_eq (i : Nat) :
    nativeCutMap S epochOf rho hn i = (nativeAddresses S epochOf rho hn i).length := by rfl

theorem nativeAddresses_zero : nativeAddresses S epochOf rho hn 0 = [] := by rfl

theorem nativeAddresses_succ (i : Nat) :
    nativeAddresses S epochOf rho hn (i + 1) =
      nativeAddresses S epochOf rho hn i ++ nativeEventAddresses S epochOf rho hn i := by
  simp only [nativeAddresses, List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem nativeCutMap_zero : nativeCutMap S epochOf rho hn 0 = 0 := by rfl

theorem nativeCutMap_succ (i : Nat) :
    nativeCutMap S epochOf rho hn (i + 1) = nativeCutMap S epochOf rho hn i +
      (nativeEventAddresses S epochOf rho hn i).length := by
  simp only [nativeCutMap, nativeAddresses_succ, List.length_append]

theorem nativeCutMap_mono : Monotone (nativeCutMap S epochOf rho hn) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [nativeCutMap_succ]
  omega

theorem nativeAddress_range (n k : Nat) (a : Nat × Nat)
    (ha : (nativeAddresses S epochOf rho hn n)[k]? = some a) :
    ∃ i < n, nativeCutMap S epochOf rho hn i ≤ k ∧ k < nativeCutMap S epochOf rho hn (i + 1) ∧
      (nativeEventAddresses S epochOf rho hn i)[k - nativeCutMap S epochOf rho hn i]? = some a := by
  induction n with
  | zero => simp only [nativeAddresses_zero, List.getElem?_nil] at ha; contradiction
  | succ n ih =>
    rw [nativeAddresses_succ] at ha
    by_cases hk : k < nativeCutMap S epochOf rho hn n
    · rw [List.getElem?_append_left hk] at ha
      obtain ⟨i, hi, hlo, hhi, hm⟩ := ih ha
      exact ⟨i, by omega, hlo, hhi, hm⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_gt hk)] at ha
      change (nativeEventAddresses S epochOf rho hn n)[k - nativeCutMap S epochOf rho hn n]? =
          some a at ha
      have hlen := (List.getElem?_eq_some_iff.mp ha).1
      exact ⟨n, by omega, by omega, by rw [nativeCutMap_succ]; omega, ha⟩

theorem nativeAddress_add (n i j : Nat) (hi : i < n)
    (hj : j < (nativeEventAddresses S epochOf rho hn i).length) :
    (nativeAddresses S epochOf rho hn n)[nativeCutMap S epochOf rho hn i + j]? =
      (nativeEventAddresses S epochOf rho hn i)[j]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [nativeAddresses_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · have h := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt hi)
      rw [nativeCutMap_succ] at h
      rw [List.getElem?_append_left (by change _ < nativeCutMap S epochOf rho hn n; omega), ih hi]
    · rw [List.getElem?_append_right (by change nativeCutMap S epochOf rho hn i ≤ _; omega)]
      change (nativeEventAddresses S epochOf rho hn i)[nativeCutMap S epochOf rho hn i + j -
        nativeCutMap S epochOf rho hn i]? = _
      rw [Nat.add_sub_cancel_left]

/-- Each flattened address identifies exactly its engine event and cut. -/
theorem nativeAddress_origin {n k i j : Nat}
    (ha : (nativeAddresses S epochOf rho hn n)[k]? = some (i, j)) :
    ∃ e, rho.events[i]? = some e ∧ i < n ∧
      k = nativeCutMap S epochOf rho hn i + j ∧ j <
          (timedCutsAt S epochOf rho hn e.node i).length := by
  obtain ⟨q, hq, hlo, hhi, hm⟩ := nativeAddress_range S epochOf rho hn n k (i, j) ha
  cases he : rho.events[q]? with
  | none => simp only [nativeEventAddresses, he, List.getElem?_nil] at hm; contradiction
  | some e =>
    simp only [nativeEventAddresses, he, List.getElem?_map] at hm
    cases hg : (List.range (timedCutsAt S epochOf rho hn e.node q).length)[
        k - nativeCutMap S epochOf rho hn q]? with
    | none => simp only [hg, Option.map_none] at hm; contradiction
    | some z =>
      simp only [hg, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      have hz := (List.getElem?_eq_some_iff.mp hg).1
      have heq : z = k - nativeCutMap S epochOf rho hn q := by
        simpa only [List.getElem_range] using (List.getElem?_eq_some_iff.mp hg).2.symm
      exact ⟨e, he, hq, by omega, by simpa only [List.length_range, heq] using hz⟩

theorem nativeAddress_at {i j : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some e) (hj : j < (timedCutsAt S epochOf rho hn e.node i).length) :
    (nativeAddresses S epochOf rho hn rho.events.length)[nativeCutMap S epochOf rho hn i + j]? =
      some (i, j) := by
  have hlen : (nativeEventAddresses S epochOf rho hn i).length =
      (timedCutsAt S epochOf rho hn e.node i).length := by
    simp only [nativeEventAddresses, he, List.length_map, List.length_range]
  rw [nativeAddress_add S epochOf rho hn _ i j (List.getElem?_eq_some_iff.mp he).1 (hlen ▸ hj)]
  simp only [nativeEventAddresses, he, List.getElem?_map, List.getElem?_range hj,
    Option.map_some]

/-- Index preservation for earlier emissions, signatures and calls. Every
cut of an earlier event precedes the first cut of a later event. -/
theorem nativeIndex_lt {i j k l : Nat} (hij : i < j)
    (hk : k < (nativeEventAddresses S epochOf rho hn i).length) :
    nativeCutMap S epochOf rho hn i + k < nativeCutMap S epochOf rho hn j + l := by
  have h := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt hij)
  rw [nativeCutMap_succ] at h
  omega

/-- The native trace keeps FG and AC labels on a common index carrier. Its
post-state is the actual dynasty micro-state, with registry bookkeeping intact. -/
noncomputable def nativeTrace :
    Trace (Fin (Fintype.card V))
      (NodeState (goldilocksNode (S.params (pubOf E) hn))
          (canonicalRegistry (Fintype.card V) epochOf))
      (Cut (goldilocksNode (S.params (pubOf E) hn))) where
  init y := (stateAt S epochOf rho hn (rho.key y) 0).node
  node k := match (nativeAddresses S epochOf rho hn rho.events.length)[k]? with
    | none => ⟨0, by omega⟩
    | some (i, _) => match rho.events[i]? with
      | none => ⟨0, by omega⟩
      | some e => rho.ownKey e.node
  time k := match (nativeAddresses S epochOf rho hn rho.events.length)[k]? with
    | none => rho.horizon + 1
    | some (i, j) => match rho.events[i]? with
      | none => rho.horizon + 1
      | some e => ((timedCutsAt S epochOf rho hn e.node i)[j]?).map Prod.fst |>.getD (rho.horizon
          + 1)
  event k := ((nativeAddresses S epochOf rho hn rho.events.length)[k]?).map
    (fun (i, j) => Nat.pair i (nativeSegmentStart S epochOf rho hn i j))
    |>.getD (Nat.pair rho.events.length 0)
  pos k := ((nativeAddresses S epochOf rho hn rho.events.length)[k]?).map
    (fun (i, j) => j - nativeSegmentStart S epochOf rho hn i j) |>.getD 0
  label k := (nativeAddresses S epochOf rho hn rho.events.length)[k]? >>= fun (i, j) =>
    rho.events[i]? >>= fun e => ((timedCutsAt S epochOf rho hn e.node i)[j]?).map Prod.snd
  post k := match (nativeAddresses S epochOf rho hn rho.events.length)[k]? with
    | none => (stateAt S epochOf rho hn (rho.key ⟨0, by omega⟩) rho.events.length).node
    | some (i, j) => match rho.events[i]? with
      | none => (stateAt S epochOf rho hn (rho.key ⟨0, by omega⟩) rho.events.length).node
      | some e => timedMicroState S epochOf rho hn e.node i (j + 1)
  awake y t := E.awake (rho.key y) t = true ∧ 0 ≤ t ∧ t ≤ rho.horizon
  observationHorizon := some rho.horizon

theorem nativeTrace_init_eq (y : Fin (Fintype.card V)) :
    (nativeTrace S epochOf rho hn).init y = (stateAt S epochOf rho hn (rho.key y) 0).node := by rfl

theorem nativeTrace_node_eq (k : Nat) :
    (nativeTrace S epochOf rho hn).node k =
      (match (nativeAddresses S epochOf rho hn rho.events.length)[k]? with
      | none => ⟨0, hn⟩
      | some (i, _) => match rho.events[i]? with
        | none => ⟨0, hn⟩
        | some e => rho.ownKey e.node) := by rfl

theorem nativeTrace_time_eq (k : Nat) :
    (nativeTrace S epochOf rho hn).time k =
      (match (nativeAddresses S epochOf rho hn rho.events.length)[k]? with
      | none => rho.horizon + 1
      | some (i, j) => match rho.events[i]? with
        | none => rho.horizon + 1
        | some e => ((timedCutsAt S epochOf rho hn e.node i)[j]?).map Prod.fst
          |>.getD (rho.horizon + 1)) := by rfl

theorem nativeTrace_event_eq (k : Nat) :
    (nativeTrace S epochOf rho hn).event k =
      (((nativeAddresses S epochOf rho hn rho.events.length)[k]?).map
        (fun (i, j) => Nat.pair i (nativeSegmentStart S epochOf rho hn i j))).getD
        (Nat.pair rho.events.length 0) := by rfl

theorem nativeTrace_pos_eq (k : Nat) :
    (nativeTrace S epochOf rho hn).pos k =
      (((nativeAddresses S epochOf rho hn rho.events.length)[k]?).map
        (fun (i, j) => j - nativeSegmentStart S epochOf rho hn i j)).getD 0 := by rfl

theorem nativeTrace_post_eq (k : Nat) :
    (nativeTrace S epochOf rho hn).post k =
      (match (nativeAddresses S epochOf rho hn rho.events.length)[k]? with
      | none => (stateAt S epochOf rho hn (rho.key ⟨0, hn⟩) rho.events.length).node
      | some (i, j) => match rho.events[i]? with
        | none => (stateAt S epochOf rho hn (rho.key ⟨0, hn⟩) rho.events.length).node
        | some e => timedMicroState S epochOf rho hn e.node i (j + 1)) := by rfl

theorem nativeTrace_label_eq (k : Nat) :
    (nativeTrace S epochOf rho hn).label k =
      ((nativeAddresses S epochOf rho hn rho.events.length)[k]? >>= fun (i, j) =>
        rho.events[i]? >>= fun e => ((timedCutsAt S epochOf rho hn
            e.node i)[j]?).map Prod.snd) := by
  rfl

theorem nativeTrace_awake_iff (y : Fin (Fintype.card V)) (t : Time) :
    (nativeTrace S epochOf rho hn).awake y t ↔
      E.awake (rho.key y) t = true ∧ 0 ≤ t ∧ t ≤ rho.horizon := by
  rfl

theorem nativeTrace_observationHorizon_eq :
    (nativeTrace S epochOf rho hn).observationHorizon = some rho.horizon := by rfl

/-- Both component projections use exactly the native trace's call indices. -/
noncomputable def nativeACTrace : ACTrace (goldilocksNode (S.params (pubOf E) hn)) where
  init y := (nativeTrace S epochOf rho hn).init y |>.ac
  node := (nativeTrace S epochOf rho hn).node
  time := (nativeTrace S epochOf rho hn).time
  event := (nativeTrace S epochOf rho hn).event
  pos := (nativeTrace S epochOf rho hn).pos
  label k := (nativeTrace S epochOf rho hn).label k >>= fun c => match c with
    | .ac l => some l
    | .fg _ => none
  post k := (nativeTrace S epochOf rho hn).post k |>.ac
  awake := (nativeTrace S epochOf rho hn).awake
  observationHorizon := some rho.horizon

theorem nativeACTrace_init_eq (y : Fin (Fintype.card V)) :
    (nativeACTrace S epochOf rho hn).init y = ((nativeTrace S epochOf rho hn).init y).ac := by rfl

theorem nativeACTrace_post_eq (k : Nat) :
    (nativeACTrace S epochOf rho hn).post k = ((nativeTrace S epochOf rho hn).post k).ac := by rfl

theorem nativeACTrace_node_eq (k : Nat) :
    (nativeACTrace S epochOf rho hn).node k = (nativeTrace S epochOf rho hn).node k := by rfl

theorem nativeACTrace_time_eq (k : Nat) :
    (nativeACTrace S epochOf rho hn).time k = (nativeTrace S epochOf rho hn).time k := by rfl

theorem nativeACTrace_event_eq (k : Nat) :
    (nativeACTrace S epochOf rho hn).event k = (nativeTrace S epochOf rho hn).event k := by rfl

theorem nativeACTrace_pos_eq (k : Nat) :
    (nativeACTrace S epochOf rho hn).pos k = (nativeTrace S epochOf rho hn).pos k := by rfl

theorem nativeACTrace_label_eq (k : Nat) :
    (nativeACTrace S epochOf rho hn).label k =
      ((nativeTrace S epochOf rho hn).label k >>= fun c => match c with
        | .ac l => some l
        | .fg _ => none) := by rfl

theorem nativeACTrace_label_some_iff (k : Nat)
    (l : ACLabel (goldilocksNode (S.params (pubOf E) hn))) :
    (nativeACTrace S epochOf rho hn).label k = some l ↔
      (nativeTrace S epochOf rho hn).label k = some (.ac l) := by
  rw [nativeACTrace_label_eq]
  cases h : (nativeTrace S epochOf rho hn).label k with
  | none => simp
  | some c => cases c <;> simp

theorem nativeACTrace_awake_iff (y : Fin (Fintype.card V)) (t : Time) :
    (nativeACTrace S epochOf rho hn).awake y t ↔ (nativeTrace S epochOf rho hn).awake y t := by rfl

theorem nativeACTrace_observationHorizon_eq :
    (nativeACTrace S epochOf rho hn).observationHorizon = some rho.horizon := by rfl

theorem nativeACTrace_restartAt_iff (y : Fin (Fintype.card V)) (k : Nat) :
    (nativeACTrace S epochOf rho hn).RestartAt y k ↔
      ∃ l, (nativeTrace S epochOf rho hn).CallAt y k (.ac l) ∧ l.call = .restart := by
  simp only [ACTrace.RestartAt, Trace.CallAt, nativeACTrace_node_eq,
    nativeACTrace_label_some_iff S epochOf rho hn]

noncomputable def nativeFGTrace :
    FGTrace (S.params (pubOf E) hn).toParams (AC.Payload (Fintype.card V)) where
  init y := ((nativeTrace S epochOf rho hn).init y |>.fg.toStore,
    (nativeTrace S epochOf rho hn).init y |>.record)
  node := (nativeTrace S epochOf rho hn).node
  time := (nativeTrace S epochOf rho hn).time
  event := (nativeTrace S epochOf rho hn).event
  pos := (nativeTrace S epochOf rho hn).pos
  label k := (nativeTrace S epochOf rho hn).label k >>= fun c => match c with
    | .ac _ => none
    | .fg l => some l
  post k := ((nativeTrace S epochOf rho hn).post k |>.fg.toStore,
    (nativeTrace S epochOf rho hn).post k |>.record)
  awake := (nativeTrace S epochOf rho hn).awake
  observationHorizon := some rho.horizon

theorem nativeFGTrace_post (k : Nat) :
    (nativeFGTrace S epochOf rho hn).post k =
      (((nativeTrace S epochOf rho hn).post k).fg.toStore,
        ((nativeTrace S epochOf rho hn).post k).record) := by rfl

theorem nativeFGTrace_eq : nativeFGTrace S epochOf rho hn = {
    init := fun y => (((nativeTrace S epochOf rho hn).init y).fg.toStore,
      ((nativeTrace S epochOf rho hn).init y).record)
    node := (nativeTrace S epochOf rho hn).node
    time := (nativeTrace S epochOf rho hn).time
    event := (nativeTrace S epochOf rho hn).event
    pos := (nativeTrace S epochOf rho hn).pos
    label := fun k => (nativeTrace S epochOf rho hn).label k >>= fun c => match c with
      | .ac _ => none
      | .fg l => some l
    post := fun k => (((nativeTrace S epochOf rho hn).post k).fg.toStore,
      ((nativeTrace S epochOf rho hn).post k).record)
    awake := (nativeTrace S epochOf rho hn).awake
    observationHorizon := some rho.horizon } := by rfl

theorem nativeTrace_at {i j : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    {tc : Time × Cut (goldilocksNode (S.params (pubOf E) hn))}
    (he : rho.events[i]? = some e) (hc : (timedCutsAt S epochOf rho hn e.node i)[j]? = some tc) :
    let k := nativeCutMap S epochOf rho hn i + j
    (nativeTrace S epochOf rho hn).node k = rho.ownKey e.node ∧
      (nativeTrace S epochOf rho hn).time k = tc.1 ∧
      (nativeTrace S epochOf rho hn).event k = Nat.pair i
          (nativeSegmentStart S epochOf rho hn i j) ∧
      (nativeTrace S epochOf rho hn).pos k = j - nativeSegmentStart S epochOf rho hn i j ∧
      (nativeTrace S epochOf rho hn).label k = some tc.2 ∧
      (nativeTrace S epochOf rho hn).post k = timedMicroState S epochOf rho hn e.node i
          (j + 1) := by
  have ha := nativeAddress_at S epochOf rho hn he (List.getElem?_eq_some_iff.mp hc).1
  simp [nativeTrace, ha, he, hc]

theorem nativeACTrace_callAt (y : Fin (Fintype.card V)) (k : Nat)
    (l : ACLabel (goldilocksNode (S.params (pubOf E) hn))) :
    (nativeACTrace S epochOf rho hn).CallAt y k l ↔ (nativeTrace S epochOf rho hn).CallAt y k
        (.ac l) := by
  simp only [Trace.CallAt, nativeACTrace]
  cases h : (nativeTrace S epochOf rho hn).label k with
  | none => simp
  | some c => cases c <;> simp

theorem nativeTrace_micro {i : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some e) (j : Nat)
    (hj : j ≤ (timedCutsAt S epochOf rho hn e.node i).length)
    (hstart : ∀ y, (nativeTrace S epochOf rho hn).state y (nativeCutMap S epochOf rho hn i) =
      (stateAt S epochOf rho hn (rho.key y) i).node) :
    ∀ y, (nativeTrace S epochOf rho hn).state y (nativeCutMap S epochOf rho hn i + j) =
      if e.node = rho.key y then timedMicroState S epochOf rho hn (rho.key y) i j
      else (stateAt S epochOf rho hn (rho.key y) i).node := by
  classical
  induction j with
  | zero =>
    intro y
    rw [Nat.add_zero, hstart, timedMicroState_zero]
    split <;> rfl
  | succ j ih =>
    have hlt : j < (timedCutsAt S epochOf rho hn e.node i).length := by omega
    have hc : (timedCutsAt S epochOf rho hn e.node i)[j]? =
        some (timedCutsAt S epochOf rho hn e.node i)[j] := List.getElem?_eq_some_iff.mpr ⟨hlt, rfl⟩
    have ht := nativeTrace_at S epochOf rho hn he hc
    intro y
    rw [Nat.add_succ, Trace.state, ht.1, ht.2.2.2.2.1]
    by_cases hy : e.node = rho.key y
    · have hkey : rho.ownKey e.node = y := by rw [hy]; exact rho.key.symm_apply_apply y
      rw [ite_eq_left ⟨hkey, by simp⟩, ht.2.2.2.2.2, ite_eq_left hy, ← hy]
    · have hkey : rho.ownKey e.node ≠ y := by
        intro h
        apply hy
        rw [← h]
        exact (rho.key.apply_symm_apply e.node).symm
      rw [ite_eq_right (by simp [hkey]), ih (by omega), ite_eq_right hy, ite_eq_right hy]

/-- At an event boundary the flattened trace agrees with every actual node,
including nodes not addressed by that event. -/
theorem nativeTrace_state_boundary (i : Nat) (y : Fin (Fintype.card V)) :
    (nativeTrace S epochOf rho hn).state y (nativeCutMap S epochOf rho hn i) =
      (stateAt S epochOf rho hn (rho.key y) i).node := by
  classical
  induction i generalizing y with
  | zero => rw [nativeCutMap_zero, Trace.state]; rfl
  | succ i ih =>
    cases he : rho.events[i]? with
    | none =>
      have hempty := timedCutsAt_none S epochOf rho hn (rho.key y) he
      rw [nativeCutMap_succ]
      simp only [nativeEventAddresses, he, List.length_nil, Nat.add_zero]
      have hend := timedMicroState_end S epochOf rho hn (rho.key y) i
      rw [hempty, List.length_nil, timedMicroState_zero] at hend
      exact (ih y).trans hend
    | some e =>
      have hstart : ∀ z, (nativeTrace S epochOf rho hn).state z (nativeCutMap S epochOf rho hn i) =
          (stateAt S epochOf rho hn (rho.key z) i).node := by
        intro z
        exact ih z
      have hm := nativeTrace_micro S epochOf rho hn he
        (timedCutsAt S epochOf rho hn e.node i).length (by rfl) hstart y
      rw [nativeCutMap_succ]
      simp only [nativeEventAddresses, he, List.length_map, List.length_range]
      rw [hm]
      by_cases hy : e.node = rho.key y
      · rw [ite_eq_left hy, ← hy, timedMicroState_end]
      · rw [ite_eq_right hy]
        have hempty : timedCutsAt S epochOf rho hn (rho.key y) i = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro tc htc
          exact hy (timedCutsAt_node S epochOf rho hn he htc)
        have hend := timedMicroState_end S epochOf rho hn (rho.key y) i
        rwa [hempty, List.length_nil, timedMicroState_zero] at hend

theorem nativeTrace_state_at {i j : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some e) (hj : j ≤ (timedCutsAt S epochOf rho hn e.node i).length) :
    (nativeTrace S epochOf rho hn).state (rho.ownKey e.node) (nativeCutMap S epochOf rho hn i + j) =
      timedMicroState S epochOf rho hn e.node i j := by
  have h := nativeTrace_micro S epochOf rho hn he j hj
    (nativeTrace_state_boundary S epochOf rho hn i) (rho.ownKey e.node)
  simpa only [show rho.key (rho.ownKey e.node) = e.node from rho.key.apply_symm_apply e.node,
    ite_true] using h

theorem nativeTrace_origin {k : Nat} {c : Cut (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (nativeTrace S epochOf rho hn).label k = some c) :
    ∃ i j e, rho.events[i]? = some e ∧
      (timedCutsAt S epochOf rho hn e.node i)[j]? = some
          ((nativeTrace S epochOf rho hn).time k, c) ∧
      k = nativeCutMap S epochOf rho hn i + j ∧ (nativeTrace S epochOf rho hn).node k =
          rho.ownKey e.node := by
  cases ha : (nativeAddresses S epochOf rho hn rho.events.length)[k]? with
  | none => simp [nativeTrace, ha] at hc
  | some a =>
    obtain ⟨i, j⟩ := a
    obtain ⟨e, he, _, hk, hj⟩ := nativeAddress_origin S epochOf rho hn ha
    have hg : (timedCutsAt S epochOf rho hn e.node i)[j]? =
        some (timedCutsAt S epochOf rho hn e.node i)[j] := List.getElem?_eq_some_iff.mpr ⟨hj, rfl⟩
    have ht := nativeTrace_at S epochOf rho hn he hg
    subst k
    rw [ht.2.2.2.2.1, Option.some.injEq] at hc
    exact ⟨i, j, e, he, by rw [ht.2.1, ← hc]; exact hg, rfl, ht.1⟩

/-- Projecting the native history onto AC labels preserves the AC pre-state;
registry-sensitive FG steps are stutters for votes and locks. -/
theorem nativeACTrace_state (y : Fin (Fintype.card V)) (k : Nat) :
    (nativeACTrace S epochOf rho hn).state y k = ((nativeTrace S epochOf rho hn).state y k).ac := by
  classical
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Trace.state, Trace.state]
    cases hc : (nativeTrace S epochOf rho hn).label k with
    | none => simpa [nativeACTrace, hc] using ih
    | some c =>
      by_cases hy : (nativeTrace S epochOf rho hn).node k = y
      · obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hc
        have ht := nativeTrace_at S epochOf rho hn he hg
        cases c with
        | ac l => simp [nativeACTrace, hc, hy]
        | fg l =>
          suffices h : ((nativeTrace S epochOf rho hn).state y k).ac =
              ((nativeTrace S epochOf rho hn).post k).ac by
            simpa [nativeACTrace, hc, hy] using ih.trans h
          rw [← hy, hnode, hk, nativeTrace_state_at S epochOf rho hn he
            (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hg).1), ht.2.2.2.2.2,
            timedMicroState_fg_ac S epochOf rho hn e.node i j _ l hg]
      · simpa [nativeACTrace, hy] using ih

theorem nativeACTrace_state_at {i j : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some e) (hj : j ≤ (timedCutsAt S epochOf rho hn e.node i).length) :
    (nativeACTrace S epochOf rho hn).state (rho.ownKey e.node)
        (nativeCutMap S epochOf rho hn i + j) =
      (timedMicroState S epochOf rho hn e.node i j).ac := by
  rw [nativeACTrace_state, nativeTrace_state_at S epochOf rho hn he hj]

theorem nativeFGTrace_callAt (y : Fin (Fintype.card V)) (k : Nat)
    (l : FGLabel (S.params (pubOf E) hn).toParams (AC.Payload (Fintype.card V))) :
    (nativeFGTrace S epochOf rho hn).CallAt y k l ↔ (nativeTrace S epochOf rho hn).CallAt y k
        (.fg l) := by
  simp only [Trace.CallAt, nativeFGTrace]
  cases h : (nativeTrace S epochOf rho hn).label k with
  | none => simp
  | some c => cases c <;> simp

theorem nativeFGTrace_state (y : Fin (Fintype.card V)) (k : Nat) :
    (nativeFGTrace S epochOf rho hn).state y k =
      (((nativeTrace S epochOf rho hn).state y k).fg.toStore,
        ((nativeTrace S epochOf rho hn).state y k).record) := by
  classical
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Trace.state, Trace.state]
    cases hc : (nativeTrace S epochOf rho hn).label k with
    | none => simpa [nativeFGTrace, hc] using ih
    | some c =>
      by_cases hy : (nativeTrace S epochOf rho hn).node k = y
      · obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hc
        have ht := nativeTrace_at S epochOf rho hn he hg
        cases c with
        | fg l => simp [nativeFGTrace, hc, hy]
        | ac l =>
          suffices h : (((nativeTrace S epochOf rho hn).state y k).fg.toStore,
                ((nativeTrace S epochOf rho hn).state y k).record) =
              (((nativeTrace S epochOf rho hn).post k).fg.toStore,
                ((nativeTrace S epochOf rho hn).post k).record) by
            simpa [nativeFGTrace, hc, hy] using ih.trans h
          rw [← hy, hnode, hk, nativeTrace_state_at S epochOf rho hn he
            (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hg).1), ht.2.2.2.2.2,
            timedMicroState_succ S epochOf rho hn e.node i j hg, Node.cutPost_ac]
      · simpa [nativeFGTrace, hy] using ih

theorem nativeACTrace_exec {k : Nat}
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (nativeACTrace S epochOf rho hn).label k = some l) :
    (goldilocksNode (S.params (pubOf E) hn)).step (nativeACTrace S epochOf rho hn |>.node k)
      ((nativeACTrace S epochOf rho hn).state ((nativeACTrace S epochOf rho hn).node k) k)
      l.frame ((nativeACTrace S epochOf rho hn).time k) l.call =
        ((nativeACTrace S epochOf rho hn).post k, l.emits) := by
  have hcall := (nativeACTrace_callAt S epochOf rho hn _ k l).mp ⟨rfl, hc⟩
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hcall.2
  have ht := nativeTrace_at S epochOf rho hn he hg
  have hs := timedMicroState_ac S epochOf rho hn e.node i j _ l hg
  have hl := (timedMicroState_ac_law S epochOf rho hn e.node i j _ l hg).2
  change _ = (((nativeTrace S epochOf rho hn).post k).ac, l.emits)
  rw [nativeACTrace_state]
  change (goldilocksNode (S.params (pubOf E) hn)).step ((nativeTrace S epochOf rho hn).node k)
    (((nativeTrace S epochOf rho hn).state ((nativeTrace S epochOf rho hn).node k) k).ac)
    l.frame ((nativeTrace S epochOf rho hn).time k) l.call = _
  rw [hnode, hk, nativeTrace_state_at S epochOf rho hn he
    (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hg).1), ht.2.2.2.2.2]
  rw [hk] at hs hl
  exact Prod.ext hs.symm hl

theorem nativeTrace_time_event (hv : rho.ExecutionValid) {k : Nat}
    {c : Cut (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (nativeTrace S epochOf rho hn).label k = some c) :
    ∃ i j e, rho.events[i]? = some e ∧ k = nativeCutMap S epochOf rho hn i + j ∧
      (nativeTrace S epochOf rho hn).time k = e.time ∧
      (nativeTrace S epochOf rho hn).node k = rho.ownKey e.node ∧
      (timedCutsAt S epochOf rho hn e.node i)[j]? = some (e.time, c) := by
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hc
  have ht : (nativeTrace S epochOf rho hn).time k = e.time :=
    timedCutsAt_clock S epochOf rho hn hv he rfl (List.mem_of_getElem? hg)
  exact ⟨i, j, e, he, hk, ht, hnode, by rwa [ht] at hg⟩

theorem nativeTrace_awake_of_call (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat}
    {c : Cut (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (nativeTrace S epochOf rho hn).CallAt y k c) :
    (nativeTrace S epochOf rho hn).awake y ((nativeTrace S epochOf rho hn).time k) := by
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hc.2
  have hkey : rho.key y = e.node := by
    rw [← hc.1, hnode]
    exact rho.key.apply_symm_apply e.node
  change E.awake (rho.key y) _ = true ∧ _
  rw [hkey]
  exact ⟨timedCutsAt_awake S epochOf rho hn hv (List.mem_of_getElem? hg),
    timedCutsAt_time_bounds S epochOf rho hn hv (List.mem_of_getElem? hg)⟩

theorem nativeTrace_time_none {k : Nat}
    (hc : (nativeTrace S epochOf rho hn).label k = none) :
    (nativeTrace S epochOf rho hn).time k = rho.horizon + 1 := by
  cases ha : (nativeAddresses S epochOf rho hn rho.events.length)[k]? with
  | none => simp [nativeTrace, ha]
  | some a =>
    obtain ⟨i, j⟩ := a
    obtain ⟨e, he, _, hk, hj⟩ := nativeAddress_origin S epochOf rho hn ha
    have hg : (timedCutsAt S epochOf rho hn e.node i)[j]? =
        some (timedCutsAt S epochOf rho hn e.node i)[j] := List.getElem?_eq_some_iff.mpr ⟨hj, rfl⟩
    have ht := nativeTrace_at S epochOf rho hn he hg
    rw [hk, ht.2.2.2.2.1] at hc
    contradiction

theorem nativeTrace_time_nonneg (hv : rho.ExecutionValid) (k : Nat) :
    0 ≤ (nativeTrace S epochOf rho hn).time k := by
  cases hc : (nativeTrace S epochOf rho hn).label k with
  | none =>
    rw [nativeTrace_time_none S epochOf rho hn hc]
    exact hv.horizon_nonneg.trans (le_add_of_nonneg_right (by decide))
  | some c =>
    obtain ⟨i, j, e, he, hg, _, _⟩ := nativeTrace_origin S epochOf rho hn hc
    exact (timedCutsAt_time_bounds S epochOf rho hn hv (List.mem_of_getElem? hg)).1

/-- Native micro-cut order preserves the engine's time order. -/
theorem nativeTrace_time_mono (hv : rho.ExecutionValid) :
    Monotone (nativeTrace S epochOf rho hn).time := by
  intro k l hkl
  cases hl : (nativeTrace S epochOf rho hn).label l with
  | none =>
    rw [nativeTrace_time_none S epochOf rho hn hl]
    cases hk : (nativeTrace S epochOf rho hn).label k with
    | none => rw [nativeTrace_time_none S epochOf rho hn hk]
    | some c =>
      obtain ⟨i, j, e, he, hg, _, _⟩ := nativeTrace_origin S epochOf rho hn hk
      exact (timedCutsAt_time_bounds S epochOf rho hn hv (List.mem_of_getElem? hg)).2.trans
        (le_add_of_nonneg_right (by decide))
  | some d =>
    obtain ⟨j, q, f, hf, hfl, hlidx, _⟩ := nativeTrace_origin S epochOf rho hn hl
    have hlen : l < (nativeAddresses S epochOf rho hn rho.events.length).length := by
      rw [hlidx]
      exact (List.getElem?_eq_some_iff.mp
        (nativeAddress_at S epochOf rho hn hf (List.getElem?_eq_some_iff.mp hfl).1)).1
    have hex : ∃ a, (nativeAddresses S epochOf rho hn rho.events.length)[k]? = some a :=
      ⟨_, List.getElem?_eq_getElem (hkl.trans_lt hlen)⟩
    obtain ⟨⟨i, p⟩, ha⟩ := hex
    obtain ⟨e, he, _, hki, hp⟩ := nativeAddress_origin S epochOf rho hn ha
    have hg : (timedCutsAt S epochOf rho hn e.node i)[p]? =
        some (timedCutsAt S epochOf rho hn e.node i)[p] :=
      List.getElem?_eq_some_iff.mpr ⟨hp, rfl⟩
    have ht := nativeTrace_at S epochOf rho hn he hg
    have hij : i ≤ j := by
      by_contra! hji
      have hq : q < (nativeEventAddresses S epochOf rho hn j).length := by
        simpa only [nativeEventAddresses, hf, List.length_map, List.length_range] using
          (List.getElem?_eq_some_iff.mp hfl).1
      have hlt := nativeIndex_lt S epochOf rho hn (l := p) hji hq
      omega
    have hkt : (nativeTrace S epochOf rho hn).time k = e.time := by
      rw [hki, ht.2.1]
      exact timedCutsAt_clock S epochOf rho hn hv he rfl (List.mem_of_getElem? hg)
    have hlt : (nativeTrace S epochOf rho hn).time l = f.time :=
      timedCutsAt_clock S epochOf rho hn hv hf rfl (List.mem_of_getElem? hfl)
    rw [hkt, hlt]
    rcases hij.lt_or_eq with hij | rfl
    · exact (Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt rho hv he hf hij).elim
        le_of_lt (fun h => h.1.le)
    · cases he.symm.trans hf
      exact le_rfl

/-- Each projected call satisfies the native dynasty FG execution law. -/
theorem nativeFGTrace_exec {k : Nat}
    {l : FGLabel (S.params (pubOf E) hn).toParams (AC.Payload (Fintype.card V))}
    (hc : (nativeFGTrace S epochOf rho hn).label k = some l) :
    FGLabel.StepWith (OnBlockLaw.dynasty (canonicalRegistry (Fintype.card V) epochOf)
      (AsChainShape.encodeAC (sp := S.params (pubOf E) hn)))
          ((nativeFGTrace S epochOf rho hn).node k)
      ((nativeFGTrace S epochOf rho hn).state ((nativeFGTrace S epochOf rho hn).node k) k) l
      ((nativeFGTrace S epochOf rho hn).post k) := by
  have hcall := (nativeFGTrace_callAt S epochOf rho hn _ k l).mp ⟨rfl, hc⟩
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hcall.2
  have ht := nativeTrace_at S epochOf rho hn he hg
  have hl := timedMicroState_fg_law S epochOf rho hn e.node i j _ l hg
  change FGLabel.StepWith _ _ _ l
    (((nativeTrace S epochOf rho hn).post k).fg.toStore,
        ((nativeTrace S epochOf rho hn).post k).record)
  rw [nativeFGTrace_state]
  change FGLabel.StepWith _ ((nativeTrace S epochOf rho hn).node k)
    ((((nativeTrace S epochOf rho hn).state ((nativeTrace S epochOf rho hn).node k) k).fg.toStore,
      ((nativeTrace S epochOf rho hn).state ((nativeTrace S epochOf rho hn).node k) k).record)) l _
  rw [hnode, hk, nativeTrace_state_at S epochOf rho hn he
    (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hg).1), ht.2.2.2.2.2]
  exact hl

end Consensus.Goldilocks.Dynasty.Simulation
end
