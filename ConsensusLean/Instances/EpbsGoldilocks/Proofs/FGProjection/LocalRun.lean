module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Trace
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Growing
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Model
public import ConsensusLean.Spec.Model.Conditions
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.TreeFrom
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Run
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant

public section

/-! # The FG laws of an ePBS run trace

The fields of `Growing.FGLocalRun` for the run trace of an ePBS run (`RunCuts.runTrace`), at the
honesty horizon of the run's validators (`honestAt`: the keys whose validator is not compromised
by the time), cut by cut. -/

namespace Consensus.EpbsGoldilocks.FGProjection.RunCuts

open Goldilocks Model Consensus.EpbsGoldilocks.Family Calls

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}
  (rho : Model.Run (epbsFamily ep) E) (hn : 0 < (pubOf E).n)

/-- The keys honest at time `t`: those whose validator is not compromised by `t`. -/
def honestAt (t : Time) : Set (Fin (Fintype.card V)) := {k | rho.key k ∉ rho.faultyAt t}

omit [DecidableEq V] in
theorem mem_honestAt {t : Time} {k : Fin (Fintype.card V)} :
    k ∈ honestAt rho t ↔ rho.key k ∉ rho.faultyAt t := Iff.rfl

omit [DecidableEq V] in
/-- Compromise is permanent. -/
theorem honestAt_antitone : Antitone (honestAt rho) := fun _ _ h _ hk hf =>
  hk (rho.faultyAt_mono h hf)

/-- The FG projection's state is the `(Σ, Λ)` part of the run trace's state. -/
theorem projFG_state (y : Fin (Fintype.card V)) (i : Nat) :
    (runTrace rho hn).projFG.state y i =
      (((runTrace rho hn).state y i).fg, ((runTrace rho hn).state y i).record) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    erw [Trace.state.eq_2, Trace.state.eq_2]
    rcases hc : (cuts rho hn)[i]? with _ | c
    · have hl : (runTrace rho hn).label i = none := label_none hc
      have hl' : (runTrace rho hn).projFG.label i = none := by
        simp [RunTrace.projFG, hl]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hl'])),
        ite_eq_right_of_eq_false _ _ (eq_false (by simp [hl])), ih]
    · have hl : (runTrace rho hn).label i = some (.fg c.2.2) := label_of hc
      have hl' : (runTrace rho hn).projFG.label i = some c.2.2 := by
        simp only [RunTrace.projFG, hl, Option.bind_some, RunTrace.fgLabel]
        rfl
      by_cases hy : (runTrace rho hn).node i = y
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hy, by rw [hl']; exact Option.some_ne_none _⟩),
          ite_eq_left_of_eq_true _ _ (eq_true ⟨hy, by rw [hl]; exact Option.some_ne_none _⟩)]
        rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hy h.1)),
          ite_eq_right_of_eq_false _ _ (eq_false (fun h => hy h.1)), ih]

/-- **Init.** Every node starts from the initial FG state and the empty record. -/
theorem fg_init (y : Fin (Fintype.card V)) :
    (runTrace rho hn).projFG.init y =
      (Store.init (epbsAC (sp ep E hn)).genesisPayload, FG.Record.empty) := by
  change (((runTrace rho hn).init y).fg, ((runTrace rho hn).init y).record) = _
  rw [init_eq]
  rfl

/-- **Execution.** Every cut executes its FG call on the node's pre-state. -/
theorem fg_exec (i : Nat) (ℓ : FGLabel (sp ep E hn).toParams (epbsAC (sp ep E hn)).Payload)
    (hl : (runTrace rho hn).projFG.label i = some ℓ) :
    FGLabel.Step ((runTrace rho hn).projFG.node i)
      ((runTrace rho hn).projFG.state ((runTrace rho hn).projFG.node i) i) ℓ
      ((runTrace rho hn).projFG.post i) := by
  rcases hc : (cuts rho hn)[i]? with _ | c
  · simp [RunTrace.projFG, label_none hc] at hl
  obtain ⟨he, hj, hi, hℓ⟩ := cuts_inv rho hn hc
  have hl' : ℓ = c.2.2 := by
    simp only [RunTrace.projFG, label_of hc, Option.bind_some, RunTrace.fgLabel] at hl
    exact (Option.some.inj hl).symm
  obtain ⟨e, j, ℓ'⟩ := c
  dsimp only at he hj hi hℓ hl'
  subst hl' hℓ hi
  obtain ⟨ev, hev⟩ : ∃ ev, rho.events[e]? = some ev :=
    ⟨rho.events[e], List.getElem?_eq_getElem he⟩
  have hnode : (runTrace rho hn).projFG.node (offs rho hn e + j) =
      rho.ownKey (evNode rho hn e) := node_of hc
  have hpost : (runTrace rho hn).projFG.post (offs rho hn e + j) =
      fgFold (key' hn (rho.stateBefore e (evNode rho hn e)).st)
        (fgState hn (rho.stateBefore e (evNode rho hn e)).st)
        ((calls rho hn e).take (j + 1)) := post_of hc
  have h0 : ∀ y, (runTrace rho hn).projFG.state y (offs rho hn e) =
      fgState hn (rho.stateBefore e (rho.key y)).st := fun y => state_offs rho hn he.le y
  rw [hnode, hpost, state_within rho hn he h0 hj.le,
    ite_eq_left_of_eq_true _ _ (eq_true (show rho.key (rho.ownKey (evNode rho hn e)) =
      evNode rho hn e from rho.key.apply_symm_apply _))]
  have hch := (event_fgChain rho hn (rho.stateBefore e) ev).1
  rw [← calls_of rho hn hev, ← evNode_of rho hn hev] at hch
  have hk : key' hn (rho.stateBefore e (evNode rho hn e)).st = rho.ownKey (evNode rho hn e) := by
    erw [key'_eq]; exact key_stateBefore rho hn e _
  rw [hk] at hch
  rw [hk]
  exact hch.step_at (List.getElem?_eq_getElem hj)


/-! ## Time -/

theorem evTime_le_horizon (hv : rho.ExecutionValid) (e : Nat) : evTime rho e ≤ rho.horizon := by
  rcases he : rho.events[e]? with _ | ev
  · rw [evTime_none he]
  · rw [evTime_of he]
    exact (hv.in_horizon ev (List.mem_of_getElem? he)).2

theorem evTime_nonneg (hv : rho.ExecutionValid) (e : Nat) : 0 ≤ evTime rho e := by
  rcases he : rho.events[e]? with _ | ev
  · rw [evTime_none he]; exact hv.horizon_nonneg
  · rw [evTime_of he]
    exact (hv.in_horizon ev (List.mem_of_getElem? he)).1

theorem evTime_mono (hv : rho.ExecutionValid) {e e' : Nat} (h : e ≤ e') :
    evTime rho e ≤ evTime rho e' := by
  rcases he' : rho.events[e']? with _ | ev'
  · rw [evTime_none he']; exact evTime_le_horizon rho hv e
  rcases Nat.lt_or_eq_of_le h with h | rfl
  · have hl' := (List.getElem?_eq_some_iff.mp he').1
    obtain ⟨ev, he⟩ : ∃ ev, rho.events[e]? = some ev :=
      ⟨rho.events[e], List.getElem?_eq_getElem (by omega)⟩
    rw [evTime_of he, evTime_of he']
    have hk := List.pairwise_iff_getElem.mp hv.sorted e e' (by omega) hl' h
    rw [(List.getElem?_eq_some_iff.mp he).2, (List.getElem?_eq_some_iff.mp he').2] at hk
    rcases hk with hk | ⟨hk, -⟩
    · exact hk.le
    · exact hk.le
  · exact le_rfl

/-- The events of cuts are in cut order. -/
theorem cut_event_mono {i i' : Nat} (h : i ≤ i') {c c' : Nat × Nat × Label ep (pubOf E) hn}
    (hc : (cuts rho hn)[i]? = some c) (hc' : (cuts rho hn)[i']? = some c') : c.1 ≤ c'.1 := by
  obtain ⟨-, hj, hi, -⟩ := cuts_inv rho hn hc
  obtain ⟨-, hj', hi', -⟩ := cuts_inv rho hn hc'
  by_contra hlt
  have h1 := offs_mono rho hn (show c'.1 + 1 ≤ c.1 by omega)
  rw [offs_succ] at h1
  omega

/-- **Time.** Cuts are at times from `0` on. -/
theorem fg_time_nonneg (hv : rho.ExecutionValid) (i : Nat) :
    0 ≤ (runTrace rho hn).projFG.time i := by
  change 0 ≤ (runTrace rho hn).time i
  rcases hc : (cuts rho hn)[i]? with _ | c
  · rw [time_none hc]; exact hv.horizon_nonneg
  · rw [time_of hc]; exact evTime_nonneg rho hv _

/-- **Time.** The cut order is by time. -/
theorem fg_time_mono (hv : rho.ExecutionValid) : Monotone (runTrace rho hn).projFG.time := by
  intro i i' h
  change (runTrace rho hn).time i ≤ (runTrace rho hn).time i'
  rcases hc' : (cuts rho hn)[i']? with _ | c'
  · rw [time_none hc']
    rcases hc : (cuts rho hn)[i]? with _ | c
    · rw [time_none hc]
    · rw [time_of hc]; exact evTime_le_horizon rho hv _
  · rcases hc : (cuts rho hn)[i]? with _ | c
    · have := (List.getElem?_eq_none_iff.mp hc)
      have := (List.getElem?_eq_some_iff.mp hc').1
      omega
    · rw [time_of hc, time_of hc']
      exact evTime_mono rho hv (cut_event_mono rho hn h hc hc')

/-! ## The honest trees -/

/-- **Tree.** Every block a node holds while honest is a block of the honest trees. -/
theorem fg_tree_subset (y : Fin (Fintype.card V)) (i : Nat) (t : Time) (ht : 0 ≤ t)
    (hk : ∀ k < i, (runTrace rho hn).projFG.time k ≤ t) (hy : y ∈ honestAt rho t) :
    ((runTrace rho hn).projFG.store y i).tree ⊆
      (runTrace rho hn).HonestBlocksAt (honestAt rho) := by
  intro B hB
  refine ⟨y, i, t, ht, hk, hy, ?_⟩
  have h := congrArg Prod.fst (projFG_state rho hn y i)
  change B ∈ ((runTrace rho hn).projFG.state y i).1.tree at hB
  rw [h] at hB
  exact hB


/-! ## Signing -/

/-- **Public signing.** A node signs only at public times. -/
theorem fg_attest_public (y : Fin (Fintype.card V)) (i : Nat)
    (src : NodeBlock (sp ep E hn).toParams (epbsAC (sp ep E hn)).Payload)
    (signed : Option (FG.Att (sp ep E hn).toParams.n))
    (h : (runTrace rho hn).projFG.CallAt y i (.attest src signed)) :
    (sp ep E hn).toParams.IsPublic ((runTrace rho hn).projFG.time i) := by
  obtain ⟨-, hl⟩ := h
  rcases hc : (cuts rho hn)[i]? with _ | c
  · simp [RunTrace.projFG, label_none hc] at hl
  obtain ⟨he, hj, -, hℓ⟩ := cuts_inv rho hn hc
  simp only [RunTrace.projFG, label_of hc, Option.bind_some, RunTrace.fgLabel] at hl
  have hm : FGLabel.attest src signed ∈ calls rho hn c.1 := by
    rw [← Option.some.inj hl, hℓ]; exact List.getElem_mem _
  obtain ⟨ev, hev⟩ : ∃ ev, rho.events[c.1]? = some ev :=
    ⟨rho.events[c.1], List.getElem?_eq_getElem he⟩
  change (sp ep E hn).toParams.IsPublic ((runTrace rho hn).time i)
  rw [time_of hc, evTime_of hev]
  rw [calls_of rho hn hev] at hm
  exact (eventCalls_attestPublic rho hn _ ev).of_mem hm


/-! ## Stores -/

/-- Every store of the trace is reachable. -/
theorem fg_reachable (y : Fin (Fintype.card V)) (i : Nat) :
    ((runTrace rho hn).projFG.store y i).Reachable (epbsAC (sp ep E hn)).genesisPayload :=
  Store.store_reachable_of_exec (H := Set.univ)
    ⟨fun y _ => fg_init rho hn y, fun i ℓ hl _ => fg_exec rho hn i ℓ hl⟩ (Set.mem_univ y) i

/-- A node's tree only grows along the trace. -/
theorem fg_tree_succ (y : Fin (Fintype.card V)) (i : Nat) :
    ((runTrace rho hn).projFG.store y i).tree ⊆
      ((runTrace rho hn).projFG.store y (i + 1)).tree := by
  have hr := fg_reachable rho hn y i
  change ((runTrace rho hn).projFG.state y i).1.tree ⊆
    ((runTrace rho hn).projFG.state y (i + 1)).1.tree
  erw [Trace.state.eq_2]
  split
  · rename_i hc
    obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.1 hc.2
    have hs := fg_exec rho hn i ℓ hℓ
    rw [hc.1] at hs
    cases ℓ with
    | block B acc =>
      rcases hs with ⟨-, hb, -⟩ | ⟨-, -, he⟩
      · rw [((Store.tree_grows _ _ _ _ hr).1 B _ hb)]
        exact Set.subset_insert _ _
      · rw [he]
    | attestation a =>
      rw [hs]
      exact ((Store.tree_grows _ _ _ _ hr).2 a).symm.subset
    | attest src signed =>
      rw [hs.1]
  · exact fun _ h => h

theorem fg_tree_mono (y : Fin (Fintype.card V)) {i j : Nat} (h : i ≤ j) :
    ((runTrace rho hn).projFG.store y i).tree ⊆ ((runTrace rho hn).projFG.store y j).tree := by
  induction h with
  | refl => exact fun _ h => h
  | step _ ih => exact ih.trans (fg_tree_succ rho hn y _)

/-- Past the last cut the trace stutters. -/
theorem fg_state_after (y : Fin (Fintype.card V)) {i : Nat}
    (hi : offs rho hn rho.events.length ≤ i) :
    (runTrace rho hn).projFG.state y i =
      (runTrace rho hn).projFG.state y (offs rho hn rho.events.length) := by
  induction hi with
  | refl => rfl
  | @step k hk ih =>
    erw [Trace.state.eq_2]
    have hc : (cuts rho hn)[k]? = none := List.getElem?_eq_none_iff.mpr (by
      rw [cuts_length]; exact hk)
    rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h.2 (by
      simp [RunTrace.projFG, label_none hc]))), ih]

/-- Every tree of the trace lies in the node's final engine tree. -/
theorem fg_tree_final (y : Fin (Fintype.card V)) (i : Nat) :
    ((runTrace rho hn).projFG.store y i).tree ⊆
      (rho.stateBefore rho.events.length (rho.key y)).st.node.fg.tree := by
  have hN := state_offs rho hn (le_refl rho.events.length) y
  intro B hB
  by_cases hi : i ≤ offs rho hn rho.events.length
  · have h := fg_tree_mono rho hn y hi hB
    change B ∈ ((runTrace rho hn).projFG.state y _).1.tree at h
    rw [hN] at h
    exact h
  · have h := fg_state_after rho hn y (i := i) (by omega)
    change B ∈ ((runTrace rho hn).projFG.state y i).1.tree at hB
    rw [h, hN] at hB
    exact hB

end Consensus.EpbsGoldilocks.FGProjection.RunCuts

end
