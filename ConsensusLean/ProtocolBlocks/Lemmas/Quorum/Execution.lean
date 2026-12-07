module
public import ConsensusLean.ProtocolBlocks.Lemmas.Quorum.Interface
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Invariants
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Live

public section

namespace Consensus.Goldilocks

/-- The stock transition and canonical quorum transition are the same function. -/
theorem stock_heightEvents (gp : FG.FGParams) :
    gp.heightEvents = @FG.QuorumStep.heightEvents gp.n (QuorumModel.stock gp).Q
      (Classical.decPred _) gp.δt := by
  funext s
  have hQ : (QuorumModel.stock gp).Q = fun S => gp.q ≤ S.card := by
    funext S
    exact propext (QuorumModel.stock_quorum gp S)
  simpa only [hQ] using gp.heightEvents_quorumStep s

/-- A concrete FG execution, retaining its full state and block while exposing the
quorum-parametric counted step. The family index is the pre-step configuration. -/
structure FGExecution {ι : Type} (gp : FG.FGParams) (K : QuorumFamily ι gp.n) where
  State : Type
  Block : Type
  view : State → FG.ChainState gp.n
  block : Block → FG.FGBlock gp.n
  index : State → ι
  initial : State
  step : State → Block → Option State
  initial_view : view initial = FG.ChainState.init gp
  step_sound : ∀ s B t, step s B = some t →
    (view s).s < (block B).slot ∧
    (∀ a ∈ (block B).atts, a.WellFormed ∧ (view s).validAtt a) ∧
    view t = @FG.QuorumStep.heightEvents gp.n (K.model (index s)).Q
      (Classical.decPred _) gp.δt
      { (block B).atts.foldl FG.ChainState.processAtt { view s with s := (block B).slot }
        with L := (block B).root }
  step_complete : ∀ s B, (view s).s < (block B).slot →
    (∀ a ∈ (block B).atts, a.WellFormed ∧ (view s).validAtt a) →
    ∃ t, step s B = some t
  index_stable : ∀ s B t, step s B = some t →
    (view t).h = (view s).h → index t = index s

namespace FGExecution

variable {ι : Type} {gp : FG.FGParams} {K : QuorumFamily ι gp.n} (E : FGExecution gp K)

/-- Replay is the actual concrete step fold, not an independent interface field. -/
def replay (blocks : List E.Block) : Option E.State :=
  blocks.foldl (fun acc B => acc.bind (fun s => E.step s B)) (some E.initial)

theorem replay_nil : E.replay [] = some E.initial := by rfl

theorem replay_append (c : List E.Block) (B : E.Block) :
    E.replay (c ++ [B]) = (E.replay c).bind (fun s => E.step s B) := by
  simp only [replay, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Induction keeps the complete state, including fork-local snapshot identities. -/
theorem replay_induction {P : List E.Block → E.State → Prop}
    (init : P [] E.initial)
    (step : ∀ c s B t, E.replay c = some s → P c s → E.step s B = some t →
      P (c ++ [B]) t)
    {c : List E.Block} {s : E.State} (h : E.replay c = some s) : P c s := by
  induction c using List.reverseRecOn generalizing s with
  | nil => cases h; exact init
  | append_singleton c B ih =>
    rw [E.replay_append, Option.bind_eq_some_iff] at h
    obtain ⟨s₀, hs, ht⟩ := h
    exact step c s₀ B s hs (ih hs) ht

/-- Every successful concrete replay satisfies the quorum-independent FG invariants. -/
theorem invariant {c : List E.Block} {s : E.State} (h : E.replay c = some s) :
    FG.QuorumStep.Invariant gp (E.view s) := by
  classical
  refine E.replay_induction (P := fun _ s => FG.QuorumStep.Invariant gp (E.view s)) ?_ ?_ h
  · rw [E.initial_view]
    exact FG.QuorumStep.invariant_init gp
  · intro c s B t _ ih ht
    exact FG.QuorumStep.invariant_step gp (K.model (E.index s)).Q ih
      (E.step_sound s B t ht).2.2.symm

/-- Concrete execution inherits the quorum-independent entry geometry. -/
theorem step_ThSlot {s t : E.State} {B : E.Block} (ht : E.step s B = some t) :
    ((E.view t).h = (E.view s).h ∧ (E.view t).ThSlot = (E.view s).ThSlot ∧
      (E.view t).Th = (E.view s).Th) ∨
    ((E.view t).h = (E.view s).h + 1 ∧ (E.view t).ThSlot = (E.block B).slot ∧
      (E.view t).Th = (E.block B).root) := by
  classical
  rw [(E.step_sound _ _ _ ht).2.2]
  obtain ⟨f, p, q, he⟩ := FG.ChainState.foldl_processAtt_eq
    { E.view s with s := (E.block B).slot } (E.block B).atts
  rw [he]
  exact FG.QuorumStep.heightEvents_ThSlot (K.model (E.index s)).Q gp.δt _

/-- A mature counted progress quorum crosses under the pre-step family's test. -/
theorem cross_of_progress {s t : E.State} {B : E.Block} (ht : E.step s B = some t)
    (hq : (K.model (E.index s)).Q
      ((E.block B).atts.foldl FG.ChainState.processAtt
        { E.view s with s := (E.block B).slot }).prog)
    (hage : (E.view s).ThSlot + gp.δt ≤ (E.block B).slot) :
    (E.view t).h = (E.view s).h + 1 := by
  classical
  rw [(E.step_sound _ _ _ ht).2.2]
  obtain ⟨f, p, q, he⟩ := FG.ChainState.foldl_processAtt_eq
    { E.view s with s := (E.block B).slot } (E.block B).atts
  rw [he] at hq ⊢
  exact FG.QuorumStep.cross_of_progress (K.model (E.index s)).Q gp.δt _ hq hage

/-- The predecessor finalization forced by an early crossing is quorum-independent. -/
theorem early_cross_justifies {s t : E.State} {B : E.Block} (ht : E.step s B = some t)
    (hh : (E.view t).h = (E.view s).h + 1)
    (hs : (E.block B).slot < (E.view s).ThSlot + gp.δt) :
    (E.view t).hj = (E.view s).h ∧
      ((E.view s).previousHeightJustified → (E.view t).hF = (E.view s).hj) := by
  classical
  have he := (E.step_sound _ _ _ ht).2.2
  obtain ⟨f, p, q, hf⟩ := FG.ChainState.foldl_processAtt_eq
    { E.view s with s := (E.block B).slot } (E.block B).atts
  rw [hf] at he
  have hj : (E.view t).hj = (E.view s).h := by
    by_contra hn
    have hm := FG.QuorumStep.timeout_slot (K.model (E.index s)).Q gp.δt _
      (by rw [← he]; exact hh) (by rw [← he]; exact hn)
    exact (Nat.not_le.2 hs) hm
  refine ⟨hj, fun hb => ?_⟩
  rw [he]
  exact FG.QuorumStep.previousHeightJustified_justify_finalizes
    (K.model (E.index s)).Q gp.δt _ hb (by rw [← he]; exact hj)

/-- A target quorum and the necessary predecessor finality quorum justify on replay. -/
theorem justify_of_target {c : List E.Block} {s t : E.State} {B : E.Block}
    (hc : E.replay c = some s) (ht : E.step s B = some t)
    (hq : (K.model (E.index s)).Q
      ((E.block B).atts.foldl FG.ChainState.processAtt
        { E.view s with s := (E.block B).slot }).target)
    (hf : (E.view s).previousHeightJustified →
      ((E.view s).hj, (E.view s).J) ∈ (E.view s).pending →
      (K.model (E.index s)).Q
        (((E.block B).atts.foldl FG.ChainState.processAtt
          { E.view s with s := (E.block B).slot }).fin (E.view s).hj)) :
    (E.view t).hj = (E.view s).h ∧ (E.view t).J = (E.view s).Th ∧
      ((E.view s).previousHeightJustified → (E.view t).hF = (E.view s).hj) := by
  classical
  have hI := E.invariant hc
  have hsub := FG.ChainState.foldl_processAtt_target_subset
    { E.view s with s := (E.block B).slot } (E.block B).atts hI.target_subset
  rw [(E.step_sound _ _ _ ht).2.2]
  obtain ⟨f, p, q, he⟩ := FG.ChainState.foldl_processAtt_eq
    { E.view s with s := (E.block B).slot } (E.block B).atts
  rw [he] at hq hf hsub ⊢
  exact FG.QuorumStep.justify_of_target gp _ (K.model (E.index s)).Q
    ⟨hI.one_le_h, hI.hF_le_hj, hI.hj_lt_h, hI.J_eq, hI.F_eq, hI.length_le,
      hI.pairwise, hI.mem_pending, hI.getLast, hsub⟩ hq hf

end FGExecution

/-- Stock execution has one constant configuration. -/
noncomputable abbrev FGExecution.stock (gp : FG.FGParams) :
    FGExecution gp (QuorumFamily.stock Unit gp) where
  State := FG.ChainState gp.n
  Block := FG.FGBlock gp.n
  view := id
  block := id
  index _ := ()
  initial := FG.ChainState.init gp
  step := gp.stateTransition
  initial_view := rfl
  step_sound s B t h := by
    obtain ⟨ha, he⟩ := gp.stateTransition_eq_some.mp h
    refine ⟨ha.1, ha.2, ?_⟩
    rw [QuorumFamily.stock_model]
    exact he.symm.trans (congrFun (stock_heightEvents gp) _)
  step_complete s B hs ha := by
    exact ⟨_, gp.stateTransition_eq_some.mpr ⟨⟨hs, ha⟩, rfl⟩⟩
  index_stable _ _ _ _ _ := rfl

theorem FGExecution.stock_replay (gp : FG.FGParams) (c : List (FG.FGBlock gp.n)) :
    (FGExecution.stock gp).replay c = gp.chainState c := by rfl

end Consensus.Goldilocks

end
