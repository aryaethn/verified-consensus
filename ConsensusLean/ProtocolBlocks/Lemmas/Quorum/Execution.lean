module
public import ConsensusLean.ProtocolBlocks.Lemmas.Quorum.Interface
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Invariants
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Replay

public section

namespace Consensus.Goldilocks

/-- Full installed snapshot identities, independent of application-only updates. -/
abbrev InstalledPair (n : Nat) := Snapshot (Fin n) × Snapshot (Fin n)

/-- The configuration carrying an installed pair; unused registry fields are inert. -/
private def pairCfg {n : Nat} (p : InstalledPair n) : Dynasty.Cfg n Unit :=
  ⟨0, 0, p.1, p.2, p.2, ()⟩

/-- The weighted family indexed only by the two installed full snapshots. -/
noncomputable def QuorumFamily.installed (n : Nat) : QuorumFamily (InstalledPair n) n where
  model p := (QuorumFamily.dynasty n Unit).model (pairCfg p)
  Compat p q := (QuorumFamily.dynasty n Unit).Compat (pairCfg p) (pairCfg q)
  shareAcross p q := (QuorumFamily.dynasty n Unit).shareAcross (pairCfg p) (pairCfg q)

theorem QuorumFamily.installed_quorum {n : Nat} {App : Type} (c : Dynasty.Cfg n App) :
    ((QuorumFamily.installed n).model (c.previous, c.current)).Q = Dynasty.dualQuorum c := by
  funext S
  apply propext
  exact QuorumFamily.dynasty_quorum n Unit (pairCfg (c.previous, c.current)) S

theorem QuorumFamily.installed_budget {n : Nat} (p : InstalledPair n)
    (F : Finset (Fin n)) :
    ((QuorumFamily.installed n).model p).Ok F ↔
      Valset.Below p.1.weights F (1 / 3) ∧ Valset.Below p.2.weights F (1 / 3) := by
  exact QuorumFamily.dynasty_budget n Unit (pairCfg p) F

theorem QuorumFamily.installed_compatible {n : Nat} (p q : InstalledPair n) :
    (QuorumFamily.installed n).Compat p q ↔
      ∃ s, (s = p.1 ∨ s = p.2) ∧ (s = q.1 ∨ s = q.2) := by
  exact QuorumFamily.dynasty_compatible n Unit (pairCfg p) (pairCfg q)

/-- The stock transition and canonical quorum transition are the same function. -/
theorem stock_heightEvents (gp : FG.FGParams) :
    gp.heightEvents = @FG.QuorumStep.heightEvents gp.n (QuorumModel.stock gp).Q
      (Classical.decPred _) gp.δt := by
  funext s
  have hQ : (QuorumModel.stock gp).Q = fun S => gp.q ≤ S.card := by
    funext S
    exact propext (QuorumModel.stock_quorum gp S)
  simpa only [hQ] using gp.heightEvents_quorumStep s

/-- The dynasty algorithm uses exactly its two frozen pre-step quorum tests. -/
theorem dynasty_heightEvents {n : Nat} {App : Type} (gp : FG.FGParams)
    (c : Dynasty.Cfg n App) :
    Dynasty.heightEvents gp c = @FG.QuorumStep.heightEvents n (Dynasty.dualQuorum c)
      (Classical.decPred _) gp.δt := by
  funext s
  exact (FG.Dynasty_heightEvents_quorumStep gp c s).trans
    (FG.QuorumStep.heightEvents_decidable _ _ (Classical.decPred _) gp.δt s)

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

/-- Native dynasty execution. Its index is the installed pair, never a dynasty number. -/
noncomputable abbrev FGExecution.dynasty (gp : Dynasty.FGParams) :
    FGExecution gp.toFGParams (QuorumFamily.installed gp.n) where
  State := Dynasty.ChainState gp.n gp.registry.App
  Block := Dynasty.FGBlock gp.n
  view := Dynasty.ChainState.toChainState
  block := Dynasty.FGBlock.toFGBlock
  index s := (s.cfg.previous, s.cfg.current)
  initial := Dynasty.initial gp
  step := Dynasty.stateTransition gp
  initial_view := rfl
  step_sound s B t h := by
    obtain ⟨ha, rfl⟩ := (Dynasty.stateTransition_eq_some gp).mp h
    refine ⟨ha.1, ha.2, ?_⟩
    rw [QuorumFamily.installed_quorum]
    exact congrFun (dynasty_heightEvents gp.toFGParams s.cfg) _
  step_complete s B hs ha := by
    exact ⟨_, (Dynasty.stateTransition_eq_some gp).mpr ⟨⟨hs, ha⟩, rfl⟩⟩
  index_stable s B t h hh := by
    obtain ⟨ha, rfl⟩ := (Dynasty.stateTransition_eq_some gp).mp h
    dsimp only at hh ⊢
    unfold Dynasty.rotate
    split_ifs with hr
    · exact False.elim ((Nat.ne_of_lt hr.1) hh.symm)
    · rfl

theorem FGExecution.dynasty_replay (gp : Dynasty.FGParams) (c : List (Dynasty.FGBlock gp.n)) :
    (FGExecution.dynasty gp).replay c = Dynasty.replay gp c := by rfl

end Consensus.Goldilocks

end
