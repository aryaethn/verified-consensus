module
public import ConsensusLean.ProtocolBlocks.Lemmas.Quorum.Execution
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Replay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.QuorumFamily
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.QuorumStep

public section

/-! # Dynasty execution of the quorum-parametric FG step

The weighted family indexed by installed snapshot pairs, the dynasty height events as its
quorum step, and native dynasty replay as an `FGExecution`. -/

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

/-- The dynasty algorithm uses exactly its two frozen pre-step quorum tests. -/
theorem dynasty_heightEvents {n : Nat} {App : Type} (gp : FG.FGParams)
    (c : Dynasty.Cfg n App) :
    Dynasty.heightEvents gp c = @FG.QuorumStep.heightEvents n (Dynasty.dualQuorum c)
      (Classical.decPred _) gp.δt := by
  funext s
  exact (FG.Dynasty_heightEvents_quorumStep gp c s).trans
    (FG.QuorumStep.heightEvents_decidable _ _ (Classical.decPred _) gp.δt s)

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
    (FGExecution.dynasty gp).replay c = Dynasty.replay gp c := by
  induction c using List.reverseRecOn with
  | nil => exact FGExecution.replay_nil _
  | append_singleton c B ih =>
    rw [FGExecution.replay_append, ih]
    unfold Dynasty.replay
    rw [List.foldl_append]
    rfl

end Consensus.Goldilocks

end
