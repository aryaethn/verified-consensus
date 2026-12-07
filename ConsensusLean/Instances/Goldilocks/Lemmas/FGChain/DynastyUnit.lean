module
public import ConsensusLean.Instances.Goldilocks.Dynasty.Spec.FG.State

public section

namespace Consensus.Goldilocks.Dynasty

theorem Registry.zeroPath_capture {n : Nat} (R : Registry n) (hn : R.WitnessNoop)
    {a : R.App} (h : ZeroPath R a) : R.capture a = R.capture R.seed := by
  induction h with
  | seed => rfl
  | update h B s hz ih => exact ((hn _ h B s Consensus.unit hz).1).trans ih
  | cycle h B s w hz ih => exact ((hn _ h B s w hz).2.2).trans ih

theorem Registry.unit_witnessNoop (n : Nat) : (Registry.unit n).WitnessNoop :=
  fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩

theorem unit_quorum_all_n (n k : Nat) :
    (0 < n ∧ 2 * n ≤ 3 * k) ↔ (0 < n ∧ (2 * n + 2) / 3 ≤ k) := by omega

theorem dualQuorum_unit {n : Nat} {App : Type} (c : Cfg n App) (hc : UnitCfg c)
    (hn : 0 < n) (A : Finset (Fin n)) :
    dualQuorum c A ↔ (2 * n + 2) / 3 ≤ A.card := by
  simp only [dualQuorum, quorum, hc.1, hc.2.1, total, mass, Consensus.unit]
  simp only [Finset.sum_const, Nat.nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
  omega

theorem rotate_unit {n : Nat} (s : ChainState n Unit) (hs : UnitCfg s.cfg)
    (t : FG.ChainState n) (B : FGBlock n) (slots : Nat → Nat) :
    UnitCfg (rotate (Registry.unit n) s t B slots) := by
  unfold rotate
  split
  · exact ⟨hs.2.1, hs.2.2, rfl⟩
  · exact hs

theorem bestFinal_unit {App : Type} (gp : FG.FGParams)
    (c : Cfg gp.n App) (hc : UnitCfg c)
    (s : FG.ChainState gp.n) : bestFinal c s = gp.bestFinal s := by
  unfold bestFinal FG.FGParams.bestFinal
  simp_rw [dualQuorum_unit c hc (by have := gp.hn; omega)]
  rfl

theorem heightEvents_unit {App : Type} (gp : FG.FGParams)
    (c : Cfg gp.n App) (hc : UnitCfg c)
    (s : FG.ChainState gp.n) : heightEvents gp c s = gp.heightEvents s := by
  unfold heightEvents finalizedCountingState JustificationGuard
    FG.FGParams.heightEvents FG.FGParams.finalizePrune
  rw [bestFinal_unit gp c hc]
  simp_rw [dualQuorum_unit c hc (by have := gp.hn; omega)]
  rfl

theorem stateTransition_unit (gp : FGParams) (s : ChainState gp.n gp.registry.App)
    (hc : UnitCfg s.cfg) (B : FGBlock gp.n) :
    (stateTransition gp s B).map ChainState.toChainState =
      gp.toFGParams.stateTransition s.toChainState B.toFGBlock := by
  unfold stateTransition FG.FGParams.stateTransition
  split
  · simp only [Option.map_some]
    exact congrArg some (heightEvents_unit gp.toFGParams s.cfg hc _)
  · rfl

end Consensus.Goldilocks.Dynasty

end
