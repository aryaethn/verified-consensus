module
public import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Witnessed.Relay

public section

/-! # Witnessed timeout: the relay premises are inhabited

A concrete two-level envelope under the witnessed rules (`stateTransitionW`, `gated`), received
by the initial store: a block `W` on genesis, and a block `B` on genesis that carries a timeout at
height `1` naming `W`. The envelope of `B` nests the envelope of `W` (no dependencies: its parent
is genesis, which the receiver keeps). Every premise of `depEnv_kept` holds, and its conclusion
is not trivial: the receiver did not keep `B` before, and could not keep `B` alone, since the
gate needs `W` (`witnessEnvelope_premises`). -/

namespace Consensus.Goldilocks.KStore

variable {P : Params} {ACP : Type} (acp₀ : ACP)

/-- The witness: a block on genesis without attestations. -/
def witnessBlock : NodeBlock P ACP where
  root := P.genesisRoot + 1
  parent := some P.genesisRoot
  slot := 1
  proposer := ⟨0, P.hn⟩
  input := 0
  fgPayload := []
  acPayload := acp₀

/-- A timeout at height `1` naming the witness. -/
def witnessTimeout : FG.Att P.n where
  val := ⟨0, P.hn⟩
  h := 1
  T := P.genesisRoot + 1
  timeout := true
  fin := none

/-- A block on genesis carrying the timeout that names the witness. -/
def witnessedBlock : NodeBlock P ACP where
  root := P.genesisRoot + 2
  parent := some P.genesisRoot
  slot := 2
  proposer := ⟨0, P.hn⟩
  input := 0
  fgPayload := [witnessTimeout]
  acPayload := acp₀

/-- The envelope of the witnessed block, nesting the witness's envelope. -/
def witnessEnvelope : DepEnv (NodeBlock P ACP) :=
  .mk [.mk [] (witnessBlock acp₀)] (witnessedBlock acp₀)

/-- The transition of the witnessed rules, typed by `P.n`. -/
noncomputable def witnessedTransition (P : Params) :
    FG.ChainState P.n → FG.FGBlock P.n → Option (FG.ChainState P.n) :=
  P.fg.stateTransitionW

private theorem witnessEnvelope_visit :
    (witnessEnvelope acp₀ : DepEnv (NodeBlock P ACP)).visit =
      [witnessBlock acp₀, witnessedBlock acp₀] := by
  simp [witnessEnvelope, DepEnv.visit_mk]

private theorem init_kept_apply (r : Nat) :
    (init acp₀ : KStore P ACP).kept r =
      if r = P.genesisRoot then some (P.genesisBlock acp₀) else none := by
  rw [init_kept]
  rfl

private theorem init_σ_apply (r : Nat) :
    (init acp₀ : KStore P ACP).σ r = FG.ChainState.init P.fg := by
  rw [init_toStore]
  rfl

/-- The only root that the gate names for the witnessed block is the witness's. -/
private theorem gated_witnessed {σ : FG.ChainState P.n} {w : Nat}
    (hw : w ∈ FG.gated σ (witnessedBlock acp₀ : NodeBlock P ACP).fgView) :
    w = P.genesisRoot + 1 := by
  obtain ⟨a, ha, -, -, rfl⟩ := FG.mem_gated.1 hw
  change a ∈ [witnessTimeout] at ha
  rw [List.mem_singleton.1 ha]
  rfl

private theorem stateTransitionW_witnessed {σ : FG.ChainState P.n} (hs : σ.s = 0)
    (hh : σ.h = 1) :
    (witnessedTransition P σ (witnessedBlock acp₀ : NodeBlock P ACP).fgView).isSome := by
  refine (FG.FGParams.stateTransitionW_isSome_iff P.fg).2 ⟨?_, fun a ha => ?_⟩
  · change σ.s < 2
    omega
  · change a ∈ [witnessTimeout] at ha
    rw [List.mem_singleton.1 ha]
    refine ⟨⟨le_refl 1, by simp [witnessTimeout]⟩, (FG.FGParams.validAttW_iff P.fg).2
      (Or.inl ⟨hh.symm, Or.inl rfl⟩)⟩

private theorem stateTransitionW_witness {σ : FG.ChainState P.n} (hs : σ.s = 0) :
    (witnessedTransition P σ (witnessBlock acp₀ : NodeBlock P ACP).fgView).isSome := by
  refine (FG.FGParams.stateTransitionW_isSome_iff P.fg).2 ⟨?_, fun a ha => ?_⟩
  · change σ.s < 1
    omega
  · change a ∈ ([] : List (FG.Att P.n)) at ha
    cases ha

/-- **The premises of `depEnv_kept` are inhabited.** For the initial store under the witnessed
rules and the two-level witness envelope: every node of the envelope is sound, the receiver
holds no other block under the witnessed block's root and no other visited block has it; and
the conclusion is not trivial: the witnessed block was not kept before the visit, and the
receiver refuses it without its witness (`keep … = none`). Its gate does name the witness. -/
theorem witnessEnvelope_premises :
    (∀ d, (witnessEnvelope (P := P) acp₀).Contains d →
        NodeSound (witnessedTransition P) FG.gated (init acp₀)
          (process (witnessedTransition P) FG.gated (init acp₀)
            (witnessEnvelope (P := P) acp₀).visit) d) ∧
      (∀ X, (init acp₀ : KStore P ACP).kept (witnessEnvelope (P := P) acp₀).block.root = some X →
        X = (witnessEnvelope (P := P) acp₀).block) ∧
      (∀ X ∈ (witnessEnvelope (P := P) acp₀).visit,
        X.root = (witnessEnvelope (P := P) acp₀).block.root →
          X = (witnessEnvelope (P := P) acp₀).block) ∧
      (witnessEnvelope (P := P) acp₀).block ∉ (init acp₀ : KStore P ACP).keptSet ∧
      keep (witnessedTransition P) FG.gated (init acp₀)
        (witnessEnvelope (P := P) acp₀).block = none ∧
      (witnessBlock acp₀ : NodeBlock P ACP).root ∈
        FG.gated ((init acp₀ : KStore P ACP).σ P.genesisRoot)
          (witnessEnvelope (P := P) acp₀).block.fgView ∧
      (witnessEnvelope (P := P) acp₀).block ∈ (process (witnessedTransition P) FG.gated (init acp₀)
        (witnessEnvelope (P := P) acp₀).visit).keptSet := by
  set e := (witnessEnvelope acp₀ : DepEnv (NodeBlock P ACP))
  set dst := (init acp₀ : KStore P ACP)
  have hne1 : P.genesisRoot + 1 ≠ P.genesisRoot := by omega
  have hne2 : P.genesisRoot + 2 ≠ P.genesisRoot := by omega
  have hgen : (dst.kept P.genesisRoot).isSome := by
    rw [init_kept_apply]
    simp
  have hW0 : dst.kept (P.genesisRoot + 1) = none := by
    rw [init_kept_apply]
    simp
  have hB0 : dst.kept (P.genesisRoot + 2) = none := by
    rw [init_kept_apply]
    simp
  have hσg : dst.σ P.genesisRoot = FG.ChainState.init P.fg := init_σ_apply acp₀ _
  have hblock : e.block = witnessedBlock acp₀ := DepEnv.block_mk _ _
  have hvisit : e.visit = [witnessBlock acp₀, witnessedBlock acp₀] := witnessEnvelope_visit acp₀
  -- The receiver keeps the witness.
  obtain ⟨σW, hσW⟩ := Option.isSome_iff_exists.1
    (stateTransitionW_witness acp₀ (σ := dst.σ P.genesisRoot) (by rw [hσg]; rfl))
  have hkW : keep (witnessedTransition P) FG.gated dst (witnessBlock acp₀) = some
      { dst with kept := Function.update dst.kept (P.genesisRoot + 1) (some (witnessBlock acp₀)),
                 σ := Function.update dst.σ (P.genesisRoot + 1) σW } := by
    refine (keep_eq_some_iff _ _).2 ⟨P.genesisRoot, σW, rfl, hW0, hgen, fun w hw => ?_, hσW, rfl⟩
    obtain ⟨a, ha, -⟩ := FG.mem_gated.1 hw
    exact absurd ha List.not_mem_nil
  set s₁ := process (witnessedTransition P) FG.gated dst [witnessBlock acp₀]
  have hs₁ : s₁ = acceptT { dst with
      kept := Function.update dst.kept (P.genesisRoot + 1) (some (witnessBlock acp₀)),
      σ := Function.update dst.σ (P.genesisRoot + 1) σW } (witnessBlock acp₀) := by
    change process _ _ dst [witnessBlock acp₀] = _
    rw [process_cons, (onBlock_eq_some_iff _ _).2 ⟨_, hkW, rfl⟩, Option.getD_some, process_nil]
  have hk₁ : s₁.kept = Function.update dst.kept (P.genesisRoot + 1)
      (some (witnessBlock acp₀)) := by
    rw [hs₁, acceptT_kept]
  have hσ₁ : s₁.σ P.genesisRoot = FG.ChainState.init P.fg := by
    rw [hs₁, acceptT_σ]
    change Function.update dst.σ (P.genesisRoot + 1) σW P.genesisRoot = _
    rw [Function.update_of_ne hne1.symm, hσg]
  -- The witnessed block is kept after the witness.
  obtain ⟨σB, hσB⟩ := Option.isSome_iff_exists.1
    (stateTransitionW_witnessed acp₀ (σ := s₁.σ P.genesisRoot) (by rw [hσ₁]; rfl)
      (by rw [hσ₁]; rfl))
  have hkB : ∃ s₂, keep (witnessedTransition P) FG.gated s₁ (witnessedBlock acp₀) = some s₂ := by
    refine ⟨_, (keep_eq_some_iff _ _).2 ⟨P.genesisRoot, σB, rfl, ?_, ?_, fun w hw => ?_, hσB, rfl⟩⟩
    · change s₁.kept (P.genesisRoot + 2) = none
      rw [hk₁, Function.update_of_ne (by omega)]
      exact hB0
    · rw [hk₁, Function.update_of_ne hne1.symm]
      exact hgen
    · rw [gated_witnessed acp₀ hw, hk₁, Function.update_self]
      rfl
  obtain ⟨s₂, hs₂⟩ := hkB
  have hR : process (witnessedTransition P) FG.gated dst e.visit =
      process (witnessedTransition P) FG.gated s₁ [witnessedBlock acp₀] := by
    rw [hvisit, show [witnessBlock acp₀, witnessedBlock acp₀] =
      [witnessBlock acp₀] ++ [witnessedBlock acp₀] from rfl, process_append]
  have hsound : ∀ d, e.Contains d →
      NodeSound (witnessedTransition P) FG.gated dst
        (process (witnessedTransition P) FG.gated dst e.visit) d := by
    intro d hd
    have he : e = .mk [.mk [] (witnessBlock acp₀)] (witnessedBlock acp₀) := rfl
    rw [he] at hd
    rcases hd with _ | ⟨hd', hc⟩
    · -- The witnessed block: kept by `s₁`; its parent is genesis, its witness is carried.
      rw [nodeSound_iff, DepEnv.block_mk, DepEnv.deps_mk]
      refine ⟨s₁, s₂, P.genesisRoot, rfl, hs₂, ?_, Or.inl hgen, fun w hw => Or.inr
        ⟨.mk [] (witnessBlock acp₀), List.mem_singleton_self _, ?_⟩⟩
      · rw [hR]
        exact sameRootσ_of_extends (extends_process _ _ s₁ _)
      · rw [DepEnv.block_mk, gated_witnessed acp₀ hw]
        rfl
    · obtain rfl := List.mem_singleton.1 hd'
      rcases hc with _ | ⟨hm, -⟩
      · rw [nodeSound_iff, DepEnv.block_mk]
        refine ⟨dst, _, P.genesisRoot, rfl, hkW, ?_, Or.inl hgen, fun w hw => ?_⟩
        · exact sameRootσ_of_extends (extends_process _ _ dst _)
        · obtain ⟨a, ha, -⟩ := FG.mem_gated.1 hw
          exact absurd ha List.not_mem_nil
      · exact absurd hm List.not_mem_nil
  have hnew : ∀ X, dst.kept e.block.root = some X → X = e.block := by
    intro X hX
    rw [hblock] at hX
    change dst.kept (P.genesisRoot + 2) = some X at hX
    rw [hB0] at hX
    cases hX
  have hnc : ∀ X ∈ e.visit, X.root = e.block.root → X = e.block := by
    intro X hX hr
    rw [hvisit] at hX
    rcases List.mem_pair.1 hX with rfl | rfl
    · rw [hblock] at hr
      exact absurd hr (by change P.genesisRoot + 1 ≠ P.genesisRoot + 2; omega)
    · exact hblock.symm
  have hmem : (witnessBlock acp₀ : NodeBlock P ACP).root ∈
      FG.gated (dst.σ P.genesisRoot) e.block.fgView := by
    rw [hblock]
    exact FG.mem_gated.2 ⟨witnessTimeout, List.mem_singleton_self _, rfl, by rw [hσg]; rfl, rfl⟩
  refine ⟨hsound, hnew, hnc, fun h => ?_, ?_, hmem, depEnv_kept _ _ hsound hnew hnc⟩
  · rw [mem_keptSet, hblock] at h
    change dst.kept (P.genesisRoot + 2) = _ at h
    rw [hB0] at h
    cases h
  · cases h : keep (witnessedTransition P) FG.gated dst e.block with
    | none => rfl
    | some s =>
      obtain ⟨pr, -, hp, -, -, hwit, -⟩ := keep_spec _ _ h
      rw [hblock] at hp
      obtain rfl : P.genesisRoot = pr := Option.some.inj hp
      have hw := hwit _ hmem
      change (dst.kept (P.genesisRoot + 1)).isSome = true at hw
      rw [hW0] at hw
      cases hw

end Consensus.Goldilocks.KStore

end
