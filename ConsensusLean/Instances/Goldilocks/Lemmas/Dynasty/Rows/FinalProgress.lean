module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Rows
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProjectedTrace
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Decoder
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Regimes.Growing
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

public section
namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape

namespace FinalProgress

variable (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]
  (cfg : AsChainShape.AdapterConfig V) (M : Valset.Policy (Valset.Slot V))

private theorem mem_chains_of_anc {P : Params} {ACP : Type} {R : Registry P.n}
    {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hs : Store.Reachable encode acp₀ st) {B F : NodeBlock P ACP}
    (hF : F ∈ st.toStore.tree) (hBF : st.toStore.Anc B F)
    (hne : B ≠ P.genesisBlock acp₀) : B ∈ st.chains F.root := by
  classical
  induction hBF with
  | refl =>
      rcases (Store.chain_local hs hF).2.2.1 with hgen | hlast
      · exact (hne hgen.2).elim
      · exact List.mem_of_mem_getLast? hlast
  | @tail X Y hBX edge ih =>
      have hYne : Y ≠ P.genesisBlock acp₀ := by
        intro he
        have hlt := (Store.tree_coherent hs).2.1.2 X edge.1 Y edge.2.1 edge.2.2
        rw [he] at hlt
        exact Nat.not_lt_zero _ hlt
      obtain ⟨pr, hp, hc, _⟩ := (Store.chain_local hs edge.2.1).2.2.2.2.2 hYne
      have he : pr = X.root := Option.some.inj (hp.symm.trans edge.2.2)
      rw [hc, he]
      exact List.mem_append_left _ (ih edge.1)

/-- A final query retains the native run and the actual reader cut. The extra
latency interval is the advertised reserve, not a change to the window gap. -/
structure FinalQueryAt where
  run : (WSys (AsChainShape.goldilocks S
    (fun n => (cfg.policies M n).toFGPolicy)) V).Run
  hn : 1 ≤ Fintype.card V
  index : (goldilocksContract A (contract_coefficients S A)).Idx
  gst : Time
  query : Time
  reader : V
  cut : Nat
  valid : run.2.ExecutionValid
  noCollision : ¬ run.2.HashCollision
  observationBudget : Valset.FGObservationBudget
    (WSys (AsChainShape.goldilocks S
      (fun n => (cfg.policies M n).toFGPolicy)) V)
    (AsChainShape.interface S (cfg.policies M)) run
  healthy : (WSys (AsChainShape.goldilocks S
    (fun n => (cfg.policies M n).toFGPolicy)) V).Healthy
      (shapeProgress (Shape.unweighted (AsChainShape.goldilocks S
        (fun n => (cfg.policies M n).toFGPolicy))) V).toExternal
      (goldilocksContract A (contract_coefficients S A)) gst run
  progress : (WSys (AsChainShape.goldilocks S
    (fun n => (cfg.policies M n).toFGPolicy)) V).prog
      (shapeProgress (Shape.unweighted (AsChainShape.goldilocks S
        (fun n => (cfg.policies M n).toFGPolicy))) V)
      (goldilocksContract A (contract_coefficients S A)) .final index
      ((WSys (AsChainShape.goldilocks S
        (fun n => (cfg.policies M n).toFGPolicy)) V).ready
        (goldilocksContract A (contract_coefficients S A)) gst run) run.2.horizon run
  mature : (WSys (AsChainShape.goldilocks S
    (fun n => (cfg.policies M n).toFGPolicy)) V).heal
      (goldilocksContract A (contract_coefficients S A)) .final index gst run ≤ query
  cut_bound : cut ≤ run.2.events.length
  reserve : query +
    ((goldilocksContract A (contract_coefficients S A)).params.latency .final index + 1 : Nat) *
      run.1.ΔAC ≤ run.2.cutTime cut
  ready : run.2.point.Ready
    ((WSys (AsChainShape.goldilocks S
      (fun n => (cfg.policies M n).toFGPolicy)) V).cDur
      (goldilocksContract A (contract_coefficients S A)) run) reader (run.2.cutTime cut)

namespace FinalQueryAt
variable {S A V cfg M} (Q : FinalQueryAt S A V cfg M)

abbrev params := S.params (Model.pubOf Q.run.1) Q.hn

noncomputable abbrev trace := projectedTrace S
  (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn

noncomputable abbrev readerCut := Simulation.nativeCutMap S
  (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.cut

noncomputable abbrev readerKey := Q.run.2.key.symm Q.reader

theorem reader_state :
    Q.trace.state Q.readerKey Q.readerCut =
      Simulation.project ((Q.run.2.stateBefore Q.cut Q.reader).st.1 Q.hn).node := by
  rw [projectedTrace_state_boundary]
  simp only [Simulation.stateAt, Equiv.apply_symm_apply]

/-- Honesty is the native run's time-indexed honesty, clamped at its horizon. -/
def keys (t : Time) : Set (Fin (Fintype.card V)) :=
  {y | Q.run.2.key y ∉ Q.run.2.faultyAt (min t Q.run.2.horizon)}

theorem mem_keys (t : Time) (y : Fin (Fintype.card V)) :
    y ∈ Q.keys t ↔ Q.run.2.key y ∉ Q.run.2.faultyAt (min t Q.run.2.horizon) := by rfl

noncomputable abbrev deadline : Time := Q.run.2.cutTime Q.cut

theorem deadline_bounded : Q.deadline ≤ Q.run.2.horizon :=
  ((Model.sysOf_laws _ _ V).trace Q.run Q.valid).cutTime_le_horizon Q.cut Q.cut_bound

/-- The reserved query has the ordinary latency budget through the actual cut. -/
theorem latency_bounded : Q.query +
    ((goldilocksContract A (contract_coefficients S A)).params.latency .final Q.index : Nat) *
      Q.run.1.ΔAC ≤ Q.deadline := by
  have reserve := Q.reserve
  have hd := Q.run.1.ΔAC_pos
  push_cast at reserve
  linarith

/-- A held block's decoded public time is its actual slot time. -/
theorem blockTime_eq {B : Blk Q.params}
    (hb : ((Q.run.2.stateBefore Q.cut Q.reader).st.1 Q.hn).fg.blocks B.root = some B) :
    AsChainShape.blockTime S (cfg.policies M) Q.run B.root =
      Q.params.toParams.slotTime B.slot := by
  have slot := (Binding.decoder_fields S (cfg.policies M) Q.run Q.hn Q.valid Q.noCollision
    Q.reader Q.cut Q.cut_bound Q.ready.1 hb).2.1
  simp only [AsChainShape.blockTime, dite_eq_left Q.hn, slot]

/-- The cache/window bridge returns a concrete held block, not a decoded root
with an assumed timestamp. Both ledger membership and metadata are derived. -/
theorem read_of_capture {B : Blk Q.params}
    (hchain : B ∈ ((Q.run.2.stateBefore Q.cut Q.reader).st.1 Q.hn).fg.chains
      ((Q.run.2.stateBefore Q.cut Q.reader).st.1 Q.hn).fg.F.root)
    (hfresh : Q.query ≤ Q.params.toParams.slotTime B.slot) :
    ∃ root ∈ (AsChainShape.interface S (cfg.policies M)).readChain
      Q.run .finalized Q.reader Q.cut,
      Q.query ≤ AsChainShape.blockTime S (cfg.policies M) Q.run root := by
  have held := Store.chains_mem (Simulation.engine_reachable S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.reader Q.cut)
    _ B hchain
  refine ⟨B.root, ?_, ?_⟩
  · change B.root ∈ AsChainShape.readChain S
      (fun n => (cfg.policies M n).toFGPolicy) Q.run .finalized Q.reader Q.cut
    simp only [AsChainShape.readChain, dite_eq_left Q.hn]
    exact List.mem_map.mpr ⟨B, hchain, rfl⟩
  · rw [Q.blockTime_eq held]
    exact hfresh

/-- Native cache ancestry entails captured read membership, with genesis
excluded because it is implicit rather than stored in the captured list. -/
theorem read_of_ancestry {B : Blk Q.params}
    (hanc : ((Q.run.2.stateBefore Q.cut Q.reader).st.1 Q.hn).fg.toStore.Anc B
      ((Q.run.2.stateBefore Q.cut Q.reader).st.1 Q.hn).fg.F)
    (positive : 0 < B.slot)
    (fresh : Q.query ≤ Q.params.toParams.slotTime B.slot) :
    ∃ root ∈ (AsChainShape.interface S (cfg.policies M)).readChain
      Q.run .finalized Q.reader Q.cut,
      Q.query ≤ AsChainShape.blockTime S (cfg.policies M) Q.run root := by
  have hr := Simulation.engine_reachable S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.reader Q.cut
  apply Q.read_of_capture (mem_chains_of_anc hr (Store.cache_invariants hr).1 hanc ?_) fresh
  intro he
  have hz : B.slot = 0 := congrArg (·.slot) he
  omega

end FinalQueryAt

/-- Four anchors on the projected native cuts. Acceptance, ancestry and height
steps are retained jointly; arithmetic alone cannot inhabit this witness. -/
structure FinalWindowAt (Q : FinalQueryAt S A V cfg M) where
  start : Nat
  gap : Nat
  gap_two : 2 ≤ gap
  gap_span : 3 * gap ≤ S.δt
  block : Fin 4 → Blk Q.params
  cut : Fin 4 → Nat
  slots : ∀ a, (block a).slot = start + a.val * gap
  positive : ∀ a, 0 < (block a).slot
  proposals : ∀ a, Q.trace.ProposesAt (block a).proposer (cut a) (block a)
  accepted : ∀ a, Q.trace.AcceptAt (block a).proposer (cut a) (block a)
  ready : ∀ a, Regimes.Growing.ReadyAt Q.trace Q.keys
    ((WSys (AsChainShape.goldilocks S
      (fun n => (cfg.policies M n).toFGPolicy)) V).cDur
      (goldilocksContract A (contract_coefficients S A)) Q.run)
    (block a).proposer (Q.trace.time (cut a))
  fresh : Q.query < Q.trace.time (cut 0)
  proposal_time : ∀ a, Q.trace.time (cut a) = Q.params.toParams.slotTime (block a).slot
  ordered : StrictMono cut
  bounded : ∀ a, Q.trace.time (cut a) ≤ Q.deadline
  publication : Q.trace.time (cut 3) + Q.params.toParams.Δ ≤ Q.deadline
  carrierProcessed : ∃ j < Q.readerCut,
    Q.trace.BlockCallAt Q.readerKey j (block 3)
  chain : ∀ a b, a ≤ b →
    Anc (Q.trace.HonestBlocksAt Q.keys) (block a) (block b)
  steps : ∀ a : Fin 3, ∃ z i j,
    z ∈ Q.keys (Q.trace.time i) ∧ z ∈ Q.keys (Q.trace.time j) ∧
    block a.castSucc ∈ (Q.trace.state z i).fg.tree ∧
    block a.succ ∈ (Q.trace.state z j).fg.tree ∧
    ((Q.trace.state z i).fg.σ (block a.castSucc).root).h + 1 ≤
      ((Q.trace.state z j).fg.σ (block a.succ).root).h

/-- Cache acceptance of the first window anchor suffices for the actual read;
the decoder time is proved from held metadata, never supplied independently. -/
theorem read_of_window (Q : FinalQueryAt S A V cfg M)
    (W : FinalWindowAt S A V cfg M Q)
    (cache : W.block 0 ∈ ((Q.run.2.stateBefore Q.cut Q.reader).st.1 Q.hn).fg.chains
      ((Q.run.2.stateBefore Q.cut Q.reader).st.1 Q.hn).fg.F.root) :
    ∃ root ∈ (AsChainShape.interface S (cfg.policies M)).readChain
      Q.run .finalized Q.reader Q.cut,
      Q.query ≤ AsChainShape.blockTime S (cfg.policies M) Q.run root := by
  apply Q.read_of_capture cache
  exact W.fresh.le.trans (W.proposal_time 0).le

/-- Consume an actual-query cache supplier, retaining all policy and runtime
premises. Missing native window laws remain arguments, not endpoint hypotheses. -/
theorem final_progress_of_capture (C : Valset.Advertisement V) (K : DynamicContract S A)
    (capture : DynamicPremises S A V cfg C K → ∀ M ∈ C.supports,
      ∀ Q : FinalQueryAt S A V cfg M,
      ∃ B : Blk Q.params,
        B ∈ ((Q.run.2.stateBefore Q.cut Q.reader).st.1 Q.hn).fg.chains
          ((Q.run.2.stateBefore Q.cut Q.reader).st.1 Q.hn).fg.F.root ∧
        Q.query ≤ Q.params.toParams.slotTime B.slot) :
    Dynasty.FinalProgress S A V cfg C K := by
  intro H M hM
  dsimp only
  intro gst idx r hv h
  by_cases hc : r.2.HashCollision
  · exact Or.inr hc
  left
  intro t v i hm hi hb hr
  let Q : FinalQueryAt S A V cfg M :=
    { run := r, hn := Fintype.card_pos_iff.mpr ⟨v⟩, index := idx, gst := gst,
      query := t, reader := v, cut := i, valid := hv, noCollision := hc,
      observationBudget := h.2.1,
      healthy := h.1, progress := h.2.2, mature := hm, cut_bound := hi,
      reserve := hb, ready := hr }
  obtain ⟨B, hB, fresh⟩ := capture H M hM Q
  exact Q.read_of_capture hB fresh

/-- Separate the four-anchor supplier from native cache adoption. Neither
supplier may replace the policy-built run by a stock handler execution. -/
theorem final_progress_of_window (C : Valset.Advertisement V) (K : DynamicContract S A)
    (window : DynamicPremises S A V cfg C K → ∀ M ∈ C.supports,
      ∀ Q : FinalQueryAt S A V cfg M, Nonempty (FinalWindowAt S A V cfg M Q))
    (cache : DynamicPremises S A V cfg C K → ∀ M ∈ C.supports,
      ∀ (Q : FinalQueryAt S A V cfg M) (W : FinalWindowAt S A V cfg M Q),
        ((Q.run.2.stateBefore Q.cut Q.reader).st.1 Q.hn).fg.toStore.Anc (W.block 0)
          ((Q.run.2.stateBefore Q.cut Q.reader).st.1 Q.hn).fg.F) :
    Dynasty.FinalProgress S A V cfg C K := by
  apply final_progress_of_capture S A V cfg C K
  intro H M hM Q
  obtain ⟨W⟩ := window H M hM Q
  have hr := Simulation.engine_reachable S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.reader Q.cut
  refine ⟨W.block 0,
    mem_chains_of_anc hr (Store.cache_invariants hr).1 (cache H M hM Q W) ?_,
    W.fresh.le.trans (W.proposal_time 0).le⟩
  intro he
  have hz : (W.block 0).slot = 0 := congrArg (·.slot) he
  exact (Nat.ne_of_gt (W.positive 0)) hz

end FinalProgress
end Consensus.Goldilocks.Dynasty
end
