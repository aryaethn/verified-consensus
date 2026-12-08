module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalReset
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.RoundPlacement
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.SelectedFinalTiming
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.OwnPlacement
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedOwnOrder
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLocalFacts
import ConsensusLean.Lemmas.Tactic.Linarith
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.Execution

public section

/-! # The later actual step of the native final reset -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

set_option backward.isDefEq.respectTransparency false in
/-- The parent's installed pair at an honest own acceptance is charged to the test
that the acceptance consumes, so it meets the live budget up to the run horizon. -/
theorem final_step_live_budget (Q : FinalQueryAt S A V cfg M)
    {p : Fin (Fintype.card V)} {q : Nat} {X : Blk Q.params} {t : Time}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace p q (q + 1) X)
    (htq : Q.trace.time (q + 1) = Q.params.ts X.slot)
    (hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.params.ts X.slot))
    (ht : t ≤ Q.run.2.horizon) :
    let st := ((Simulation.nativeTrace S (fun n => (cfg.policies M n).toFGPolicy)
      Q.run.2 Q.hn).state p (q + 1)).fg
    ∀ pr, X.parent = some pr →
      (selectedQuorumFacts S (cfg.policies M) Q.run Q.hn Q.valid Q.noCollision
        Q.observationBudget).LiveBudget
        ((st.chainState pr).cfg.previous, (st.chainState pr).cfg.current) t := by
  intro st pr hpr
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hm := Simulation.projectedTrace_time_mono S policy Q.run.2 Q.hn Q.valid
  have h0 : 0 ≤ Q.params.ts X.slot :=
    htq ▸ Simulation.projectedTrace_time_nonneg S policy Q.run.2 Q.hn Q.valid (q + 1)
  obtain ⟨pr', hpr', hch⟩ := own_proposal_post_chains S policy Q.run.2 Q.hn ho
  cases Option.some.inj (hpr'.symm.trans hpr)
  have hs := Simulation.nativeTrace_store_reachable S policy Q.run.2 Q.hn p (q + 1)
  have hs' := Simulation.nativeTrace_store_reachable S policy Q.run.2 Q.hn p (q + 1 + 1)
  obtain ⟨i, hi, hit, subset⟩ := projectedTrace_tree_subset_engine_before S policy
    Q.run.2 Q.hn Q.valid p (q + 1 + 1) _ h0 (fun r hr => by
      simpa only [projectedTrace_time] using (hm (show r ≤ q + 1 by omega)).trans_eq htq)
  have budget := Simulation.step_prefix_observation_budget S (cfg.policies M) Q.run Q.hn
    (Q.run.2.key p) i hi Q.valid (fun hf => hp (Q.run.2.faultyAt_mono hit hf))
    Q.observationBudget.1
    (chain := ((Simulation.nativeTrace S policy Q.run.2 Q.hn).state p (q + 1 + 1)).fg.chains
      X.root |>.map (Store.blockView AsChainShape.encodeAC))
    (by exact Option.isSome_iff_exists.mpr ⟨_, Store.chains_replay hs' X.root⟩)
    (Store.chains_replay hs pr)
    (by rw [hch, List.map_append]; exact List.prefix_refl _)
    (Store.parentLinked_of_linked _ (Store.chains_linked hs' X.root))
    (by
      intro b hb
      obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hb
      refine ⟨Z, subset ?_, rfl⟩
      rw [projectedTrace_state, Simulation.project_eq]
      exact Store.chains_mem hs' X.root Z hZ)
  rw [selectedQuorumFacts_liveBudget_iff]
  exact selectedBudget_mono Q.run.2 ((selectedBudget_iff Q.run.2 _ _).mpr budget) ht

set_option backward.isDefEq.respectTransparency false in
/-- A later honest proposal supplies the actual successful step of the final reset.
Its own acceptance is located natively and charges the parent's installed pair to
the test it consumes; follow ancestry and processed current-entry rows stay inputs at
that acceptance cut. -/
theorem final_reset_step_of_round (Q : FinalQueryAt S A V cfg M) :
    let H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}
    let P := Q.params.toParams
    let E := FGExecution.dynasty { P.fg with
      registry := policyRegistry (cfg.policies M (Fintype.card V)).toFGPolicy }
    let facts := selectedQuorumFacts S (cfg.policies M) Q.run Q.hn Q.valid
      Q.noCollision Q.observationBudget
    let proposer := NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn
    let native := Simulation.nativeTrace S (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn
    ∀ {u x : Nat} {z p : Fin (Fintype.card V)} {kB kX : Nat} {B X : Blk Q.params},
    u + P.δt ≤ x → Q.trace.time kX ≤ Q.run.2.horizon →
    Generic.HonestProposal Q.trace H proposer u z kB B →
    Generic.HonestProposal Q.trace H proposer x p kX X →
    (∀ q, q + 1 ≤ kX →
      Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
        Q.trace p q (q + 1) X →
      let st := (native.state p (q + 1)).fg
      (∀ pr, X.parent = some pr →
        ∃ W ∈ st.toStore.tree, W.root = pr ∧ B ∈ st.toStore.tree ∧ st.toStore.Anc B W) ∧
      (∀ pr, X.parent = some pr → (st.σ B.root).h = (st.σ pr).h →
        ∀ v ∈ H (Q.trace.time kX), ∃ a, a.val = v ∧ a.h = (st.σ pr).h ∧
          a.T = (st.σ pr).Th ∧ ∃ j < q + 1, Q.trace.ProcessAttAt p j a)) →
    ∃ s s' Y, E.step s Y = some s' ∧
      (E.view s').h = ((Q.trace.state p (kX + 1)).fg.σ X.root).h ∧
      facts.LiveBudget (E.index s) (Q.trace.time kX) ∧
      ((Q.trace.state z (kB + 1)).fg.σ B.root).h ≤ (E.view s).h ∧
      (((Q.trace.state z (kB + 1)).fg.σ B.root).h = (E.view s).h →
        (∀ v ∈ H (Q.trace.time kX), v ∈ (E.view s).prog ∨
          ∃ a ∈ (E.block Y).atts, a.val = v ∧ a.h = (E.view s).h ∧ a.T = (E.view s).Th) ∧
        (E.view s).ThSlot ≤ u ∧ (E.block Y).slot = x) := by
  intro H P E facts proposer native u x z p kB kX B X hux hkX hB hX hround
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hm := Simulation.projectedTrace_time_mono S policy Q.run.2 Q.hn Q.valid
  have hnon := Simulation.projectedTrace_time_nonneg S policy Q.run.2 Q.hn Q.valid
  have honest {w : Fin (Fintype.card V)} {s k : Nat} {C : Blk Q.params}
      (hp : Generic.HonestProposal Q.trace H proposer s w k C) :
      Q.run.2.key w ∉ Q.run.2.faultyAt (Q.params.ts C.slot) := by
    intro hf
    apply hp.honest
    apply Q.run.2.faultyAt_mono (show Q.params.ts C.slot ≤
      Q.params.toParams.slotTime s + Q.params.Δ by
        rw [hp.slot]; exact le_add_of_nonneg_right Q.params.toParams.hΔ.le) hf
  have hzB := honest hB
  have hpX := honest hX
  obtain ⟨qB, hqB, hoB, htB⟩ := Simulation.projectedTrace_proposes_ownProposalAt_before
    S policy Q.run.2 Q.hn Q.valid Q.noCollision hB.proposes hzB
  obtain ⟨qX, hqX, hoX, htX⟩ := Simulation.projectedTrace_proposes_ownProposalAt_before
    S policy Q.run.2 Q.hn Q.valid Q.noCollision hX.proposes hpX
  have htB' : Q.trace.time kB = Q.params.ts B.slot := hB.proposes.2.2
  have htX' : Q.trace.time kX = Q.params.ts X.slot := hX.proposes.2.2
  have h0B : 0 ≤ Q.params.ts B.slot := htB' ▸ hnon kB
  have h0X : 0 ≤ Q.params.ts X.slot := htX' ▸ hnon kX
  have G := heldStoreGeometry S policy Q.run.2 Q.hn
    (max (Q.params.ts B.slot) (Q.params.ts X.slot)) Q.valid Q.noCollision
  have hBq := (ownProposalAt_placement S policy Q.run.2 Q.hn Q.valid Q.noCollision hoB
    (by rw [htB]; exact hzB)).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1
  have hXq := (ownProposalAt_placement S policy Q.run.2 Q.hn Q.valid Q.noCollision hoX
    (by rw [htX]; exact hpX)).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1
  have hBin : B ∈ (Q.trace.state z (kB + 1)).fg.tree :=
    G.tree_mono z (kB + 1) _ h0B (le_max_left _ _)
      (fun r hr => (hm (show r ≤ kB by omega)).trans_eq htB') hzB (qB + 1 + 1)
      (by omega) hBq
  have hXin : X ∈ (Q.trace.state p (kX + 1)).fg.tree :=
    G.tree_mono p (kX + 1) _ h0X (le_max_right _ _)
      (fun r hr => (hm (show r ≤ kX by omega)).trans_eq htX') hpX (qX + 1 + 1)
      (by omega) hXq
  obtain ⟨hfollow, hrows⟩ := hround qX hqX hoX
  obtain ⟨pr, t, hp, hstep, hview, hbud, hle, heq⟩ :=
    own_proposal_round S policy Q.run.2 Q.hn (follow := S.δt) hoX hB.slot hX.slot
      hux (H (Q.trace.time kX)) (fun pair => facts.LiveBudget pair (Q.trace.time kX))
      (fun _ => hfollow)
      (by
        intro Y hYz hYp
        have hs := G.shared_state p (qX + 1) _ z (kB + 1) _ h0X (le_max_right _ _)
          (fun r hr => (hm (show r ≤ qX + 1 by omega)).trans_eq htX) hpX
          h0B (le_max_left _ _) (fun r hr => (hm (show r ≤ kB by omega)).trans_eq htB') hzB Y
          (by rw [projectedTrace_state, Simulation.project_eq]; exact hYp)
          (by rw [projectedTrace_state, Simulation.project_eq]; exact hYz)
        rw [projectedTrace_state, projectedTrace_state, Simulation.project_eq,
          Simulation.project_eq] at hs
        exact hs)
      (by rw [projectedTrace_state, Simulation.project_eq] at hBin; exact hBin)
      hrows (final_step_live_budget Q hoX htX hpX hkX)
  refine ⟨_, t, _, hstep, ?_, hbud, hle, heq⟩
  have hs := G.shared_state p (qX + 1 + 1) _ p (kX + 1) _ h0X (le_max_right _ _)
    (fun r hr => (hm (show r ≤ qX + 1 by omega)).trans_eq htX) hpX
    h0X (le_max_right _ _) (fun r hr => (hm (show r ≤ kX by omega)).trans_eq htX') hpX
    X hXq hXin
  change t.toChainState.h = _
  rw [hview, hs]

set_option backward.isDefEq.respectTransparency false in
/-- The native final reset with its later actual step located at the honest
proposer's own acceptance. Service and timed report production stay inputs, as do
follow ancestry and, at an equal-height parent, each honest voter's signed and
processed current-entry row at that cut. -/
theorem final_reset_within_of_round_rows (Q : FinalQueryAt S A V cfg M) :
    let H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}
    let P := Q.params.toParams
    let T := Q.start +
      (16 * (healthyDrainLen S Q.index : Time) +
        24 * ((P.δt + (Q.index : Nat) - 1 : Nat) : Time) + 52) * P.Δ +
        4 * ((A.signGap : Time) * P.Δ)
    let lo := Q.start + 4 * P.Δ
    let proposer := NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn
    let native := Simulation.nativeTrace S (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn
    ∀ ΔF hold, Generic.Service Q.trace H Q.gst ΔF Q.deadline hold →
    (∀ af bf m top J s₀ u z k B, lo ≤ af → bf < T →
      Generic.FrameWindow Q.trace H af bf m top J → af ≤ P.slotTime s₀ → s₀ + 2 * S.k ≤ u →
      P.slotTime (u + 1) + 2 * P.Δ + (A.signGap : Time) * P.Δ ≤ bf →
      Generic.HonestProposal Q.trace H proposer u z k B →
      ∃ y i R, y ∈ H (max (Healing.cutZ P Q.gst) (Q.trace.time i)) ∧
        Generic.ReportAt Q.trace y i R ∧
        Q.trace.time i ≤ P.slotTime (u + 1) + 2 * P.Δ + (A.signGap : Time) * P.Δ ∧
        ((Q.trace.state z (k + 1)).fg.σ B.root).h ≤ ((Q.trace.state y i).fg.σ R.root).h) →
    (∀ af bf m top J s₀ u x z p kB kX B X q,
      lo ≤ af → bf < T → Generic.FrameWindow Q.trace H af bf m top J →
      af ≤ P.slotTime s₀ → s₀ + 2 * S.k ≤ u → u + P.δt ≤ x →
      P.slotTime (x + 1) + 2 * P.Δ + (A.signGap : Time) * P.Δ ≤ bf →
      Generic.HonestProposal Q.trace H proposer u z kB B →
      Generic.HonestProposal Q.trace H proposer x p kX X → q + 1 ≤ kX →
      Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
        Q.trace p q (q + 1) X →
      let st := (native.state p (q + 1)).fg
      let ft := (Q.trace.state p (q + 1)).fg
      (∀ pr, X.parent = some pr →
        ∃ W ∈ st.toStore.tree, W.root = pr ∧ B ∈ st.toStore.tree ∧ st.toStore.Anc B W) ∧
      (∀ W : Blk Q.params, X.parent = some W.root → B ∈ ft.tree → ft.Anc B W →
        (ft.σ B.root).h = (ft.σ W.root).h → ∀ v ∈ H (Q.trace.time kX),
        ∃ att j r, Q.trace.SignAt v j att ∧ att.WellFormed ∧ att.val = v ∧
          att.h = (ft.σ W.root).h ∧ att.T = (ft.σ W.root).Th ∧
          Q.trace.time j ≤ Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
            (A.signGap : Time) * Q.params.Δ ∧
          r < q + 1 ∧ Q.trace.ProcessAttAt p r att)) →
    ∃ a, Healing.Growing.IsReset Q.trace H Q.gst a ∧ a ≤ T := by
  intro H P T lo proposer native ΔF hold svc hreport hround
  have hTb : T ≤ Q.run.2.horizon := by
    have hTq : T ≤ Q.query := by
      simpa only [mul_assoc] using (final_reset_budget Q).trans (final_reset_before_query Q)
    have := Q.latency_bounded
    have hΔ := P.hΔ
    have hn : (0 : Time) ≤
        ((goldilocksContract A (contract_coefficients S A)).params.latency .final Q.index : Nat) :=
      Nat.cast_nonneg _
    change Q.query + _ * P.Δ ≤ Q.deadline at this
    nlinarith [Q.deadline_bounded]
  exact final_reset_within_of_suppliers Q ΔF hold svc hreport
    fun af bf m top J s₀ u x z p kB kX B X hlo hbf win hs₀ hu hux hx hB hX => by
      have hslot : P.slotTime x ≤ P.slotTime (x + 1) := by
        rw [Q.params.slotTime_eq, Q.params.slotTime_eq]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ x)
          (mul_nonneg (by norm_num) P.hΔ.le)
      have hg : (0 : Time) ≤ (A.signGap : Time) * P.Δ :=
        mul_nonneg (Nat.cast_nonneg _) P.hΔ.le
      have hkX : Q.trace.time kX = P.slotTime x := by
        rw [hX.proposes.2.2, hX.slot]
      refine final_reset_step_of_round Q hux (by rw [hkX]; linarith [P.hΔ]) hB hX
        fun q hq ho => ?_
      obtain ⟨hfollow, hrows⟩ :=
        hround af bf m top J s₀ u x z p kB kX B X q hlo hbf win hs₀ hu hux hx hB hX hq ho
      refine ⟨hfollow, fun pr hpr heq v hv => ?_⟩
      obtain ⟨W, hW, hWr, hBt, hBW⟩ := hfollow pr hpr
      subst pr
      rw [projectedTrace_state, Simulation.project_eq] at hrows
      obtain ⟨att, _, r, _, _, hval, hh, hT, _, hr, hproc⟩ :=
        hrows W hpr hBt hBW heq v hv
      exact ⟨att, hval, hh, hT, r, hr, hproc⟩

/-- The reset before the query, from `final_reset_within_of_round_rows` and `T ≤ Q.query`. -/
theorem final_reset_of_round_rows (Q : FinalQueryAt S A V cfg M) :
    let H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}
    let P := Q.params.toParams
    let T := Q.start +
      (16 * (healthyDrainLen S Q.index : Time) +
        24 * ((P.δt + (Q.index : Nat) - 1 : Nat) : Time) + 52) * P.Δ +
        4 * ((A.signGap : Time) * P.Δ)
    let lo := Q.start + 4 * P.Δ
    let proposer := NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn
    let native := Simulation.nativeTrace S (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn
    ∀ ΔF hold, Generic.Service Q.trace H Q.gst ΔF Q.deadline hold →
    (∀ af bf m top J s₀ u z k B, lo ≤ af → bf < T →
      Generic.FrameWindow Q.trace H af bf m top J → af ≤ P.slotTime s₀ → s₀ + 2 * S.k ≤ u →
      P.slotTime (u + 1) + 2 * P.Δ + (A.signGap : Time) * P.Δ ≤ bf →
      Generic.HonestProposal Q.trace H proposer u z k B →
      ∃ y i R, y ∈ H (max (Healing.cutZ P Q.gst) (Q.trace.time i)) ∧
        Generic.ReportAt Q.trace y i R ∧
        Q.trace.time i ≤ P.slotTime (u + 1) + 2 * P.Δ + (A.signGap : Time) * P.Δ ∧
        ((Q.trace.state z (k + 1)).fg.σ B.root).h ≤ ((Q.trace.state y i).fg.σ R.root).h) →
    (∀ af bf m top J s₀ u x z p kB kX B X q,
      lo ≤ af → bf < T → Generic.FrameWindow Q.trace H af bf m top J →
      af ≤ P.slotTime s₀ → s₀ + 2 * S.k ≤ u → u + P.δt ≤ x →
      P.slotTime (x + 1) + 2 * P.Δ + (A.signGap : Time) * P.Δ ≤ bf →
      Generic.HonestProposal Q.trace H proposer u z kB B →
      Generic.HonestProposal Q.trace H proposer x p kX X → q + 1 ≤ kX →
      Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
        Q.trace p q (q + 1) X →
      let st := (native.state p (q + 1)).fg
      let ft := (Q.trace.state p (q + 1)).fg
      (∀ pr, X.parent = some pr →
        ∃ W ∈ st.toStore.tree, W.root = pr ∧ B ∈ st.toStore.tree ∧ st.toStore.Anc B W) ∧
      (∀ W : Blk Q.params, X.parent = some W.root → B ∈ ft.tree → ft.Anc B W →
        (ft.σ B.root).h = (ft.σ W.root).h → ∀ v ∈ H (Q.trace.time kX),
        ∃ att j r, Q.trace.SignAt v j att ∧ att.WellFormed ∧ att.val = v ∧
          att.h = (ft.σ W.root).h ∧ att.T = (ft.σ W.root).Th ∧
          Q.trace.time j ≤ Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
            (A.signGap : Time) * Q.params.Δ ∧
          r < q + 1 ∧ Q.trace.ProcessAttAt p r att)) →
    ∃ a, Healing.Growing.IsReset Q.trace H Q.gst a ∧ a ≤ Q.query := by
  intro H P T lo proposer native ΔF hold svc hreport hround
  obtain ⟨a, ha, hat⟩ := final_reset_within_of_round_rows Q ΔF hold svc hreport hround
  exact ⟨a, ha, hat.trans (by
    simpa only [mul_assoc] using (final_reset_budget Q).trans (final_reset_before_query Q))⟩

end Consensus.Goldilocks.Dynasty.FinalProgress
end
