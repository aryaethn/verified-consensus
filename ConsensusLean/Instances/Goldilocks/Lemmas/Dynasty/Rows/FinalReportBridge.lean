module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalWarmParent
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalResetStep
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalReportPassage
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalLaterReport
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SignGap
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.SelectedFinalTiming
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedOwnOrder
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.AcceptanceUnique
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalPlateauHeight
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalRowCover
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalService
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.OwnPlacement
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowProposal
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Honest reports below a later proposer's held parent -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

/-- An honest report `C` above a warm ancestor in a frame window from `ts s₀` is
held by a later honest proposer at its own acceptance and is a store ancestor of
the proposal's parent. -/
theorem final_report_parent_bridge (Q : FinalQueryAt S A V cfg M)
    {s₀ u N m x : Nat} {hi : Time} {top : Prop} {J B C X : Blk Q.params}
    (hdl : hi ≤ Q.deadline)
    (win : Generic.FrameWindow Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) (Q.params.ts s₀) hi m top J)
    (hm : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts s₀)
    (hwarm : s₀ + 2 * Q.params.k ≤ u) (hN : Q.params.ts N + Q.params.Δ ≤ hi)
    {y : Fin (Fintype.card V)} {i : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i))
    (hrep : Generic.ReportAt Q.trace y i C) (hBs : B.slot = u)
    (hBC : Anc (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B C)
    (hihi : Q.trace.time i ≤ hi) (ht : Q.trace.time i < Q.params.ts x) (hxN : x ≤ N)
    {p : Fin (Fintype.card V)} {kX q : Nat}
    (hpX : Generic.HonestProposal Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) x p kX X)
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace p q (q + 1) X)
    (htq : Q.trace.time (q + 1) = Q.params.ts x) :
    let st := ((Simulation.nativeTrace S
      (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn).state p (q + 1)).fg
    ∀ pr, X.parent = some pr →
      ∃ P ∈ st.toStore.tree, P.root = pr ∧ C ∈ st.toStore.tree ∧ st.toStore.Anc C P := by
  refine final_warm_parent_ancestry Q hpX ho htq fun ellp d pay hcp hcall hd => ?_
  obtain ⟨_, _, _, _, _, _, htime, _⟩ := (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho
  refine final_report_later_proposal_head Q hdl win hm hwarm hN hy hrep hBs hBC hihi ht hxN
    ?_ hcp hcall (htime.trans htq) hd
  rw [htime, htq]
  intro hfa
  apply hpX.honest
  exact Q.run.2.faultyAt_mono
    (by change Q.params.ts x ≤ Q.params.toParams.slotTime x + Q.params.Δ
        rw [Q.params.slotTime_eq]
        exact le_add_of_nonneg_right Q.params.toParams.hΔ.le) hfa

set_option backward.isDefEq.respectTransparency false in
/-- An honest designated proposal's own acceptance is at its slot time, by an
honest proposer. -/
private theorem own_acceptance_time (Q : FinalQueryAt S A V cfg M)
    {x : Nat} {p : Fin (Fintype.card V)} {kX q : Nat} {X : Blk Q.params}
    (hX : Generic.HonestProposal Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) x p kX X)
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace p q (q + 1) X) :
    Q.run.2.key p ∉ Q.run.2.faultyAt (Q.params.ts X.slot) ∧
      Q.trace.time (q + 1) = Q.params.ts x := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hpx : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.params.ts X.slot) := by
    intro hfa
    apply hX.honest
    exact Q.run.2.faultyAt_mono (show Q.params.ts X.slot ≤
      Q.params.toParams.slotTime x + Q.params.Δ by
        rw [hX.slot, Q.params.slotTime_eq]
        exact le_add_of_nonneg_right Q.params.toParams.hΔ.le) hfa
  refine ⟨hpx, ?_⟩
  obtain ⟨q', _, ho', ht'⟩ := Simulation.projectedTrace_proposes_ownProposalAt_before
    S policy Q.run.2 Q.hn Q.valid Q.noCollision hX.proposes hpx
  have c := ((Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho).choose_spec.2.2.2.2.1
  have c' := ((Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho').choose_spec.2.2.2.2.1
  have he := native_accept_unique S policy Q.run.2 Q.hn
    ((projectedTrace_callAt S policy Q.run.2 Q.hn _ _ _).mp c)
    ((projectedTrace_callAt S policy Q.run.2 Q.hn _ _ _).mp c')
  rw [he, ht', hX.slot]

set_option backward.isDefEq.respectTransparency false in
/-- The native final reset with the later step's follow ancestry and each voter's
report bridge discharged by honest-report propagation. Service and timed report
production stay inputs, as do one honest report above the warm proposal before the
later slot and the per-voter signed, processed row given the report bridge. -/
theorem final_reset_within_of_reports (Q : FinalQueryAt S A V cfg M) :
    let H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}
    let P := Q.params.toParams
    let T := Q.start +
      (16 * (healthyDrainLen S Q.index : Time) +
        24 * ((P.δt + (Q.index : Nat) - 1 : Nat) : Time) + 52) * P.Δ +
        4 * ((A.signGap : Time) * P.Δ)
    let lo := Q.start + 4 * P.Δ
    let proposer := NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn
    ∀ ΔF hold, Generic.Service Q.trace H Q.gst ΔF Q.deadline hold →
    (∀ af bf m top J s₀ u z k B, lo ≤ af → bf < T →
      Generic.FrameWindow Q.trace H af bf m top J → af ≤ P.slotTime s₀ → s₀ + 2 * S.k ≤ u →
      P.slotTime (u + 1) + 2 * P.Δ + (A.signGap : Time) * P.Δ ≤ bf →
      Generic.HonestProposal Q.trace H proposer u z k B →
      ∃ y i R, y ∈ H (max (Healing.cutZ P Q.gst) (Q.trace.time i)) ∧
        Generic.ReportAt Q.trace y i R ∧
        Q.trace.time i ≤ P.slotTime (u + 1) + 2 * P.Δ + (A.signGap : Time) * P.Δ ∧
        ((Q.trace.state z (k + 1)).fg.σ B.root).h ≤ ((Q.trace.state y i).fg.σ R.root).h) →
    (∀ af bf m top J s₀ u x z p kB kX B X,
      lo ≤ af → bf < T → Generic.FrameWindow Q.trace H af bf m top J →
      af ≤ P.slotTime s₀ → s₀ + 2 * S.k ≤ u → u + P.δt ≤ x →
      P.slotTime (x + 1) + 2 * P.Δ + (A.signGap : Time) * P.Δ ≤ bf →
      Generic.HonestProposal Q.trace H proposer u z kB B →
      Generic.HonestProposal Q.trace H proposer x p kX X →
      ∃ y i C, y ∈ H (Q.trace.time i) ∧ Generic.ReportAt Q.trace y i C ∧
        Anc (Q.trace.HonestBlocksAt H) B C ∧ Q.trace.time i < Q.params.ts x) →
    (∀ af bf m top J s₀ u x z p kB kX B X q,
      lo ≤ af → bf < T → Generic.FrameWindow Q.trace H af bf m top J →
      af ≤ P.slotTime s₀ → s₀ + 2 * S.k ≤ u → u + P.δt ≤ x →
      P.slotTime (x + 1) + 2 * P.Δ + (A.signGap : Time) * P.Δ ≤ bf →
      Generic.HonestProposal Q.trace H proposer u z kB B →
      Generic.HonestProposal Q.trace H proposer x p kX X → q + 1 ≤ kX →
      Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
        Q.trace p q (q + 1) X →
      let ft := (Q.trace.state p (q + 1)).fg
      ∀ W : Blk Q.params, X.parent = some W.root → B ∈ ft.tree → ft.Anc B W →
        (ft.σ B.root).h = (ft.σ W.root).h → ∀ v ∈ H (Q.trace.time kX),
        (∀ i C, Generic.ReportAt Q.trace v i C →
          Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ ≤ Q.trace.time i →
          Q.trace.time i ≤ Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
            (A.signGap : Time) * Q.params.Δ →
          Anc (Q.trace.HonestBlocksAt H) B C → C ∈ ft.tree ∧ ft.Anc C W) →
        ∃ att j r, Q.trace.SignAt v j att ∧ att.WellFormed ∧ att.val = v ∧
          att.h = (ft.σ W.root).h ∧ att.T = (ft.σ W.root).Th ∧
          Q.trace.time j ≤ Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
            (A.signGap : Time) * Q.params.Δ ∧
          r < q + 1 ∧ Q.trace.ProcessAttAt p r att) →
    ∃ a, Healing.Growing.IsReset Q.trace H Q.gst a ∧ a ≤ T := by
  intro H P T lo proposer ΔF hold svc hreport hsource hrows
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hΔ := P.hΔ
  have hTd : T ≤ Q.deadline := by
    have hTq : T ≤ Q.query := by
      simpa only [mul_assoc] using (final_reset_budget Q).trans (final_reset_before_query Q)
    have := Q.latency_bounded
    have hn : (0 : Time) ≤
        ((goldilocksContract A (contract_coefficients S A)).params.latency .final Q.index : Nat) :=
      Nat.cast_nonneg _
    change Q.query + _ * P.Δ ≤ Q.deadline at this
    nlinarith
  have hgap : 6 * P.Δ + (A.signGap : Time) * P.Δ < 4 * P.Δ * (S.δt : Time) := by
    have ht := Obligations.signGap_δt A
    have hg : (A.signGap : Time) ≤ 4 * ((A.signGap + 3) / 4 : Nat) := by
      exact_mod_cast (show A.signGap ≤ 4 * ((A.signGap + 3) / 4) by omega)
    have ht' : 3 + (((A.signGap + 3) / 4 : Nat) : Time) ≤ S.δt := by exact_mod_cast ht
    nlinarith
  apply final_reset_within_of_round_rows Q ΔF hold svc hreport
  intro af bf m top J s₀ u x z p kB kX B X q hlo hbf win hs₀ hu hux hx hB hX hq ho
  have hts (a : Nat) : P.slotTime a = Q.params.ts a := by
    rw [Q.params.slotTime_eq]; rfl
  have hux' : Q.params.ts u + 4 * P.Δ * (S.δt : Time) ≤ Q.params.ts x := by
    have := (AC.ts_le_iff Q.params).mpr (show ((u + S.δt : Nat) : Int) ≤ x by
      change u + S.δt ≤ x at hux; exact_mod_cast hux)
    simp only [AC.ACParams.ts] at this ⊢; push_cast at this; nlinarith
  have hsucc (a : Nat) : Q.params.ts (a + 1 : Nat) = Q.params.ts a + 4 * P.Δ := by
    simp only [AC.ACParams.ts]; push_cast; ring
  have hm : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts s₀ := by
    have : lo ≤ Q.params.ts s₀ := hlo.trans (hts s₀ ▸ hs₀)
    change AC.gbar Q.gst + 19 * Q.run.1.ΔAC + 1 + 4 * P.Δ ≤ _ at this
    have := Q.run.1.ΔAC_pos
    change _ ≤ _; linarith
  have hN : Q.params.ts x + Q.params.Δ ≤ bf := by
    have := hsucc x; rw [hts] at hx
    linarith [mul_nonneg (Nat.cast_nonneg A.signGap) hΔ.le]
  have hlo' : af ≤ Q.params.ts s₀ := hs₀.trans_eq (hts s₀)
  have win' : Generic.FrameWindow Q.trace H (Q.params.ts s₀) bf m top J :=
    ⟨fun y i hy h₁ h₂ => win.M_eq y i hy (hlo'.trans h₁) h₂,
      fun y i hy h₁ h₂ => win.top_iff y i hy (hlo'.trans h₁) h₂,
      fun y i hy h₁ h₂ => win.root_eq y i hy (hlo'.trans h₁) h₂⟩
  have hdl : bf ≤ Q.deadline := hbf.le.trans hTd
  obtain ⟨hpx, htq⟩ := own_acceptance_time Q hX ho
  obtain ⟨y, i, C, hy, hrep, hBC, hit⟩ :=
    hsource af bf m top J s₀ u x z p kB kX B X hlo hbf win hs₀ hu hux hx hB hX
  have hfollow := final_warm_parent_ancestry Q hX ho htq fun ell d pay hc hcall hd => by
    obtain ⟨_, _, _, _, _, _, htime, _⟩ := (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho
    have hz : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time q) := by
      rw [htime, htq, ← hX.slot]; exact hpx
    exact hBC.trans (final_report_later_proposal_head Q hdl win' hm hu hN hy hrep hB.slot hBC
      (hit.le.trans (by linarith)) hit le_rfl hz hc hcall (htime.trans htq) hd)
  refine ⟨hfollow, ?_⟩
  intro W hW hBt hBW heq v hv
  apply hrows af bf m top J s₀ u x z p kB kX B X q hlo hbf win hs₀ hu hux hx hB hX hq ho
    W hW hBt hBW heq v hv
  intro i' C' hrep' hlo' hhi' hBC'
  have hkX : Q.trace.time kX = Q.params.ts x := by rw [hX.proposes.2.2, hX.slot, hts]
  have hit' : Q.trace.time i' < Q.params.ts x := by
    have := hsucc u; linarith
  have hvi : Q.run.2.key v ∉ Q.run.2.faultyAt (Q.trace.time i') := fun hfa =>
    hv (Q.run.2.faultyAt_mono (by rw [hkX]; exact hit'.le) hfa)
  obtain ⟨Pw, hPw, hPr, hCt, hCP⟩ := final_report_parent_bridge Q hdl win' hm hu hN hvi hrep'
    hB.slot hBC' (hit'.le.trans (by linarith)) hit' le_rfl hX ho htq W.root hW
  have hsub : ∀ D, D ∈ (Q.trace.state p (q + 1)).fg.tree →
      D ∈ Q.trace.HonestBlocksAt H := fun D hD =>
    ⟨p, q + 1, Q.trace.time (q + 1),
      Simulation.projectedTrace_time_nonneg S policy Q.run.2 Q.hn Q.valid _,
      fun j hj => Simulation.projectedTrace_time_mono S policy Q.run.2 Q.hn Q.valid hj.le,
      by rw [htq, ← hX.slot]; exact hpx, hD⟩
  have hWt : W ∈ (Q.trace.state p (q + 1)).fg.tree := by
    by_cases hne : B = W
    · exact hne ▸ hBt
    · exact (hBW.mem hne).2
  rw [projectedTrace_state, Simulation.project_eq]
  have hPw' : Pw ∈ (Q.trace.state p (q + 1)).fg.tree := by
    rw [projectedTrace_state, Simulation.project_eq]; exact hPw
  obtain rfl : Pw = W := Simulation.projectedTrace_honest_blocks_root_injective S policy Q.run.2
    Q.hn Q.valid Q.noCollision (hsub _ hPw') (hsub _ hWt) hPr
  exact ⟨hCt, hCP⟩

/-- The reset before the query, from `final_reset_within_of_reports` and `T ≤ Q.query`. -/
theorem final_reset_of_reports (Q : FinalQueryAt S A V cfg M) :
    let H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}
    let P := Q.params.toParams
    let T := Q.start +
      (16 * (healthyDrainLen S Q.index : Time) +
        24 * ((P.δt + (Q.index : Nat) - 1 : Nat) : Time) + 52) * P.Δ +
        4 * ((A.signGap : Time) * P.Δ)
    let lo := Q.start + 4 * P.Δ
    let proposer := NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn
    ∀ ΔF hold, Generic.Service Q.trace H Q.gst ΔF Q.deadline hold →
    (∀ af bf m top J s₀ u z k B, lo ≤ af → bf < T →
      Generic.FrameWindow Q.trace H af bf m top J → af ≤ P.slotTime s₀ → s₀ + 2 * S.k ≤ u →
      P.slotTime (u + 1) + 2 * P.Δ + (A.signGap : Time) * P.Δ ≤ bf →
      Generic.HonestProposal Q.trace H proposer u z k B →
      ∃ y i R, y ∈ H (max (Healing.cutZ P Q.gst) (Q.trace.time i)) ∧
        Generic.ReportAt Q.trace y i R ∧
        Q.trace.time i ≤ P.slotTime (u + 1) + 2 * P.Δ + (A.signGap : Time) * P.Δ ∧
        ((Q.trace.state z (k + 1)).fg.σ B.root).h ≤ ((Q.trace.state y i).fg.σ R.root).h) →
    (∀ af bf m top J s₀ u x z p kB kX B X,
      lo ≤ af → bf < T → Generic.FrameWindow Q.trace H af bf m top J →
      af ≤ P.slotTime s₀ → s₀ + 2 * S.k ≤ u → u + P.δt ≤ x →
      P.slotTime (x + 1) + 2 * P.Δ + (A.signGap : Time) * P.Δ ≤ bf →
      Generic.HonestProposal Q.trace H proposer u z kB B →
      Generic.HonestProposal Q.trace H proposer x p kX X →
      ∃ y i C, y ∈ H (Q.trace.time i) ∧ Generic.ReportAt Q.trace y i C ∧
        Anc (Q.trace.HonestBlocksAt H) B C ∧ Q.trace.time i < Q.params.ts x) →
    (∀ af bf m top J s₀ u x z p kB kX B X q,
      lo ≤ af → bf < T → Generic.FrameWindow Q.trace H af bf m top J →
      af ≤ P.slotTime s₀ → s₀ + 2 * S.k ≤ u → u + P.δt ≤ x →
      P.slotTime (x + 1) + 2 * P.Δ + (A.signGap : Time) * P.Δ ≤ bf →
      Generic.HonestProposal Q.trace H proposer u z kB B →
      Generic.HonestProposal Q.trace H proposer x p kX X → q + 1 ≤ kX →
      Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
        Q.trace p q (q + 1) X →
      let ft := (Q.trace.state p (q + 1)).fg
      ∀ W : Blk Q.params, X.parent = some W.root → B ∈ ft.tree → ft.Anc B W →
        (ft.σ B.root).h = (ft.σ W.root).h → ∀ v ∈ H (Q.trace.time kX),
        (∀ i C, Generic.ReportAt Q.trace v i C →
          Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ ≤ Q.trace.time i →
          Q.trace.time i ≤ Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
            (A.signGap : Time) * Q.params.Δ →
          Anc (Q.trace.HonestBlocksAt H) B C → C ∈ ft.tree ∧ ft.Anc C W) →
        ∃ att j r, Q.trace.SignAt v j att ∧ att.WellFormed ∧ att.val = v ∧
          att.h = (ft.σ W.root).h ∧ att.T = (ft.σ W.root).Th ∧
          Q.trace.time j ≤ Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
            (A.signGap : Time) * Q.params.Δ ∧
          r < q + 1 ∧ Q.trace.ProcessAttAt p r att) →
    ∃ a, Healing.Growing.IsReset Q.trace H Q.gst a ∧ a ≤ Q.query := by
  intro H P T lo proposer ΔF hold svc hreport hsource hrows
  obtain ⟨a, ha, hat⟩ := final_reset_within_of_reports Q ΔF hold svc hreport hsource hrows
  exact ⟨a, ha, hat.trans (by
    simpa only [mul_assoc] using (final_reset_budget Q).trans (final_reset_before_query Q))⟩

set_option backward.isDefEq.respectTransparency false in
/-- The frame witness of a warm proposal at a voter's report above it: the
window floor and, at a top window, the justified root below it. The witness is
taken at the proposer's own acceptance and carried by the shared stored views. -/
private theorem voter_frame_witness (Q : FinalQueryAt S A V cfg M)
    {af bf : Time} {m : Nat} {top : Prop} {J B C : Blk Q.params}
    (win : Generic.FrameWindow Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) af bf m top J)
    {u : Nat} {z : Fin (Fintype.card V)} {kB : Nat}
    (hB : Generic.HonestProposal Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) u z kB B)
    (hlo : af ≤ Q.params.toParams.slotTime u) (hhi : Q.params.toParams.slotTime u ≤ bf)
    {v : Fin (Fintype.card V)} {i : Nat}
    (hv : Q.run.2.key v ∉ Q.run.2.faultyAt (Q.trace.time i))
    (hR : Generic.ReportAt Q.trace v i C)
    (hBC : Anc (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B C) :
    m - 1 ≤ ((Q.trace.state v i).fg.σ B.root).h ∧
      (top → ((Q.trace.state v i).fg.σ B.root).h = m - 1 →
        Anc (Q.trace.HonestBlocksAt
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) J B) := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hm := Simulation.projectedTrace_time_mono S policy Q.run.2 Q.hn Q.valid
  have hnon := Simulation.projectedTrace_time_nonneg S policy Q.run.2 Q.hn Q.valid
  have hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts B.slot) := by
    intro hf
    apply hB.honest
    apply Q.run.2.faultyAt_mono (show Q.params.ts B.slot ≤
      Q.params.toParams.slotTime u + Q.params.Δ by
        rw [hB.slot]; exact le_add_of_nonneg_right Q.params.toParams.hΔ.le) hf
  obtain ⟨q, _, ho, ht⟩ := Simulation.projectedTrace_proposes_ownProposalAt_before
    S policy Q.run.2 Q.hn Q.valid Q.noCollision hB.proposes hz
  obtain ⟨ell, _, _, _, _, _, hq, _⟩ := (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho
  have hfull := final_full_frame Q (hq ▸ ht ▸ hz)
  have place := ownProposalAt_window_placement S policy Q.run.2 Q.hn Q.valid Q.noCollision
    (projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision)
    ho (ht ▸ hz) ht (show af ≤ Q.trace.time (q + 1) by rw [ht, hB.slot]; exact hlo)
    (show Q.trace.time (q + 1) ≤ bf by rw [ht, hB.slot]; exact hhi) hfull
  obtain ⟨hfloor, hroot⟩ := Healing.Growing.proposal_window_witness_of_placement hm win place hnon
  obtain ⟨_, _, _, _, _, _, _, _, _, hBz, _⟩ :=
    ownProposalAt_placement S policy Q.run.2 Q.hn Q.valid Q.noCollision ho (ht ▸ hz)
  have hzq : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time (q + 1)) := ht ▸ hz
  let hor := max (Q.trace.time (q + 1)) (Q.trace.time i)
  have G := heldStoreGeometry S policy Q.run.2 Q.hn hor Q.valid Q.noCollision
  obtain ⟨ellr, hc, _, hreport⟩ := hR
  have hCv : C ∈ (Q.trace.state v i).fg.tree := by
    have hmem := AC.toFG_mem_frame hreport
    rw [Simulation.projectedTrace_call_frame S policy Q.run.2 Q.hn hc,
      Node.frame_eq, Goldilocks.Store.toFrame_tree] at hmem
    exact hmem.1
  have ha := G.lift_anc v i _ (hnon i) (le_max_right _ _)
    (fun _ hq => hm hq.le) hv B C hBC hCv
  have hBv : B ∈ (Q.trace.state v i).fg.tree := by
    by_cases he : B = C
    · simpa only [he] using hCv
    · exact (ha.mem he).1
  have heq := G.shared_state z (q + 1 + 1) (Q.trace.time (q + 1)) v i (Q.trace.time i)
    (hnon _) (le_max_left _ _) (fun r hr => hm (by omega)) hzq
    (hnon i) (le_max_right _ _) (fun _ hq => hm hq.le) hv B hBz hBv
  rw [← heq]
  exact ⟨hfloor, hroot⟩

set_option backward.isDefEq.respectTransparency false in
/-- The native final reset from report sources. The ready reader's sign-gap
report above each warm proposal supplies both the reset report and the follow
report; each later voter's signed, processed row comes from its own acquired
report, whose parent bridge is discharged by honest-report propagation. Service
with its delivery bound, the reader's source report, and each voter's selection,
renewal, signing-frontier and frame-witness evidence stay inputs. -/
theorem final_reset_within_of_sources (Q : FinalQueryAt S A V cfg M) :
    let H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}
    let P := Q.params.toParams
    let T := Q.start +
      (16 * (healthyDrainLen S Q.index : Time) +
        24 * ((P.δt + (Q.index : Nat) - 1 : Nat) : Time) + 52) * P.Δ +
        4 * ((A.signGap : Time) * P.Δ)
    let lo := Q.start + 4 * P.Δ
    let proposer := NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn
    ∀ ΔF hold, Generic.Service Q.trace H Q.gst ΔF Q.deadline hold →
    6 * P.Δ + (A.signGap : Time) * P.Δ + ΔF ≤ 4 * P.Δ * (S.δt : Time) →
    (∀ af bf m top J s₀ u z k B, lo ≤ af → bf < T →
      Generic.FrameWindow Q.trace H af bf m top J → af ≤ P.slotTime s₀ → s₀ + 2 * S.k ≤ u →
      P.slotTime (u + 1) + 2 * P.Δ + (A.signGap : Time) * P.Δ ≤ bf →
      Generic.HonestProposal Q.trace H proposer u z k B →
      ∃ i R, Q.run.2.key Q.readerKey ∉ Q.run.2.faultyAt
          (max (Healing.cutZ P Q.gst) (Q.trace.time i)) ∧
        Generic.ReportAt Q.trace Q.readerKey i R ∧
        Q.trace.time i ≤ P.slotTime (u + 1) + 2 * P.Δ + (A.signGap : Time) * P.Δ ∧
        Anc (Q.trace.HonestBlocksAt H) B R) →
    (∀ af bf m top J s₀ u x z p kB kX B X q,
      lo ≤ af → bf < T → Generic.FrameWindow Q.trace H af bf m top J →
      af ≤ P.slotTime s₀ → s₀ + 2 * S.k ≤ u → u + P.δt ≤ x →
      P.slotTime (x + 1) + 2 * P.Δ + (A.signGap : Time) * P.Δ ≤ bf →
      Generic.HonestProposal Q.trace H proposer u z kB B →
      Generic.HonestProposal Q.trace H proposer x p kX X → q + 1 ≤ kX →
      Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
        Q.trace p q (q + 1) X →
      ∀ v ∈ H (Q.trace.time kX),
      (∀ {y : Fin (Fintype.card V)} {j : Nat},
        Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
        ∀ {ell : ACLabel (goldilocksNode Q.params)},
        AC.UpdateAt Q.trace.projAC y j u ell →
        Q.trace.time j ≤ bf → B ∈ ell.frame.tree →
        AC.getConfirmation Q.params (Q.trace.projAC.state y j) ell.frame u = some B ∧
        AC.fastSelect Q.params (Q.trace.projAC.state y j) ell.frame u B = some B) ∧
      (S.sign (Model.pubOf Q.run.1) v
          (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ) = true →
        ∃ j ell, AC.UpdateAt Q.trace.projAC v j u ell ∧
          Q.trace.time j = Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ ∧
          B ∈ ell.frame.viableTree ell.frame.tree ∧ ell.frame.viableAncestor B = B ∧
          ¬ AC.conflictsWithLock Q.params (Q.trace.projAC.state v j).locks
            ell.frame (Q.trace.time j) B ∧ B ∈ ell.frame.viableHeads) ∧
      (∀ t, Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ < t →
        t ≤ Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
          (A.signGap : Time) * Q.params.Δ →
        ∀ i ell, Q.trace.projAC.CallAt v i ell → ell.call = .toFG →
        Q.trace.time i = t → ∀ r, u ≤ r →
        Q.params.ts r + 6 * Q.params.Δ < Q.trace.time i →
        ∃ j D CV, AC.FastUpdateAt Q.trace.projAC v j r D CV ∧
          Anc (Q.trace.HonestBlocksAt H) B D ∧
          ∃ C X l, C ∈ ell.frame.viableTree ell.frame.tree ∧
            l ∈ (Q.trace.projAC.state v i).locks ∧
            X ∈ ell.frame.tree ∧ X.root = l.block ∧
            (ell.frame.viableAncestor X).root = C.root ∧ l.fast = true ∧ r ≤ l.slot ∧
            Anc (Q.trace.HonestBlocksAt H) B C) ∧
      (∃ (T' : Time) (hfront : Nat), (∀ y j att, Q.run.2.key y ∉ Q.run.2.faultyAt
          (max (Healing.cutZ P Q.gst) (Q.trace.time j)) →
        Q.trace.SignAt y j att → Q.trace.time j < T' → att.h ≤ hfront) ∧
        Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
          (A.signGap : Time) * Q.params.Δ < T') ∧
      (∀ i C, Generic.ReportAt Q.trace v i C →
        Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ ≤ Q.trace.time i →
        Q.trace.time i ≤ Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
          (A.signGap : Time) * Q.params.Δ →
        Anc (Q.trace.HonestBlocksAt H) B C →
        m - 1 ≤ ((Q.trace.state v i).fg.σ B.root).h ∧
        (top → ((Q.trace.state v i).fg.σ B.root).h = m - 1 →
          Anc (Q.trace.HonestBlocksAt H) J B))) →
    ∃ a, Healing.Growing.IsReset Q.trace H Q.gst a ∧ a ≤ T := by
  intro H P T lo proposer ΔF hold svc hΔF hreader hvoter
  have hΔ := P.hΔ
  have hg0 : (0 : Time) ≤ (A.signGap : Time) * P.Δ := mul_nonneg (Nat.cast_nonneg _) hΔ.le
  have hTd : T ≤ Q.deadline := by
    have hTq : T ≤ Q.query := by
      simpa only [mul_assoc] using (final_reset_budget Q).trans (final_reset_before_query Q)
    have := Q.latency_bounded
    have hn : (0 : Time) ≤
        ((goldilocksContract A (contract_coefficients S A)).params.latency .final Q.index : Nat) :=
      Nat.cast_nonneg _
    change Q.query + _ * P.Δ ≤ Q.deadline at this
    nlinarith
  have hts (a : Nat) : P.slotTime a = Q.params.ts a := by
    rw [Q.params.slotTime_eq]; rfl
  have hsucc (a : Nat) : Q.params.ts (a + 1 : Nat) = Q.params.ts a + 4 * P.Δ := by
    simp only [AC.ACParams.ts]; push_cast; ring
  have hdelta {u x : Nat} (hux : u + P.δt ≤ x) :
      Q.params.ts (u + 1 : Nat) + 2 * P.Δ + (A.signGap : Time) * P.Δ + ΔF ≤
        Q.params.ts x := by
    have := (AC.ts_le_iff Q.params).mpr (show ((u + S.δt : Nat) : Int) ≤ x by
      change u + S.δt ≤ x at hux; exact_mod_cast hux)
    have h2 : Q.params.ts ((u + S.δt : Nat) : Int) = Q.params.ts u + 4 * P.Δ * (S.δt : Time) := by
      simp only [AC.ACParams.ts]; push_cast; change _ = _ + 4 * Q.run.1.ΔAC * _; ring
    have := hsucc u
    linarith
  apply final_reset_within_of_reports Q ΔF hold svc
  · intro af bf m top J s₀ u z k B hlo hbf win hs₀ hu hgap hB
    exact reset_report_of_source Q hB (hreader af bf m top J s₀ u z k B hlo hbf win hs₀ hu hgap hB)
  · intro af bf m top J s₀ u x z p kB kX B X hlo hbf win hs₀ hu hux hx hB hX
    have hux1 := (AC.ts_le_iff Q.params).mpr (show ((u + 1 : Nat) : Int) ≤ (x + 1 : Nat) by
      have : u ≤ x := by change u + S.δt ≤ x at hux; omega
      exact_mod_cast (Nat.succ_le_succ this))
    have hgap : P.slotTime (u + 1) + 2 * P.Δ + (A.signGap : Time) * P.Δ ≤ bf := by
      rw [hts] at hx ⊢; linarith
    obtain ⟨i, R, hi, hR, hit, hBR⟩ :=
      hreader af bf m top J s₀ u z kB B hlo hbf win hs₀ hu hgap hB
    refine ⟨Q.readerKey, i, R, fun hf => hi (Q.run.2.faultyAt_mono (le_max_right _ _) hf),
      hR, hBR, ?_⟩
    have hstrict : 6 * P.Δ + (A.signGap : Time) * P.Δ < 4 * P.Δ * (S.δt : Time) := by
      have ht := Obligations.signGap_δt A
      have hg : (A.signGap : Time) ≤ 4 * ((A.signGap + 3) / 4 : Nat) := by
        exact_mod_cast (show A.signGap ≤ 4 * ((A.signGap + 3) / 4) by omega)
      have ht' : 3 + (((A.signGap + 3) / 4 : Nat) : Time) ≤ S.δt := by exact_mod_cast ht
      nlinarith
    have := (AC.ts_le_iff Q.params).mpr (show ((u + S.δt : Nat) : Int) ≤ x by
      change u + S.δt ≤ x at hux; exact_mod_cast hux)
    have h2 : Q.params.ts ((u + S.δt : Nat) : Int) =
        Q.params.ts u + 4 * P.Δ * (S.δt : Time) := by
      simp only [AC.ACParams.ts]; push_cast; change _ = _ + 4 * Q.run.1.ΔAC * _; ring
    have := hsucc u
    rw [hts] at hit
    linarith
  · intro af bf m top J s₀ u x z p kB kX B X q hlo hbf win hs₀ hu hux hx hB hX hq ho
      ft W hW hBt hBW heq v hv hbridge
    obtain ⟨hsel, hupd, hren, ⟨T', hfront, hna, hbef⟩, hwit⟩ :=
      hvoter af bf m top J s₀ u x z p kB kX B X q hlo hbf win hs₀ hu hux hx hB hX hq ho v hv
    obtain ⟨hpx, htq⟩ := own_acceptance_time Q hX ho
    have hux1 := (AC.ts_le_iff Q.params).mpr (show ((u + 1 : Nat) : Int) ≤ (x + 1 : Nat) by
      have : u ≤ x := by change u + S.δt ≤ x at hux; omega
      exact_mod_cast (Nat.succ_le_succ this))
    have hgap : P.slotTime (u + 1) + 2 * P.Δ + (A.signGap : Time) * P.Δ ≤ bf := by
      rw [hts] at hx ⊢; linarith
    have hdl : bf ≤ Q.deadline := hbf.le.trans hTd
    obtain ⟨hlo', hcut, hmargin, hpub, _⟩ := reset_report_timing Q hlo hs₀ hu hgap hdl
    have hdel := hdelta hux
    have hkX : Q.trace.time kX = Q.params.ts x := by rw [hX.proposes.2.2, hX.slot, hts]
    have hxbf : Q.params.ts x ≤ bf := by
      have := hsucc x; rw [hts] at hx; linarith
    have hvx : Q.run.2.key v ∉ Q.run.2.faultyAt (Q.params.ts x) := by
      have h : v ∈ H (Q.trace.time kX) := hv
      rw [hkX] at h; exact h
    have hsg : Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
        (A.signGap : Time) * Q.params.Δ ≤ Q.params.ts x := by
      rw [hts] at hgap
      have := (AC.ts_le_iff Q.params).mpr (show ((u + S.δt : Nat) : Int) ≤ x by
        change u + S.δt ≤ x at hux; exact_mod_cast hux)
      have h2 : Q.params.ts ((u + S.δt : Nat) : Int) =
          Q.params.ts u + 4 * P.Δ * (S.δt : Time) := by
        simp only [AC.ACParams.ts]; push_cast; change _ = _ + 4 * Q.run.1.ΔAC * _; ring
      have h3 := Obligations.signGap_δt A
      have hg : (A.signGap : Time) ≤ 4 * ((A.signGap + 3) / 4 : Nat) := by
        exact_mod_cast (show A.signGap ≤ 4 * ((A.signGap + 3) / 4) by omega)
      have ht' : 3 + (((A.signGap + 3) / 4 : Nat) : Time) ≤ S.δt := by exact_mod_cast h3
      have := hsucc u
      nlinarith
    have hv' : Q.run.2.key v ∉ Q.run.2.faultyAt
        (max (Healing.cutZ Q.params.toParams Q.gst)
          (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
            (A.signGap : Time) * Q.params.Δ)) := fun hf =>
      hvx (Q.run.2.faultyAt_mono (max_le (hcut.trans (by linarith)) hsg) hf)
    have hc : Q.trace.IsCall p (q + 1) :=
      ⟨_, ((Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho).choose_spec.2.2.2.2.1⟩
    have hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time (q + 1)) := by
      rw [htq, ← hX.slot]; exact hpx
    have hvq : Q.run.2.key v ∉ Q.run.2.faultyAt (Q.trace.time (q + 1)) := by
      rw [htq]; exact hvx
    exact final_acquired_report_row Q win hdl hlo' (hts (u + 1) ▸ hgap) hcut hmargin hpub hv'
      hsel hupd hren svc hna hbef hp hc (htq ▸ hdel) (htq ▸ hxbf.trans hdl) hvq hBt hBW heq
      (fun i C hR h1 h2 hBC => ⟨(hwit i C hR h1 h2 hBC).1, (hwit i C hR h1 h2 hBC).2,
        hbridge i C hR h1 h2 hBC⟩)

/-- The reset before the query, from `final_reset_within_of_sources` and `T ≤ Q.query`. -/
theorem final_reset_of_sources (Q : FinalQueryAt S A V cfg M) :
    let H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}
    let P := Q.params.toParams
    let T := Q.start +
      (16 * (healthyDrainLen S Q.index : Time) +
        24 * ((P.δt + (Q.index : Nat) - 1 : Nat) : Time) + 52) * P.Δ +
        4 * ((A.signGap : Time) * P.Δ)
    let lo := Q.start + 4 * P.Δ
    let proposer := NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn
    ∀ ΔF hold, Generic.Service Q.trace H Q.gst ΔF Q.deadline hold →
    6 * P.Δ + (A.signGap : Time) * P.Δ + ΔF ≤ 4 * P.Δ * (S.δt : Time) →
    (∀ af bf m top J s₀ u z k B, lo ≤ af → bf < T →
      Generic.FrameWindow Q.trace H af bf m top J → af ≤ P.slotTime s₀ → s₀ + 2 * S.k ≤ u →
      P.slotTime (u + 1) + 2 * P.Δ + (A.signGap : Time) * P.Δ ≤ bf →
      Generic.HonestProposal Q.trace H proposer u z k B →
      ∃ i R, Q.run.2.key Q.readerKey ∉ Q.run.2.faultyAt
          (max (Healing.cutZ P Q.gst) (Q.trace.time i)) ∧
        Generic.ReportAt Q.trace Q.readerKey i R ∧
        Q.trace.time i ≤ P.slotTime (u + 1) + 2 * P.Δ + (A.signGap : Time) * P.Δ ∧
        Anc (Q.trace.HonestBlocksAt H) B R) →
    (∀ af bf m top J s₀ u x z p kB kX B X q,
      lo ≤ af → bf < T → Generic.FrameWindow Q.trace H af bf m top J →
      af ≤ P.slotTime s₀ → s₀ + 2 * S.k ≤ u → u + P.δt ≤ x →
      P.slotTime (x + 1) + 2 * P.Δ + (A.signGap : Time) * P.Δ ≤ bf →
      Generic.HonestProposal Q.trace H proposer u z kB B →
      Generic.HonestProposal Q.trace H proposer x p kX X → q + 1 ≤ kX →
      Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
        Q.trace p q (q + 1) X →
      ∀ v ∈ H (Q.trace.time kX),
      (∀ {y : Fin (Fintype.card V)} {j : Nat},
        Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
        ∀ {ell : ACLabel (goldilocksNode Q.params)},
        AC.UpdateAt Q.trace.projAC y j u ell →
        Q.trace.time j ≤ bf → B ∈ ell.frame.tree →
        AC.getConfirmation Q.params (Q.trace.projAC.state y j) ell.frame u = some B ∧
        AC.fastSelect Q.params (Q.trace.projAC.state y j) ell.frame u B = some B) ∧
      (S.sign (Model.pubOf Q.run.1) v
          (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ) = true →
        ∃ j ell, AC.UpdateAt Q.trace.projAC v j u ell ∧
          Q.trace.time j = Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ ∧
          B ∈ ell.frame.viableTree ell.frame.tree ∧ ell.frame.viableAncestor B = B ∧
          ¬ AC.conflictsWithLock Q.params (Q.trace.projAC.state v j).locks
            ell.frame (Q.trace.time j) B ∧ B ∈ ell.frame.viableHeads) ∧
      (∀ t, Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ < t →
        t ≤ Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
          (A.signGap : Time) * Q.params.Δ →
        ∀ i ell, Q.trace.projAC.CallAt v i ell → ell.call = .toFG →
        Q.trace.time i = t → ∀ r, u ≤ r →
        Q.params.ts r + 6 * Q.params.Δ < Q.trace.time i →
        ∃ j D CV, AC.FastUpdateAt Q.trace.projAC v j r D CV ∧
          Anc (Q.trace.HonestBlocksAt H) B D ∧
          ∃ C X l, C ∈ ell.frame.viableTree ell.frame.tree ∧
            l ∈ (Q.trace.projAC.state v i).locks ∧
            X ∈ ell.frame.tree ∧ X.root = l.block ∧
            (ell.frame.viableAncestor X).root = C.root ∧ l.fast = true ∧ r ≤ l.slot ∧
            Anc (Q.trace.HonestBlocksAt H) B C) ∧
      (∃ (T' : Time) (hfront : Nat), (∀ y j att, Q.run.2.key y ∉ Q.run.2.faultyAt
          (max (Healing.cutZ P Q.gst) (Q.trace.time j)) →
        Q.trace.SignAt y j att → Q.trace.time j < T' → att.h ≤ hfront) ∧
        Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
          (A.signGap : Time) * Q.params.Δ < T') ∧
      (∀ i C, Generic.ReportAt Q.trace v i C →
        Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ ≤ Q.trace.time i →
        Q.trace.time i ≤ Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
          (A.signGap : Time) * Q.params.Δ →
        Anc (Q.trace.HonestBlocksAt H) B C →
        m - 1 ≤ ((Q.trace.state v i).fg.σ B.root).h ∧
        (top → ((Q.trace.state v i).fg.σ B.root).h = m - 1 →
          Anc (Q.trace.HonestBlocksAt H) J B))) →
    ∃ a, Healing.Growing.IsReset Q.trace H Q.gst a ∧ a ≤ Q.query := by
  intro H P T lo proposer ΔF hold svc hΔF hreader hvoter
  obtain ⟨a, ha, hat⟩ := final_reset_within_of_sources Q ΔF hold svc hΔF hreader hvoter
  exact ⟨a, ha, hat.trans (by
    simpa only [mul_assoc] using (final_reset_budget Q).trans (final_reset_before_query Q))⟩

set_option backward.isDefEq.respectTransparency false in
/-- The native final reset from report sources at the native service: the
query's own FG service with its release hold, whose delivery bound follows from
the healthy FG delay and the timeout, and each voter's frame witness from the
warm proposal's own acceptance. The reader's source report and each voter's
selection, update, renewal and signing-frontier evidence stay inputs. -/
theorem final_reset_within_of_native_sources (Q : FinalQueryAt S A V cfg M) :
    let H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}
    let P := Q.params.toParams
    let T := Q.start +
      (16 * (healthyDrainLen S Q.index : Time) +
        24 * ((P.δt + (Q.index : Nat) - 1 : Nat) : Time) + 52) * P.Δ +
        4 * ((A.signGap : Time) * P.Δ)
    let lo := Q.start + 4 * P.Δ
    let proposer := NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn
    (∀ af bf m top J s₀ u z k B, lo ≤ af → bf < T →
      Generic.FrameWindow Q.trace H af bf m top J → af ≤ P.slotTime s₀ → s₀ + 2 * S.k ≤ u →
      P.slotTime (u + 1) + 2 * P.Δ + (A.signGap : Time) * P.Δ ≤ bf →
      Generic.HonestProposal Q.trace H proposer u z k B →
      ∃ i R, Q.run.2.key Q.readerKey ∉ Q.run.2.faultyAt
          (max (Healing.cutZ P Q.gst) (Q.trace.time i)) ∧
        Generic.ReportAt Q.trace Q.readerKey i R ∧
        Q.trace.time i ≤ P.slotTime (u + 1) + 2 * P.Δ + (A.signGap : Time) * P.Δ ∧
        Anc (Q.trace.HonestBlocksAt H) B R) →
    (∀ af bf m top J s₀ u x z p kB kX B X q,
      lo ≤ af → bf < T → Generic.FrameWindow Q.trace H af bf m top J →
      af ≤ P.slotTime s₀ → s₀ + 2 * S.k ≤ u → u + P.δt ≤ x →
      P.slotTime (x + 1) + 2 * P.Δ + (A.signGap : Time) * P.Δ ≤ bf →
      Generic.HonestProposal Q.trace H proposer u z kB B →
      Generic.HonestProposal Q.trace H proposer x p kX X → q + 1 ≤ kX →
      Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
        Q.trace p q (q + 1) X →
      ∀ v ∈ H (Q.trace.time kX),
      (∀ {y : Fin (Fintype.card V)} {j : Nat},
        Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
        ∀ {ell : ACLabel (goldilocksNode Q.params)},
        AC.UpdateAt Q.trace.projAC y j u ell →
        Q.trace.time j ≤ bf → B ∈ ell.frame.tree →
        AC.getConfirmation Q.params (Q.trace.projAC.state y j) ell.frame u = some B ∧
        AC.fastSelect Q.params (Q.trace.projAC.state y j) ell.frame u B = some B) ∧
      (S.sign (Model.pubOf Q.run.1) v
          (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ) = true →
        ∃ j ell, AC.UpdateAt Q.trace.projAC v j u ell ∧
          Q.trace.time j = Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ ∧
          B ∈ ell.frame.viableTree ell.frame.tree ∧ ell.frame.viableAncestor B = B ∧
          ¬ AC.conflictsWithLock Q.params (Q.trace.projAC.state v j).locks
            ell.frame (Q.trace.time j) B ∧ B ∈ ell.frame.viableHeads) ∧
      (∀ t, Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ < t →
        t ≤ Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
          (A.signGap : Time) * Q.params.Δ →
        ∀ i ell, Q.trace.projAC.CallAt v i ell → ell.call = .toFG →
        Q.trace.time i = t → ∀ r, u ≤ r →
        Q.params.ts r + 6 * Q.params.Δ < Q.trace.time i →
        ∃ j D CV, AC.FastUpdateAt Q.trace.projAC v j r D CV ∧
          Anc (Q.trace.HonestBlocksAt H) B D ∧
          ∃ C X l, C ∈ ell.frame.viableTree ell.frame.tree ∧
            l ∈ (Q.trace.projAC.state v i).locks ∧
            X ∈ ell.frame.tree ∧ X.root = l.block ∧
            (ell.frame.viableAncestor X).root = C.root ∧ l.fast = true ∧ r ≤ l.slot ∧
            Anc (Q.trace.HonestBlocksAt H) B C) ∧
      (∃ (T' : Time) (hfront : Nat), (∀ y j att, Q.run.2.key y ∉ Q.run.2.faultyAt
          (max (Healing.cutZ P Q.gst) (Q.trace.time j)) →
        Q.trace.SignAt y j att → Q.trace.time j < T' → att.h ≤ hfront) ∧
        Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
          (A.signGap : Time) * Q.params.Δ < T')) →
    ∃ a, Healing.Growing.IsReset Q.trace H Q.gst a ∧ a ≤ T := by
  intro H P T lo proposer hreader hvoter
  let ΔF := Q.run.1.ΔFG + (A.releaseGap : Time) * Q.run.1.ΔAC
  let hold := (A.releaseGap : Time) * Q.run.1.ΔAC
  have svc0 := final_service Q
  have svc : Generic.Service Q.trace H Q.gst ΔF Q.deadline hold :=
    ⟨svc0.deltaF, svc0.message, svc0.block, svc0.relay,
      fun x i att hx hs hh y j hy hc hj hd =>
        svc0.signedRow x i att hx hs hh y j hy hc (hj.trans Q.deadline_bounded) hd,
      svc0.hold_le⟩
  have hts (a : Nat) : P.slotTime a = Q.params.ts a := by
    rw [Q.params.slotTime_eq]; rfl
  have hΔF : 6 * P.Δ + (A.signGap : Time) * P.Δ + ΔF ≤ 4 * P.Δ * (S.δt : Time) := by
    have h := final_row_delivery_slack Q (u := 0) (x := S.δt) (by omega) le_rfl
    rw [hts, hts] at h
    simp only [AC.ACParams.ts] at h
    push_cast at h
    change _ ≤ 4 * Q.run.1.ΔAC * _
    change 6 * Q.run.1.ΔAC + _ + _ ≤ _
    linarith
  apply final_reset_within_of_sources Q ΔF hold svc hΔF hreader
  intro af bf m top J s₀ u x z p kB kX B X q hlo hbf win hs₀ hu hux hx hB hX hq ho v hv
  obtain ⟨hsel, hupd, hren, hfront⟩ :=
    hvoter af bf m top J s₀ u x z p kB kX B X q hlo hbf win hs₀ hu hux hx hB hX hq ho v hv
  refine ⟨hsel, hupd, hren, hfront, fun i C hR _ h2 hBC => ?_⟩
  have hsu : P.slotTime s₀ ≤ P.slotTime u := by
    rw [hts, hts]; exact (AC.ts_le_iff Q.params).mpr (by exact_mod_cast (show s₀ ≤ u by omega))
  have hux1 : P.slotTime u ≤ P.slotTime (x + 1) := by
    rw [hts, hts]; exact (AC.ts_le_iff Q.params).mpr (by
      change u + S.δt ≤ x at hux; exact_mod_cast (show u ≤ x + 1 by omega))
  have hg0 : (0 : Time) ≤ (A.signGap : Time) * P.Δ := mul_nonneg (Nat.cast_nonneg _) P.hΔ.le
  have hkX : Q.trace.time kX = P.slotTime x := by rw [hX.proposes.2.2, hX.slot]
  have hix : Q.trace.time i ≤ Q.trace.time kX := by
    have h := final_row_delivery_slack Q hux (h2.trans_eq (by rw [hts]))
    rw [hkX]; linarith [svc0.deltaF]
  have hvi : Q.run.2.key v ∉ Q.run.2.faultyAt (Q.trace.time i) := fun hf =>
    hv (Q.run.2.faultyAt_mono hix hf)
  exact voter_frame_witness Q win hB (hs₀.trans hsu) (by linarith [P.hΔ]) hvi hR hBC

/-- The reset before the query, from `final_reset_within_of_native_sources` and `T ≤ Q.query`. -/
theorem final_reset_of_native_sources (Q : FinalQueryAt S A V cfg M) :
    let H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}
    let P := Q.params.toParams
    let T := Q.start +
      (16 * (healthyDrainLen S Q.index : Time) +
        24 * ((P.δt + (Q.index : Nat) - 1 : Nat) : Time) + 52) * P.Δ +
        4 * ((A.signGap : Time) * P.Δ)
    let lo := Q.start + 4 * P.Δ
    let proposer := NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn
    (∀ af bf m top J s₀ u z k B, lo ≤ af → bf < T →
      Generic.FrameWindow Q.trace H af bf m top J → af ≤ P.slotTime s₀ → s₀ + 2 * S.k ≤ u →
      P.slotTime (u + 1) + 2 * P.Δ + (A.signGap : Time) * P.Δ ≤ bf →
      Generic.HonestProposal Q.trace H proposer u z k B →
      ∃ i R, Q.run.2.key Q.readerKey ∉ Q.run.2.faultyAt
          (max (Healing.cutZ P Q.gst) (Q.trace.time i)) ∧
        Generic.ReportAt Q.trace Q.readerKey i R ∧
        Q.trace.time i ≤ P.slotTime (u + 1) + 2 * P.Δ + (A.signGap : Time) * P.Δ ∧
        Anc (Q.trace.HonestBlocksAt H) B R) →
    (∀ af bf m top J s₀ u x z p kB kX B X q,
      lo ≤ af → bf < T → Generic.FrameWindow Q.trace H af bf m top J →
      af ≤ P.slotTime s₀ → s₀ + 2 * S.k ≤ u → u + P.δt ≤ x →
      P.slotTime (x + 1) + 2 * P.Δ + (A.signGap : Time) * P.Δ ≤ bf →
      Generic.HonestProposal Q.trace H proposer u z kB B →
      Generic.HonestProposal Q.trace H proposer x p kX X → q + 1 ≤ kX →
      Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
        Q.trace p q (q + 1) X →
      ∀ v ∈ H (Q.trace.time kX),
      (∀ {y : Fin (Fintype.card V)} {j : Nat},
        Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
        ∀ {ell : ACLabel (goldilocksNode Q.params)},
        AC.UpdateAt Q.trace.projAC y j u ell →
        Q.trace.time j ≤ bf → B ∈ ell.frame.tree →
        AC.getConfirmation Q.params (Q.trace.projAC.state y j) ell.frame u = some B ∧
        AC.fastSelect Q.params (Q.trace.projAC.state y j) ell.frame u B = some B) ∧
      (S.sign (Model.pubOf Q.run.1) v
          (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ) = true →
        ∃ j ell, AC.UpdateAt Q.trace.projAC v j u ell ∧
          Q.trace.time j = Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ ∧
          B ∈ ell.frame.viableTree ell.frame.tree ∧ ell.frame.viableAncestor B = B ∧
          ¬ AC.conflictsWithLock Q.params (Q.trace.projAC.state v j).locks
            ell.frame (Q.trace.time j) B ∧ B ∈ ell.frame.viableHeads) ∧
      (∀ t, Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ < t →
        t ≤ Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
          (A.signGap : Time) * Q.params.Δ →
        ∀ i ell, Q.trace.projAC.CallAt v i ell → ell.call = .toFG →
        Q.trace.time i = t → ∀ r, u ≤ r →
        Q.params.ts r + 6 * Q.params.Δ < Q.trace.time i →
        ∃ j D CV, AC.FastUpdateAt Q.trace.projAC v j r D CV ∧
          Anc (Q.trace.HonestBlocksAt H) B D ∧
          ∃ C X l, C ∈ ell.frame.viableTree ell.frame.tree ∧
            l ∈ (Q.trace.projAC.state v i).locks ∧
            X ∈ ell.frame.tree ∧ X.root = l.block ∧
            (ell.frame.viableAncestor X).root = C.root ∧ l.fast = true ∧ r ≤ l.slot ∧
            Anc (Q.trace.HonestBlocksAt H) B C) ∧
      (∃ (T' : Time) (hfront : Nat), (∀ y j att, Q.run.2.key y ∉ Q.run.2.faultyAt
          (max (Healing.cutZ P Q.gst) (Q.trace.time j)) →
        Q.trace.SignAt y j att → Q.trace.time j < T' → att.h ≤ hfront) ∧
        Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
          (A.signGap : Time) * Q.params.Δ < T')) →
    ∃ a, Healing.Growing.IsReset Q.trace H Q.gst a ∧ a ≤ Q.query := by
  intro H P T lo proposer hreader hvoter
  obtain ⟨a, ha, hat⟩ := final_reset_within_of_native_sources Q hreader hvoter
  exact ⟨a, ha, hat.trans (by
    simpa only [mul_assoc] using (final_reset_budget Q).trans (final_reset_before_query Q))⟩

end Consensus.Goldilocks.Dynasty.FinalProgress
end
