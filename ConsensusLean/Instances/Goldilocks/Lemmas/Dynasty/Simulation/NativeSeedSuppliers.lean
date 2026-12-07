module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalProgress
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.Obligations
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.AC
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.FGProjection
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSeedHeight
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalReportBridge
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.RoundPlacement
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun

public section

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape

/-- A mature seed-to-child slot gap pays the actual native parent's entry age.
Only the equal-height case needs maturity; neither row placement nor a quorum
budget is needed for this supplier. -/
theorem native_seed_parent_maturity
    {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (P : ∀ n, Valset.FGPolicy n)
    (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
    (hn : 1 ≤ Fintype.card V)
    {p : Fin (Fintype.card V)} {k u x : Nat}
    {B Pr X : Blk (S.params (Model.pubOf E) hn)}
    (hB : B ∈ ((projectedTrace S P rho hn).state p k).fg.tree)
    (hBP : ((projectedTrace S P rho hn).state p k).fg.Anc B Pr)
    (hBs : B.slot = u) (hXs : X.slot = x) (hgap : u + S.δt ≤ x)
    (heq : (((projectedTrace S P rho hn).state p k).fg.σ Pr.root).h =
      (((projectedTrace S P rho hn).state p k).fg.σ B.root).h) :
    (((projectedTrace S P rho hn).state p k).fg.σ Pr.root).ThSlot +
      (S.params (Model.pubOf E) hn).toParams.fg.δt ≤ X.slot := by
  rw [projectedTrace_state, Simulation.project_eq] at hB hBP heq ⊢
  have hage := ancestor_entry_age
    (Simulation.nativeTrace_store_reachable S P rho hn p k) hB hBP heq.symm
  rw [hBs] at hage
  change _ + S.δt ≤ X.slot
  rw [hXs]
  exact (Nat.add_le_add_right hage S.δt).trans hgap

namespace FinalProgress
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

set_option backward.isDefEq.respectTransparency false in
/-- A higher warm report forces the actual later proposal parent above the
seed. Native report passage supplies ancestry; separately honest held readers
share the seed's replay state. The conclusion is the strict growth supplier
of the selected seed-height step, at the own acceptance pre-cut. -/
theorem final_seed_parent_above_report (Q : FinalQueryAt S A V cfg M)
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
    (hC : C ∈ (Q.trace.state y i).fg.tree)
    (hhigher : ((Q.trace.state y i).fg.σ B.root).h <
      ((Q.trace.state y i).fg.σ C.root).h)
    (hihi : Q.trace.time i ≤ hi) (ht : Q.trace.time i < Q.params.ts x) (hxN : x ≤ N)
    {p : Fin (Fintype.card V)} {kX q : Nat}
    (hpX : Generic.HonestProposal Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) x p kX X)
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace p q (q + 1) X)
    (htq : Q.trace.time (q + 1) = Q.params.ts x) :
    ∀ pr, X.parent = some pr →
      ((Q.trace.state p (q + 1)).fg.σ B.root).h <
        ((Q.trace.state p (q + 1)).fg.σ pr).h := by
  intro pr hpr
  let policy := fun n => (cfg.policies M n).toFGPolicy
  let H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}
  have htime := Simulation.projectedTrace_time_mono S policy Q.run.2 Q.hn Q.valid
  have h0 := Simulation.projectedTrace_time_nonneg S policy Q.run.2 Q.hn Q.valid
  have hp : p ∈ H (Q.trace.time (q + 1)) := by
    rw [htq]
    intro hf
    apply hpX.honest
    exact Q.run.2.faultyAt_mono
      (by change Q.params.ts x ≤ Q.params.toParams.slotTime x + Q.params.Δ
          rw [Q.params.slotTime_eq]
          exact le_add_of_nonneg_right Q.params.toParams.hΔ.le) hf
  obtain ⟨Pr, hPr, hPrr, hCp, hCPr⟩ := final_report_parent_bridge Q hdl win hm hwarm hN
    hy hrep hBs hBC hihi ht hxN hpX ho htq pr hpr
  have hPr' : Pr ∈ (Q.trace.state p (q + 1)).fg.tree := by
    rw [projectedTrace_state, Simulation.project_eq]
    exact hPr
  have hCp' : C ∈ (Q.trace.state p (q + 1)).fg.tree := by
    rw [projectedTrace_state, Simulation.project_eq]
    exact hCp
  have hCPr' : (Q.trace.state p (q + 1)).fg.Anc C Pr := by
    rw [projectedTrace_state, Simulation.project_eq]
    exact hCPr
  have hxb : Q.trace.time (q + 1) ≤ hi := by
    rw [htq]
    exact ((AC.ts_le_iff Q.params).mpr (by exact_mod_cast hxN)).trans
      ((le_add_of_nonneg_right Q.params.toParams.hΔ.le).trans hN)
  have G := heldStoreGeometry S policy Q.run.2 Q.hn hi Q.valid Q.noCollision
  have localB := G.lift_anc y i (Q.trace.time i) (h0 i) hihi
    (fun j hj => htime hj.le) hy B C hBC hC
  have hBy : B ∈ (Q.trace.state y i).fg.tree := by
    by_cases he : B = C
    · exact he ▸ hC
    · exact (localB.mem he).1
  have hBCp := G.lift_anc p (q + 1) (Q.trace.time (q + 1)) (h0 _) hxb
    (fun j hj => htime hj.le) hp B C hBC hCp'
  have hBp : B ∈ (Q.trace.state p (q + 1)).fg.tree := by
    by_cases he : B = C
    · exact he ▸ hCp'
    · exact (hBCp.mem he).1
  have shared (D) (hyD : D ∈ (Q.trace.state y i).fg.tree)
      (hpD : D ∈ (Q.trace.state p (q + 1)).fg.tree) :=
    G.shared_state y i (Q.trace.time i) p (q + 1) (Q.trace.time (q + 1))
      (h0 i) hihi (fun j hj => htime hj.le) hy (h0 _) hxb
      (fun j hj => htime hj.le) hp D hyD hpD
  rw [shared B hBy hBp, shared C hC hCp'] at hhigher
  have hheight := (G.height p (q + 1) (Q.trace.time (q + 1)) (h0 _) hxb
    (fun j hj => htime hj.le) hp C Pr hCPr').1
  rw [hPrr] at hheight
  exact hhigher.trans_le hheight

set_option backward.isDefEq.respectTransparency false in
/-- The actual native own step consumes the warm higher-report and maturity
suppliers. Report acquisition, the seed floor and equal-height placed rows
remain explicit; no held-child premise is imposed on the acceptance pre-cut. -/
theorem final_seed_height_of_reports (Q : FinalQueryAt S A V cfg M)
    {s₀ u N m x h : Nat} {hi c d : Time} {top : Prop} {J B Pr X : Blk Q.params}
    (hdl : hi ≤ Q.deadline)
    (win : Generic.FrameWindow Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) (Q.params.ts s₀) hi m top J)
    (hm : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts s₀)
    (hwarm : s₀ + 2 * Q.params.k ≤ u) (hN : Q.params.ts N + Q.params.Δ ≤ hi)
    (hc : c < Q.params.ts x) (hd : d ≤ Q.run.2.horizon) (hxN : x ≤ N)
    (hBs : B.slot = u) (hgap : u + S.δt ≤ x)
    {p : Fin (Fintype.card V)} {kX q : Nat}
    (hpX : Generic.HonestProposal Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) x p kX X)
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace p q (q + 1) X)
    (htq : Q.trace.time (q + 1) = Q.params.ts x)
    (hpar : X.parent = some Pr.root)
    (hB : B ∈ (Q.trace.state p (q + 1)).fg.tree)
    (hBP : (Q.trace.state p (q + 1)).fg.Anc B Pr)
    (hhigh : h + 1 ≤ ((Q.trace.state p (q + 1)).fg.σ B.root).h)
    (hcover :
      (∀ z, Q.run.2.key z ∉ Q.run.2.faultyAt d →
        ∃ r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
          Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) ∧
          R ∈ (Q.trace.state z r).fg.tree ∧
          Anc (Q.trace.HonestBlocksAt
            (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B R) ∨
      ∃ z r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
        Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) ∧
        R ∈ (Q.trace.state z r).fg.tree ∧
        Anc (Q.trace.HonestBlocksAt
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B R ∧
        ((Q.trace.state z r).fg.σ B.root).h < ((Q.trace.state z r).fg.σ R.root).h)
    (hrows : ∀ T ∈ (Q.trace.state p (q + 1)).fg.tree,
      T.root = ((Q.trace.state p (q + 1)).fg.σ B.root).Th →
      (Q.trace.state p (q + 1)).fg.Anc T B →
      ((Q.trace.state p (q + 1)).fg.σ T.root).h =
        ((Q.trace.state p (q + 1)).fg.σ B.root).h →
      ((Q.trace.state p (q + 1)).fg.σ T.root).Th = T.root →
      ((Q.trace.state p (q + 1)).fg.σ Pr.root).h =
        ((Q.trace.state p (q + 1)).fg.σ B.root).h →
      ∀ z, Q.run.2.key z ∉ Q.run.2.faultyAt d → ∀ r R,
        Generic.ReportAt Q.trace z r R → Q.trace.time r ≤ c →
        Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) →
        R ∈ (Q.trace.state z r).fg.tree →
        Anc (Q.trace.HonestBlocksAt
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) T R →
        ((Q.trace.state z r).fg.σ R.root).h =
          ((Q.trace.state p (q + 1)).fg.σ T.root).h →
        z ∈ ((Q.trace.state p (q + 1)).fg.σ Pr.root).prog ∨
          ∃ a ∈ X.fgPayload, a.val = z ∧
            a.h = ((Q.trace.state p (q + 1)).fg.σ Pr.root).h ∧
            a.T = ((Q.trace.state p (q + 1)).fg.σ Pr.root).Th) :
    h + 2 ≤ ((Q.trace.state p (q + 1 + 1)).fg.σ X.root).h := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  let st := ((Simulation.nativeTrace S policy Q.run.2 Q.hn).state p (q + 1)).fg
  let E := FGExecution.dynasty { Q.params.toParams.fg with
    registry := policyRegistry (policy _) }
  have htime := Simulation.projectedTrace_time_mono S policy Q.run.2 Q.hn Q.valid
  have h0 := Simulation.projectedTrace_time_nonneg S policy Q.run.2 Q.hn Q.valid
  have hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.params.ts x) := by
    intro hf
    apply hpX.honest
    exact Q.run.2.faultyAt_mono
      (by change Q.params.ts x ≤ Q.params.toParams.slotTime x + Q.params.Δ
          rw [Q.params.slotTime_eq]
          exact le_add_of_nonneg_right Q.params.toParams.hΔ.le) hf
  have hxb : Q.params.ts x ≤ hi :=
    ((AC.ts_le_iff Q.params).mpr (by exact_mod_cast hxN)).trans
      ((le_add_of_nonneg_right Q.params.toParams.hΔ.le).trans hN)
  obtain ⟨pr, t, hpr, _, hstep, _⟩ := own_proposal_complete S policy Q.run.2 Q.hn ho
  have he : pr = Pr.root := Option.some.inj (hpr.symm.trans hpar)
  subst pr
  have view : E.view (st.chainState Pr.root) =
      (Q.trace.state p (q + 1)).fg.σ Pr.root := by
    rw [projectedTrace_state, Simulation.project_eq]
    rfl
  have hbudget := final_step_live_budget Q ho (by simpa only [hpX.slot] using htq)
    (by simpa only [hpX.slot] using hp) hd Pr.root hpar
  have result := Generic.selected_seed_height_of_reports
    (heldStoreGeometry S policy Q.run.2 Q.hn hi Q.valid Q.noCollision)
    (selectedQuorumFacts S (cfg.policies M) Q.run Q.hn Q.valid
      Q.noCollision Q.observationBudget) E hstep (hc.le.trans hxb) hbudget
    (htq ▸ h0 _) hxb (fun j hj => (htime hj.le).trans_eq htq) hp hB hBP hhigh
    (congrArg FG.ChainState.h view) hcover h0 (fun _ _ hj => htime hj.le)
    (by
      intro z r R hr hrc hz hR hBR hh
      exact final_seed_parent_above_report Q hdl win hm hwarm hN hz hr hBs hBR hR hh
        (hrc.trans (hc.le.trans hxb)) (hrc.trans_lt hc) hxN hpX ho htq Pr.root hpar)
    (by
      intro T hT hTr hTB hTh hTe heq z hz r R hr hrc hzr hR hTR hRh
      change z ∈ (E.view (st.chainState Pr.root)).prog ∨
        ∃ a ∈ X.fgPayload, a.val = z ∧
          a.h = (E.view (st.chainState Pr.root)).h ∧
          a.T = (E.view (st.chainState Pr.root)).Th
      rw [view]
      exact hrows T hT hTr hTB hTh hTe heq z hz r R hr hrc hzr hR hTR hRh)
    (by
      intro heq
      rw [view]
      exact native_seed_parent_maturity S policy Q.run.2 Q.hn hB hBP hBs hpX.slot hgap heq)
  have post := own_proposal_post_view S policy Q.run.2 Q.hn ho hpar hstep
  exact post ▸ result

end FinalProgress
end Consensus.Goldilocks.Dynasty
end
