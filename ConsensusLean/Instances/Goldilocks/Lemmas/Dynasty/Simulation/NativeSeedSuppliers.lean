module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalProgress
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.Obligations
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.AC
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.FGProjection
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

end FinalProgress
end Consensus.Goldilocks.Dynasty
end
