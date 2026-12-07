module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalProgress
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.Obligations
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedRowService
public section

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

/-- A signature naming the actual target entry retains ancestry to its
actual report-backed source, including historical signatures. -/
theorem final_signed_source_above_target (Q : HealthyQueryAt S A V cfg M cap)
    {z y : Fin (Fintype.card V)} {j m : Nat} {t : Time}
    {T : Blk Q.params} {att : FG.Att (Fintype.card V)}
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time j))
    (hjb : Q.trace.time j ≤ Q.deadline)
    (hs : Q.trace.SignAt z j att)
    (ht : 0 ≤ t)
    (hm : ∀ q < m, Q.trace.time q ≤ t)
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt t)
    (hT : T ∈ (Q.trace.state y m).fg.tree) (haT : att.T = T.root) :
    ∃ D, Q.trace.CallAt z j (.fg (.attest D (some att))) ∧
      Anc (Q.trace.HonestBlocksAt
        (fun u => {x | Q.run.2.key x ∉ Q.run.2.faultyAt u})) T D := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hr := Simulation.projectedTrace_localRun S policy Q.run.2 Q.hn Q.valid Q.noCollision
  have G := heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  obtain ⟨D, hc⟩ := hs
  obtain ⟨i, _, _, htime, E, hE, hEr, hED, _, _⟩ :=
    Generic.selected_sign_from_report_of_geometry G
      (Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn _ Q.deadline)
      hr hz hjb hc
  have hEU : E ∈ Q.trace.HonestBlocksAt
      (fun u => {x | Q.run.2.key x ∉ Q.run.2.faultyAt u}) :=
    ⟨z, i, Q.trace.time j, hr.time_nonneg j,
      fun q hq => (hr.time_mono hq.le).trans_eq htime, hz, hE⟩
  have hTU : T ∈ Q.trace.HonestBlocksAt
      (fun u => {x | Q.run.2.key x ∉ Q.run.2.faultyAt u}) :=
    ⟨y, m, t, ht, hm, hy, hT⟩
  have he : E = T :=
    (Simulation.projectedTrace_honest_blocks_coherent S policy Q.run.2 Q.hn
      Q.valid Q.noCollision).1 hEU hTU (hEr.trans haT)
  refine ⟨D, hc, ?_⟩
  rw [← he]
  exact hED.mono (fun C hC => ⟨z, i, Q.trace.time j, hr.time_nonneg j,
    fun q hq => (hr.time_mono hq.le).trans_eq htime, hz, hC⟩)

/-- A safe paired report acquires an actual signing source above its target,
even when the paired attempt was suppressed by an earlier signature. -/
theorem final_report_high_sign_source (Q : HealthyQueryAt S A V cfg M cap)
    {z y : Fin (Fintype.card V)} {r m : Nat} {t : Time}
    {C T : Blk Q.params} {signed : Option (FG.Att (Fintype.card V))}
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r))
    (hrb : Q.trace.time r ≤ Q.deadline)
    (hrep : Generic.ReportAt Q.trace z r C)
    (hc : Q.trace.CallAt z (r + 1) (.fg (.attest C signed)))
    (htime : Q.trace.time (r + 1) = Q.trace.time r)
    (hfg : (Q.trace.state z (r + 1)).fg = (Q.trace.state z r).fg)
    (ht : 0 ≤ t) (htb : t ≤ Q.deadline) (hm : ∀ q < m, Q.trace.time q ≤ t)
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt t)
    (hT : T ∈ (Q.trace.state y m).fg.tree)
    (hTe : ((Q.trace.state y m).fg.σ T.root).Th = T.root)
    (hTC : Anc (Q.trace.HonestBlocksAt
      (fun u => {x | Q.run.2.key x ∉ Q.run.2.faultyAt u})) T C)
    (hCh : ((Q.trace.state z r).fg.σ C.root).h =
      ((Q.trace.state y m).fg.σ T.root).h)
    (hfinal : ∀ W ∈ (Q.trace.state z (r + 1)).fg.tree,
      (Q.trace.state z (r + 1)).fg.hj < ((Q.trace.state z (r + 1)).fg.σ W.root).h →
        (Q.trace.state z (r + 1)).fg.Anc (Q.trace.state z (r + 1)).fg.F W)
    (hjust : ∀ W ∈ (Q.trace.state z (r + 1)).fg.tree,
      ∀ D ∈ (Q.trace.state z (r + 1)).fg.tree,
      ((Q.trace.state z (r + 1)).fg.σ W.root).hj =
        ((Q.trace.state z (r + 1)).fg.σ D.root).hj →
      ((Q.trace.state z (r + 1)).fg.σ W.root).J =
        ((Q.trace.state z (r + 1)).fg.σ D.root).J)
    (hkind : (Q.trace.state z (r + 1)).fg.hj < ((Q.trace.state y m).fg.σ T.root).h ∨
      ((Q.trace.state z (r + 1)).fg.hj = ((Q.trace.state y m).fg.σ T.root).h ∧
        (Q.trace.state z (r + 1)).fg.Anc (Q.trace.state z (r + 1)).fg.J C)) :
    ∃ j att D, Q.trace.SignAt z j att ∧ Q.trace.time j ≤ Q.trace.time r ∧
      att.h = ((Q.trace.state y m).fg.σ T.root).h ∧ att.T = T.root ∧
      Q.trace.CallAt z j (.fg (.attest D (some att))) ∧
      Anc (Q.trace.HonestBlocksAt
        (fun u => {x | Q.run.2.key x ∉ Q.run.2.faultyAt u})) T D := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hr := Simulation.projectedTrace_localRun S policy Q.run.2 Q.hn Q.valid Q.noCollision
  obtain ⟨j, att, hs, hjr, hah, haT⟩ := Healing.Growing.selected_sign_of_report
    (heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision)
    (Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn _ Q.deadline)
    (Simulation.projectedTrace_honest_blocks_coherent S policy Q.run.2 Q.hn
      Q.valid Q.noCollision) hr hz hrb hrep hc htime hfg ht htb hm hy hT hTe hTC hCh
      hfinal hjust hkind
  obtain ⟨D, hD, hTD⟩ := final_signed_source_above_target Q
    (fun hf => hz (Q.run.2.faultyAt_mono hjr hf)) (hjr.trans hrb) hs ht hm hy hT haT
  exact ⟨j, att, D, hs, hjr, hah, haT, hD, hTD⟩

end Consensus.Goldilocks.Dynasty.FinalProgress
end
