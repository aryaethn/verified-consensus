module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeVoterTree
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeProposalPivot
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.PivotBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Native deadline frame facts on the original historical universe -/

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape Compose.Growing

set_option backward.isDefEq.respectTransparency false in
/-- The accepted proposal and its parent are actual viable heads at a deadline
vote; the proposal is also in the viable voter tree. -/
theorem native_deadline_heads {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hcol : ¬ run.2.HashCollision) (ahead : Time) (hahead : 0 ≤ ahead)
    (hb : Valset.PairBudget _ (AsChainShape.interface S P) ahead run)
    (hnet : run.2.log.PSync run.2.point 0)
    (hinv : SleepyInvariantUpTo (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {x | run.2.key x ∉ run.2.faultyAt t}) run.2.horizon)
    {K : AC.CommitteeDict (Fintype.card V)}
    (hKB : CommitteeFacts (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {x | run.2.key x ∉ run.2.faultyAt t}) K)
    (hBK : CommitteeBoundsFrom (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {x | run.2.key x ∉ run.2.faultyAt t}) K 0 run.2.horizon)
    {s : Nat} (hs0 : 0 < s) {p : Fin (Fintype.card V)}
    (hp : run.2.key p ∉ run.2.faultyAt
      ((S.params (Model.pubOf run.1) hn).ts s + (S.params (Model.pubOf run.1) hn).Δ))
    {B : Blk (S.params (Model.pubOf run.1) hn)} {k : Nat}
    (hacc : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC.AcceptAt p k B)
    (htk : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k =
      (S.params (Model.pubOf run.1) hn).ts s) (hBs : B.slot = s)
    {i : Nat} {ℓp : ACLabel (goldilocksNode (S.params (Model.pubOf run.1) hn))}
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)}
    (hc : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC.CallAt p i ℓp)
    (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal (S.params (Model.pubOf run.1) hn)
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC.state p i)
      ℓp.frame ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i)).2 = some (d, pay))
    (hti : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i =
      (S.params (Model.pubOf run.1) hn).ts s)
    (hib : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i ≤ run.2.horizon)
    (hPQ : B.parent = some d.head.root)
    {y : Fin (Fintype.card V)} {j : Nat}
    (hy : run.2.key y ∉ run.2.faultyAt
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j))
    {ℓy : ACLabel (goldilocksNode (S.params (Model.pubOf run.1) hn))}
    {e : AC.Em (S.params (Model.pubOf run.1) hn) (List (FG.Att (Fintype.card V)))}
    (hcy : AC.CastAt (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC y j ℓy e)
    (hes : e.msg.slot = s)
    (htj : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j =
      (S.params (Model.pubOf run.1) hn).ts s + (S.params (Model.pubOf run.1) hn).Δ)
    (hjb : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j ≤ run.2.horizon) :
    B ∈ ℓy.frame.viableTree
        (AC.voterBlockTree (S.params (Model.pubOf run.1) hn) e.readPoint ℓy.frame s) ∧
      B ∈ ℓy.frame.viableHeads ∧ d.head ∈ ℓy.frame.viableHeads := by
  let facts := native_sleepy_historicalFacts S P run hn hv hcol ahead hahead hb
  let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
  let H := fun t => {x | run.2.key x ∉ run.2.faultyAt t}
  have hpi : p ∈ H (tr.time i) := facts.run.antitone (by
    rw [hti]; linarith [(S.params (Model.pubOf run.1) hn).toParams.hΔ]) hp
  have sync := native_sleepyServiceBefore S (fun n => (P n).toFGPolicy) run.2 hn hv hcol hnet
  have hold := SleepyKernel.proposal_walk_passes_old_with facts.run facts.acRun sync
    facts.store facts.calendar hinv hpi hc hcall hd hti hib hKB hBK
  obtain ⟨hΦp, hΦpU⟩ := SleepyKernel.frameIn_at facts.run facts.acRun hpi hc
  obtain ⟨hΦy, hΦyU⟩ := SleepyKernel.frameIn_at facts.run facts.acRun hy hcy.1
  obtain ⟨hstart, hsQ⟩ := Compose.acProposal_start_anc_head hΦp hd
  have hQt : d.head ∈ ℓp.frame.tree := by
    by_cases h : d.start = d.head
    · exact h ▸ hstart
    · exact (Anc.mem hsQ h).2
  have hpk : p ∈ H (tr.time k) := facts.run.antitone (by
    rw [htk]; linarith [(S.params (Model.pubOf run.1) hn).toParams.hΔ]) hp
  obtain ⟨ℓB, hcB, hcallB⟩ := hacc
  have hBk := (AC.accept_new _ (facts.acRun.upTo (facts.run.time_nonneg k)).localRun hpk
    ⟨ℓB, (Trace.upTo_callAt _).mpr ⟨le_rfl, hcB⟩, hcallB⟩).1 ℓB
      ((Trace.upTo_callAt _).mpr ⟨le_rfl, hcB⟩)
  have hBU : B ∈ tr.HonestBlocksAt H :=
    (SleepyKernel.frameIn_at facts.run facts.acRun hpk hcB).2 hBk
  have hQP : Anc (tr.HonestBlocksAt H) d.head B := .single ⟨hΦpU hQt, hBU, hPQ⟩
  have holdB := fun O hO => (hold O hO).trans hQP
  have hvt := native_proposal_at_deadline S P run hn hv hcol ahead hahead hb hnet hKB hBK
    hs0 hp ⟨ℓB, hcB, hcallB⟩ htk hBs holdB hy hcy hes htj hjb
  have hBt := hvt.1.1
  have hFQ : Anc (tr.HonestBlocksAt H) ℓy.frame.F d.head := by
    rcases native_vote_fcRoot_old S P run hn hv hcol ahead hahead hb hKB hBK hs0 hy hcy hes hjb
        with hg | ⟨O, hO, hFO⟩
    · have hgen := facts.store.genesis p i (tr.time i) (facts.run.time_nonneg i) hib
        (fun _ h => facts.run.time_mono h.le) hpi
      have hfr := SleepyKernel.frame_of_projAC_at facts.run hpi hc
      have hQfg := hQt
      rw [hfr] at hQfg
      have sub : (tr.state p i).fg.tree ⊆ tr.HonestBlocksAt H :=
        fun _ h => ⟨p, i, tr.time i, facts.run.time_nonneg i,
          (fun _ hk => facts.run.time_mono hk.le), hpi, h⟩
      have heq := facts.coherent.1 (hΦyU hΦy.rooted.1) (sub hgen.1) hg
      exact heq ▸ ((hgen.2.2.2.2 _ hQfg.1).mono sub)
    · exact hFO.trans (hold O hO)
  have hQty := AC.frame_mem_of_between _ facts.coherent hΦy hΦyU hBt hQP hFQ
  have viable : ∀ X, X ∈ ℓy.frame.tree →
      (∀ O, OldOrigin tr H s O → Anc (tr.HonestBlocksAt H) O X) →
      X ∈ ℓy.frame.viableHeads := by
    intro X hX hOX
    rw [SleepyKernel.frame_of_projAC_at facts.run hy hcy.1] at hX ⊢
    exact ⟨hX.1, hX.2, native_vote_viable_of_old S P run hn hv hcol ahead hahead hb
      hKB hBK hs0 hy hcy hes hjb hX.1 hOX⟩
  exact ⟨hvt, viable B hBt holdB, viable d.head hQty hold⟩

end Consensus.Goldilocks.Dynasty

end
