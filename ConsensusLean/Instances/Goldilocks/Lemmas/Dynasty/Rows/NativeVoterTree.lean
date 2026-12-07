module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeVoterFloor
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Service
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.SuffixFrame
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.WalkEnd

public section

/-! # Native deadline membership of a relayed proposal

Historical cache sources bound the voter's finalized root. Native acceptance
relay and the historical voter floor then place the proposal in its viable tree.
-/

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape Compose.Growing

set_option backward.isDefEq.respectTransparency false in
/-- An accepted proposal above all old origins belongs to the deadline voter's
viable voter tree on the original historical universe. -/
theorem native_proposal_at_deadline {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hcol : ¬ run.2.HashCollision) (ahead : Time) (hahead : 0 ≤ ahead)
    (hb : Valset.PairBudget _ (AsChainShape.interface S P) ahead run)
    (hnet : run.2.log.PSync run.2.point 0)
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
      (S.params (Model.pubOf run.1) hn).ts s)
    (hBs : B.slot = s)
    (hold : ∀ O, OldOrigin (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {x | run.2.key x ∉ run.2.faultyAt t}) s O →
      Anc ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun t => {x | run.2.key x ∉ run.2.faultyAt t})) O B)
    {y : Fin (Fintype.card V)} {i : Nat}
    (hy : run.2.key y ∉ run.2.faultyAt
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i))
    {ℓ : ACLabel (goldilocksNode (S.params (Model.pubOf run.1) hn))}
    {e : AC.Em (S.params (Model.pubOf run.1) hn) (List (FG.Att (Fintype.card V)))}
    (hc : AC.CastAt (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC y i ℓ e)
    (hes : e.msg.slot = s)
    (hti : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i =
      (S.params (Model.pubOf run.1) hn).ts s + (S.params (Model.pubOf run.1) hn).Δ)
    (hib : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i ≤ run.2.horizon) :
    B ∈ ℓ.frame.viableTree (AC.voterBlockTree (S.params (Model.pubOf run.1) hn)
      e.readPoint ℓ.frame s) := by
  let facts := native_sleepy_historicalFacts S P run hn hv hcol ahead hahead hb
  let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
  let H := fun t => {x | run.2.key x ∉ run.2.faultyAt t}
  have hi : ∀ j < i, tr.time j ≤ tr.time i := fun _ h => facts.run.time_mono h.le
  have hj : ∀ j < k, tr.time j ≤ tr.time k := fun _ h => facts.run.time_mono h.le
  have hpk : p ∈ H (tr.time k) := facts.run.antitone (by
    rw [htk]
    exact le_add_of_nonneg_right (S.params (Model.pubOf run.1) hn).toParams.hΔ.le) hp
  obtain ⟨ℓB, hcB, hcallB⟩ := hacc
  have hhr := (facts.acRun.upTo (facts.run.time_nonneg k)).localRun
  have hcall := (Trace.upTo_callAt _).mpr ⟨le_rfl, hcB⟩
  have hBprop := (AC.accept_new _ hhr hpk ⟨ℓB, hcall, hcallB⟩).1 ℓB hcall
  rw [SleepyKernel.frame_of_projAC_at facts.run hpk hcB] at hBprop
  obtain ⟨hΦ, hΦU⟩ := SleepyKernel.frameIn_at facts.run facts.acRun hy hc.1
  have hFB : Anc (tr.HonestBlocksAt H) ℓ.frame.F B := by
    rcases native_vote_fcRoot_old S P run hn hv hcol ahead hahead hb hKB hBK hs0 hy hc hes hib
        with hg | ⟨O, hO, hFO⟩
    · have hgen := facts.store.genesis y i (tr.time i) (facts.run.time_nonneg i) hib hi hy
      have hF := hΦU hΦ.rooted.1
      have sub : (tr.state y i).fg.tree ⊆ tr.HonestBlocksAt H :=
        fun _ h => ⟨y, i, tr.time i, facts.run.time_nonneg i, hi, hy, h⟩
      have heq := facts.coherent.1 hF (sub hgen.1) hg
      rw [heq]
      exact (SleepyKernel.genesis_anc_at facts.store (facts.run.time_nonneg k)
        (by rw [htk]; exact (le_add_of_nonneg_right
          (S.params (Model.pubOf run.1) hn).toParams.hΔ.le).trans (hti ▸ hib))
        hj hpk hBprop.1).2
    · exact hFO.trans (hold O hO)
  have hBt := SleepyKernel.proposal_mem_at_deadline_with facts.run facts.acRun
    (native_sleepyServiceBefore S (fun n => (P n).toFGPolicy) run.2 hn hv hcol hnet)
    hs0 hp ⟨ℓB, hcB, hcallB⟩ htk hy hc hes hti hib hFB
  have hBtree : B ∈ (tr.state y i).fg.tree := by
    rw [SleepyKernel.frame_of_projAC_at facts.run hy hc.1] at hBt
    exact hBt.1
  have hBv := native_vote_viable_of_old S P run hn hv hcol ahead hahead hb
    hKB hBK hs0 hy hc hes hib hBtree hold
  have hdom : B ∈ AC.voterBlockTree (S.params (Model.pubOf run.1) hn) e.readPoint ℓ.frame s :=
    ⟨hBt, Or.inr ⟨B, hBt, hBs, .refl⟩⟩
  refine Frame.mem_viableTree_iff.mpr ⟨hdom, ?_, B, hdom, ?_, .refl⟩
  · exact ProtocolBlocks.Frame.anc_tree_of_anc_U facts.coherent hΦ hΦU hΦ.rooted.1 hFB hBt
  · rw [SleepyKernel.frame_of_projAC_at facts.run hy hc.1]
    rw [SleepyKernel.frame_of_projAC_at facts.run hy hc.1] at hBt
    exact ⟨hBtree, hBt.2, hBv⟩

end Consensus.Goldilocks.Dynasty

end
