module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeVoterFloor
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProposalLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.HistoricalProvenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.VoterFloor
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.OldAnchor
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Native proposal-store viability above old origins

Historical signatures precede the proposal cut. Native proposal chronology
excludes same-slot optimistic sources, so every named entry is below an old
origin. The shared row-floor kernel supplies actual held-block viability.
-/

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape Compose.Growing

set_option backward.isDefEq.respectTransparency false in
/-- Every held block above all old origins is viable at an honest proposal cut. -/
theorem native_proposal_viable_of_old {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hcol : ¬ run.2.HashCollision) (ahead : Time) (hahead : 0 ≤ ahead)
    (hb : Valset.PairBudget _ (AsChainShape.interface S P) ahead run)
    {K : AC.CommitteeDict (Fintype.card V)}
    (hKB : CommitteeFacts (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {x | run.2.key x ∉ run.2.faultyAt t}) K)
    (hBK : CommitteeBoundsFrom (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {x | run.2.key x ∉ run.2.faultyAt t}) K 0 run.2.horizon)
    {s : Nat} {p : Fin (Fintype.card V)} {i : Nat}
    (hp : run.2.key p ∉ run.2.faultyAt
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i))
    {ℓ : ACLabel (goldilocksNode (S.params (Model.pubOf run.1) hn))}
    (hc : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC.CallAt p i ℓ)
    (hcall : ℓ.call = .proposal)
    (hti : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i =
      (S.params (Model.pubOf run.1) hn).ts s)
    (hib : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i ≤ run.2.horizon)
    {B : Blk (S.params (Model.pubOf run.1) hn)}
    (hB : B ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state p i).fg.tree)
    (hold : ∀ O, OldOrigin (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {x | run.2.key x ∉ run.2.faultyAt t}) s O →
      Anc ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun t => {x | run.2.key x ∉ run.2.faultyAt t})) O B) :
    ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state p i).fg.IsViable B := by
  let facts := native_sleepy_historicalFacts S P run hn hv hcol ahead hahead hb
  let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
  let H := fun t => {x | run.2.key x ∉ run.2.faultyAt t}
  have hi : ∀ k < i, tr.time k ≤ tr.time i := fun _ h => facts.run.time_mono h.le
  have sub : (tr.state p i).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ h => ⟨p, i, tr.time i, facts.run.time_nonneg i, hi, hp, h⟩
  have hfK := hBK.twoK s (tr.time i) (Nat.zero_le _) hti.ge hib
    (by rw [hti]; linarith [(S.params (Model.pubOf run.1) hn).toParams.hΔ])
  rw [hKB.hsize] at hfK
  have hno := projected_proposal_no_optimistic S (fun n => (P n).toFGPolicy) run.2 hn hv
    _ (Goldilocks.Simulation.dgOf run.2.hash S.genesisRoot) facts.acRun hKB.hP hc hcall hti hfK
  refine SleepyKernel.held_viable_of_rows facts (facts.run.time_nonneg i) hib hi hp
    (fun a => ∃ j < i, tr.SignAt a.val j a ∧ a.val ∈ H (tr.time j))
    (facts.cache_rows (facts.run.time_nonneg i) hib hi hp) ?_ hB ?_
  · intro E hE W hW hEW hlt
    obtain ⟨Z, hZ, a, ha, hsigned, _, haT⟩ :=
      native_left_signed_row S P run hn hv hcol ahead hahead hb p i (tr.time i)
        (facts.run.time_nonneg i) hi hp hW hEW hlt
    exact ⟨Z, hZ, a, ha, hsigned, haT⟩
  · intro Z hZ a ha ⟨j, hji, hsig, hjH⟩ E hE hEr
    obtain ⟨E', hE', hr, hg | ⟨C, m, hC, hEC⟩⟩ :=
      SleepyKernel.Historical.signed_row_before facts ((hi j hji).trans hib) hjH hsig
    · have hgen := facts.store.genesis p i (tr.time i) (facts.run.time_nonneg i) hib hi hp
      have heq := facts.coherent.1 (sub hE) (sub hgen.1) (hEr.trans (hr.symm.trans hg))
      rw [heq]
      exact (hgen.2.2.2.2 B hB).mono sub
    · obtain rfl : E' = E := facts.coherent.1 hE' (sub hE) (hr.trans hEr.symm)
      have hCi : OriginBefore tr H C m i := by
        obtain ⟨x, k, CV, hkj, hx, hO⟩ := originBefore_iff.1 hC
        exact originBefore_iff.2 ⟨x, k, CV, hkj.trans hji, hx, hO⟩
      exact hEC.trans (hold C (SleepyKernel.oldOrigin_of_before facts.run hti hno hCi))

set_option backward.isDefEq.respectTransparency false in
/-- The native proposal frame's suffix above every old origin consists of viable heads. -/
theorem native_proposal_suffix_viable {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hcol : ¬ run.2.HashCollision) (ahead : Time) (hahead : 0 ≤ ahead)
    (hb : Valset.PairBudget _ (AsChainShape.interface S P) ahead run)
    {K : AC.CommitteeDict (Fintype.card V)}
    (hKB : CommitteeFacts (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {x | run.2.key x ∉ run.2.faultyAt t}) K)
    (hBK : CommitteeBoundsFrom (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {x | run.2.key x ∉ run.2.faultyAt t}) K 0 run.2.horizon)
    {s : Nat} {p : Fin (Fintype.card V)} {i : Nat}
    (hp : run.2.key p ∉ run.2.faultyAt
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i))
    {ℓ : ACLabel (goldilocksNode (S.params (Model.pubOf run.1) hn))}
    (hc : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC.CallAt p i ℓ)
    (hcall : ℓ.call = .proposal)
    (hti : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i =
      (S.params (Model.pubOf run.1) hn).ts s)
    (hib : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i ≤ run.2.horizon)
    {D X : Blk (S.params (Model.pubOf run.1) hn)} (hD : D ∈ ℓ.frame.tree)
    (hold : ∀ O, OldOrigin (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {x | run.2.key x ∉ run.2.faultyAt t}) s O →
      Anc ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun t => {x | run.2.key x ∉ run.2.faultyAt t})) O D)
    (hDX : ℓ.frame.Anc D X) : X ∈ ℓ.frame.viableHeads := by
  let facts := native_sleepy_historicalFacts S P run hn hv hcol ahead hahead hb
  obtain ⟨_, hΦU⟩ := SleepyKernel.frameIn_at facts.run facts.acRun hp hc
  have hX : X ∈ ℓ.frame.tree := by
    by_cases h : D = X
    · exact h ▸ hD
    · exact (Anc.mem hDX h).2
  have hDXU := hDX.mono hΦU
  have hX' := hX
  rw [SleepyKernel.frame_of_projAC_at facts.run hp hc] at hX' ⊢
  exact ⟨hX'.1, hX'.2, native_proposal_viable_of_old S P run hn hv hcol ahead hahead hb
    hKB hBK hp hc hcall hti hib hX'.1 (fun O hO => (hold O hO).trans hDXU)⟩

end Consensus.Goldilocks.Dynasty

end
