module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.HistoricalFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.HistoricalLeftRow
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.SourceLabels
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.OldOrigin
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.VoterFloor
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.OldAnchor
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The native voter's height floor

Historically signed crossing rows and cache rows have old sources at a vote.
A held block above every old origin is therefore viable in the actual store.
-/

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape Compose.Growing

set_option backward.isDefEq.respectTransparency false in
/-- Every held descendant of all old origins meets the native voter's floor. -/
theorem native_vote_viable_of_old {V : Type} [Fintype V] [DecidableEq V]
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
    {s : Nat} (hs0 : 0 < s) {y : Fin (Fintype.card V)} {i : Nat}
    (hy : run.2.key y ∉ run.2.faultyAt
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i))
    {ℓ : ACLabel (goldilocksNode (S.params (Model.pubOf run.1) hn))}
    {e : AC.Em (S.params (Model.pubOf run.1) hn) (List (FG.Att (Fintype.card V)))}
    (hc : AC.CastAt (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC y i ℓ e)
    (hes : e.msg.slot = s)
    (hib : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i ≤ run.2.horizon)
    {B : Blk (S.params (Model.pubOf run.1) hn)}
    (hB : B ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg.tree)
    (hold : ∀ O, OldOrigin (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {x | run.2.key x ∉ run.2.faultyAt t}) s O →
      Anc ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun t => {x | run.2.key x ∉ run.2.faultyAt t})) O B) :
    ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg.IsViable B := by
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  let facts := native_sleepy_historicalFacts S P run hn hv hcol ahead hahead hb
  let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
  let H := fun t => {x | run.2.key x ∉ run.2.faultyAt t}
  have hi : ∀ k < i, tr.time k ≤ tr.time i := fun _ h => facts.run.time_mono h.le
  refine SleepyKernel.held_viable_of_rows facts (facts.run.time_nonneg i) hib hi hy
    (fun a => ∃ j < i, tr.SignAt a.val j a ∧ a.val ∈ H (tr.time j))
    (facts.cache_rows (facts.run.time_nonneg i) hib hi hy) ?_ hB ?_
  · intro E hE W hW hEW hlt
    obtain ⟨Z, hZ, a, ha, hsigned, _, haT⟩ :=
      native_left_signed_row S P run hn hv hcol ahead hahead hb y i (tr.time i)
        (facts.run.time_nonneg i) hi hy hW hEW hlt
    exact ⟨Z, hZ, a, ha, hsigned, haT⟩
  · intro Z hZ a ha hsigned E hE hEr
    obtain ⟨D, hDU, hED, hg | ⟨C, m, hC, hm, hDC⟩⟩ :=
      native_historical_vote_frame_sources S (fun n => (P n).toFGPolicy) run.2 hn hv
        _ _ _ _ _ _ facts K hKB hBK.twoK hy hc hes hib Z hZ a ha hsigned E hE hEr
    · have sub : (tr.state y i).fg.tree ⊆ tr.HonestBlocksAt H :=
        fun _ h => ⟨y, i, tr.time i, facts.run.time_nonneg i, hi, hy, h⟩
      have heq := facts.coherent.1 hDU
        (sub (facts.store.genesis y i _ (facts.run.time_nonneg i) hib hi hy).1) hg
      exact hED.trans (heq ▸
        ((facts.store.genesis y i _ (facts.run.time_nonneg i) hib hi hy).2.2.2.2 B hB).mono sub)
    · have ht := (SleepyKernel.cast_head_fcRoot_at facts.run facts.acRun hy hc).2
      rw [hes] at ht
      have hsi : (S.params (Model.pubOf run.1) hn).slot (tr.time i) = s' + 1 :=
        (SleepyKernel.castAt_spec_at facts.run facts.acRun hy hc).2.1.symm.trans hes
      rcases SleepyKernel.origin_before_cases facts.run ht hsi.le hC with hOld | ⟨heq, _⟩
      · exact hED.trans (hDC.trans (hold C hOld))
      · omega

set_option backward.isDefEq.respectTransparency false in
/-- The native voter's finalized block is genesis or below an old origin.
The cache row's source label excludes an optimistic origin of the vote slot. -/
theorem native_vote_fcRoot_old {V : Type} [Fintype V] [DecidableEq V]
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
    {s : Nat} (hs0 : 0 < s) {y : Fin (Fintype.card V)} {i : Nat}
    (hy : run.2.key y ∉ run.2.faultyAt
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i))
    {ℓ : ACLabel (goldilocksNode (S.params (Model.pubOf run.1) hn))}
    {e : AC.Em (S.params (Model.pubOf run.1) hn) (List (FG.Att (Fintype.card V)))}
    (hc : AC.CastAt (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC y i ℓ e)
    (hes : e.msg.slot = s)
    (hib : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i ≤ run.2.horizon) :
    ℓ.frame.F.root = (S.params (Model.pubOf run.1) hn).genesisRoot ∨
      ∃ O, OldOrigin (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
        (fun t => {x | run.2.key x ∉ run.2.faultyAt t}) s O ∧
        Anc ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
          (fun t => {x | run.2.key x ∉ run.2.faultyAt t})) ℓ.frame.F O := by
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  let facts := native_sleepy_historicalFacts S P run hn hv hcol ahead hahead hb
  let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
  let H := fun t => {x | run.2.key x ∉ run.2.faultyAt t}
  have hi : ∀ k < i, tr.time k ≤ tr.time i := fun _ h => facts.run.time_mono h.le
  have cache := facts.store.cache y i (tr.time i) (facts.run.time_nonneg i) hib hi hy
  have hF : (tr.state y i).fg.F ∈ (tr.state y i).fg.tree := cache.1
  rw [SleepyKernel.frame_of_projAC_at facts.run hy hc.1]
  rcases facts.cacheSigned y i (tr.time i) (facts.run.time_nonneg i) hib hi hy
      (tr.state y i).fg.F (by exact Or.inr rfl) with hg | ⟨Z, hZ, a, ha, haT, hsigned⟩
  · exact Or.inl hg
  obtain ⟨D, hDU, hFD, hg | ⟨C, m, hC, hm, hDC⟩⟩ :=
    native_historical_vote_frame_sources S (fun n => (P n).toFGPolicy) run.2 hn hv
      _ _ _ _ _ _ facts K hKB hBK.twoK hy hc hes hib Z hZ a ha hsigned
      _ hF haT.symm
  · have sub : (tr.state y i).fg.tree ⊆ tr.HonestBlocksAt H :=
        fun _ h => ⟨y, i, tr.time i, facts.run.time_nonneg i, hi, hy, h⟩
    have hgen := facts.store.genesis y i (tr.time i) (facts.run.time_nonneg i) hib hi hy
    have heq := facts.coherent.1 hDU (sub hgen.1) hg
    have hGF := (hgen.2.2.2.2 _ hF).mono sub
    have hFG := heq ▸ hFD
    have hEq := Anc.antisymm facts.coherent hFG hGF
    exact Or.inl (congrArg (fun B => B.root) hEq)
  · have ht := (SleepyKernel.cast_head_fcRoot_at facts.run facts.acRun hy hc).2
    rw [hes] at ht
    have hsi : (S.params (Model.pubOf run.1) hn).slot (tr.time i) = s' + 1 :=
      (SleepyKernel.castAt_spec_at facts.run facts.acRun hy hc).2.1.symm.trans hes
    rcases SleepyKernel.origin_before_cases facts.run ht hsi.le hC with hOld | ⟨heq, _⟩
    · exact Or.inr ⟨C, hOld, hFD.trans hDC⟩
    · omega

end Consensus.Goldilocks.Dynasty

end
