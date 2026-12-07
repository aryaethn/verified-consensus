module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeProposalTransfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.DrivenProposal
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.StrictReplay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.HistoricalProvenance
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The native sleepy updater's historical finalized-tip geometry -/

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape Compose.Growing

set_option backward.isDefEq.respectTransparency false in
/-- A non-genesis native cached finalization has a strict held finalizer. -/
private theorem native_F_lt_finalizer {P : Params} {ACP : Type} {R : Registry P.n}
    {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hs : Store.Reachable encode acp₀ st) (hg : st.F ≠ P.genesisBlock acp₀) :
    ∃ W ∈ st.toStore.tree, st.toStore.Anc st.F W ∧ st.F ≠ W := by
  obtain ⟨hFt, _, _, _, _, _, carrier⟩ := Store.cache_invariants hs
  obtain ⟨W, hw, _, ha, hne⟩ := (store_execution hs).F_lt_finalizer
    (Store.tree_coherent hs).2.1.1 (Store.tree_coherent hs).2.2 hFt carrier
    (fun W hw => (Store.checkpoint_anc hs hw).2.2) hg
  exact ⟨W, hw, ha, hne⟩

set_option backward.isDefEq.respectTransparency false in
/-- The updater's cached finalized block is compatible with the actual
proposal, using historical cache provenance rather than later signer honesty. -/
theorem native_updater_F_compatible_proposal {V : Type} [Fintype V] [DecidableEq V]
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
    {B : Blk (S.params (Model.pubOf run.1) hn)} {s : Nat} (hs0 : 0 < s) (hBs : B.slot = s)
    {p : Fin (Fintype.card V)} {q a : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf run.2.hash S.genesisRoot)
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) p q a B)
    (hta : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time a =
      (S.params (Model.pubOf run.1) hn).ts s)
    (hp : run.2.key p ∉ run.2.faultyAt
      ((S.params (Model.pubOf run.1) hn).ts s + (S.params (Model.pubOf run.1) hn).Δ))
    (hpp : p = NodeAsChainShape.CanonicalTrace.runProposer run.2 hn s)
    {y : Fin (Fintype.card V)} {i : Nat}
    (hy : run.2.key y ∉ run.2.faultyAt
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i))
    (hti : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i =
      (S.params (Model.pubOf run.1) hn).ts s + 6 * (S.params (Model.pubOf run.1) hn).Δ)
    (hib : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i ≤ run.2.horizon) :
    Compatible ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
      (fun t => {x | run.2.key x ∉ run.2.faultyAt t}))
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg.F B := by
  let facts := native_sleepy_historicalFacts S P run hn hv hcol ahead hahead hb
  let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
  let H := fun t => {x | run.2.key x ∉ run.2.faultyAt t}
  let sp := S.params (Model.pubOf run.1) hn
  have hΔ := sp.toParams.hΔ
  have hsb : sp.ts s + sp.Δ ≤ run.2.horizon := by dsimp [sp]; rw [hti] at hib; linarith
  have hi : ∀ k < i, tr.time k ≤ tr.time i := fun _ h => facts.run.time_mono h.le
  have hF := (SleepyKernel.Historical.provenance_at facts i).1
    (tr.time i) (facts.run.time_nonneg i) hib hi y hy
  have hFt := (facts.store.cache y i _ (facts.run.time_nonneg i) hib hi hy).1
  have hFU := SleepyKernel.mem_honestBlocksAt facts.run hy hFt
  have hgB : Anc (tr.HonestBlocksAt H)
      (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload) B := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, k, _, hacc, htk⟩ :=
      ownProposalAt_honestProposal S (fun n => (P n).toFGPolicy) run.2 hn ho
        (by rw [hBs]; exact hta)
    rw [hBs] at htk
    change tr.time k = sp.ts s at htk
    have hpk : p ∈ H (tr.time k) := facts.run.antitone (by rw [htk]; linarith) hp
    have hkb : tr.time k ≤ run.2.horizon := by rw [htk]; linarith
    obtain ⟨ell, hc, hcall⟩ := hacc
    have hr := (facts.acRun.upTo (facts.run.time_nonneg k)).localRun
    have hcp := (Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩
    have hBt := (AC.accept_new _ hr hpk ⟨ell, hcp, hcall⟩).1 ell hcp
    rw [SleepyKernel.frame_of_projAC_at facts.run hpk hc] at hBt
    exact (SleepyKernel.genesis_anc_at facts.store (facts.run.time_nonneg k) hkb
      (fun _ h => facts.run.time_mono h.le) hpk hBt.1).2
  rcases SleepyKernel.Historical.before_iff.mp hF.1 with hg | ⟨C, r, hC, hFC⟩
  · have hgU := (facts.store.genesis y i _ (facts.run.time_nonneg i) hib hi hy).1
    have heq := facts.coherent.1 hFU (SleepyKernel.mem_honestBlocksAt facts.run hy hgU) hg
    exact Or.inl (heq ▸ hgB)
  have hCb := hC.within (fun k hk => (hi k hk).trans hib)
  obtain ⟨z, k, CV, hki, hz, hreg | hopt⟩ := originBefore_iff.mp hC
  · obtain ⟨ell, ⟨_, _, htk, _⟩, _⟩ := hreg
    have hrs : r ≤ s := by
      have hkt := facts.run.time_mono hki.le
      have htk' : tr.time k = sp.ts r + 6 * sp.Δ := htk
      have hle : sp.ts (r : Int) ≤ sp.ts (s : Int) := by rw [hti] at hkt; linarith
      exact_mod_cast (AC.ts_le_iff sp).mp hle
    exact Or.inl (hFC.trans (native_origins_anc_proposal S P run hn hv hcol ahead hahead hb
      hnet hinv hKB hBK hs0 hBs ho hta hp hpp hsb hCb hrs))
  · obtain ⟨_, _, _, hslk, _⟩ := hopt
    have hsl : sp.slot (tr.time i) = s + 1 := by
      rw [hti, (AC.slot_arithmetic sp s).2.2]
      simpa using (AC.slot_arithmetic sp (s + 1)).1 2 (by omega)
    have hrs : r ≤ s + 1 := by
      have h := AC.slot_mono sp (facts.run.time_nonneg k) (facts.run.time_mono hki.le)
      change sp.slot (tr.time k) = r at hslk
      change sp.slot (tr.time k) ≤ sp.slot (tr.time i) at h
      rw [hslk, hsl] at h
      exact h
    rcases Nat.lt_or_ge r (s + 1) with hlt | hge
    · exact Or.inl (hFC.trans (native_origins_anc_proposal S P run hn hv hcol ahead hahead hb
        hnet hinv hKB hBK hs0 hBs ho hta hp hpp hsb hCb (by omega)))
    have hrs : r = s + 1 := le_antisymm hrs hge
    have sync := (native_sleepyServiceBefore S (fun n => (P n).toFGPolicy)
      run.2 hn hv hcol hnet).toFrom_with facts.run
    obtain ⟨x, j, e, he, hjb, hes, D, hD, hDr, hCD⟩ :=
      SleepyKernel.honest_supporter_at facts.run facts.calendar facts.acRun hKB sync hBK
        (Nat.zero_le _) (ts_natCast_nonneg _) hCb
    obtain ⟨D', hD', hDr', hBD⟩ := native_votes_succ_extend_proposal S P run hn hv hcol
      ahead hahead hb hnet hinv hKB hBK hs0 hBs ho hta hp hpp hsb x j e he (hes.trans hrs) hjb
    obtain rfl : D' = D := facts.coherent.1 hD' hD (hDr'.trans hDr.symm)
    exact Anc.total facts.coherent (hFC.trans hCD) hBD

set_option backward.isDefEq.respectTransparency false in
/-- Native strict finalization and the updater's frame slot bound turn
compatibility into ancestry, without a stock-store reachability premise. -/
theorem native_updater_F_anc_of_compatible {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, Valset.FGPolicy n)
    (run : (WSys (AsChainShape.goldilocks S P) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hcol : ¬ run.2.HashCollision)
    {B : Blk (S.params (Model.pubOf run.1) hn)} {s : Nat} (hBs : B.slot = s)
    {y : Fin (Fintype.card V)} {i : Nat}
    (hy : run.2.key y ∉ run.2.faultyAt ((projectedTrace S P run.2 hn).time i))
    {ell : ACLabel (goldilocksNode (S.params (Model.pubOf run.1) hn))}
    (hu : AC.UpdateAt (projectedTrace S P run.2 hn).projAC y i s ell)
    (hFR : Compatible ((projectedTrace S P run.2 hn).HonestBlocksAt
      (fun t => {x | run.2.key x ∉ run.2.faultyAt t}))
      ((projectedTrace S P run.2 hn).state y i).fg.F B) :
    Anc ((projectedTrace S P run.2 hn).HonestBlocksAt
      (fun t => {x | run.2.key x ∉ run.2.faultyAt t}))
      ((projectedTrace S P run.2 hn).state y i).fg.F B := by
  let tr := projectedTrace S P run.2 hn
  let H := fun t => {x | run.2.key x ∉ run.2.faultyAt t}
  let sp := S.params (Model.pubOf run.1) hn
  have hr := Simulation.projectedTrace_goldilocksRun S P run.2 hn hv hcol
  have har := projectedTrace_acRun S P run.2 hn hv rfl hcol
  have coh := Simulation.projectedTrace_honest_blocks_coherent S P run.2 hn hv hcol
  have reach := Simulation.nativeTrace_store_reachable S P run.2 hn y i
  have state : (tr.state y i).fg =
      ((Simulation.nativeTrace S P run.2 hn).state y i).fg.toStore := by
    rw [projectedTrace_state, Simulation.project_eq]
  have sub : (tr.state y i).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ h => SleepyKernel.mem_honestBlocksAt hr hy h
  rcases hFR with h | h
  · exact h
  by_cases hg : (tr.state y i).fg.F = sp.toParams.genesisBlock
      (goldilocksNode sp).genesisPayload
  · rw [hg] at h ⊢
    rcases h.cases_tail with he | ⟨_, _, edge⟩
    · exact he ▸ .refl
    · cases edge.2.2
  have hg' : ((Simulation.nativeTrace S P run.2 hn).state y i).fg.F ≠
      sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload := by
    simpa only [state] using hg
  obtain ⟨W, hw, hFW, hne⟩ := native_F_lt_finalizer reach hg'
  have hw' : W ∈ (tr.state y i).fg.tree := state ▸ hw
  have hFW' : (tr.state y i).fg.Anc (tr.state y i).fg.F W := state ▸ hFW
  have hne' : (tr.state y i).fg.F ≠ W := state ▸ hne
  have hfr := SleepyKernel.frame_of_projAC_at hr hy hu.1
  have hWf : W ∈ ell.frame.tree := by rw [hfr]; exact ⟨hw', hFW'⟩
  have hti : tr.time i = sp.ts s + 6 * sp.Δ := hu.2.2.1
  have hsl : sp.slot (tr.time i) = s + 1 := by
    rw [hti, (AC.slot_arithmetic sp s).2.2]
    simpa using (AC.slot_arithmetic sp (s + 1)).1 2 (by omega)
  have hWs : W.slot ≤ s + 1 := hsl ▸ SleepyKernel.frame_slot_le_at hr har hy hu.1 W hWf
  have hFs := (Anc.slot_le coh (hFW'.mono sub)).2 hne'
  by_cases he : B = (tr.state y i).fg.F
  · exact he ▸ .refl
  have hBF := (Anc.slot_le coh h).2 he
  change B.slot < (tr.state y i).fg.F.slot at hBF
  rw [hBs] at hBF
  omega

end Consensus.Goldilocks.Dynasty

end
