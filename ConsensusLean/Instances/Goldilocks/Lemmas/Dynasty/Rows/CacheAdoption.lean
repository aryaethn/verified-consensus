module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.SelectedSafety
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Finality
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Acceptance
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Coherence
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroAuthentication

public section

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape

/-- Native admission adopts replay finality using selected strict-height coverage.
The safety input ranges over held blocks, not the desired cache conclusion. -/
theorem accepted_finality_cached {P : Params} {ACP : Type} {R : Registry P.n}
    {encode : ACP → Nat} {acp₀ : ACP} {pre post : Store P ACP R}
    (hr : Store.Reachable encode acp₀ pre) {B X : NodeBlock P ACP}
    (ha : pre.onBlock encode B = some post)
    (hX : X ∈ post.toStore.tree) (hXr : X.root = (post.σ B.root).F)
    (hFX : post.toStore.Anc pre.F X)
    (hcover : ∀ W ∈ post.toStore.tree,
      (post.σ B.root).hF < (post.σ W.root).h → post.toStore.Anc X W) :
    post.toStore.Anc X post.F := by
  classical
  have hs := hr.tail (Or.inl ⟨B, ha⟩)
  have htree := Store.onBlock_tree ha
  have hB : B ∈ post.toStore.tree := htree ▸ Set.mem_insert _ _
  have sub : pre.toStore.tree ⊆ post.toStore.tree := by
    rw [htree]
    exact Set.subset_insert _ _
  obtain ⟨pr, next, _, hn, _, _, _, hout⟩ := Store.onBlock_eq_some ha
  let stock : Goldilocks.Store P ACP :=
    { pre.toStore with
      blocks := Function.update pre.blocks B.root (some B)
      σ := Function.update pre.σ B.root next.toChainState }
  have hp : post.toStore = (stock.updateFinality next.toChainState).addAtts B.fgPayload := by
    rw [hout]
  have keep : ∀ Y ∈ pre.toStore.tree, post.σ Y.root = pre.σ Y.root := by
    intro Y hY
    have hne : Y.root ≠ B.root := by
      intro he
      change pre.blocks Y.root = some Y at hY
      rw [he, hn] at hY
      cases hY
    rw [hp]
    obtain ⟨atts, he⟩ := Goldilocks.Store.addAtts_eq
      (stock.updateFinality next.toChainState) B.fgPayload
    rw [he, (Goldilocks.Store.updateFinality_spec _ _).2.1]
    exact Function.update_of_ne hne _ _
  have mono : post.toStore.Anc pre.F post.F := by
    rw [hp]
    obtain ⟨atts, he⟩ := Goldilocks.Store.addAtts_eq
      (stock.updateFinality next.toChainState) B.fgPayload
    rw [he]
    simp only [Goldilocks.Store.Anc, Goldilocks.Store.tree,
      (Goldilocks.Store.updateFinality_spec _ _).1]
    rcases (Goldilocks.Store.updateFinality_spec stock next.toChainState).2.2.2.2.2 with
      hf | ⟨_, hf, _⟩
    · rw [hf]; exact .refl
    · exact hf
  have entry : ∀ Y ∈ post.toStore.tree, ∃ A ∈ post.toStore.tree,
      A.root = (post.σ Y.root).Th ∧ post.toStore.Anc A Y ∧
      (post.σ A.root).h = (post.σ Y.root).h ∧ (post.σ A.root).Th = A.root := by
    intro Y hY
    obtain ⟨A, hA, har, haa, hah, hat⟩ := Store.entry_state hs hY
    exact ⟨A, hA, har, haa, hah, hat.trans har.symm⟩
  have just : ∀ Y ∈ post.toStore.tree, ∃ J ∈ post.toStore.tree,
      J.root = (post.σ Y.root).J ∧ post.toStore.Anc J Y ∧
      (post.σ J.root).Th = J.root ∧ (post.σ Y.root).hj ≤ (post.σ J.root).h := by
    intro Y hY
    obtain ⟨J, hJ, hjr, hjY, hjg | ⟨hjh, hjT⟩⟩ := store_justification_entry hs hY
    · obtain ⟨rfl, hj0⟩ := hjg
      refine ⟨_, hJ, hjr, hjY, ?_, ?_⟩
      · change (post.σ P.genesisRoot).Th = P.genesisRoot
        rw [store_genesis_state hs]; rfl
      · rw [hj0]; exact Nat.zero_le _
    · exact ⟨J, hJ, hjr, hjY, hjT, hjh.ge⟩
  apply ProtocolBlocks.accepted_finality_cachedWith (store_execution hs)
    (Store.tree_coherent hs).2.1 (store_genesis_state hs)
    (fun _ _ => store_execution_step hs) entry
    (fun Y hY => Store.genesis_anc hs hY) just
    hp hB hX hXr (Or.inr hFX) mono ?_ ?_ ?_ hcover
  · obtain ⟨Y, hY, hyr, hyB⟩ := (Store.checkpoint_anc hs hB).2.2
    have he := (Store.tree_coherent hs).2.1.1 hY hX (hyr.trans hXr.symm)
    exact he ▸ hyB
  · obtain ⟨_, hJ, _, ⟨Y, hY, hyr, hyh⟩, _⟩ := Store.cache_invariants hr
    exact ⟨sub hJ, Y, sub hY, by rw [keep Y hY]; exact hyr,
      by rw [keep Y hY]; exact hyh⟩
  · obtain ⟨_, _, _, _, _, ⟨M, hM, hMh⟩, _⟩ := Store.cache_invariants hr
    exact ⟨M, sub hM, by rw [keep M hM]; exact hMh⟩

/-- Selected safety at native micro-cuts. Completed engine stores only bound
the held histories; replay agreement transports the two numeric states, and
the resulting ancestry is restricted back to the receiving micro-store. -/
theorem native_finalized_cover {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Shape.Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    (y z : Fin (Fintype.card V)) (i k : Nat) (t u : Time)
    (ht : 0 ≤ t)
    (hi : ∀ q < i, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time q ≤ t)
    (hy : run.2.key y ∉ run.2.faultyAt t)
    (hu : 0 ≤ u)
    (hk : ∀ q < k, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time q ≤ u)
    (hz : run.2.key z ∉ run.2.faultyAt u)
    {B X W : AsChainShape.Blk (S.params (Model.pubOf run.1) hn)}
    (hB : B ∈ ((Simulation.nativeTrace S (fun n => (P n).toFGPolicy)
      run.2 hn).state y i).fg.tree)
    (hX : X ∈ ((Simulation.nativeTrace S (fun n => (P n).toFGPolicy)
      run.2 hn).state y i).fg.tree)
    (hW : W ∈ ((Simulation.nativeTrace S (fun n => (P n).toFGPolicy)
      run.2 hn).state z k).fg.tree)
    (hroot : X.root = (((Simulation.nativeTrace S (fun n => (P n).toFGPolicy)
      run.2 hn).state y i).fg.σ B.root).F)
    (hlt : (((Simulation.nativeTrace S (fun n => (P n).toFGPolicy)
      run.2 hn).state y i).fg.σ B.root).hF <
      (((Simulation.nativeTrace S (fun n => (P n).toFGPolicy)
        run.2 hn).state z k).fg.σ W.root).h) :
    ((Simulation.nativeTrace S (fun n => (P n).toFGPolicy)
      run.2 hn).state z k).fg.toStore.Anc X W := by
  let policy := fun n => (P n).toFGPolicy
  let a := ((Simulation.nativeTrace S policy run.2 hn).state y i).fg
  let b := ((Simulation.nativeTrace S policy run.2 hn).state z k).fg
  have ha := Simulation.nativeTrace_store_reachable S policy run.2 hn y i
  have hb' := Simulation.nativeTrace_store_reachable S policy run.2 hn z k
  obtain ⟨m, hm, hmt, subA⟩ := projectedTrace_tree_subset_engine_before S policy
    run.2 hn hv y i t ht (by simpa only [projectedTrace_time] using hi)
  obtain ⟨n, hn', hnu, subB⟩ := projectedTrace_tree_subset_engine_before S policy
    run.2 hn hv z k u hu (by simpa only [projectedTrace_time] using hk)
  rw [projectedTrace_state, Simulation.project_eq] at subA subB
  have hym : run.2.point.HonestAt (run.2.key y) (run.2.cutTime m) :=
    fun hf => hy (run.2.faultyAt_mono hmt hf)
  have hzn : run.2.point.HonestAt (run.2.key z) (run.2.cutTime n) :=
    fun hf => hz (run.2.faultyAt_mono hnu hf)
  have coh := Simulation.honest_blocks_coherent S policy run.2 hn hv hcol
  have endA : (Simulation.stateAt S policy run.2 hn (run.2.key y) m).fg.tree ⊆
      Simulation.HonestBlocks S policy run.2 hn := fun _ h =>
    (Simulation.honestBlocks_iff S policy run.2 hn).mpr ⟨_, m, hm, hym, h⟩
  have endB : (Simulation.stateAt S policy run.2 hn (run.2.key z) n).fg.tree ⊆
      Simulation.HonestBlocks S policy run.2 hn := fun _ h =>
    (Simulation.honestBlocks_iff S policy run.2 hn).mpr ⟨_, n, hn', hzn, h⟩
  have eqA := congrArg (fun s : ChainState _ _ => s.toChainState)
    (stores_shared_state ha (Simulation.engine_reachable S policy run.2 hn (run.2.key y) m)
      (coh.1.mono (Set.union_subset (subA.trans endA) endA)) hB (subA hB))
  have eqB := congrArg (fun s : ChainState _ _ => s.toChainState)
    (stores_shared_state hb' (Simulation.engine_reachable S policy run.2 hn (run.2.key z) n)
      (coh.1.mono (Set.union_subset (subB.trans endB) endB)) hW (subB hW))
  simp only [Store.chainState] at eqA eqB
  have lt' := hlt
  rw [congrArg (·.hF) eqA, congrArg (·.h) eqB] at lt'
  have cover := selected_finalized_cover S P run hn (run.2.key y) (run.2.key z) m n
    hm hn' hv hcol hym hzn hb (subA hB) (subA hX) (subB hW)
    (hroot.trans (congrArg (·.F) eqA))
    lt'
  exact store_lift_ancestry hb' (subB.trans endB) coh.1 (cover.mono endB) hW

private theorem native_accept_update {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (P : ∀ n, Valset.FGPolicy n)
    (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
    (hn : 1 ≤ Fintype.card V) {y : Fin (Fintype.card V)} {k : Nat}
    {B : AsChainShape.Blk (S.params (Model.pubOf E) hn)}
    (hc : (Simulation.nativeTrace S P rho hn).CallAt y k (.fg (.block B true))) :
    ((Simulation.nativeTrace S P rho hn).state y k).fg.onBlock AsChainShape.encodeAC B =
      some ((Simulation.nativeTrace S P rho hn).state y (k + 1)).fg := by
  classical
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := Simulation.nativeTrace_origin S P rho hn hc.2
  obtain ⟨next, ha, _, _⟩ := Simulation.timedMicroState_accept_next S P rho hn e.node i j _ B hg
  have ht := Simulation.nativeTrace_at S P rho hn he hg
  have hs : (Simulation.nativeTrace S P rho hn).state y k =
      Simulation.timedMicroState S P rho hn e.node i j := by
    rw [← hc.1, hnode, hk]
    exact Simulation.nativeTrace_state_at S P rho hn he (List.getElem?_eq_some_iff.mp hg).1.le
  rw [hs]
  conv_rhs => rw [Trace.state,
    ite_eq_left ⟨hc.1, by rw [hc.2]; simp⟩, hk, ht.2.2.2.2.2,
    Simulation.timedMicroState_succ S P rho hn e.node i j hg, Node.cutPost_fg_store]
  simp only [ha, Option.getD_some]

/-- Actual selected admission caches its replay finalization. Strict-height
coverage is derived at the same native post-cut, not supplied by the caller. -/
theorem native_accepted_finality_cached {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    {y : Fin (Fintype.card V)} {k : Nat} {t : Time}
    (ht : 0 ≤ t)
    (hi : ∀ q < k + 1,
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time q ≤ t)
    (hy : run.2.key y ∉ run.2.faultyAt t)
    {B X : AsChainShape.Blk (S.params (Model.pubOf run.1) hn)}
    (hc : (Simulation.nativeTrace S (fun n => (P n).toFGPolicy)
      run.2 hn).CallAt y k (.fg (.block B true)))
    (hX : X ∈ ((Simulation.nativeTrace S (fun n => (P n).toFGPolicy)
      run.2 hn).state y (k + 1)).fg.tree)
    (hroot : X.root = (((Simulation.nativeTrace S (fun n => (P n).toFGPolicy)
      run.2 hn).state y (k + 1)).fg.σ B.root).F)
    (hFX : ((Simulation.nativeTrace S (fun n => (P n).toFGPolicy)
      run.2 hn).state y (k + 1)).fg.toStore.Anc
        ((Simulation.nativeTrace S (fun n => (P n).toFGPolicy)
          run.2 hn).state y k).fg.F X) :
    ((Simulation.nativeTrace S (fun n => (P n).toFGPolicy)
      run.2 hn).state y (k + 1)).fg.toStore.Anc X
        ((Simulation.nativeTrace S (fun n => (P n).toFGPolicy)
          run.2 hn).state y (k + 1)).fg.F := by
  let policy := fun n => (P n).toFGPolicy
  apply accepted_finality_cached
    (Simulation.nativeTrace_store_reachable S policy run.2 hn y k)
    (native_accept_update S policy run.2 hn hc) hX hroot hFX
  intro W hW hlt
  exact native_finalized_cover S P run hn hv hcol hb y y (k + 1) (k + 1) t t
    ht hi hy ht hi hy (Simulation.nativeTrace_accept_mem S policy run.2 hn hc)
    hX hW hroot hlt

end Consensus.Goldilocks.Dynasty

end
