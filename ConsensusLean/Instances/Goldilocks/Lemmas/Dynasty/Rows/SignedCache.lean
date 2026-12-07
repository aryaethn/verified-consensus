module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ConsumedCache
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ConsumedCrossing
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProjectedTrace
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Compatibility
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroAuthentication
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingLeaves

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Model (pubOf)

private theorem native_prefix_time {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, Valset.FGPolicy n)
    (run : (WSys (AsChainShape.goldilocks S P) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    {n i : Nat} (hnlen : n ≤ run.2.events.length)
    (hi : i ≤ nativeCutMap S P run.2 hn n) :
    ∀ q < i, (nativeTrace S P run.2 hn).time q ≤ run.2.cutTime n := by
  intro q hq
  have hlen : q < (nativeAddresses S P run.2 hn n).length := by
    rw [← nativeCutMap_eq]
    exact hq.trans_le hi
  obtain ⟨⟨a, p⟩, ha⟩ : ∃ addr, (nativeAddresses S P run.2 hn n)[q]? = some addr :=
    ⟨_, List.getElem?_eq_getElem hlen⟩
  obtain ⟨e, he, han, hqp, hp⟩ := nativeAddress_origin S P run.2 hn ha
  have hg : (timedCutsAt S P run.2 hn e.node a)[p]? =
      some (timedCutsAt S P run.2 hn e.node a)[p] :=
    List.getElem?_eq_some_iff.mpr ⟨hp, rfl⟩
  have hat := nativeTrace_at S P run.2 hn he hg
  have ht : (nativeTrace S P run.2 hn).time q = e.time := by
    rw [hqp, hat.2.1]
    exact timedCutsAt_clock S P run.2 hn hv he rfl (List.mem_of_getElem? hg)
  rw [ht]
  have hc : run.2.cutTime (a + 1) = e.time := by
    simp only [Model.Run.cutTime, he]
  rw [← hc]
  exact ((Model.sysOf_laws AsChainShape.schema
    (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) V).trace run hv).cutTime_mono
      (a + 1) n (by omega) hnlen

set_option backward.isDefEq.respectTransparency false in
/-- Every non-genesis native cache retains an actual earlier signature made
while its signer was honest, independently of later signer compromise. -/
theorem native_cache_signed {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hcol : ¬ run.2.HashCollision) (ahead : Time) (hahead : 0 ≤ ahead)
    (hb : Valset.PairBudget _ (AsChainShape.interface S P) ahead run)
    (y : Fin (Fintype.card V)) (i : Nat) (t : Time) (ht : 0 ≤ t)
    (hit : ∀ q < i, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time q ≤ t)
    (hy : run.2.key y ∉ run.2.faultyAt t)
    {X : AsChainShape.Blk (S.params (pubOf run.1) hn)}
    (hX : X ∈ ({((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg.J,
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg.F} : Set _)) :
    X.root = S.genesisRoot ∨
      ∃ Z ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg.tree,
      ∃ a ∈ Z.fgPayload, a.T = X.root ∧ ∃ j < i,
        (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).SignAt a.val j a ∧
        run.2.key a.val ∉ run.2.faultyAt
          ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j) := by
  classical
  let policy := fun n => (P n).toFGPolicy
  let tr := projectedTrace S policy run.2 hn
  let H := fun d => {v | run.2.key v ∉ run.2.faultyAt d}
  have hrun := projectedTrace_goldilocksRun S policy run.2 hn hv hcol
  obtain ⟨m, hm, hmt, hsub⟩ := projectedTrace_tree_subset_engine_before S policy run.2 hn
    hv y i t ht (by simpa only [projectedTrace_time] using hit)
  have hym : run.2.point.HonestAt (run.2.key y) (run.2.cutTime m) :=
    fun hf => hy (run.2.faultyAt_mono hmt hf)
  have hreach := nativeTrace_store_reachable S policy run.2 hn y i
  have hcache : X = ((nativeTrace S policy run.2 hn).state y i).fg.F ∨
      X = ((nativeTrace S policy run.2 hn).state y i).fg.J := by
    rw [projectedTrace_state, project_eq] at hX
    rcases hX with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hsub' : ((nativeTrace S policy run.2 hn).state y i).fg.tree ⊆
      (stateAt S policy run.2 hn (run.2.key y) m).fg.tree := by
    rw [projectedTrace_state, project_eq] at hsub
    exact hsub
  rcases cache_naming_at_consumption S P run hn (run.2.key y) m ahead hm hv hym hb
      hreach hsub' hcache with hg | ⟨k, hk, Z, hZ, a, ha, hah, haT, W, hW, haW⟩
  · exact Or.inl (congrArg Block.root hg)
  have hklen : k + 1 ≤ run.2.events.length := by omega
  have hclock := ((Model.sysOf_laws AsChainShape.schema
    (compiled (Shape.unweighted (AsChainShape.goldilocks S policy))) V).trace run hv)
  have hkT : run.2.cutTime (k + 1) ≤ run.2.cutTime m :=
    hclock.cutTime_mono (k + 1) m (by omega) hm
  have hkh : run.2.cutTime (k + 1) ≤ run.2.horizon :=
    hclock.cutTime_le_horizon (k + 1) hklen
  have hlook : run.2.cutTime (k + 1) ≤
      run.2.point.lookAhead ahead (run.2.cutTime (k + 1)) := by
    change run.2.cutTime (k + 1) ≤ min (run.2.cutTime (k + 1) + ahead) run.2.horizon
    exact le_min (le_add_of_nonneg_right hahead) hkh
  have hsigner : a.val ∈ H (run.2.cutTime (k + 1)) :=
    fun hf => hah (run.2.faultyAt_mono hlook hf)
  have hholder : y ∈ H (run.2.cutTime (k + 1)) :=
    fun hf => hym (run.2.faultyAt_mono hkT hf)
  have hk0 : 0 ≤ run.2.cutTime (k + 1) := by
    have h := hclock.cutTime_mono 0 (k + 1) (Nat.zero_le _) hklen
    rwa [hclock.cutTime_zero] at h
  have hWi : W ∈ (tr.state y i).fg.tree := by
    change W ∈ ((projectedTrace S policy run.2 hn).state y i).fg.tree
    rw [projectedTrace_state, project_eq]
    exact hW
  have signed : ∃ j < i, tr.SignAt a.val j a ∧ a.val ∈ H (tr.time j) := by
    by_cases hboundary : nativeCutMap S policy run.2 hn (k + 1) ≤ i
    · have htimes := native_prefix_time S policy run hn hv hklen le_rfl
      have hZb : Z ∈ (tr.state y (nativeCutMap S policy run.2 hn (k + 1))).fg.tree := by
        rw [projectedTrace_state, project_eq, nativeTrace_state_boundary]
        exact hZ
      obtain ⟨j, hj, hs⟩ := Generic.held_att_signed_at_with hrun.toLocalRun hk0
        (by simpa only [tr, projectedTrace_time] using htimes) hholder ⟨Z, hZb, ha⟩ hsigner
      refine ⟨j, hj.trans_le hboundary, hs, ?_⟩
      exact hrun.antitone (by simpa only [tr, projectedTrace_time] using htimes j hj) hsigner
    · have htimes := native_prefix_time S policy run hn hv hklen (Nat.le_of_lt (by omega :
          i < nativeCutMap S policy run.2 hn (k + 1)))
      obtain ⟨j, hj, hs⟩ := Generic.held_att_signed_at_with hrun.toLocalRun hk0
        (by simpa only [tr, projectedTrace_time] using htimes) hholder ⟨W, hWi, haW⟩ hsigner
      exact ⟨j, hj, hs, hrun.antitone
        (by simpa only [tr, projectedTrace_time] using htimes j hj) hsigner⟩
  exact Or.inr ⟨W, hWi, a, haW, haT, signed⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every actual held replay crossing has a row naming its pre-state entry,
signed while honest strictly before the native reader's micro-index. -/
theorem native_crossing_signed {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hcol : ¬ run.2.HashCollision) (ahead : Time) (hahead : 0 ≤ ahead)
    (hb : Valset.PairBudget _ (AsChainShape.interface S P) ahead run)
    (y : Fin (Fintype.card V)) (i : Nat) (t : Time) (ht : 0 ≤ t)
    (hit : ∀ q < i, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time q ≤ t)
    (hy : run.2.key y ∉ run.2.faultyAt t)
    {pre : List (FGBlock (Fintype.card V))} {B : FGBlock (Fintype.card V)}
    {s post : ChainState (Fintype.card V) (policyRegistry (P _).toFGPolicy).App}
    (hr : replay { (S.params (pubOf run.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } pre = some s)
    (hs : stateTransition { (S.params (pubOf run.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } s B = some post)
    (hcross : s.h < post.h)
    (hl : ParentLinked S.genesisRoot (pre ++ [B]))
    (held : ∀ b ∈ pre ++ [B], ∃ W ∈
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg.tree,
      Store.blockView AsChainShape.encodeAC W = b) :
    ∃ b ∈ pre ++ [B], ∃ a ∈ b.atts,
      (∃ j < i, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).SignAt a.val j a ∧
        run.2.key a.val ∉ run.2.faultyAt
          ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j)) ∧
      a.h = s.h ∧ a.T = s.Th := by
  classical
  let policy := fun n => (P n).toFGPolicy
  let tr := projectedTrace S policy run.2 hn
  let H := fun d => {v | run.2.key v ∉ run.2.faultyAt d}
  have hrun := projectedTrace_goldilocksRun S policy run.2 hn hv hcol
  obtain ⟨m, hm, hmt, hsub⟩ := projectedTrace_tree_subset_engine_before S policy run.2 hn
    hv y i t ht (by simpa only [projectedTrace_time] using hit)
  have hym : run.2.point.HonestAt (run.2.key y) (run.2.cutTime m) :=
    fun hf => hy (run.2.faultyAt_mono hmt hf)
  have heldm : ∀ b ∈ pre ++ [B], ∃ W ∈
      (stateAt S policy run.2 hn (run.2.key y) m).fg.tree,
      Store.blockView AsChainShape.encodeAC W = b := by
    intro b hbmem
    obtain ⟨W, hW, hview⟩ := held b hbmem
    exact ⟨W, hsub hW, hview⟩
  obtain ⟨k, hk, r, _, _, _, _, _, b, hbmem, a, ha, hah, haT, hhon, Z, hZ, hview⟩ :=
    crossing_naming_at_consumption S P run hn (run.2.key y) m ahead hm hv hym hb
      hr hs hcross hl heldm
  have haZ : a ∈ Z.fgPayload := by rw [← hview] at ha; exact ha
  obtain ⟨W, hW, hWview⟩ := held b hbmem
  have haW : a ∈ W.fgPayload := by rw [← hWview] at ha; exact ha
  have hklen : k + 1 ≤ run.2.events.length := by omega
  have hclock := ((Model.sysOf_laws AsChainShape.schema
    (compiled (Shape.unweighted (AsChainShape.goldilocks S policy))) V).trace run hv)
  have hkT : run.2.cutTime (k + 1) ≤ run.2.cutTime m :=
    hclock.cutTime_mono (k + 1) m (by omega) hm
  have hlook : run.2.cutTime (k + 1) ≤
      run.2.point.lookAhead ahead (run.2.cutTime (k + 1)) := by
    change run.2.cutTime (k + 1) ≤ min (run.2.cutTime (k + 1) + ahead) run.2.horizon
    exact le_min (le_add_of_nonneg_right hahead) (hclock.cutTime_le_horizon (k + 1) hklen)
  have hsigner : a.val ∈ H (run.2.cutTime (k + 1)) :=
    fun hf => hhon (run.2.faultyAt_mono hlook hf)
  have hholder : y ∈ H (run.2.cutTime (k + 1)) :=
    fun hf => hym (run.2.faultyAt_mono hkT hf)
  have hk0 : 0 ≤ run.2.cutTime (k + 1) := by
    have h := hclock.cutTime_mono 0 (k + 1) (Nat.zero_le _) hklen
    rwa [hclock.cutTime_zero] at h
  refine ⟨b, hbmem, a, ha, ?_, hah, haT⟩
  by_cases hboundary : nativeCutMap S policy run.2 hn (k + 1) ≤ i
  · have htimes := native_prefix_time S policy run hn hv hklen le_rfl
    have hZb : Z ∈ (tr.state y (nativeCutMap S policy run.2 hn (k + 1))).fg.tree := by
      rw [projectedTrace_state, project_eq, nativeTrace_state_boundary]
      exact hZ
    obtain ⟨j, hj, hsig⟩ := Generic.held_att_signed_at_with hrun.toLocalRun hk0
      (by simpa only [tr, projectedTrace_time] using htimes) hholder ⟨Z, hZb, haZ⟩ hsigner
    exact ⟨j, hj.trans_le hboundary, hsig, hrun.antitone
      (by simpa only [tr, projectedTrace_time] using htimes j hj) hsigner⟩
  · have htimes := native_prefix_time S policy run hn hv hklen (Nat.le_of_lt (by omega :
        i < nativeCutMap S policy run.2 hn (k + 1)))
    obtain ⟨j, hj, hsig⟩ := Generic.held_att_signed_at_with hrun.toLocalRun hk0
      (by simpa only [tr, projectedTrace_time] using htimes) hholder ⟨W, hW, haW⟩ hsigner
    exact ⟨j, hj, hsig, hrun.antitone
      (by simpa only [tr, projectedTrace_time] using htimes j hj) hsigner⟩

end Consensus.Goldilocks.Dynasty.Simulation
end
