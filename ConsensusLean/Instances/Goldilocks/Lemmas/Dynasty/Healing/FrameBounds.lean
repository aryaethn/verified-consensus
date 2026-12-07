module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.CacheAdoption
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedFrameBounds
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedCallTiming
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Native selected frame bounds from relay and cached finality -/

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape
variable {V : Type} [Fintype V] [DecidableEq V]
  (S : Setup) (P : ∀ n, PolicyConfig n)
  (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
  (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
  (hb : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)

set_option backward.isDefEq.respectTransparency false in
include hv hcol hb in
theorem native_cache_F_below_held
    (y z : Fin (Fintype.card V)) (i k : Nat) (t u : Time)
    (ht : 0 ≤ t)
    (hi : ∀ q < i, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time q ≤ t)
    (hy : run.2.key y ∉ run.2.faultyAt t)
    (hu : 0 ≤ u)
    (hk : ∀ q < k, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time q ≤ u)
    (hz : run.2.key z ∉ run.2.faultyAt u)
    {B : AsChainShape.Blk (S.params (Model.pubOf run.1) hn)}
    (hB : B ∈ ((Simulation.nativeTrace S (fun n => (P n).toFGPolicy)
      run.2 hn).state z k).fg.tree)
    (hlt : ((Simulation.nativeTrace S (fun n => (P n).toFGPolicy)
      run.2 hn).state y i).fg.hj <
      (((Simulation.nativeTrace S (fun n => (P n).toFGPolicy)
        run.2 hn).state z k).fg.σ B.root).h) :
    ((Simulation.nativeTrace S (fun n => (P n).toFGPolicy)
      run.2 hn).state z k).fg.toStore.Anc
      ((Simulation.nativeTrace S (fun n => (P n).toFGPolicy)
        run.2 hn).state y i).fg.F B := by
  have G := heldStoreGeometry S (fun n => (P n).toFGPolicy) run.2 hn
    (max t u) hv hcol
  obtain ⟨hF, _, _, _, _, _, ⟨X, hX, hXF, hXh⟩⟩ :=
    G.cache y i t ht (le_max_left _ _) hi hy
  change _ ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg.tree at hF
  change _ ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg.tree at hX
  change (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg.σ X.root).F =
    ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg.F.root at hXF
  change (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg.σ X.root).hF ≤
    ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg.hj at hXh
  rw [projectedTrace_state, Simulation.project_eq] at hF hX hXF hXh
  exact native_finalized_cover S P run hn hv hcol hb y z i k t u ht hi hy hu hk hz
    hX hF hB hXF.symm (hXh.trans_lt hlt)

set_option backward.isDefEq.respectTransparency false in
include hv hcol hb in
theorem native_held_of_relay :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ (law) (labels) (proposer) (dg) (ini) (ownOrigin)
    (_ : Growing.LocalRunWith law labels proposer dg H
      (fun v : AC.Vote (Fintype.card V) => v.val) tr ini ownOrigin)
    (g ΔF b κ τ hold : Time)
    (_ : Generic.Service tr H g ΔF b hold) (_ : Healing.Growing.CatchRun tr H g κ)
    (x z : Fin (Fintype.card V)) (i m : Nat) (B : AsChainShape.Blk
      (S.params (Model.pubOf run.1) hn))
    (_ : 0 ≤ τ) (_ : τ ≤ run.2.horizon) (_ : x ∈ H τ)
    (_ : z ∈ H (tr.time m)) (_ : tr.time m ≤ run.2.horizon)
    (_ : B ∈ (tr.state x i).fg.tree)
    (_ : (tr.state z m).fg.hmax ≤ ((tr.state x i).fg.σ B.root).h)
    (_ : ∀ k < i, tr.time k ≤ τ)
    (_ : ∃ j < m, tr.IsCall z j ∧ tr.deadline z j (max τ g)
      (S.params (Model.pubOf run.1) hn).Δ ≤ tr.time j)
    (_ : AC.gbar g + κ ≤ tr.time m), B ∈ (tr.state z m).fg.tree := by
  intro tr H law labels proposer dg ini ownOrigin hrun g ΔF b κ τ hold hsvc hcatch
    x z i m B hτ0 hτb hx hz hmb hB hh hτ hcall hcm
  have G := heldStoreGeometry S (fun n => (P n).toFGPolicy) run.2 hn
    run.2.horizon hv hcol
  have hm0 := hrun.time_nonneg m
  have hm : ∀ q < m, tr.time q ≤ tr.time m := fun q hq => hrun.time_mono hq.le
  apply Generic.selected_held_of_relay hrun G hsvc hcatch hτ0 hx hz hmb hB hτ
    (fun k hk ha => Simulation.projectedTrace_accepted_mem S _ run.2 hn hk ha) ?_ hcall hcm
  intro j hj
  have hjtime : ∀ q < j, tr.time q ≤ tr.time m := fun q hq => hrun.time_mono (by omega)
  obtain ⟨_, _, _, _, _, ⟨C, hC, hCh⟩, _⟩ := G.cache z j _ hm0 hmb hjtime hz
  have hCm := G.tree_mono z m _ hm0 hmb hm hz j hj hC
  have he := G.shared_state z j _ z m _ hm0 hmb hjtime hz hm0 hmb hm hz C hC hCm
  have hheight : (tr.state z j).fg.hmax ≤ (tr.state z m).fg.hmax := by
    have hc := (G.cache z m _ hm0 hmb hm hz).2.2.2.2.1 C hCm
    rw [← he, hCh] at hc
    exact hc
  have hlt : (tr.state z j).fg.hj < ((tr.state x i).fg.σ B.root).h :=
    (G.hj_lt_hmax z j _ hm0 hmb hjtime hz).trans_le (hheight.trans hh)
  have hBn := hB
  change B ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state x i).fg.tree at hBn
  rw [projectedTrace_state, Simulation.project_eq] at hBn
  have hltn := hlt
  change ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state z j).fg.hj <
    (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state x i).fg.σ B.root).h at hltn
  rw [projectedTrace_state, projectedTrace_state, Simulation.project_eq,
    Simulation.project_eq] at hltn
  have hc := native_cache_F_below_held S P run hn hv hcol hb z x j i
    (tr.time m) τ hm0 hjtime hz hτ0 hτ hx hBn hltn
  have hc' : (tr.state x i).fg.Anc (tr.state z j).fg.F B := by
    change ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state x i).fg.Anc
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state z j).fg.F B
    rw [projectedTrace_state, projectedTrace_state, Simulation.project_eq,
      Simulation.project_eq]
    exact hc
  exact hc'.mono (fun W hW => ⟨x, i, τ, hτ0, hτ, hx, hW⟩)

set_option backward.isDefEq.respectTransparency false in
include hv hcol hb in
theorem native_HZ_le_hmax :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ (law) (labels) (proposer) (dg) (ini) (ownOrigin)
    (_ : Growing.LocalRunWith law labels proposer dg H
      (fun v : AC.Vote (Fintype.card V) => v.val) tr ini ownOrigin)
    (g ΔF b κ hold : Time)
    (_ : Generic.Service tr H g ΔF b hold) (_ : Healing.Growing.CatchRun tr H g κ)
    (_ : (H (Healing.cutZ (S.params (Model.pubOf run.1) hn).toParams g)).Nonempty)
    (_ : 0 ≤ Healing.cutZ (S.params (Model.pubOf run.1) hn).toParams g)
    (_ : Healing.cutZ (S.params (Model.pubOf run.1) hn).toParams g ≤ run.2.horizon)
    (j : Nat) (_ : Healing.FirstCutAfter tr j
      (Healing.cutZ (S.params (Model.pubOf run.1) hn).toParams g))
    (z : Fin (Fintype.card V)) (m : Nat) (_ : z ∈ H (tr.time m))
    (_ : tr.time m ≤ run.2.horizon)
    (_ : ∃ q < m, tr.IsCall z q ∧ tr.deadline z q
      (max (Healing.cutZ (S.params (Model.pubOf run.1) hn).toParams g) g)
      (S.params (Model.pubOf run.1) hn).Δ ≤ tr.time q)
    (_ : AC.gbar g + κ ≤ tr.time m),
    Healing.Growing.HZ tr H g ≤ (tr.state z m).fg.hmax ∧
      (tr.state z m).fg.hj < (tr.state z m).fg.hmax := by
  intro tr H law labels proposer dg ini ownOrigin hrun g ΔF b κ hold svc hcatch
    hH hz0 hzb j hj z m hz hmb hcall hcm
  have G := heldStoreGeometry S (fun n => (P n).toFGPolicy) run.2 hn
    run.2.horizon hv hcol
  have hm0 := hrun.time_nonneg m
  have hm : ∀ q < m, tr.time q ≤ tr.time m := fun q hq => hrun.time_mono hq.le
  refine ⟨Generic.selected_HZ_le_hmax G hH hz0 hzb hj hm0 hmb hm hz ?_,
    G.hj_lt_hmax z m _ hm0 hmb hm hz⟩
  intro x hx B hB hh
  exact native_held_of_relay S P run hn hv hcol hb law labels proposer dg ini ownOrigin
    hrun g ΔF b κ _ hold svc hcatch x z j m B hz0 hzb hx hz hmb hB hh hj.1 hcall hcm

set_option backward.isDefEq.respectTransparency false in
include hv hcol hb in
theorem native_frameKey_lag :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ (law) (labels) (proposer) (dg) (ini) (ownOrigin)
    (_ : Growing.LocalRunWith law labels proposer dg H
      (fun v : AC.Vote (Fintype.card V) => v.val) tr ini ownOrigin)
    (g ΔF b κ hold : Time)
    (_ : Generic.Service tr H g ΔF b hold) (_ : Healing.Growing.CatchRun tr H g κ)
    (_ : Coherent (tr.HonestBlocksAt H))
    (x z : Fin (Fintype.card V)) (i m : Nat)
    (_ : x ∈ H (tr.time i)) (_ : z ∈ H (tr.time m))
    (_ : tr.time i ≤ tr.time m) (_ : tr.time m ≤ run.2.horizon)
    (_ : ∃ q < m, tr.IsCall z q ∧ tr.deadline z q (max (tr.time i) g)
      (S.params (Model.pubOf run.1) hn).Δ ≤ tr.time q)
    (_ : AC.gbar g + κ ≤ tr.time m),
    Generic.frameKey (goldilocksNode (S.params (Model.pubOf run.1) hn)) (tr.state x i).fg ≤
      Generic.frameKey (goldilocksNode (S.params (Model.pubOf run.1) hn)) (tr.state z m).fg := by
  intro tr H law labels proposer dg ini ownOrigin hrun g ΔF b κ hold svc hcatch
    coh x z i m hx hz him hmb hcall hcm
  have G := heldStoreGeometry S (fun n => (P n).toFGPolicy) run.2 hn
    run.2.horizon hv hcol
  have hi0 := hrun.time_nonneg i
  have hm0 := hrun.time_nonneg m
  have hi : ∀ q < i, tr.time q ≤ tr.time i := fun q hq => hrun.time_mono hq.le
  have hm : ∀ q < m, tr.time q ≤ tr.time m := fun q hq => hrun.time_mono hq.le
  apply Generic.selected_frameKey_lag G coh hi0 (him.trans hmb) hi hx hm0 hmb hm hz
  · intro B hB hh
    exact native_held_of_relay S P run hn hv hcol hb law labels proposer dg ini ownOrigin
      hrun g ΔF b κ _ hold svc hcatch x z i m B hi0 (him.trans hmb) hx hz hmb hB hh hi hcall hcm
  · intro hlt
    have hJ := (G.cache x i _ hi0 (him.trans hmb) hi hx).2.1
    have hJn := hJ
    change _ ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state x i).fg.tree at hJn
    rw [projectedTrace_state, Simulation.project_eq] at hJn
    have hltn := hlt
    change ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state z m).fg.hj <
      (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state x i).fg.σ
        ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state x i).fg.J.root).h at hltn
    rw [projectedTrace_state, projectedTrace_state, Simulation.project_eq,
      Simulation.project_eq] at hltn
    have hc := native_cache_F_below_held S P run hn hv hcol hb z x m i
      (tr.time m) (tr.time i) hm0 hm hz hi0 hi hx hJn hltn
    change ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state x i).fg.Anc
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state z m).fg.F
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state x i).fg.J
    rw [projectedTrace_state, projectedTrace_state, Simulation.project_eq,
      Simulation.project_eq]
    exact hc

set_option backward.isDefEq.respectTransparency false in
include hv hcol hb in
/-- Wakefulness pays the native relay call by the exact two-delay lag. -/
theorem native_frameKey_lag_of_awake :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ (law) (labels) (proposer) (dg) (ini) (ownOrigin)
    (_ : Growing.LocalRunWith law labels proposer dg H
      (fun v : AC.Vote (Fintype.card V) => v.val) tr ini ownOrigin)
    (g ΔF b κ hold lo : Time)
    (_ : Generic.Service tr H g ΔF b hold) (_ : Healing.Growing.CatchRun tr H g κ)
    (_ : Coherent (tr.HonestBlocksAt H))
    (_ : ∀ y t, y ∈ H t → AC.gbar g ≤ t → t ≤ b → tr.awake y t)
    (_ : Healing.cutZ (S.params (Model.pubOf run.1) hn).toParams g ≤ lo)
    (x z : Fin (Fintype.card V)) (i m : Nat)
    (_ : x ∈ H (tr.time i)) (_ : z ∈ H (tr.time m))
    (_ : lo ≤ tr.time i)
    (_ : tr.time i + 2 * (S.params (Model.pubOf run.1) hn).Δ ≤ tr.time m)
    (_ : tr.time m ≤ b) (_ : tr.time m ≤ run.2.horizon)
    (_ : AC.gbar g + κ ≤ tr.time m),
    Generic.frameKey (goldilocksNode (S.params (Model.pubOf run.1) hn)) (tr.state x i).fg ≤
      Generic.frameKey (goldilocksNode (S.params (Model.pubOf run.1) hn)) (tr.state z m).fg := by
  intro tr H law labels proposer dg ini ownOrigin hrun g ΔF b κ hold lo
    svc hcatch coh awake hlo x z i m hx hz hi him hmb hmh hcm
  exact native_frameKey_lag S P run hn hv hcol hb law labels proposer dg ini ownOrigin
    hrun g ΔF b κ hold svc hcatch coh x z i m hx hz
    (by linarith [(S.params (Model.pubOf run.1) hn).toParams.hΔ]) hmh
    (Generic.selected_callLag_of_awake hrun awake hlo hz hi him hmb) hcm

set_option backward.isDefEq.respectTransparency false in
include hv hcol hb in
/-- Wakefulness supplies both the snapshot cut and its paid relay deadline. -/
theorem native_HZ_le_hmax_of_awake :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ (law) (labels) (proposer) (dg) (ini) (ownOrigin)
    (_ : Growing.LocalRunWith law labels proposer dg H
      (fun v : AC.Vote (Fintype.card V) => v.val) tr ini ownOrigin)
    (g ΔF b κ hold : Time)
    (_ : Generic.Service tr H g ΔF b hold) (_ : Healing.Growing.CatchRun tr H g κ)
    (_ : ∀ y t, y ∈ H t → AC.gbar g ≤ t → t ≤ b → tr.awake y t)
    (_ : 0 ≤ Healing.cutZ (S.params (Model.pubOf run.1) hn).toParams g)
    (z : Fin (Fintype.card V)) (m : Nat) (_ : z ∈ H (tr.time m))
    (_ : Healing.cutZ (S.params (Model.pubOf run.1) hn).toParams g +
      (S.params (Model.pubOf run.1) hn).Δ + 1 ≤ tr.time m)
    (_ : tr.time m ≤ b) (_ : tr.time m ≤ run.2.horizon)
    (_ : AC.gbar g + κ ≤ tr.time m),
    Healing.Growing.HZ tr H g ≤ (tr.state z m).fg.hmax ∧
      (tr.state z m).fg.hj < (tr.state z m).fg.hmax := by
  intro tr H law labels proposer dg ini ownOrigin hrun g ΔF b κ hold svc hcatch
    awake hcz z m hz hfit hmb hmh hcm
  have hczm : Healing.cutZ (S.params (Model.pubOf run.1) hn).toParams g ≤ tr.time m := by
    linarith [(S.params (Model.pubOf run.1) hn).toParams.hΔ]
  obtain ⟨⟨j, hj⟩, hcall⟩ := Generic.selected_snapshotCall_of_awake hrun awake hz hfit hmb
  exact native_HZ_le_hmax S P run hn hv hcol hb law labels proposer dg ini ownOrigin
    hrun g ΔF b κ hold svc hcatch ⟨z, hrun.antitone hczm hz⟩ hcz (hczm.trans hmh)
    j hj z m hz hmh hcall hcm

end Consensus.Goldilocks.Dynasty
end
