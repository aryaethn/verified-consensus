module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.CacheAdoption
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalProgress
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalWindow
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierSources
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.SelectedAnchorStep
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedFinalDelivery
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedFinalWindow
import ConsensusLean.ProtocolBlocks.Lemmas.FinalWindow.WindowAnchorRoute
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Blocks
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Three actual selected anchor steps give replay finality coverage at any
honest native holder of the last anchor. Each step's two observations retain
their own honesty time; no stock handler execution is used. -/
theorem native_anchor_window_coverage (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision)
    {B : Fin 4 → Blk (S.params (pubOf E) hn)}
    {y : Fin (Fintype.card V)} {k : Nat} {t : Time}
    (ht : 0 ≤ t) (hprefix : ∀ q < k, (projectedTrace S P rho hn).time q ≤ t)
    (hy : rho.key y ∉ rho.faultyAt t)
    (hB : B 3 ∈ ((nativeTrace S P rho hn).state y k).fg.tree)
    (hchain : ∀ a, Anc ((projectedTrace S P rho hn).HonestBlocksAt
      (fun t => {z | rho.key z ∉ rho.faultyAt t})) (B a) (B 3))
    (hsteps : ∀ a : Fin 3, Obligations.Growing.AnchorStepAt
      (projectedTrace S P rho hn) (fun t => {z | rho.key z ∉ rho.faultyAt t})
      (B a.castSucc) (B a.succ))
    (hspan : (B 3).slot ≤ (B 0).slot + S.δt) :
    ∃ F, ((nativeTrace S P rho hn).state y k).fg.blocks
        (((nativeTrace S P rho hn).state y k).fg.σ (B 3).root).F = some F ∧
      Anc ((projectedTrace S P rho hn).HonestBlocksAt
        (fun t => {z | rho.key z ∉ rho.faultyAt t})) (B 0) F := by
  let tr := projectedTrace S P rho hn
  let U := tr.HonestBlocksAt (fun t => {z | rho.key z ∉ rho.faultyAt t})
  let st := ((nativeTrace S P rho hn).state y k).fg
  have hr := nativeTrace_store_reachable S P rho hn y k
  have coh := projectedTrace_honest_blocks_coherent S P rho hn hv hcol
  have sub : st.toStore.tree ⊆ U := by
    intro C hC
    refine ⟨y, k, t, ht, hprefix, hy, ?_⟩
    rw [projectedTrace_state, project_eq]
    exact hC
  have hanc : ∀ a, st.toStore.Anc (B a) (B 3) := fun a =>
    store_lift_ancestry hr sub coh.1 (hchain a) hB
  have hmem : ∀ a, B a ∈ st.toStore.tree := by
    intro a
    by_cases he : B a = B 3
    · exact he ▸ hB
    · exact (Anc.mem (hanc a) he).1
  have hs : ∀ a : Fin 3, (st.σ (B a.castSucc).root).h + 1 ≤
      (st.σ (B a.succ).root).h := by
    intro a
    obtain ⟨z, i, j, hzi, hzj, hBi, hBj, hh⟩ :=
      Obligations.Growing.anchorStepAt_iff.mp (hsteps a)
    have shared {l : Nat} {C : Blk (S.params (pubOf E) hn)}
        (hz : rho.key z ∉ rho.faultyAt (tr.time l))
        (hC : C ∈ (tr.state z l).fg.tree) (hC' : C ∈ st.toStore.tree) :
        st.σ C.root = (tr.state z l).fg.σ C.root := by
      have hsub : ((nativeTrace S P rho hn).state z l).fg.toStore.tree ⊆ U := by
        intro X hX
        refine ⟨z, l, tr.time l, projectedTrace_time_nonneg S P rho hn hv l,
          fun q hq => projectedTrace_time_mono S P rho hn hv hq.le, hz, ?_⟩
        rw [projectedTrace_state, project_eq]
        exact hX
      rw [projectedTrace_state, project_eq] at hC ⊢
      exact congrArg ChainState.toChainState (stores_shared_state hr
        (nativeTrace_store_reachable S P rho hn z l)
        (coh.1.mono (Set.union_subset sub hsub)) hC' hC)
    rw [shared hzi hBi (hmem _), shared hzj hBj (hmem _)]
    exact hh
  have h0 : (st.σ (B 0).root).h + 1 ≤ (st.σ (B 1).root).h := hs 0
  have h1 : (st.σ (B 1).root).h + 1 ≤ (st.σ (B 2).root).h := hs 1
  have h2 : (st.σ (B 2).root).h + 1 ≤ (st.σ (B 3).root).h := hs 2
  have advance : (st.σ (B 0).root).h + 3 ≤ (st.σ (B 3).root).h := by omega
  obtain ⟨F, hF, ha⟩ := (store_execution hr).coverage_of_anchor_window
    (fun _ _ hY hZ hp => store_execution_step hr hY hZ hp)
    (coh.mono sub) (Store.tree_coherent hr).2.2 hB (hanc 0) advance hspan
  exact ⟨F, hF, ha.mono sub⟩

/-- Selected anchor coverage reaches the actual reader cache once native
admission of the last carrier is supplied under finalized ancestry. This
keeps processing, admission and cache adoption as distinct obligations. -/
theorem native_anchor_reader_cache_covers
    (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    {B : Fin 4 → Blk (S.params (pubOf run.1) hn)}
    {x y : Fin (Fintype.card V)} {i j : Nat} {t : Time}
    (ht : 0 ≤ t)
    (hi : ∀ q < i, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time q ≤ t)
    (hx : run.2.key x ∉ run.2.faultyAt t)
    (hj : ∀ q < j, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time q ≤ t)
    (hy : run.2.key y ∉ run.2.faultyAt t)
    (hB : B 3 ∈ ((nativeTrace S (fun n => (P n).toFGPolicy) run.2 hn).state x i).fg.tree)
    (hchain : ∀ a, Anc
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun t => {z | run.2.key z ∉ run.2.faultyAt t})) (B a) (B 3))
    (hsteps : ∀ a : Fin 3, Obligations.Growing.AnchorStepAt
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {z | run.2.key z ∉ run.2.faultyAt t}) (B a.castSucc) (B a.succ))
    (hspan : (B 3).slot ≤ (B 0).slot + S.δt)
    (hacc : Anc ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
      (fun t => {z | run.2.key z ∉ run.2.faultyAt t}))
      ((nativeTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y j).fg.F (B 3) →
      ∃ k < j, (nativeTrace S (fun n => (P n).toFGPolicy) run.2 hn).CallAt y k
        (.fg (.block (B 3) true))) :
    Anc ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
      (fun t => {z | run.2.key z ∉ run.2.faultyAt t})) (B 0)
      ((nativeTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y j).fg.F := by
  obtain ⟨F, hF, ha⟩ := native_anchor_window_coverage S
    (fun n => (P n).toFGPolicy) run.2 hn hv hcol ht hi hx hB hchain hsteps hspan
  have hr := nativeTrace_store_reachable S (fun n => (P n).toFGPolicy) run.2 hn x i
  have root := Store.root_eq_key hr hF
  have held : F ∈ ((nativeTrace S (fun n => (P n).toFGPolicy)
      run.2 hn).state x i).fg.tree := by
    change ((nativeTrace S (fun n => (P n).toFGPolicy) run.2 hn).state x i).fg.blocks
      F.root = some F
    rwa [root]
  exact native_reader_cache_covers S P run hn hv hcol hb x y i j t ht hi hx hj hy
    hB held root ha hacc

/-- A ready reader captures the first anchor in its finalized cache from an
actual publication of the last anchor. Admission is derived from network
service; chain and selected-step suppliers remain independent premises. -/
theorem native_anchor_ready_cache_covers
    (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    {g : Time} (hnet : run.2.log.PSync run.2.point g)
    {B : Fin 4 → Blk (S.params (pubOf run.1) hn)}
    {x y : Fin (Fintype.card V)} {i j a r : Nat} {t stamp τ c : Time}
    (ht : 0 ≤ t)
    (hi : ∀ q < i, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time q ≤ t)
    (hx : run.2.key x ∉ run.2.faultyAt t)
    (hj : ∀ q < j, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time q ≤ t)
    (hy : run.2.key y ∉ run.2.faultyAt t)
    (hB : B 3 ∈ ((nativeTrace S (fun n => (P n).toFGPolicy) run.2 hn).state x i).fg.tree)
    (hchain : ∀ b, Anc
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun u => {z | run.2.key z ∉ run.2.faultyAt u})) (B b) (B 3))
    (hsteps : ∀ b : Fin 3, Obligations.Growing.AnchorStepAt
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun u => {z | run.2.key z ∉ run.2.faultyAt u}) (B b.castSucc) (B b.succ))
    (hspan : (B 3).slot ≤ (B 0).slot + S.δt)
    (v : V) {o : Wire (Fintype.card V) S.vote}
    {p : Option (Wire (Fintype.card V) S.vote)}
    (hr : r ≤ run.2.events.length) (hhor : run.2.cutTime r ≤ run.2.horizon)
    (ho : CarrierBlocks (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v a).fg.tree o)
    (hd : Goldilocks.Simulation.decodeForward (S.params (pubOf run.1) hn)
      (Model.digests run.2.hash o) o = some (run.2.ownKey v, stamp, p, B 3))
    (hs : 0 < (B 3).slot)
    (hrel : run.2.releases v o τ) (hhonest : run.2.point.HonestAt v τ)
    (hdelay : run.1.ΔAC ≤ c + 1) (hτ : τ ≤ run.2.cutTime r - run.1.ΔAC)
    (htime : max 0 g + run.1.ΔAC ≤ run.2.cutTime r)
    (hready : run.2.point.Ready c (run.2.key y) (run.2.cutTime r))
    (ha : ∀ (k : Nat) (u : Time),
      run.2.events[k]? = some (.deliver (run.2.key y) o u) → stamp ≤ u)
    (har : a ≤ r) (hrj : nativeCutMap S (fun n => (P n).toFGPolicy) run.2 hn r ≤ j)
    (hsrcTime : ∀ q < nativeCutMap S (fun n => (P n).toFGPolicy) run.2 hn a,
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time q ≤ t)
    (hsrcHonest : v ∉ run.2.faultyAt t) :
    Anc ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
      (fun u => {z | run.2.key z ∉ run.2.faultyAt u})) (B 0)
      ((nativeTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y j).fg.F := by
  apply native_anchor_reader_cache_covers S hn P run hv hcol hb ht hi hx hj hy
    hB hchain hsteps hspan
  apply carrier_ready_reader_accepts_at_boundary S (fun n => (P n).toFGPolicy)
    run.2 hn hv hnet v a hr hhor ho hd hs hrel hhonest hdelay hτ htime hready
    ha har hrj (projectedTrace_honest_blocks_coherent S _ run.2 hn hv hcol)
  · intro C hC
    refine ⟨run.2.ownKey v, nativeCutMap S (fun n => (P n).toFGPolicy) run.2 hn a,
      t, ht, hsrcTime, ?_, ?_⟩
    · change run.2.key (run.2.key.symm v) ∉ run.2.faultyAt t
      rwa [Equiv.apply_symm_apply]
    · rw [projectedTrace_state, project_eq, nativeTrace_state_boundary]
      change C ∈ (stateAt S (fun n => (P n).toFGPolicy) run.2 hn
        (run.2.key (run.2.key.symm v)) a).fg.tree
      rwa [Equiv.apply_symm_apply]
  · intro C hC
    refine ⟨y, j, t, ht, hj, hy, ?_⟩
    rw [projectedTrace_state, project_eq]
    exact hC

private theorem held_ancestor_in_chain {sp : Params} {ACP : Type} {R : Registry sp.n}
    {encode : ACP → Nat} {acp₀ : ACP} {st : Store sp ACP R}
    (hs : Store.Reachable encode acp₀ st) {B F : NodeBlock sp ACP}
    (hF : F ∈ st.toStore.tree) (hBF : st.toStore.Anc B F)
    (hne : B ≠ sp.genesisBlock acp₀) : B ∈ st.chains F.root := by
  classical
  induction hBF with
  | refl =>
      rcases (Store.chain_local hs hF).2.2.1 with hgen | hlast
      · exact (hne hgen.2).elim
      · exact List.mem_of_mem_getLast? hlast
  | @tail X Y hBX edge ih =>
      have hYne : Y ≠ sp.genesisBlock acp₀ := by
        intro he
        have hlt := (Store.tree_coherent hs).2.1.2 X edge.1 Y edge.2.1 edge.2.2
        rw [he] at hlt
        exact Nat.not_lt_zero _ hlt
      obtain ⟨pr, hp, hc, _⟩ := (Store.chain_local hs edge.2.1).2.2.2.2.2 hYne
      have he : pr = X.root := Option.some.inj (hp.symm.trans edge.2.2)
      rw [hc, he]
      exact List.mem_append_left _ (ih edge.1)

/-- Positive-slot ancestry below the native cache at an engine boundary is
actual finalized-chain capture. The ambient ancestry is restricted to the
reachable engine store, rather than assuming that the anchor is already held. -/
theorem native_boundary_finalized_capture (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {y : Fin (Fintype.card V)} {r : Nat} {t : Time}
    (ht : 0 ≤ t)
    (hprefix : ∀ q < nativeCutMap S P rho hn r, (projectedTrace S P rho hn).time q ≤ t)
    (hy : rho.key y ∉ rho.faultyAt t)
    {B : Blk (S.params (pubOf E) hn)} (hpos : 0 < B.slot)
    (hcover : Anc ((projectedTrace S P rho hn).HonestBlocksAt
      (fun u => {z | rho.key z ∉ rho.faultyAt u})) B
      ((nativeTrace S P rho hn).state y (nativeCutMap S P rho hn r)).fg.F) :
    B ∈ (stateAt S P rho hn (rho.key y) r).fg.chains
      (stateAt S P rho hn (rho.key y) r).fg.F.root := by
  have hr := engine_reachable S P rho hn (rho.key y) r
  have sub : (stateAt S P rho hn (rho.key y) r).fg.tree ⊆
      (projectedTrace S P rho hn).HonestBlocksAt
        (fun u => {z | rho.key z ∉ rho.faultyAt u}) := by
    intro C hC
    refine ⟨y, nativeCutMap S P rho hn r, t, ht, hprefix, hy, ?_⟩
    rw [projectedTrace_state, project_eq, nativeTrace_state_boundary]
    exact hC
  rw [nativeTrace_state_boundary] at hcover
  have hF := (Store.cache_invariants hr).1
  have hanc := store_lift_ancestry hr sub
    (projectedTrace_honest_blocks_coherent S P rho hn hv hcol).1 hcover hF
  apply held_ancestor_in_chain hr hF hanc
  intro he
  have hz : B.slot = 0 := congrArg (·.slot) he
  omega

/-- Cache adoption permits the publishing holder and reader to be observed
at different honest times. A later compromise of the source does not erase
the already authenticated replay finalization. -/
theorem native_reader_cache_covers_at_times
    (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    (x y : Fin (Fintype.card V)) (i j : Nat) (t u : Time)
    (ht : 0 ≤ t)
    (hi : ∀ q < i, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time q ≤ t)
    (hx : run.2.key x ∉ run.2.faultyAt t)
    (hu : 0 ≤ u)
    (hj : ∀ q < j, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time q ≤ u)
    (hy : run.2.key y ∉ run.2.faultyAt u)
    {A B X : Blk (S.params (pubOf run.1) hn)}
    (hB : B ∈ ((nativeTrace S (fun n => (P n).toFGPolicy) run.2 hn).state x i).fg.tree)
    (hX : X ∈ ((nativeTrace S (fun n => (P n).toFGPolicy) run.2 hn).state x i).fg.tree)
    (hXF : X.root = (((nativeTrace S (fun n => (P n).toFGPolicy)
      run.2 hn).state x i).fg.σ B.root).F)
    (hAX : Anc ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
      (fun t => {v | run.2.key v ∉ run.2.faultyAt t})) A X)
    (hacc : Anc ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
      (fun t => {v | run.2.key v ∉ run.2.faultyAt t}))
      ((nativeTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y j).fg.F B →
      ∃ k < j, (nativeTrace S (fun n => (P n).toFGPolicy) run.2 hn).CallAt y k
        (.fg (.block B true))) :
    Anc ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
      (fun t => {v | run.2.key v ∉ run.2.faultyAt t})) A
      ((nativeTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y j).fg.F := by
  let policy := fun n => (P n).toFGPolicy
  let tr := nativeTrace S policy run.2 hn
  let U := (projectedTrace S policy run.2 hn).HonestBlocksAt
    (fun t => {v | run.2.key v ∉ run.2.faultyAt t})
  have hr := nativeTrace_store_reachable S policy run.2 hn x i
  have coh := projectedTrace_honest_blocks_coherent S policy run.2 hn hv hcol
  have subX : (tr.state x i).fg.toStore.tree ⊆ U := by
    intro C hC
    refine ⟨x, i, t, ht, hi, hx, ?_⟩
    rw [projectedTrace_state, project_eq]
    exact hC
  have subY : ∀ l ≤ j, (tr.state y l).fg.toStore.tree ⊆ U := by
    intro l hl C hC
    refine ⟨y, l, u, hu, fun q hq => hj q (lt_of_lt_of_le hq hl), hy, ?_⟩
    rw [projectedTrace_state, project_eq]
    exact hC
  have hXB : Anc U X B := by
    obtain ⟨X', hX', he, ha⟩ := (Store.checkpoint_anc hr hB).2.2
    have eq := (Store.tree_coherent hr).2.1.1 hX' hX (he.trans hXF.symm)
    exact (eq ▸ ha).mono subX
  rcases native_finalized_cache_compatible S P run hn hv hcol hb x y i j t u
      ht hi hx hu hj hy hB hX hXF with hXF' | hFX
  · exact hAX.trans hXF'
  obtain ⟨k, hkj, hc⟩ := hacc (hFX.trans hXB)
  have hkp : k + 1 ≤ j := hkj
  have post := nativeTrace_store_reachable S policy run.2 hn y (k + 1)
  have hBp := nativeTrace_accept_mem S policy run.2 hn hc
  have hXBp := store_lift_ancestry post (subY _ hkp) coh.1 hXB hBp
  have hXp : X ∈ (tr.state y (k + 1)).fg.toStore.tree := by
    by_cases he : X = B
    · exact he ▸ hBp
    · exact (Anc.mem hXBp he).1
  have eq := congrArg (fun s : ChainState _ _ => s.toChainState)
    (stores_shared_state hr post
      (coh.1.mono (Set.union_subset subX (subY _ hkp))) hB hBp)
  simp only [Store.chainState] at eq
  have root : X.root = ((tr.state y (k + 1)).fg.σ B.root).F :=
    hXF.trans (congrArg (·.F) eq)
  have grow : ∀ l ≤ j, Anc U (tr.state y l).fg.F (tr.state y j).fg.F := by
    intro l hl
    exact (nativeTrace_finalized_mono S policy run.2 hn y hl).mono (subY j le_rfl)
  have pre : (tr.state y (k + 1)).fg.toStore.Anc (tr.state y k).fg.F X :=
    store_lift_ancestry post (subY _ hkp) coh.1 ((grow k hkj.le).trans hFX) hXp
  have adopted := native_accepted_finality_cached S P run hn hv hcol hb hu
    (fun q hq => hj q (lt_of_lt_of_le hq hkp)) hy hc hXp root pre
  exact hAX.trans ((adopted.mono (subY _ hkp)).trans (grow _ hkp))

end Consensus.Goldilocks.Dynasty.Simulation

namespace Consensus.Goldilocks.Dynasty.FinalProgress

open Shape Goldilocks.AsChainShape Blocks
open Consensus.Goldilocks.Dynasty.Simulation

variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

/-- Actual accepted anchors with selected chain/step suppliers are captured by
the final query's engine read. All publication, clock, prefix, admission and
cache transport facts are derived at their own observation times. -/
theorem final_anchors_captured (Q : FinalQueryAt S A V cfg M)
    (B : Fin 4 → Blk Q.params) (k : Nat)
    (hpos : 0 < (B 0).slot)
    (ha : Q.trace.AcceptAt (B 3).proposer k (B 3))
    (hh : Regimes.Growing.ReadyAt Q.trace Q.keys Q.duration (B 3).proposer (Q.trace.time k))
    (hbudget : Q.trace.time k + Q.params.Δ ≤ Q.deadline)
    (hchain : ∀ a, Anc (Q.trace.HonestBlocksAt
      (fun u => {z | Q.run.2.key z ∉ Q.run.2.faultyAt u})) (B a) (B 3))
    (hsteps : ∀ a : Fin 3, Obligations.Growing.AnchorStepAt Q.trace
      (fun u => {z | Q.run.2.key z ∉ Q.run.2.faultyAt u}) (B a.castSucc) (B a.succ))
    (hspan : (B 3).slot ≤ (B 0).slot + S.δt) :
    B 0 ∈ (stateAt S (fun n => (cfg.policies M n).toFGPolicy)
      Q.run.2 Q.hn Q.reader Q.cut).fg.chains
      (stateAt S (fun n => (cfg.policies M n).toFGPolicy)
        Q.run.2 Q.hn Q.reader Q.cut).fg.F.root := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  let tr := nativeTrace S policy Q.run.2 Q.hn
  have hc := (projectedTrace_callAt S policy Q.run.2 Q.hn _ _ _).mp ha
  have sourceTime : ∀ q < k + 1, Q.trace.time q ≤ Q.trace.time k := by
    intro q hq
    exact projectedTrace_time_mono S policy Q.run.2 Q.hn Q.valid (by omega)
  have sourceHonest : Q.run.2.key (B 3).proposer ∉ Q.run.2.faultyAt (Q.trace.time k) := by
    have haw := projectedTrace_awake_of_call S policy Q.run.2 Q.hn Q.valid ⟨_, ha⟩
    have hor := ((nativeTrace_awake_iff S policy Q.run.2 Q.hn _ _).mp
      ((projectedTrace_awake S policy Q.run.2 Q.hn _ _).mp haw)).2.2
    have hm := hh.1
    rw [Q.mem_keys, min_eq_left hor] at hm
    exact hm
  have hnon := projectedTrace_time_nonneg S policy Q.run.2 Q.hn Q.valid k
  have held := nativeTrace_accept_mem S policy Q.run.2 Q.hn hc
  obtain ⟨F, hF, hcover⟩ := native_anchor_window_coverage S policy Q.run.2 Q.hn
    Q.valid Q.noCollision hnon sourceTime sourceHonest held hchain hsteps hspan
  have hr := nativeTrace_store_reachable S policy Q.run.2 Q.hn (B 3).proposer (k + 1)
  have root := Store.root_eq_key hr hF
  have hheld : F ∈ (tr.state (B 3).proposer (k + 1)).fg.tree := by
    change (tr.state (B 3).proposer (k + 1)).fg.blocks F.root = some F
    rwa [root]
  have reader := final_reader_prefix Q
  have deadline0 : 0 ≤ Q.deadline := by
    have hΔ := Q.run.1.ΔAC_pos
    change Q.trace.time k + Q.run.1.ΔAC ≤ Q.deadline at hbudget
    linarith
  have cache := native_reader_cache_covers_at_times S Q.hn (cfg.policies M) Q.run
    Q.valid Q.noCollision Q.observationBudget (B 3).proposer Q.readerKey
    (k + 1) Q.readerCut (Q.trace.time k) Q.deadline hnon sourceTime sourceHonest
    deadline0 reader.1 reader.2 held hheld root hcover
    (final_anchor_admitted Q ha hh hbudget)
  have capture := native_boundary_finalized_capture S policy Q.run.2 Q.hn
    Q.valid Q.noCollision deadline0 reader.1 reader.2 hpos cache
  simpa only [HealthyQueryAt.readerKey, Equiv.apply_symm_apply] using capture

/-- Captured anchors carry their real decoded block time into the actual
finalized read; neither root membership nor decoder metadata is assumed. -/
theorem final_anchors_read (Q : FinalQueryAt S A V cfg M)
    (B : Fin 4 → Blk Q.params) (k : Nat)
    (hpos : 0 < (B 0).slot)
    (ha : Q.trace.AcceptAt (B 3).proposer k (B 3))
    (hh : Regimes.Growing.ReadyAt Q.trace Q.keys Q.duration (B 3).proposer (Q.trace.time k))
    (hbudget : Q.trace.time k + Q.params.Δ ≤ Q.deadline)
    (hchain : ∀ a, Anc (Q.trace.HonestBlocksAt
      (fun u => {z | Q.run.2.key z ∉ Q.run.2.faultyAt u})) (B a) (B 3))
    (hsteps : ∀ a : Fin 3, Obligations.Growing.AnchorStepAt Q.trace
      (fun u => {z | Q.run.2.key z ∉ Q.run.2.faultyAt u}) (B a.castSucc) (B a.succ))
    (hspan : (B 3).slot ≤ (B 0).slot + S.δt)
    (hfresh : Q.query ≤ Q.params.toParams.slotTime (B 0).slot) :
    ∃ root ∈ (AsChainShape.interface S (cfg.policies M)).readChain
      Q.run .finalized Q.reader Q.cut,
      Q.query ≤ AsChainShape.blockTime S (cfg.policies M) Q.run root := by
  exact Q.read_of_capture
    (final_anchors_captured Q B k hpos ha hh hbudget hchain hsteps hspan) hfresh

/-- The capture of `final_anchors_captured` from honest ancestry between
consecutive anchors. -/
theorem final_anchors_captured_of_pairs (Q : FinalQueryAt S A V cfg M)
    (B : Fin 4 → Blk Q.params) (k : Nat)
    (hpos : 0 < (B 0).slot)
    (ha : Q.trace.AcceptAt (B 3).proposer k (B 3))
    (hh : Regimes.Growing.ReadyAt Q.trace Q.keys Q.duration (B 3).proposer (Q.trace.time k))
    (hbudget : Q.trace.time k + Q.params.Δ ≤ Q.deadline)
    (hpair : ∀ a : Fin 3, Anc (Q.trace.HonestBlocksAt
      (fun u => {z | Q.run.2.key z ∉ Q.run.2.faultyAt u})) (B a.castSucc) (B a.succ))
    (hsteps : ∀ a : Fin 3, Obligations.Growing.AnchorStepAt Q.trace
      (fun u => {z | Q.run.2.key z ∉ Q.run.2.faultyAt u}) (B a.castSucc) (B a.succ))
    (hspan : (B 3).slot ≤ (B 0).slot + S.δt) :
    B 0 ∈ (stateAt S (fun n => (cfg.policies M n).toFGPolicy)
      Q.run.2 Q.hn Q.reader Q.cut).fg.chains
      (stateAt S (fun n => (cfg.policies M n).toFGPolicy)
        Q.run.2 Q.hn Q.reader Q.cut).fg.F.root := by
  have h23 := hpair 2
  have h12 := (hpair 1).trans h23
  have h03 := (hpair 0).trans h12
  refine final_anchors_captured Q B k hpos ha hh hbudget ?_ hsteps hspan
  rintro ⟨_ | _ | _ | _ | n, hn⟩
  · exact h03
  · exact h12
  · exact h23
  · exact .refl
  · omega

/-- **Final progress from an anchor chain.** Per final query, four accepted
anchors within the timeout, the first fresh and positive, the last ready with
publication slack, with honest ancestry and an anchor step between consecutive
anchors. Ancestry to the last anchor and the read are derived; the chain and
steps are the suppliers' (`final_anc_of_duty_head`, `final_anchor_step`). -/
theorem final_progress_of_anchor_chain (C : Valset.Advertisement V) (K : DynamicContract S A)
    (anchors : DynamicPremises S A V cfg C K → ∀ M ∈ C.supports,
      ∀ Q : FinalQueryAt S A V cfg M, ∃ (B : Fin 4 → Blk Q.params) (k : Nat),
        0 < (B 0).slot ∧ Q.trace.AcceptAt (B 3).proposer k (B 3) ∧
        Regimes.Growing.ReadyAt Q.trace Q.keys Q.duration (B 3).proposer (Q.trace.time k) ∧
        Q.trace.time k + Q.params.Δ ≤ Q.deadline ∧
        (B 3).slot ≤ (B 0).slot + S.δt ∧
        Q.query ≤ Q.params.toParams.slotTime (B 0).slot ∧
        (∀ a : Fin 3, Anc (Q.trace.HonestBlocksAt
          (fun u => {z | Q.run.2.key z ∉ Q.run.2.faultyAt u})) (B a.castSucc) (B a.succ)) ∧
        ∀ a : Fin 3, Obligations.Growing.AnchorStepAt Q.trace
          (fun u => {z | Q.run.2.key z ∉ Q.run.2.faultyAt u}) (B a.castSucc) (B a.succ)) :
    Dynasty.FinalProgress S A V cfg C K := by
  apply final_progress_of_capture S A V cfg C K
  intro H M hM Q
  obtain ⟨B, k, hpos, ha, hh, hbudget, hspan, hfresh, hpair, hsteps⟩ := anchors H M hM Q
  exact ⟨B 0, final_anchors_captured_of_pairs Q B k hpos ha hh hbudget hpair hsteps hspan, hfresh⟩

end Consensus.Goldilocks.Dynasty.FinalProgress

end
