module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.OwnProposalWindow
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDriven
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRelay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.WitnessFamily
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Deadline
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.Components
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Lemmas.Tactic.Linarith

public section

open Consensus Consensus.Goldilocks Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

namespace Consensus.Goldilocks.Dynasty.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

set_option backward.isDefEq.respectTransparency false in
private theorem held_window_call
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S epochOf rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}))
    (crossing : Generic.SelectedCrossingFacts facts)
    {lo hi : Time} {M : Nat} {isTop : Prop} {J B : Blk (S.params (pubOf E) hn)}
    (hframe : Generic.FrameWindow (projectedTrace S epochOf rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}) lo hi M isTop J)
    (geometry : Generic.HeldStoreGeometry hi (projectedTrace S epochOf rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}))
    (hhorizon : ∀ horizon ∈ (projectedTrace S epochOf rho hn).observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      lo ≤ (projectedTrace S epochOf rho hn).time j → (projectedTrace S epochOf rho
          hn).time j ≤ hi →
      ∀ cfg Q root k, facts.Counted y j cfg Q root k →
        facts.LiveBudget cfg ((projectedTrace S epochOf rho hn).time j))
    {z : Fin (Fintype.card V)} {c : Nat}
    (hz : rho.key z ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time c))
    (hB : B ∈ ((projectedTrace S epochOf rho hn).state z c).fg.tree)
    (hwit : M - 1 ≤ (((projectedTrace S epochOf rho hn).state z c).fg.σ B.root).h ∧
      (isTop → (((projectedTrace S epochOf rho hn).state z c).fg.σ B.root).h = M - 1 →
        Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {y | rho.key y ∉ rho.faultyAt t})) J B))
    {y : Fin (Fintype.card V)} {i : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    (hilo : lo ≤ (projectedTrace S epochOf rho hn).time i)
    (hihi : (projectedTrace S epochOf rho hn).time i ≤ hi)
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (projectedTrace S epochOf rho hn).projAC.CallAt y i ell)
    (hBy : B ∈ ((projectedTrace S epochOf rho hn).state y i).fg.tree) :
    B ∈ ell.frame.tree ∧ ell.frame.Anc ell.frame.F B ∧ B ∈ ell.frame.viableHeads := by
  let tr := projectedTrace S epochOf rho hn
  have hr := projectedTrace_goldilocksRun S epochOf rho hn hv hcol
  have input : ∀ v j src a, rho.key v ∉ rho.faultyAt (tr.time j) →
      tr.CallAt v j (.fg (.attest src (some a))) →
      let σ := (tr.state v j).fg.σ ((tr.state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h := by
    intro v j src a _ _
    have reach := nativeTrace_store_reachable S epochOf rho hn v j
    have inv := store_chain_invariant reach (((tr.state v j).fg.σ src.root).Th)
    dsimp only [tr] at inv ⊢
    rw [projectedTrace_state, project_eq] at inv
    rw [projectedTrace_state, project_eq]
    exact ⟨inv.one_le_h, inv.hj_lt_h,
      fun p hp => (inv.mem_pending p hp).2.trans_lt inv.hj_lt_h⟩
  have hcoh := projectedTrace_honest_blocks_coherent S epochOf rho hn hv hcol
  have hheld := Healing.windowWitness_of_frameWindowWith
    (sp := S.params (pubOf E) hn) (ι := ι) (K := K) facts crossing hr input hcoh
    hframe hhorizon hbudget
    (by intro w j hw hlo hhi
        obtain ⟨hF, _, hFJ, _, _, _, hcarrier⟩ := geometry.cache w j (tr.time j)
          (hr.time_nonneg j) hhi (fun k hk => hr.time_mono hk.le) hw
        exact ⟨hF, hFJ, geometry.hj_lt_hmax w j (tr.time j) (hr.time_nonneg j)
          hhi (fun k hk => hr.time_mono hk.le) hw, hcarrier⟩)
    (by intro w j hw
        exact ((heldStoreGeometry S epochOf rho hn (tr.time j) hv hcol).genesis
          w j (tr.time j) (hr.time_nonneg j) le_rfl
          (fun k hk => hr.time_mono hk.le) hw).2.2.2.2)
    (by intro w j hw D C hDC
        exact ((heldStoreGeometry S epochOf rho hn (tr.time j) hv hcol).height
          w j (tr.time j) (hr.time_nonneg j) le_rfl
          (fun k hk => hr.time_mono hk.le) hw D C hDC).1)
    (by intro w j hw hBw
        exact (heldStoreGeometry S epochOf rho hn (max (tr.time c) (tr.time j)) hv
            hcol).shared_state
          z c (tr.time c) w j (tr.time j)
          (hr.time_nonneg c) (le_max_left _ _) (fun k hk => hr.time_mono hk.le) hz
          (hr.time_nonneg j) (le_max_right _ _) (fun k hk => hr.time_mono hk.le) hw B hB hBw)
    hwit
  obtain ⟨hFB, hvi⟩ := hheld y i hy hilo hihi hBy
  have hlocal := geometry.lift_anc y i (tr.time i) (hr.time_nonneg i) hihi
    (fun k hk => hr.time_mono hk.le) hy _ _ hFB hBy
  rw [projectedTrace_call_frame S epochOf rho hn (Compose.projAC_callAt.mp hc)]
  simp only [Node.frame_eq, Store.toFrame_tree, Store.toFrame_F,
    Store.toFrame_viableHeads]
  exact ⟨⟨hBy, hlocal⟩, Anc.restrict .refl hlocal, hBy, hlocal, hvi⟩

set_option backward.isDefEq.respectTransparency false in
private theorem accepted_window_call
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S epochOf rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}))
    (crossing : Generic.SelectedCrossingFacts facts)
    {lo hi g : Time} {M : Nat} {isTop : Prop} {J B : Blk (S.params (pubOf E) hn)}
    (hframe : Generic.FrameWindow (projectedTrace S epochOf rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}) lo hi M isTop J)
    (hhorizon : ∀ horizon ∈ (projectedTrace S epochOf rho hn).observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      lo ≤ (projectedTrace S epochOf rho hn).time j → (projectedTrace S epochOf rho
          hn).time j ≤ hi →
      ∀ cfg Q root k, facts.Counted y j cfg Q root k → facts.LiveBudget cfg hi)
    (relay : ∀ x a C, rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time a) →
      (projectedTrace S epochOf rho hn).AcceptAt x a C →
      g ≤ (projectedTrace S epochOf rho hn).time a → ∀ y j,
      rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).IsCall y j →
      (projectedTrace S epochOf rho hn).deadline y j
        (max ((projectedTrace S epochOf rho hn).time a) g) (S.params (pubOf E) hn).Δ ≤
          (projectedTrace S epochOf rho hn).time j →
      Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {y | rho.key y ∉ rho.faultyAt t}))
        ((projectedTrace S epochOf rho hn).state y j).fg.F C →
      (projectedTrace S epochOf rho hn).BlockAcceptedBy y j
        (max ((projectedTrace S epochOf rho hn).time a) g) C)
    (hnr : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).RestartAt y j →
      (projectedTrace S epochOf rho hn).time j ≤ hi →
      (projectedTrace S epochOf rho hn).time j ≤ AC.gbar g)
    {z : Fin (Fintype.card V)} {a : Nat}
    (hz : rho.key z ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time a))
    (ha : (projectedTrace S epochOf rho hn).AcceptAt z a B)
    (hga : AC.gbar g ≤ (projectedTrace S epochOf rho hn).time a)
    (halo : lo ≤ (projectedTrace S epochOf rho hn).time (a + 1))
    (hahi : (projectedTrace S epochOf rho hn).time (a + 1) ≤ hi)
    (hwit : M - 1 ≤ (((projectedTrace S epochOf rho hn).state z (a + 1)).fg.σ B.root).h ∧
      (isTop → (((projectedTrace S epochOf rho hn).state z (a + 1)).fg.σ B.root).h = M - 1 →
        Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {y | rho.key y ∉ rho.faultyAt t})) J B))
    {y : Fin (Fintype.card V)} {i : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    (hilo : lo ≤ (projectedTrace S epochOf rho hn).time i)
    (hihi : (projectedTrace S epochOf rho hn).time i ≤ hi)
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (projectedTrace S epochOf rho hn).projAC.CallAt y i ell)
    (hlate : (projectedTrace S epochOf rho hn).time a + (S.params (pubOf E) hn).Δ ≤
      (projectedTrace S epochOf rho hn).time i) :
    B ∈ ell.frame.tree ∧ ell.frame.Anc ell.frame.F B ∧ B ∈ ell.frame.viableHeads := by
  let tr := projectedTrace S epochOf rho hn
  have hr := projectedTrace_goldilocksRun S epochOf rho hn hv hcol
  have geom := heldStoreGeometry S epochOf rho hn hi hv hcol
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  obtain ⟨⟨ella, hca, hblock⟩, hta⟩ := projected_accept_ac_next S epochOf rho hn ha
  have hza : rho.key z ∉ rho.faultyAt (tr.time (a + 1)) := hta ▸ hz
  have input : ∀ v j src att, rho.key v ∉ rho.faultyAt (tr.time j) →
      tr.CallAt v j (.fg (.attest src (some att))) →
      let σ := (tr.state v j).fg.σ ((tr.state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h := by
    intro v j src att _ _
    have inv := store_chain_invariant (nativeTrace_store_reachable S epochOf rho hn v j)
      (((tr.state v j).fg.σ src.root).Th)
    dsimp only [tr] at inv ⊢
    rw [projectedTrace_state, project_eq] at inv
    rw [projectedTrace_state, project_eq]
    exact ⟨inv.one_le_h, inv.hj_lt_h,
      fun p hp => (inv.mem_pending p hp).2.trans_lt inv.hj_lt_h⟩
  have hBa : B ∈ (tr.state z (a + 1)).fg.tree := by
    have h := (AC.accept_new (S.params (pubOf E) hn)
      (hac.localRun.upTo (hac.localRun.time_nonneg (a + 1))) hza
      ⟨ella, (Trace.upTo_callAt _).mpr ⟨le_rfl, hca⟩, hblock⟩).1 ella
      ((Trace.upTo_callAt _).mpr ⟨le_rfl, hca⟩)
    rw [projectedTrace_call_frame S epochOf rho hn (Compose.projAC_callAt.mp hca),
      Node.frame_eq, Store.toFrame_tree] at h
    exact h.1
  obtain ⟨hF, _, hFJ, _, _, _, hcarrier⟩ := geom.cache y i (tr.time i)
    (hr.time_nonneg i) hihi (fun k hk => hr.time_mono hk.le) hy
  have hj := geom.hj_lt_hmax y i (tr.time i) (hr.time_nonneg i) hihi
    (fun k hk => hr.time_mono hk.le) hy
  have hcoh := projectedTrace_honest_blocks_coherent S epochOf rho hn hv hcol
  have hFB := hframe.finalized_below_descendant_atWith
    (ι := ι) (K := K) facts crossing hr input hcoh hy hza
    (fun _ hh => hihi.trans (hhorizon _ hh))
    (fun _ hh => hahi.trans (hhorizon _ hh))
    (fun cfg Q root k hcount => facts.live_mono cfg hi _
      (hbudget y i hy hilo hihi cfg Q root k hcount) (max_le hihi hahi))
    (fun cfg Q root k hcount => facts.live_mono cfg hi _
      (hbudget z (a + 1) hza halo hahi cfg Q root k hcount) (max_le hihi hahi))
    hilo hihi hF hFJ hj hcarrier
    ((geom.genesis z (a + 1) (tr.time (a + 1)) (hr.time_nonneg _) hahi
      (fun k hk => hr.time_mono hk.le) hza).2.2.2.2)
    (fun D C hDC => (geom.height z (a + 1) (tr.time (a + 1))
      (hr.time_nonneg _) hahi (fun k hk => hr.time_mono hk.le) hza D C hDC).1)
    (fun _ => rfl) hwit hBa .refl
  have hdl : tr.deadline y i (max (tr.time a) g) (S.params (pubOf E) hn).Δ ≤ tr.time i := by
    have h := Compose.deadline_le_of_restarts (tr := tr) (a := AC.gbar g)
      (fun k hk hrs => hnr y k (hr.antitone (hr.time_mono hk) hy) hrs
        ((hr.time_mono hk).trans hihi))
      (max (tr.time a) g) (S.params (pubOf E) hn).Δ
    rw [max_eq_left ((AC.le_gbar g).trans hga), max_eq_left hga] at h
    rw [max_eq_left ((AC.le_gbar g).trans hga)]
    exact h.trans hlate
  have hrel := relay z a B hz ha ((AC.le_gbar g).trans hga) y i hy
    ⟨_, Compose.projAC_callAt.mp hc⟩ hdl hFB
  obtain ⟨k, hki, hak, _⟩ := Compose.acRelay_of_acceptNext hc hrel
    (fun k _ hk => by
      obtain ⟨⟨l, hl, hb⟩, ht⟩ := projected_accept_ac_next S epochOf rho hn hk
      exact ⟨l, Compose.projAC_callAt.mp hl, hb, ht⟩)
  have hFB' : Anc (tr.HonestBlocksAt (fun t => {y | rho.key y ∉ rho.faultyAt t}))
      ell.frame.F B := by
    rw [projectedTrace_call_frame S epochOf rho hn (Compose.projAC_callAt.mp hc)]
    exact hFB
  have hBframe := AC.mem_tree_of_acceptAtU (S.params (pubOf E) hn)
    (hac.localRun.upTo (hac.localRun.time_nonneg i)).toU hy
    (by obtain ⟨lk, hk, hb⟩ := hak
        exact ⟨lk, (Trace.upTo_callAt _).mpr ⟨hr.time_mono hki, hk⟩, hb⟩)
    hki ((Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩) hFB'
  have hBy : B ∈ (tr.state y i).fg.tree := by
    rw [projectedTrace_call_frame S epochOf rho hn (Compose.projAC_callAt.mp hc),
      Node.frame_eq, Store.toFrame_tree] at hBframe
    exact hBframe.1
  exact held_window_call S epochOf rho hn hv hcol facts crossing hframe geom hhorizon
    (fun w j hw hlo hhi cfg Q root k hcount => facts.live_mono cfg hi _
      (hbudget w j hw hlo hhi cfg Q root k hcount) hhi) hza hBa hwit hy hilo hihi hc hBy

set_option backward.isDefEq.respectTransparency false in
/-- An honest native proposal is a viable head at a late reader call in the same
selected frame window. Acceptance relay is supplied with its restart-aware deadline;
no reader candidate or initial viability witness is assumed. -/
theorem projectedTrace_proposal_viable_at_call
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S epochOf rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}))
    (crossing : Generic.SelectedCrossingFacts facts)
    {u : Nat} {hi g : Time} {M : Nat} {isTop : Prop} {J B : Blk (S.params (pubOf E) hn)}
    (hframe : Generic.FrameWindow (projectedTrace S epochOf rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}) ((S.params (pubOf E) hn).ts u) hi M isTop J)
    (hhorizon : ∀ horizon ∈ (projectedTrace S epochOf rho hn).observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (S.params (pubOf E) hn).ts u ≤ (projectedTrace S epochOf rho hn).time j →
      (projectedTrace S epochOf rho hn).time j ≤ hi →
      ∀ cfg Q root k, facts.Counted y j cfg Q root k → facts.LiveBudget cfg hi)
    (relay : ∀ x a C, rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time a) →
      (projectedTrace S epochOf rho hn).AcceptAt x a C →
      g ≤ (projectedTrace S epochOf rho hn).time a → ∀ y j,
      rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).IsCall y j →
      (projectedTrace S epochOf rho hn).deadline y j
        (max ((projectedTrace S epochOf rho hn).time a) g) (S.params (pubOf E) hn).Δ ≤
          (projectedTrace S epochOf rho hn).time j →
      Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {y | rho.key y ∉ rho.faultyAt t}))
        ((projectedTrace S epochOf rho hn).state y j).fg.F C →
      (projectedTrace S epochOf rho hn).BlockAcceptedBy y j
        (max ((projectedTrace S epochOf rho hn).time a) g) C)
    (hnr : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).RestartAt y j →
      (projectedTrace S epochOf rho hn).time j ≤ hi →
      (projectedTrace S epochOf rho hn).time j ≤ AC.gbar g)
    {z : Fin (Fintype.card V)} {q k : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S epochOf rho hn) z q k B)
    (hz : rho.key z ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    (hslot : (projectedTrace S epochOf rho hn).time k = (S.params (pubOf E) hn).ts u)
    (hBs : B.slot = u) (hgu : AC.gbar g ≤ (S.params (pubOf E) hn).ts u)
    {y : Fin (Fintype.card V)} {i : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    (hihi : (projectedTrace S epochOf rho hn).time i ≤ hi)
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (projectedTrace S epochOf rho hn).projAC.CallAt y i ell)
    (hlate : (S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ ≤
      (projectedTrace S epochOf rho hn).time i) :
    B ∈ ell.frame.tree ∧ ell.frame.Anc ell.frame.F B ∧ B ∈ ell.frame.viableHeads ∧
      B ∈ ell.frame.viableTree ell.frame.tree ∧ ell.frame.viableAncestor B = B := by
  let tr := projectedTrace S epochOf rho hn
  have hr := projectedTrace_goldilocksRun S epochOf rho hn hv hcol
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have geom := heldStoreGeometry S epochOf rho hn hi hv hcol
  obtain ⟨ellp, hcp, _, _, hqk, ha, hqt, _⟩ :=
    (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho
  have hqtime : tr.time q = (S.params (pubOf E) hn).ts u := hqt.trans hslot
  have hqhi : tr.time q ≤ hi := by
    rw [hqtime]
    exact (le_add_of_nonneg_right (le_of_lt (S.params (pubOf E) hn).toParams.hΔ)).trans
      (hlate.trans hihi)
  have hkhi : tr.time k ≤ hi := by
    change tr.time q = tr.time k at hqt
    rwa [hqt] at hqhi
  have hzq := hr.antitone (hr.time_mono hqk.le) hz
  have input : ∀ v j src att, rho.key v ∉ rho.faultyAt (tr.time j) →
      tr.CallAt v j (.fg (.attest src (some att))) →
      let σ := (tr.state v j).fg.σ ((tr.state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h := by
    intro v j src att _ _
    have inv := store_chain_invariant (nativeTrace_store_reachable S epochOf rho hn v j)
      (((tr.state v j).fg.σ src.root).Th)
    dsimp only [tr] at inv ⊢
    rw [projectedTrace_state, project_eq] at inv
    rw [projectedTrace_state, project_eq]
    exact ⟨inv.one_le_h, inv.hj_lt_h,
      fun p hp => (inv.mem_pending p hp).2.trans_lt inv.hj_lt_h⟩
  obtain ⟨hF, _, _, _, _, hmax, hcarrier⟩ := geom.cache z q (tr.time q)
    (hr.time_nonneg q) hqhi (fun j hj => hr.time_mono hj.le) hzq
  have hj := geom.hj_lt_hmax z q (tr.time q) (hr.time_nonneg q) hqhi
    (fun j hj => hr.time_mono hj.le) hzq
  obtain ⟨ella, hca, _, _, hta, hwit⟩ := ownProposalAt_accepted_window_witness
    S epochOf rho hn hv hcol facts crossing hr hac input hframe ho hz
    (by simpa only [hBs] using hslot) (by rw [hslot]) hkhi
    (fun cfg Q root j hcount => facts.live_mono cfg hi _
      (hbudget z q hzq (by rw [hqtime]) hqhi cfg Q root j hcount) hqhi)
    hF hcarrier hj hmax
  have hahi : tr.time (k + 1) ≤ hi := hta ▸ hkhi
  have hilo : (S.params (pubOf E) hn).ts u ≤ tr.time i := by
    exact (le_add_of_nonneg_right (le_of_lt (S.params (pubOf E) hn).toParams.hΔ)).trans hlate
  obtain ⟨hB, hFB, hhead⟩ := accepted_window_call S epochOf rho hn hv hcol facts crossing
    hframe hhorizon hbudget relay hnr hz ha (hslot ▸ hgu)
    (by rw [hta, hslot]) hahi hwit hy hilo hihi hc (hslot ▸ hlate)
  have hvi := Frame.mem_viableTree_iff.mpr ⟨hB, hFB, B, hB, hhead, .refl⟩
  refine ⟨hB, hFB, hhead, hvi, ?_⟩
  exact Frame.viableAncestor_self_of_candidate
    (AC.frameIn_of_callAt (hac.localRun.upTo (hac.localRun.time_nonneg i)) hy
      ((Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩)).1
    (Frame.ancestorCandidate_iff.mpr (Or.inr hvi))

/-- The native deadline tick supplies an honest early viable call. The
descendant is the actual proposal itself; no selected-head premise is used. -/
theorem projectedTrace_warm_early_viable_call
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S epochOf rho hn)
      (fun t => {x | rho.key x ∉ rho.faultyAt t}))
    (crossing : Generic.SelectedCrossingFacts facts)
    {g : Time} {s₀ u M : Nat} {isTop : Prop} {J B : Blk (S.params (pubOf E) hn)}
    (hframe : Generic.FrameWindow (projectedTrace S epochOf rho hn)
      (fun t => {x | rho.key x ∉ rho.faultyAt t})
      ((S.params (pubOf E) hn).ts s₀)
      ((S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ) M isTop J)
    (hhorizon : ∀ horizon ∈ (projectedTrace S epochOf rho hn).observationHorizon,
      (S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ ≤ horizon)
    (hbudget : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (S.params (pubOf E) hn).ts s₀ ≤ (projectedTrace S epochOf rho hn).time j →
      (projectedTrace S epochOf rho hn).time j ≤
        (S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ →
      ∀ cfg Q root k, facts.Counted y j cfg Q root k →
        facts.LiveBudget cfg
          ((S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ))
    (hnet : rho.log.PSync rho.point g)
    (hnr : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).RestartAt y j →
      (projectedTrace S epochOf rho hn).time j ≤
        (S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ →
        (projectedTrace S epochOf rho hn).time j ≤ AC.gbar g)
    (hgu : AC.gbar g ≤ (S.params (pubOf E) hn).ts u)
    (hsu : s₀ ≤ u) (hBs : B.slot = u)
    {z : Fin (Fintype.card V)} {q a : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S epochOf rho hn) z q a B)
    (hta : (projectedTrace S epochOf rho hn).time a = (S.params (pubOf E) hn).ts u)
    (hz : rho.key z ∉ rho.faultyAt
      ((S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ))
    (hw : (projectedTrace S epochOf rho hn).awake z
      ((S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ)) :
    ∃ (w : Fin (Fintype.card V)) (c : Nat)
      (ell : ACLabel (goldilocksNode (S.params (pubOf E) hn)))
      (Q : Blk (S.params (pubOf E) hn)),
      rho.key w ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time c) ∧
      (S.params (pubOf E) hn).ts u ≤ (projectedTrace S epochOf rho hn).time c ∧
      (projectedTrace S epochOf rho hn).time c ≤
        (S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ ∧
      (projectedTrace S epochOf rho hn).time c <
        (S.params (pubOf E) hn).ts u + 2 * (S.params (pubOf E) hn).Δ ∧
      (projectedTrace S epochOf rho hn).projAC.CallAt w c ell ∧
      Q ∈ ell.frame.viableHeads ∧
      Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {x | rho.key x ∉ rho.faultyAt t})) B Q := by
  let sp := S.params (pubOf E) hn
  have hp : sp.toParams.IsPublic (sp.ts u + sp.Δ) := by
    refine ⟨4 * (u : Int) + 1, ?_⟩
    simp only [AC.ACParams.ts]
    ring
  have hwn : (nativeACTrace S epochOf rho hn).awake z (sp.ts u + sp.Δ) := by
    rw [nativeACTrace_awake_iff]
    exact (projectedTrace_awake S epochOf rho hn z _).mp hw
  obtain ⟨c, ell, hc, _, ht⟩ := nativeACTrace_tick_of_awake S epochOf rho hn hv hz hp hwn
  have hcp : (projectedTrace S epochOf rho hn).projAC.CallAt z c ell := by
    rwa [projectedTrace_projAC]
  have htc : (projectedTrace S epochOf rho hn).time c = sp.ts u + sp.Δ := by
    simpa only [nativeACTrace_time_eq, projectedTrace_time] using ht
  have hzc : rho.key z ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time c) := htc ▸ hz
  have hza : rho.key z ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time a) := by
    rw [hta]
    exact fun hf => hz (rho.faultyAt_mono (le_add_of_nonneg_right sp.toParams.hΔ.le) hf)
  have hsu' : sp.ts s₀ ≤ sp.ts u := (AC.ts_le_iff sp).mpr (by exact_mod_cast hsu)
  have hvi := projectedTrace_proposal_viable_at_call S epochOf rho hn hv hcol facts crossing
    (hframe.mono hsu' le_rfl) hhorizon
    (fun y j hy hlo hhi => hbudget y j hy (hsu'.trans hlo) hhi)
    (projectedTrace_relay S epochOf rho hn hv hcol hnet) hnr ho hza hta hBs hgu
    hzc htc.le hcp htc.ge
  refine ⟨z, c, ell, B, hzc, ?_, htc.le, ?_, hcp, hvi.2.2.1, .refl⟩
  · rw [htc]
    exact le_add_of_nonneg_right sp.toParams.hΔ.le
  · rw [htc]
    have hd := sp.toParams.hΔ
    linarith

end Consensus.Goldilocks.Dynasty.Simulation
