module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroAuthentication
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FreshVotesFinality
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run

public section

/-! # A native finalized observation below a receiving cast head -/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- An ancestor of a block retained by an honest prefix is retained in that
same prefix, even when its original observer is later compromised. -/
theorem projectedTrace_anc_upTo_of_right
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {d : Time} (hd : 0 ≤ d)
    {B C : Blk (S.params (pubOf E) hn)}
    (hC : C ∈ ((projectedTrace S epochOf rho hn).upTo d).HonestBlocks
      {x | rho.key x ∉ rho.faultyAt d})
    (hBC : Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {x | rho.key x ∉ rho.faultyAt t})) B C) :
    Anc (((projectedTrace S epochOf rho hn).upTo d).HonestBlocks
      {x | rho.key x ∉ rho.faultyAt d}) B C := by
  let tr := projectedTrace S epochOf rho hn
  have hr := projectedTrace_goldilocksRun S epochOf rho hn hv hcol
  obtain ⟨y, hy, i, hC⟩ := hC
  obtain ⟨j, _, hj, hs⟩ := Trace.upTo_state_exists tr hr.time_mono y (d := d) i
  have hCj : C ∈ (tr.state y j).fg.tree := by
    rw [← hs]
    exact hC
  have ha := (heldStoreGeometry S epochOf rho hn d hv hcol).lift_anc
    y j d hd le_rfl hj hy B C hBC hCj
  apply ha.mono
  intro X hX
  refine ⟨y, hy, i, ?_⟩
  rw [hs]
  exact hX

/-- Selected native replay and the cast's actual frozen witness put a
historical cached finalization below the receiving head walk. -/
theorem projectedTrace_finalized_anc_head_at_cast
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S epochOf rho hn)
      (fun t => {x | rho.key x ∉ rho.faultyAt t}))
    (crossing : Generic.SelectedCrossingFacts facts)
    {lo hi : Time} {M : Nat} {isTop : Prop} {J : Blk (S.params (pubOf E) hn)}
    (hframe : Generic.FrameWindow (projectedTrace S epochOf rho hn)
      (fun t => {x | rho.key x ∉ rho.faultyAt t}) lo hi M isTop J)
    (hhorizon : ∀ horizon ∈ (projectedTrace S epochOf rho hn).observationHorizon, hi ≤ horizon)
    (hbudget : ∀ x j, rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      lo ≤ (projectedTrace S epochOf rho hn).time j → (projectedTrace S epochOf rho
          hn).time j ≤ hi →
      ∀ cfg Q root k, facts.Counted x j cfg Q root k → facts.LiveBudget cfg hi)
    {z y : Fin (Fintype.card V)} {c i : Nat}
    (hz : rho.key z ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time c))
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    (hclo : lo ≤ (projectedTrace S epochOf rho hn).time c)
    (hchi : (projectedTrace S epochOf rho hn).time c ≤ hi)
    (hilo : lo ≤ (projectedTrace S epochOf rho hn).time i)
    (hihi : (projectedTrace S epochOf rho hn).time i ≤ hi)
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hc : AC.CastAt (projectedTrace S epochOf rho hn).projAC y i ell e)
    {Y : Blk (S.params (pubOf E) hn)}
    (hY : Y ∈ AC.voterBlockTree (S.params (pubOf E) hn) e.readPoint ell.frame e.msg.slot)
    (hvY : Y ∈ ell.frame.viableHeads)
    (haF : Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {x | rho.key x ∉ rho.faultyAt t}))
      (AC.getAnchor (S.params (pubOf E) hn) e.readPoint ell.frame
        ((projectedTrace S epochOf rho hn).time i)) ((projectedTrace S epochOf rho
            hn).state z c).fg.F) :
    Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {x | rho.key x ∉ rho.faultyAt t})) ((projectedTrace S epochOf rho
          hn).state z c).fg.F
      (AC.getHead (S.params (pubOf E) hn) e.readPoint ell.frame
        ((projectedTrace S epochOf rho hn).time i)
        (ell.frame.viableTree
          (AC.voterBlockTree (S.params (pubOf E) hn) e.readPoint ell.frame e.msg.slot))
        (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ell.frame e.msg.slot)
        ((e.msg.slot : Int) - 1)) := by
  let tr := projectedTrace S epochOf rho hn
  have hr := projectedTrace_goldilocksRun S epochOf rho hn hv hcol
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have geom := heldStoreGeometry S epochOf rho hn hi hv hcol
  have input : ∀ v j src a, rho.key v ∉ rho.faultyAt (tr.time j) →
      tr.CallAt v j (.fg (.attest src (some a))) →
      let σ := (tr.state v j).fg.σ ((tr.state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h := by
    intro v j src a _ _
    have inv := store_chain_invariant (nativeTrace_store_reachable S epochOf rho hn v j)
      (((tr.state v j).fg.σ src.root).Th)
    dsimp only [tr] at inv ⊢
    rw [projectedTrace_state, project_eq] at inv
    rw [projectedTrace_state, project_eq]
    exact ⟨inv.one_le_h, inv.hj_lt_h,
      fun p hp => (inv.mem_pending p hp).2.trans_lt inv.hj_lt_h⟩
  obtain ⟨hF, _, hFJ, _, _, _, hcarrier⟩ := geom.cache z c (tr.time c)
    (hr.time_nonneg c) hchi (fun k hk => hr.time_mono hk.le) hz
  have hj := geom.hj_lt_hmax z c (tr.time c) (hr.time_nonneg c) hchi
    (fun k hk => hr.time_mono hk.le) hz
  exact Healing.Growing.Shadow.finalized_anc_head_at_cast_atWith
    facts crossing hr hac input hframe hz hy
    (fun horizon hh => hchi.trans (hhorizon horizon hh))
    (fun horizon hh => hihi.trans (hhorizon horizon hh))
    (fun cfg Q root k hcount => facts.live_mono cfg hi _
      (hbudget z c hz hclo hchi cfg Q root k hcount) (max_le hchi hihi))
    (fun cfg Q root k hcount => facts.live_mono cfg hi _
      (hbudget y i hy hilo hihi cfg Q root k hcount) (max_le hchi hihi))
    hclo hchi hilo hihi hF hFJ hj hcarrier
    (geom.genesis y i (tr.time i) (hr.time_nonneg i) hihi
      (fun k hk => hr.time_mono hk.le) hy).2.2.2.2
    (fun B C hBC => (geom.height y i (tr.time i) (hr.time_nonneg i) hihi
      (fun k hk => hr.time_mono hk.le) hy B C hBC).1)
    hc (projectedTrace_call_frame S epochOf rho hn (Compose.projAC_callAt.mp hc.1)) hY hvY haF

end Consensus.Goldilocks.Dynasty.Simulation

end
