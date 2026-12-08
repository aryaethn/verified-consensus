module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.OwnAdmission
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.AC
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTraceFrames
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedCredentials
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Components

public section

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape Blocks
open Consensus.Model (pubOf protoOf)
open Consensus.Goldilocks.Dynasty.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Native admission passes its block to AC at the next cut, at the same clock. -/
theorem projected_accept_ac_next {y : Fin (Fintype.card V)} {k : Nat}
    {B : Blk (S.params (pubOf E) hn)}
    (hc : (projectedTrace S epochOf rho hn).CallAt y k (.fg (.block B true))) :
    (projectedTrace S epochOf rho hn).projAC.AcceptAt y (k + 1) B ∧
      (projectedTrace S epochOf rho hn).time (k + 1) =
        (projectedTrace S epochOf rho hn).time k := by
  have hc := (projectedTrace_callAt S epochOf rho hn _ _ _).mp hc
  obtain ⟨l, hl, hb⟩ := nativeTrace_accept_next S epochOf rho hn hc
  refine ⟨⟨l, Compose.projAC_callAt.mpr
    ((projectedTrace_callAt S epochOf rho hn _ _ _).mpr hl), hb⟩, ?_⟩
  obtain ⟨i, j, e, he, hg, hk, _⟩ := nativeTrace_origin S epochOf rho hn hc.2
  obtain ⟨_, _, _, hnext⟩ := timedMicroState_accept_next S epochOf rho hn e.node i j _ B hg
  have ht := (nativeTrace_at S epochOf rho hn he hnext).2.1
  simpa only [projectedTrace_time, hk, Nat.add_assoc] using ht

/-- The actual own-proposal pair is an honest proposal in the frozen AC vocabulary. -/
theorem ownProposalAt_honestProposal {y : Fin (Fintype.card V)} {q k : Nat}
    {B : Blk (S.params (pubOf E) hn)}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S epochOf rho hn) y q k B)
    (ht : (projectedTrace S epochOf rho hn).time k = (S.params (pubOf E) hn).ts B.slot) :
    AC.HonestProposal (projectedTrace S epochOf rho hn).projAC y B.slot B := by
  obtain ⟨l, hq, hl, _, hqk, hc, htime, _, d, p, hr, hB⟩ :=
    (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho
  obtain ⟨ha, hat⟩ := projected_accept_ac_next S epochOf rho hn hc
  have hstate : (projectedTrace S epochOf rho hn).projAC.state y q =
      ((projectedTrace S epochOf rho hn).state y q).ac := by
    rw [projectedTrace_projAC, nativeACTrace_state, projectedTrace_state, project_eq]
  refine ⟨q, l, d, p, Compose.projAC_callAt.mpr hq, hl, ?_, htime.trans ht,
    ?_, rfl, ?_, ?_, k + 1, by omega, ha, hat.trans ht⟩
  · rw [hstate]
    exact hr
  all_goals rw [hB, Goldilocks.Node.mkBlock]

/-- The selected honest proposer invokes AC at the slot boundary and passes
every successful return to its own AC block handler. -/
theorem projected_driven_proposal (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    (s : Nat) (hs : 0 < s) (y : Fin (Fintype.card V))
    (hh : rho.key y ∉ rho.faultyAt ((S.params (pubOf E) hn).ts s))
    (hy : y = NodeAsChainShape.CanonicalTrace.runProposer rho hn s)
    (hw : (projectedTrace S epochOf rho hn).projAC.awake y ((S.params (pubOf E) hn).ts s))
    (_hj : AC.JoinedAt (projectedTrace S epochOf rho hn).projAC y
      ((S.params (pubOf E) hn).ts s)) :
    ∃ k l, (projectedTrace S epochOf rho hn).projAC.CallAt y k l ∧ l.call = .proposal ∧
      (projectedTrace S epochOf rho hn).projAC.time k = (S.params (pubOf E) hn).ts s ∧
      ((∃ pay, AC.ProposalAt (projectedTrace S epochOf rho hn).projAC y k l pay) →
        ∃ B, AC.HonestProposal (projectedTrace S epochOf rho hn).projAC y s B) := by
  have hw' : E.awake (rho.key y) ((S.params (pubOf E) hn).ts s) = true ∧
      0 ≤ (S.params (pubOf E) hn).ts s ∧ (S.params (pubOf E) hn).ts s ≤ rho.horizon := by
    rw [projectedTrace_projAC, nativeACTrace_awake_iff, nativeTrace_awake_iff] at hw
    exact hw
  have hkey : rho.ownKey (rho.key y) = y := rho.key.symm_apply_apply y
  obtain ⟨i, he⟩ := List.mem_iff_getElem?.mp
    (hv.tick_total _ _ hw'.2.1 hw'.2.2 hh hw'.1)
  have hcard := hv.selValid (.proposer s)
  change (rho.sel (.proposer s)).card = min 1 (Fintype.card V) at hcard
  rw [min_eq_left hn] at hcard
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
  have hsel : rho.ownKey (rho.key y) ∈ rho.sel (.proposer s) := by
    rw [hkey, hy, NodeAsChainShape.CanonicalTrace.runProposer_eq, hp]
    simp
  obtain ⟨k, l, hc, hl, ht, hstate, hf⟩ :=
    scheduled_proposal_projected_call S epochOf rho hn hv hs he hsel
  rw [hkey] at hc hstate
  refine ⟨k, l, Compose.projAC_callAt.mpr hc, hl, ht, ?_⟩
  rintro ⟨pay, _, _, d, hr⟩
  have hac : (projectedTrace S epochOf rho hn).projAC.state y k =
      ((projectedTrace S epochOf rho hn).state y k).ac := by
    rw [projectedTrace_projAC, nativeACTrace_state, projectedTrace_state, project_eq]
  change (AC.acProposal _ _ _ ((projectedTrace S epochOf rho hn).time k)).2 = _ at hr
  rw [hac, hstate, project_eq, hf, ht] at hr
  obtain ⟨B, q, ho, hb, hprop, htime, _⟩ :=
    scheduled_ownProposalAt S epochOf rho hn hv hcol hs he hsel hh hr
  rw [hkey] at ho
  have htB : (projectedTrace S epochOf rho hn).time (q + 1) =
      (S.params (pubOf E) hn).ts B.slot := hb ▸ htime
  exact ⟨B, hb ▸ ownProposalAt_honestProposal S epochOf rho hn ho htB⟩

/-- Receiver admission authenticates the proposer's actual slot-time proposal. -/
theorem accepted_proposal_honestProposal (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hc : (projectedTrace S epochOf rho hn).CallAt y k (.fg (.block B true)))
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    (hh : rho.key B.proposer ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k)) :
    AC.HonestProposal (projectedTrace S epochOf rho hn).projAC B.proposer B.slot B := by
  obtain ⟨q, ho, ht⟩ := accepted_proposal_ownProposalAt S epochOf rho hn hv hcol hc hy hh
  exact ownProposalAt_honestProposal S epochOf rho hn ho ht

/-- The native honest-slot field uses honesty of both receiver and selected
proposer at the receiver's AC acceptance cut. -/
theorem projected_driven_honest_slot (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).projAC.time k))
    (hc : (projectedTrace S epochOf rho hn).projAC.AcceptAt y k B)
    (_hg : B.root ≠ (S.params (pubOf E) hn).genesisRoot)
    (hh : rho.key (NodeAsChainShape.CanonicalTrace.runProposer rho hn B.slot) ∉
      rho.faultyAt ((projectedTrace S epochOf rho hn).projAC.time k)) :
    AC.HonestProposal (projectedTrace S epochOf rho hn).projAC
      (NodeAsChainShape.CanonicalTrace.runProposer rho hn B.slot) B.slot B := by
  obtain ⟨l, hl, hb⟩ := hc
  have hl' := (projectedTrace_callAt S epochOf rho hn _ _ _).mp
    (Compose.projAC_callAt.mp hl)
  obtain ⟨j, rfl, hj⟩ := nativeTrace_block_prev S epochOf rho hn hl' hb
  have hjp := (projectedTrace_callAt S epochOf rho hn _ _ _).mpr hj
  have ht := (projected_accept_ac_next S epochOf rho hn hjp).2
  have hACtime : (projectedTrace S epochOf rho hn).projAC.time (j + 1) =
      (projectedTrace S epochOf rho hn).time j := by
    rw [projectedTrace_projAC, nativeACTrace_time_eq, ← projectedTrace_time]; exact ht
  rw [hACtime] at hy hh
  obtain ⟨_, _, hsel⟩ := nativeTrace_block_credentials S epochOf rho hn hv hj
    (by simpa only [projectedTrace_time] using hy)
  have hcard := hv.selValid (.proposer B.slot)
  change (rho.sel (.proposer B.slot)).card = min 1 (Fintype.card V) at hcard
  rw [min_eq_left hn] at hcard
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
  have hprop : B.proposer = NodeAsChainShape.CanonicalTrace.runProposer rho hn B.slot := by
    rw [NodeAsChainShape.CanonicalTrace.runProposer_eq, hp]
    simpa [hp] using hsel
  rw [← hprop]
  exact accepted_proposal_honestProposal S epochOf rho hn hv hcol hjp hy (hprop ▸ hh)

end Consensus.Goldilocks.Dynasty

end
