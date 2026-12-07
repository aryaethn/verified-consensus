module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Service.AgreeKernel
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeVoteHeads
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.DrivenProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Native unanimity of a post-drain slot

The native instance of `SleepyKernel.honest_votes_eq_proposal_kernel`: on the projected trace,
every honest vote of slot `u` heads the actual proposal of slot `u`, from the early-vote
agreement before `t_u + Δ` and the deadline certificates (the pivot `D` with its viable suffix,
the voter-tree viability of the proposal, the suffix transfer and the old-child exclusion),
without a frame window. -/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)
open Compose.Growing

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

set_option backward.isDefEq.respectTransparency false in
/-- **Native slot unanimity from deadline certificates.** The actual proposal `B` of slot
`u > 0`, an own proposal of its designated proposer honest through `t_u + Δ`, made at the call
`i` with duty head `d`, heads every honest slot-`u` vote up to `b`, given a pivot `D` on its walk
and, at each honest deadline vote, the walk certificate `hvot`, the suffix transfer `hsuf`, the
voter-tree viability of `B` (`hvt`) and the old-child exclusion (`hold`). Early votes are
native (`projectedTrace_early_vote_head_eq`). -/
theorem projectedTrace_votes_eq_proposal_of (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision)
    {u : Nat} (hu : 0 < u) {B : Blk (S.params (pubOf E) hn)} (hBs : B.slot = u)
    {z : Fin (Fintype.card V)} {q a : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S P rho hn) z q a B)
    (hta : (projectedTrace S P rho hn).time a = (S.params (pubOf E) hn).ts u)
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer rho hn u)
    (hz : rho.key z ∉ rho.faultyAt
      ((S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ))
    {b : Time} (hub : (S.params (pubOf E) hn).ts u ≤ b) {i : Nat}
    {ℓp : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)}
    (hc : (projectedTrace S P rho hn).projAC.CallAt z i ℓp)
    (hd : (AC.acProposal (S.params (pubOf E) hn) ((projectedTrace S P rho hn).projAC.state z i)
      ℓp.frame ((projectedTrace S P rho hn).time i)).2 = some (d, pay))
    (hti : (projectedTrace S P rho hn).time i = (S.params (pubOf E) hn).ts u)
    (hPQ : B.parent = some d.head.root)
    {D : Blk (S.params (pubOf E) hn)} (hsD : ℓp.frame.Anc d.start D)
    (hDQ : ℓp.frame.Anc D d.head)
    (hvot : ∀ y j ℓy e, rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time j) →
      AC.CastAt (projectedTrace S P rho hn).projAC y j ℓy e →
      (projectedTrace S P rho hn).time j ≤ b → e.msg.slot = u →
      (projectedTrace S P rho hn).time j =
        (S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ →
      (∀ x j' e', j' < j → HVoteAt (projectedTrace S P rho hn)
          (fun t => {x | rho.key x ∉ rho.faultyAt t}) x j' e' →
        e'.msg.slot = u → e'.msg.head = B.root) →
      ∃ X, (X = B ∨ (ℓp.frame.Anc D X ∧ ℓp.frame.Anc X d.head)) ∧
        ℓy.frame.Anc (AC.getAnchor (S.params (pubOf E) hn) e.readPoint ℓy.frame
          ((projectedTrace S P rho hn).time j)) X ∧
        ℓy.frame.Anc X (AC.getHead (S.params (pubOf E) hn) e.readPoint ℓy.frame
          ((projectedTrace S P rho hn).time j)
          (ℓy.frame.viableTree (AC.voteDomain (S.params (pubOf E) hn) e.readPoint ℓy.frame u))
          (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ℓy.frame u) ((u : Int) - 1)))
    (hsuf : ∀ y j ℓy e, rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time j) →
      AC.CastAt (projectedTrace S P rho hn).projAC y j ℓy e → e.msg.slot = u →
      (projectedTrace S P rho hn).time j ≤ b →
      (projectedTrace S P rho hn).time j =
        (S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ →
      ∀ X, ℓp.frame.Anc D X → ℓp.frame.Anc X d.head →
        Anc ((projectedTrace S P rho hn).HonestBlocksAt
            (fun t => {x | rho.key x ∉ rho.faultyAt t}))
          (AC.getAnchor (S.params (pubOf E) hn) e.readPoint ℓy.frame
            ((projectedTrace S P rho hn).time j)) X →
        X ≠ d.head →
        ∀ C, AC.IsBest (S.params (pubOf E) hn)
            (AC.headScore (S.params (pubOf E) hn) ℓp.frame (AC.View.ofLists pay) ((u : Int) - 1))
            {C' | C' ∈ ℓp.frame.viableTree ℓp.frame.tree ∧ C'.parent = some X.root ∧
              AC.headEligible (S.params (pubOf E) hn) ℓp.frame ((projectedTrace S P rho hn).time i)
                (AC.View.ofLists pay) ((u : Int) - 1) C'} C →
          AC.IsBest (S.params (pubOf E) hn)
            (AC.headScore (S.params (pubOf E) hn) ℓy.frame
              (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ℓy.frame u) ((u : Int) - 1))
            {C' | C' ∈ ℓy.frame.viableTree
                (AC.voterBlockTree (S.params (pubOf E) hn) e.readPoint ℓy.frame u) ∧
              C'.parent = some X.root ∧
              AC.headEligible (S.params (pubOf E) hn) ℓy.frame ((projectedTrace S P rho hn).time j)
                (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ℓy.frame u)
                ((u : Int) - 1) C'} C)
    (hvt : ∀ y j ℓy e, rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time j) →
      AC.CastAt (projectedTrace S P rho hn).projAC y j ℓy e → e.msg.slot = u →
      (projectedTrace S P rho hn).time j ≤ b →
      (projectedTrace S P rho hn).time j =
        (S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ →
      B ∈ ℓy.frame.viableTree (AC.voterBlockTree (S.params (pubOf E) hn) e.readPoint ℓy.frame u))
    (hold : ∀ y j ℓy e, rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time j) →
      AC.CastAt (projectedTrace S P rho hn).projAC y j ℓy e → e.msg.slot = u →
      (projectedTrace S P rho hn).time j ≤ b →
      (projectedTrace S P rho hn).time j =
        (S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ →
      ∀ C ∈ ℓy.frame.viableTree (AC.voterBlockTree (S.params (pubOf E) hn) e.readPoint ℓy.frame u),
        C.parent = some d.head.root → C.slot < u →
        ¬ AC.headEligible (S.params (pubOf E) hn) ℓy.frame ((projectedTrace S P rho hn).time j)
          (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ℓy.frame u)
          ((u : Int) - 1) C) :
    ∀ x j e, rho.key x ∉ rho.faultyAt ((projectedTrace S P rho hn).time j) →
      AC.VoteAt (projectedTrace S P rho hn).projAC x j e → e.msg.slot = u →
      (projectedTrace S P rho hn).time j ≤ b → e.msg.head = B.root := by
  have hrun := projectedTrace_goldilocksRun S P rho hn hv hcol
  have hac := projectedTrace_acRun S P rho hn hv rfl hcol
  have hΔ := (S.params (pubOf E) hn).toParams.hΔ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hBp, -, -, -, -, -⟩ :=
    ownProposalAt_honestProposal S P rho hn ho (by rw [hBs]; exact hta)
  have hzi : rho.key z ∉ rho.faultyAt ((projectedTrace S P rho hn).time i) :=
    hac.localRun.antitone (by rw [hti]; linarith) hz
  have hFt : ℓp.frame.F ∈ ((projectedTrace S P rho hn).state z i).fg.tree := by
    have h := (AC.frameIn_of_callAt (hac.upTo (hac.localRun.time_nonneg i)).localRun hzi
      ((Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩)).1.rooted.1
    rw [SleepyKernel.frame_of_projAC_at hrun hzi hc] at h ⊢
    exact h.1
  have hgen := (SleepyKernel.genesis_anc_at (heldStoreGeometry S P rho hn b hv hcol)
    (hac.localRun.time_nonneg i) (hti ▸ hub) (fun _ hk => hac.localRun.time_mono hk.le) hzi
    hFt).1
  intro x j e hx hvote hes hjb
  exact SleepyKernel.honest_votes_eq_proposal_kernel hrun hac hgen hz hBp hBs hc hd hti hPQ hsD
    hDQ (fun y j e hw hes _ hearly => projectedTrace_early_vote_head_eq S P rho hn hv hcol hu ho
      hta hBs hz hdes (hVoteAt_iff.1 hw).1 (hVoteAt_iff.1 hw).2 hes hearly)
    hvot hsuf hvt hold x j e (hVoteAt_iff.2 ⟨hx, hvote⟩) hes hjb

end Consensus.Goldilocks.Dynasty.Simulation

end
