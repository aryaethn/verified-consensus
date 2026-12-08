module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.PivotAt
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProposalLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.DrivenProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The pivot of a native honest proposal

The native instance of `SleepyKernel.pivot_at_with`: on the projected trace, the actual honest
proposal is held while honest (its proposer's own acceptance), and no historically honest
optimistic write of its slot precedes the proposal call (`projected_proposal_no_optimistic`). -/

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)
open Compose.Growing

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- An actual own proposal, by a proposer honest at its slot start, is held while honest. -/
theorem projectedTrace_ownProposal_mem (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {z : Fin (Fintype.card V)} {q a : Nat} {B : Blk (S.params (pubOf E) hn)}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S epochOf rho hn) z q a B)
    (hta : (projectedTrace S epochOf rho hn).time a = (S.params (pubOf E) hn).ts B.slot)
    (hz : rho.key z ∉ rho.faultyAt ((S.params (pubOf E) hn).ts B.slot)) :
    B ∈ (projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {x | rho.key x ∉ rho.faultyAt t}) := by
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, jB, -, hacc, hjB⟩ :=
    ownProposalAt_honestProposal S epochOf rho hn ho hta
  have hzj : rho.key z ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time jB) := by
    rw [show (projectedTrace S epochOf rho hn).time jB = (S.params (pubOf E) hn).ts B.slot from hjB]
    exact hz
  have hrB := (hac.upTo (hac.localRun.time_nonneg jB)).localRun
  obtain ⟨ℓB, hcB, hcallB⟩ := hacc
  have hcB' := (Trace.upTo_callAt _).mpr ⟨le_rfl, hcB⟩
  exact (AC.frameIn_of_callAt hrB hzj hcB').2
    ((AC.accept_new _ hrB hzj ⟨ℓB, hcB', hcallB⟩).1 ℓB hcB')

set_option backward.isDefEq.respectTransparency false in
/-- **The pivot of a native honest proposal** (`SleepyKernel.pivot_at_with` on the projected
trace): the proposal `B` of slot `s`, an own proposal of its proposer honest at `t_s + Δ`, and
its proposal call; the absence of an earlier honest optimistic write of slot `s` is native. The
selected historical facts, service, record invariant and committee counts up to `b` are the
regime's inputs; the suffix viability `hsuf` is an input. -/
theorem projectedTrace_pivot_at (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {law : OnBlockLaw (S.params (pubOf E) hn).toParams (AC.Payload (Fintype.card V))}
    {labels : RunTrace.EventLabels (goldilocksNode (S.params (pubOf E) hn))}
    {proposer : Nat → Fin (Fintype.card V)}
    {dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V))}
    {ini : Fin (Fintype.card V) → (goldilocksNode (S.params (pubOf E) hn)).State}
    {b ΔF : Time}
    (facts : SleepyKernel.HistoricalFacts law labels b proposer dg
      (fun t => {x | rho.key x ∉ rho.faultyAt t}) (projectedTrace S epochOf rho hn) ini)
    (hsync : SleepyServiceBefore (projectedTrace S epochOf rho hn)
      (fun t => {x | rho.key x ∉ rho.faultyAt t}) ΔF b)
    (hinv : SleepyInvariantUpTo (projectedTrace S epochOf rho hn)
      (fun t => {x | rho.key x ∉ rho.faultyAt t}) b)
    {K : AC.CommitteeDict (Fintype.card V)}
    (hKB : CommitteeFacts (projectedTrace S epochOf rho hn)
      (fun t => {x | rho.key x ∉ rho.faultyAt t}) K)
    (hBK : CommitteeBoundsFrom (projectedTrace S epochOf rho hn)
      (fun t => {x | rho.key x ∉ rho.faultyAt t}) K 0 b)
    {B : Blk (S.params (pubOf E) hn)} {s : Nat} (hs0 : 0 < s) (hBs : B.slot = s)
    {z : Fin (Fintype.card V)} {q a : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S epochOf rho hn) z q a B)
    (hta : (projectedTrace S epochOf rho hn).time a = (S.params (pubOf E) hn).ts s)
    (hz : rho.key z ∉ rho.faultyAt
      ((S.params (pubOf E) hn).ts s + (S.params (pubOf E) hn).Δ)) {i : Nat}
    {ℓp : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)}
    (hc : (projectedTrace S epochOf rho hn).projAC.CallAt z i ℓp) (hcall : ℓp.call = .proposal)
    (hd :
        (AC.acProposal (S.params (pubOf E) hn) ((projectedTrace S epochOf rho hn).projAC.state z i)
      ℓp.frame ((projectedTrace S epochOf rho hn).time i)).2 = some (d, pay))
    (hti : (projectedTrace S epochOf rho hn).time i = (S.params (pubOf E) hn).ts s)
    (hPQ : B.parent = some d.head.root) (hib : (projectedTrace S epochOf rho hn).time i ≤ b)
    (hsuf : ∀ D ∈ ℓp.frame.tree, ℓp.frame.Anc d.start D →
      (∀ O, OldOrigin (projectedTrace S epochOf rho hn)
          (fun t => {x | rho.key x ∉ rho.faultyAt t}) s O →
        Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {x | rho.key x ∉ rho.faultyAt t})) O D) →
      ∀ X, ℓp.frame.Anc D X → ℓp.frame.Anc X d.head → X ∈ ℓp.frame.viableHeads) :
    ∃ D, ℓp.frame.Anc d.start D ∧ ℓp.frame.Anc D d.head ∧
      (∀ X, ℓp.frame.Anc D X → ℓp.frame.Anc X d.head → X ∈ ℓp.frame.viableHeads) ∧
      ∀ y j ℓy e, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
        AC.CastAt (projectedTrace S epochOf rho hn).projAC y j ℓy e →
        (projectedTrace S epochOf rho hn).time j ≤ b → e.msg.slot = s →
        (∀ x j' e', j' < j → HVoteAt (projectedTrace S epochOf rho hn)
            (fun t => {x | rho.key x ∉ rho.faultyAt t}) x j' e' →
          e'.msg.slot = s → e'.msg.head = B.root) →
        ∃ X, (X = B ∨ (ℓp.frame.Anc D X ∧ ℓp.frame.Anc X d.head)) ∧
          ℓy.frame.Anc (AC.getAnchor (S.params (pubOf E) hn) e.readPoint ℓy.frame
            ((projectedTrace S epochOf rho hn).time j)) X ∧
          ℓy.frame.Anc X (AC.getHead (S.params (pubOf E) hn) e.readPoint ℓy.frame
            ((projectedTrace S epochOf rho hn).time j)
            (ℓy.frame.viableTree (AC.voteDomain (S.params (pubOf E) hn) e.readPoint ℓy.frame s))
            (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ℓy.frame s)
            ((s : Int) - 1)) := by
  have hΔ := (S.params (pubOf E) hn).toParams.hΔ
  have hzi : rho.key z ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i) :=
    facts.run.antitone (by rw [hti]; linarith) hz
  have hfK := hBK.twoK s _ (Nat.zero_le _) hti.ge hib (by rw [hti]; linarith)
  rw [hKB.hsize] at hfK
  refine SleepyKernel.pivot_at_with facts hsync hinv hKB hBK hs0 hz
    (projectedTrace_ownProposal_mem S epochOf rho hn hv hcol ho (by rw [hBs]; exact hta)
      (by rw [hBs]; exact facts.run.antitone (by linarith) hz))
    hc hcall hd hti hPQ hib ?_ hsuf
  exact projected_proposal_no_optimistic S epochOf rho hn hv proposer dg facts.acRun hKB.hP hc
      hcall hti
    hfK

end Consensus.Goldilocks.Dynasty

end
