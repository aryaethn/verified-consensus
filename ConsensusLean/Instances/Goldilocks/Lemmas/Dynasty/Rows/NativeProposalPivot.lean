module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeProposalFloor
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativePivot
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Service
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The native proposal pivot with its viable suffix

The selected sleepy pivot retains the original historical universe. Native
historical rows discharge its proposer-suffix viability callback.
-/

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape Compose.Growing

set_option backward.isDefEq.respectTransparency false in
/-- An actual native proposal has a viable pivot and deadline walk certificate,
under the sleepy service and invariant on the original historical universe. -/
theorem native_proposal_pivot {V : Type} [Fintype V] [DecidableEq V]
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
    {i : Nat} {ℓp : ACLabel (goldilocksNode (S.params (Model.pubOf run.1) hn))}
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)}
    (hc : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC.CallAt p i ℓp)
    (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal (S.params (Model.pubOf run.1) hn)
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC.state p i)
      ℓp.frame ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i)).2 = some (d, pay))
    (hti : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i =
      (S.params (Model.pubOf run.1) hn).ts s)
    (hPQ : B.parent = some d.head.root)
    (hib : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i ≤ run.2.horizon) :
    ∃ D, ℓp.frame.Anc d.start D ∧ ℓp.frame.Anc D d.head ∧
      (∀ X, ℓp.frame.Anc D X → ℓp.frame.Anc X d.head → X ∈ ℓp.frame.viableHeads) ∧
      ∀ y j ℓy e, run.2.key y ∉ run.2.faultyAt
          ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j) →
        AC.CastAt (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC y j ℓy e →
        (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j ≤ run.2.horizon →
        e.msg.slot = s →
        (∀ x j' e', j' < j → HVoteAt (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
            (fun t => {x | run.2.key x ∉ run.2.faultyAt t}) x j' e' →
          e'.msg.slot = s → e'.msg.head = B.root) →
        ∃ X, (X = B ∨ (ℓp.frame.Anc D X ∧ ℓp.frame.Anc X d.head)) ∧
          ℓy.frame.Anc (AC.getAnchor (S.params (Model.pubOf run.1) hn) e.readPoint ℓy.frame
            ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j)) X ∧
          ℓy.frame.Anc X (AC.getHead (S.params (Model.pubOf run.1) hn) e.readPoint ℓy.frame
            ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j)
            (ℓy.frame.viableTree
              (AC.voteDomain (S.params (Model.pubOf run.1) hn) e.readPoint ℓy.frame s))
            (AC.mergedVoteView (S.params (Model.pubOf run.1) hn) e.readPoint ℓy.frame s)
            ((s : Int) - 1)) := by
  let facts := native_sleepy_historicalFacts S P run hn hv hcol ahead hahead hb
  have hpi : run.2.key p ∉ run.2.faultyAt
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i) :=
    facts.run.antitone (by rw [hti]; linarith [(S.params (Model.pubOf run.1) hn).toParams.hΔ]) hp
  refine projectedTrace_pivot_at S (fun n => (P n).toFGPolicy) run.2 hn hv hcol facts
    (native_sleepyServiceBefore S (fun n => (P n).toFGPolicy) run.2 hn hv hcol hnet)
    hinv hKB hBK hs0 hBs ho hta hp hc hcall hd hti hPQ hib ?_
  intro D hD _ hold X hDX _
  exact native_proposal_suffix_viable S P run hn hv hcol ahead hahead hb
    hKB hBK hpi hc hcall hti hib hD hold hDX

end Consensus.Goldilocks.Dynasty

end
