module
public import ConsensusLean.Dynamic.Spec.Membership
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # Tests of canonical membership

Named tests of `Valset.members` on concrete committed logs over three key slots. Each
expected table is computed by hand from the rule in `Valset.applyRequest`, and each test is
chosen so that a plausible wrong rule gives a different table:

* `deposit_adds_amount`: a deposit adds exactly its amount (not "sets to amount", not the
  encoded `amount + 1`).
* `deposits_accumulate`: two deposits by one owner add up (not "last deposit wins").
* `deposit_then_exit`: an exit after a deposit zeroes the owner.
* `exit_then_deposit`: a deposit after an exit counts from zero (exits are neither permanent
  nor ignored).
* `exit_leaves_others`: an exit zeroes only its owner; another owner's request with the same
  nonce still applies (the replay key is the pair, not the nonce).
* `replay_ignored`: a second request with an used `(owner, nonce)` is ignored, whatever its
  kind or amount.
* `ownerless_ignored`, `unknown_owner_ignored`: a transaction without an owner, or naming a
  slot that does not exist, changes nothing and does not wrap to an existing slot.
* `genesis_all_one`: the empty log and a log of handoff markers give one unit per slot. -/

public section
namespace Consensus.Valset.Test.Members

open Consensus.Valset

/-- The transaction of slot `o` (`0` ownerless, else slot `o - 1`) with kind code `k` (`0`
exit, `a + 1` deposit of `a`) and nonce `nonce`, in the format `Request.decode` reads. -/
def tx (o k nonce : Nat) : Tx := Nat.pair o (Nat.pair k nonce)

/-- A deposit of `amount` by slot `owner`. -/
def deposit (owner amount nonce : Nat) : Entry := .request (tx (owner + 1) (amount + 1) nonce) 0

/-- An exit by slot `owner`. -/
def exit (owner nonce : Nat) : Entry := .request (tx (owner + 1) 0 nonce) 0

/-- Canonical membership over three key slots. -/
noncomputable abbrev members3 (L : CommittedLog) : Weight (Fin 3) := members L

theorem deposit_adds_amount : members3 [deposit 0 5 0] = ![6, 1, 1] := by
  funext i
  fin_cases i <;>
    simp [members3, members, membersOn, List.zipIdx, memberStep, deposit, tx,
      Request.decode, applyRequest, genesis, Function.update]

theorem deposits_accumulate : members3 [deposit 0 2 0, deposit 0 3 1] = ![6, 1, 1] := by
  funext i
  fin_cases i <;>
    simp [members3, members, membersOn, List.zipIdx, memberStep, deposit, tx,
      Request.decode, applyRequest, genesis, Function.update]

theorem deposit_then_exit : members3 [deposit 0 5 0, exit 0 1] = ![0, 1, 1] := by
  funext i
  fin_cases i <;>
    simp [members3, members, membersOn, List.zipIdx, memberStep, deposit, exit, tx,
      Request.decode, applyRequest, genesis, Function.update]

theorem exit_then_deposit : members3 [exit 0 0, deposit 0 4 1] = ![4, 1, 1] := by
  funext i
  fin_cases i <;>
    simp [members3, members, membersOn, List.zipIdx, memberStep, deposit, exit, tx,
      Request.decode, applyRequest, genesis, Function.update]

theorem exit_leaves_others :
    members3 [deposit 1 2 0, deposit 2 3 0, exit 0 0] = ![0, 3, 4] := by
  funext i
  fin_cases i <;>
    simp [members3, members, membersOn, List.zipIdx, memberStep, deposit, exit, tx,
      Request.decode, applyRequest, genesis, Function.update]

theorem replay_ignored :
    members3 [deposit 0 5 7, deposit 0 9 7, exit 0 7] = ![6, 1, 1] := by
  funext i
  fin_cases i <;>
    simp [members3, members, membersOn, List.zipIdx, memberStep, deposit, exit, tx,
      Request.decode, applyRequest, genesis, Function.update]

theorem ownerless_ignored : members3 [.request (tx 0 6 0) 0] = ![1, 1, 1] := by
  funext i
  fin_cases i <;>
    simp [members3, members, membersOn, List.zipIdx, memberStep, tx,
      Request.decode, applyRequest, genesis]

theorem unknown_owner_ignored :
    members3 [.request (tx 4 6 0) 0, .request (tx 4 0 1) 0] = ![1, 1, 1] := by
  funext i
  fin_cases i <;>
    simp [members3, members, membersOn, List.zipIdx, memberStep, tx,
      Request.decode, applyRequest, genesis]

theorem genesis_all_one :
    members3 [] = ![1, 1, 1] ∧ members3 [.handoff 0 0, .handoff 1 0] = ![1, 1, 1] := by
  constructor <;>
  · funext i
    fin_cases i <;>
      simp [members3, members, membersOn, List.zipIdx, memberStep,
        Request.decode, applyRequest, genesis]

end Consensus.Valset.Test.Members
end
