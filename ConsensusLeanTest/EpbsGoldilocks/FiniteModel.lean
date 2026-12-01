module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Settlement

@[expose] public section

/-! # External FULL with payment, on the Spec's pure functions

A finite model: three validators, proposer `0`, external builder `1` with a bid of value `5`
on digest `7`. Genesis `G` (root `0`), the external block `B` (root `1`, slot `1`) and its
child `C` (root `2`, slot `2`), which binds `B` FULL.

* `extFull_directSplit`, `extFull_chooseStatus`: at slot `2` the split of `B` is FULL. The PTC
  declaration has two YES samples on `(B, 7)` and one NO, so `3 < 2 · 2`. The builder's exact
  envelope is held.
* `extFull_path`: the refined path to `(C, PENDING)` is `G EMPTY, B FULL, C PENDING`.
* `extFull_ledger_*`: settlement over that path debits the builder `5`, credits the proposer
  `5`, leaves validator `2` alone, and spends the bid once.

The functions are classical, so the counts are evaluated with `simp`, not `decide`. -/

namespace Consensus.EpbsGoldilocks.FiniteModel

abbrev n := 3

def bidB : Bid n := ⟨1, 1, 7, 5⟩

def emptyDecl {α : Type} : Declaration n α := ⟨∅, ∅⟩

def G : Beacon n := ⟨0, none, 0, 0, 0, [], ⟨none, ⟨0, 0, 0, 0⟩, emptyDecl, emptyDecl, []⟩⟩

def B : Beacon n := ⟨1, some 0, 1, 0, 0, [], ⟨none, bidB, emptyDecl, emptyDecl, []⟩⟩

def C : Beacon n := ⟨2, some 1, 2, 0, 0, [], ⟨some 7, ⟨2, 0, 0, 0⟩, emptyDecl, emptyDecl, []⟩⟩

def Φ : Frame n := ⟨{G, B, C}, G, {C}⟩

/-- The builder's envelope binding exactly `B`. -/
def P : Envelope n := ⟨1, 1, 1, 7⟩

def signed (Q : Envelope n) : Prop := Q = P

def yes (i : Fin n) : PtcVote n := ⟨i, 1, ⟨1, 7, true⟩⟩
def no (i : Fin n) : PtcVote n := ⟨i, 1, ⟨1, 7, false⟩⟩

/-- Two YES samples and one NO, all resolved. -/
def ptc : PtcDeclaration n := ⟨{yes 0, yes 1, no 2}, {yes 0, yes 1, no 2}⟩

theorem P_binds : P.Binds B id := ⟨rfl, rfl, rfl, rfl⟩

theorem B_external : B.acPayload.bid.builder ≠ B.proposer := by decide

theorem bid_value_pos : 0 < B.acPayload.bid.value := by decide

theorem ptc_participants : ptc.participants.card = 3 := by
  classical
  simp [Declaration.participants, ptc, yes, no, Finset.image_insert]

theorem ptc_score : ptc.score (· = ⟨B.root, B.acPayload.bid.digest, true⟩) = 2 := by
  classical
  simp only [Declaration.score, Declaration.participants, ptc]
  rw [show (({yes 0, yes 1, no 2} : Finset (PtcVote n)).image Ballot.signer) = Finset.univ by
    decide]
  rw [Finset.card_eq_two]
  refine ⟨0, 1, by decide, ?_⟩
  ext i
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
    simp [yes, no, B, bidB, Finset.filter_insert, Finset.filter_singleton, Fin.ext_iff]

theorem extFull_directSplit :
    ForkChoice.directSplit B ptc (fun _ => True) signed id := by
  refine ⟨trivial, ⟨P, rfl, P_binds⟩, ?_⟩
  unfold directMajority
  rw [ptc_participants, ptc_score]
  decide

theorem extFull_chooseStatus (anchor : Node) :
    chooseStatus Φ anchor 2 B emptyDecl ptc (fun _ => True) signed id = .full := by
  have h1 : (2 ≤ B.slot) = False := eq_false (by decide)
  have h2 : (2 = B.slot + 1) = True := eq_true rfl
  have zero (p : Node → Prop) : emptyDecl.score p true = 0 := by
    simp [emptyDecl, Declaration.score]
  simp [chooseStatus, h1, h2, extFull_directSplit.2.1, extFull_directSplit.2.2, zero]

/-- `C` binds `B` FULL, and `B` binds genesis EMPTY. -/
theorem C_binds_full : ChildBinds B C .full := ⟨rfl, by decide, rfl⟩

theorem extFull_path :
    refinedPath [G, B, C] ⟨C.root, .pending⟩ = [(G, .empty), (B, .full), (C, .pending)] := by
  simp [refinedPath, refinedPath.collect, G, B, C, bidB]

/-- No carrier evidence: EMPTY settlement never fires, so only the FULL edge pays. -/
noncomputable def ledger : Ledger n :=
  ledgerFold (fun _ => 10) signed id (fun _ => Finset.univ) (fun _ => True) (fun _ => [])
    (refinedPath [G, B, C] ⟨C.root, .pending⟩)

theorem ledger_eq : ledger = (Ledger.pay ⟨fun _ => 10, ∅, [G]⟩ B) := by
  unfold ledger
  rw [extFull_path]
  have hfull : FullHeld signed id B := ⟨P, rfl, P_binds⟩
  simp [ledgerFold, hfull]

theorem extFull_ledger_builder : ledger.balance 1 = 10 - 5 := by
  rw [ledger_eq]; simp [Ledger.pay, B, bidB]

theorem extFull_ledger_proposer : ledger.balance 0 = 10 + 5 := by
  rw [ledger_eq]; simp [Ledger.pay, B, bidB]

theorem extFull_ledger_other : ledger.balance 2 = 10 := by
  rw [ledger_eq]; simp [Ledger.pay, B, bidB]

theorem extFull_ledger_spent : ledger.spent = {bidB} := by
  rw [ledger_eq]; simp [Ledger.pay, B, bidB]

end Consensus.EpbsGoldilocks.FiniteModel
