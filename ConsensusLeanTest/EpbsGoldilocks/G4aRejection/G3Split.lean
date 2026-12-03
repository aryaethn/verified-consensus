module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Settlement

@[expose] public section

/-! # X4: the G3 payment split on the reader's ledger

`ledgerFold` pays `B` on a confirmed chain in exactly two ways:

* `full_pays`: `B` at FULL, with an envelope binding `B` held by the reader (`FullHeld`);
* `empty_pays`: `B` at EMPTY, then a carrier at slot `≤ B.slot + 2` whose evidence names `B`
  with `paymentCount` exact, verified, assigned signers. An intermediate EMPTY block in between
  does not matter.

Controls: `empty_no_evidence` (EMPTY without evidence is unpaid), `late_carrier` (evidence at
slot `B.slot + 3` is out of range), `full_unheld` (FULL without the envelope is unpaid).

The G3 argument (see the X4 report): on an honest reader's chain, `B` is FULL only through a
FULL-binding child or a FULL tip. Each is admitted or walked only with `ReadyPayload`, hence with
a held envelope, so `full_unheld` cannot occur. `B` is EMPTY only through the child on the path
to the carrier `C` (`Anc B C`, slot `≤ B.slot + 2`), and `C` carries certified evidence. -/

namespace Consensus.EpbsGoldilocks.Test.G4aRejection.G3Split

abbrev N := 5

def hdr (s : Nat) (k : Fin N) (pp : Option Nat) (digest : Nat) : Header N :=
  ⟨pp, ⟨s, k, digest, 1⟩, ⟨∅, ∅⟩, []⟩

/-- `B`: slot 2, proposer 1, external builder 2, digest 7, value 1. -/
def B : Beacon N := ⟨10, some 0, 2, 1, 0, [], hdr 2 2 none 7⟩
/-- A faulty slot-3 block binding `B` EMPTY, without evidence. -/
def D : Beacon N := ⟨11, some 10, 3, 3, 0, [], hdr 3 3 none 8⟩
/-- The honest carrier at slot 4 (`= B.slot + 2`). -/
def C : Beacon N := ⟨12, some 11, 4, 4, 0, [], hdr 4 4 none 9⟩
/-- A carrier one slot too late. -/
def C5 : Beacon N := ⟨13, some 11, 5, 4, 0, [], hdr 5 4 none 9⟩

def env : Envelope N := ⟨2, 2, 10, 7⟩

def votes : Finset (HeadVote N) :=
  {⟨0, 2, ⟨10, .pending⟩⟩, ⟨1, 2, ⟨10, .pending⟩⟩, ⟨2, 2, ⟨10, .pending⟩⟩, ⟨4, 2, ⟨10, .pending⟩⟩}

def committee : Nat → Finset (Fin N) := fun _ => Finset.univ

def ev (root : Nat) : Nat → List (PaymentEvidence N) :=
  fun r => if r = root then [⟨10, votes⟩] else []

def opening : Fin N → Int := fun _ => 1

theorem exact_votes : paymentCount (committee 2).card ≤
    (exactSigners B (committee 2) (fun _ => True) votes).card := by
  classical
  have : exactSigners B (committee 2) (fun _ => True) votes = {0, 1, 2, 4} := by
    unfold exactSigners committee votes
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, B]
    revert i; decide
  rw [this]; decide

theorem full_pays :
    B.acPayload.bid ∈ (ledgerFold opening (· = env) id committee (fun _ => True) (fun _ => [])
      [(B, .full), (C, .pending)]).spent := by
  classical
  have hf : FullHeld (· = env) id B := ⟨env, rfl, rfl, rfl, rfl, rfl⟩
  simp only [ledgerFold, List.foldl, hf, ↓reduceIte,
    Ledger.pay]
  simp [B, hdr]

theorem empty_pays :
    B.acPayload.bid ∈ (ledgerFold opening (fun _ => False) id committee (fun _ => True) (ev 12)
      [(B, .empty), (D, .empty), (C, .pending)]).spent := by
  classical
  have hx := exact_votes
  simp [ledgerFold, Ledger.pay, ev, B, C, D, hdr, committee] at hx ⊢
  simp_all

theorem empty_no_evidence :
    B.acPayload.bid ∉ (ledgerFold opening (fun _ => False) id committee (fun _ => True)
      (fun _ => []) [(B, .empty), (D, .empty), (C, .pending)]).spent := by
  classical
  simp [ledgerFold, Ledger.pay, B, C, D, hdr]

theorem late_carrier :
    B.acPayload.bid ∉ (ledgerFold opening (fun _ => False) id committee (fun _ => True) (ev 13)
      [(B, .empty), (D, .empty), (C5, .pending)]).spent := by
  classical
  simp [ledgerFold, Ledger.pay, ev, B, C5, D, hdr]

theorem full_unheld :
    B.acPayload.bid ∉ (ledgerFold opening (fun _ => False) id committee (fun _ => True)
      (fun _ => []) [(B, .full), (C, .pending)]).spent := by
  classical
  simp [ledgerFold, FullHeld, B, C, hdr]

end Consensus.EpbsGoldilocks.Test.G4aRejection.G3Split

end
