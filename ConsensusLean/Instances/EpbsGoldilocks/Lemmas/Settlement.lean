module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC

/-! # Settlement replay and payment erasure -/

public section

namespace Consensus.EpbsGoldilocks

variable {n : Nat}

theorem eraseBlock_idem (B : Beacon n) : eraseBlock (eraseBlock B) = eraseBlock B := by
  rfl

private theorem eraseBlock_image_idem (s : Set (Beacon n)) :
    eraseBlock '' (eraseBlock '' s) = eraseBlock '' s := by
  rw [Set.image_image]
  simp only [eraseBlock_idem]

theorem eraseFrame_idem (Φ : Frame n) : eraseFrame (eraseFrame Φ) = eraseFrame Φ := by
  cases Φ
  simp only [eraseFrame, eraseBlock_image_idem, eraseBlock_idem]

theorem eraseState_idem (A : State n) : eraseState (eraseState A) = eraseState A := by
  have h : Prod.map (eraseBlock (n := n)) (id (α := Time)) ∘ Prod.map eraseBlock id =
      Prod.map eraseBlock id := by
    funext x
    cases x
    rfl
  cases A
  simp only [eraseState, List.map_map, h]

/-- Once a bid is spent, neither settlement route can transfer it again, even if a different
canonical block names it. -/
theorem Ledger.pay_eq_self_of_mem_spent (L : Ledger n) (B : Beacon n)
    (h : B.acPayload.bid ∈ L.spent) : L.pay B = L := by
  simp only [Ledger.pay, h, true_or, ite_true]

/-- A fresh external bid is recorded as spent together with its debit and credit. -/
theorem Ledger.pay_of_unspent (L : Ledger n) (B : Beacon n)
    (h : B.acPayload.bid ∉ L.spent) (hExternal : B.acPayload.bid.builder ≠ B.proposer) :
    let b := B.acPayload.bid
    (L.pay B).spent = insert b L.spent ∧
    (L.pay B).balance b.builder = L.balance b.builder - b.value ∧
    (L.pay B).balance B.proposer = L.balance B.proposer + b.value := by
  simp [Ledger.pay, h, hExternal, Ne.symm hExternal]

private theorem Ledger.spent_subset_pay (L : Ledger n) (B : Beacon n) :
    L.spent ⊆ (L.pay B).spent := by
  by_cases h : B.acPayload.bid ∈ L.spent ∨ B.acPayload.bid.builder = B.proposer
  · simp [Ledger.pay, h]
  · simp [Ledger.pay, h, Finset.subset_insert]

private theorem Ledger.pay_emptyBids (L : Ledger n) (B : Beacon n) :
    (L.pay B).emptyBids = L.emptyBids := by
  simp only [Ledger.pay]
  split <;> rfl

section Replay

variable (opening : Fin n → Int) (signed : Envelope n → Prop) (digest : Nat → Nat)
  (committee : Nat → Finset (Fin n)) (verified : HeadVote n → Prop)
  (evidence : Nat → List (PaymentEvidence n))

open Classical in
/-- Extending a replay cannot unspend a bid. Together with `Ledger.pay_eq_self_of_mem_spent`
this applies the charge-once guard across all FULL edges and EMPTY-carrier checks. -/
theorem ledgerFold_spent_mono_append (pre suffix : List (Beacon n × Status)) :
    (ledgerFold opening signed digest committee verified evidence pre).spent ⊆
      (ledgerFold opening signed digest committee verified evidence (pre ++ suffix)).spent := by
  generalize hs : (ledgerFold opening signed digest committee verified evidence pre).spent = spent
  simp only [ledgerFold, List.foldl_append]
  apply List.foldlRecOn (motive := fun L : Ledger n => spent ⊆ L.spent) suffix _
  · rw [← hs]
    exact Finset.Subset.rfl
  rintro L h ⟨C, status⟩ -
  dsimp only
  have hCarrier (eligible : Beacon n → Prop) [DecidablePred eligible] :
      spent ⊆ (L.emptyBids.foldl (fun acc B => if eligible B then acc.pay B else acc) L).spent := by
    refine List.foldlRecOn (motive := fun acc : Ledger n => spent ⊆ acc.spent) _ _ h ?_
    intro acc hAcc B _
    split
    · exact hAcc.trans (acc.spent_subset_pay B)
    · exact hAcc
  cases status
  · exact hCarrier _
  · dsimp only
    split
    · exact (hCarrier _).trans (Ledger.spent_subset_pay _ C)
    · exact hCarrier _
  · exact hCarrier _

open Classical in
/-- Replay depends on evidence only at carrier roots on the selected chain. In particular,
retaining certificates from losing carriers cannot carry their payments across a reorg. -/
theorem ledgerFold_congr_evidence (other : Nat → List (PaymentEvidence n))
    (chain : List (Beacon n × Status))
    (h : ∀ x ∈ chain, evidence x.1.root = other x.1.root) :
    ledgerFold opening signed digest committee verified evidence chain =
      ledgerFold opening signed digest committee verified other chain := by
  simp only [ledgerFold]
  generalize (⟨opening, ∅, []⟩ : Ledger n) = initial
  induction chain generalizing initial with
  | nil => rfl
  | cons x xs ih =>
      rcases x with ⟨C, status⟩
      simp only [List.foldl_cons, h (C, status) (List.mem_cons_self ..)]
      exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) _

open Classical in
private theorem ledgerFold_invariant (chain : List (Beacon n × Status))
    (safe : Beacon n → Prop) (P : (Fin n → Int) → Finset (Bid n) → Prop)
    (h : ∀ x ∈ chain, safe x.1) (initial : P opening ∅)
    (pay : ∀ (L : Ledger n) B, P L.balance L.spent → safe B → P (L.pay B).balance (L.pay B).spent) :
    let L := ledgerFold opening signed digest committee verified evidence chain
    P L.balance L.spent := by
  let inv (L : Ledger n) := P L.balance L.spent ∧ ∀ B ∈ L.emptyBids, safe B
  have hFold : inv (ledgerFold opening signed digest committee verified evidence chain) := by
    simp only [ledgerFold]
    apply List.foldlRecOn (motive := inv)
    · simpa [inv] using initial
    · rintro L hL ⟨C, status⟩ hC
      dsimp only
      have hCarrier (eligible : Beacon n → Prop) [DecidablePred eligible] :
          inv (L.emptyBids.foldl (fun acc B => if eligible B then acc.pay B else acc) L) := by
        refine List.foldlRecOn (motive := inv) _ _ hL ?_
        intro acc hAcc B hB
        split
        · exact ⟨pay acc B hAcc.1 (hL.2 B hB), (acc.pay_emptyBids B).symm ▸ hAcc.2⟩
        · exact hAcc
      have hb := h (C, status) hC
      cases status
      · exact hCarrier _
      · dsimp only
        split
        · refine ⟨pay _ C (hCarrier _).1 hb, ?_⟩
          rw [Ledger.pay_emptyBids]
          exact (hCarrier _).2
        · exact hCarrier _
      · exact ⟨(hCarrier _).1, List.forall_mem_cons.mpr ⟨hb, (hCarrier _).2⟩⟩
  exact hFold.1

open Classical in
/-- Replay of a replacement chain cannot retain the spend flag of a bid exclusive to
the losing chain. A surviving spend must be sourced from a canonical header. -/
theorem ledgerFold_not_mem_spent (chain : List (Beacon n × Status)) (bid : Bid n)
    (h : ∀ x ∈ chain, x.1.acPayload.bid ≠ bid) :
    bid ∉ (ledgerFold opening signed digest committee verified evidence chain).spent := by
  apply ledgerFold_invariant opening signed digest committee verified evidence chain
    (fun B => B.acPayload.bid ≠ bid) (fun _ spent => bid ∉ spent) h (Finset.notMem_empty _)
  intro L B hL hb
  by_cases hc : B.acPayload.bid ∈ L.spent ∨ B.acPayload.bid.builder = B.proposer
  · simpa only [Ledger.pay, ite_eq_left hc] using hL
  · simpa [Ledger.pay, hc, Ne.symm hb] using hL

open Classical in
/-- A replacement chain that does not name an account as builder or proposer leaves
that account at its opening balance, even if the losing branch paid or debited it. -/
theorem ledgerFold_balance_eq_opening (chain : List (Beacon n × Status)) (key : Fin n)
    (h : ∀ x ∈ chain, key ≠ x.1.acPayload.bid.builder ∧ key ≠ x.1.proposer) :
    (ledgerFold opening signed digest committee verified evidence chain).balance key =
      opening key := by
  apply ledgerFold_invariant opening signed digest committee verified evidence chain
    (fun B => key ≠ B.acPayload.bid.builder ∧ key ≠ B.proposer)
    (fun balance _ => balance key = opening key) h rfl
  intro L B hL hb
  by_cases hc : B.acPayload.bid ∈ L.spent ∨ B.acPayload.bid.builder = B.proposer
  · simpa only [Ledger.pay, ite_eq_left hc] using hL
  · simpa [Ledger.pay, hc, hb.1, hb.2] using hL

end Replay

end Consensus.EpbsGoldilocks

end
