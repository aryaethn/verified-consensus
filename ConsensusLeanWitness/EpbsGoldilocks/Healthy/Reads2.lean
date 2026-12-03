module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.G4b
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Economics

@[expose] public section

/-! # Healthy kit: release checks, held votes, viability and settlement

The reads G1 and G3 add: the release checks of one event (`releaseChecksAt_eq`), a node's
held exact signers (`heldHeads_ge`), viability in a node's frame (`viable_of`), and the settled
bids of a confirmed chain (`spent_of_full`): a FULL block whose envelope the reader holds is paid,
whatever else the chain holds. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

/-- The release checks an event adds at `v`, in order. -/
noncomputable def rcW (w : Wd) (e : Ev) (v : VH) : List (Family.ReleaseCheck N) :=
  let pre := (w v).rc
  let post := ((stepE w e).1 v).rc
  (post.take (post.length - pre.length)).reverse

theorem releaseChecksAt_eq (h : HKOk) {i : Nat} {e : Ev} (he : esH[i]? = some e) (v : VH) :
    Reads.releaseChecksAt RH v i = rcW (simW w0 (esH.take i)) e v := by
  unfold Reads.releaseChecksAt
  rw [atCut_eq h, atCut_eq h, simW_take_succ he]
  rfl

/-- No release check of `v` in the events of the list passes `p`. -/
def NoCheck (v : VH) (p : Family.ReleaseCheck N → Bool) : Wd → List Ev → Prop
  | _, [] => True
  | w, e :: es => (∀ c ∈ rcW w e v, p c = false) ∧ NoCheck v p (stepE w e).1 es

noncomputable instance decNoCheck (v : VH) (p : Family.ReleaseCheck N → Bool) :
    ∀ (w : Wd) (es : List Ev), Decidable (NoCheck v p w es)
  | _, [] => isTrue trivial
  | w, e :: es => by
    unfold NoCheck
    haveI := decNoCheck v p (stepE w e).1 es
    infer_instance

theorem noCheck_at {v : VH} {p : Family.ReleaseCheck N → Bool} :
    ∀ (es : List Ev) (w : Wd) {i : Nat} {e : Ev}, NoCheck v p w es → es[i]? = some e →
      ∀ c ∈ rcW (simW w (es.take i)) e v, p c = false
  | [], _, _, _, _, he => by cases he
  | e' :: es, w, 0, e, h, he => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at he
    subst he; unfold NoCheck at h; exact h.1
  | e' :: es, w, i + 1, e, h, he => by
    unfold NoCheck at h; exact noCheck_at es (stepE w e').1 h.2 he

-- Concrete `NoCheck` terms must not be unfolded by the elaborator: that evaluates the run.
attribute [irreducible] NoCheck

/-! ## Held exact signers -/

/-- `heldHeads`, computably, at a node state on its chain frame. -/
noncomputable def heldC (S : Sym) (s : Nat) (B : Blk) (k : Fin N) : Prop :=
  ∃ a ∈ (headViewC S.ac (S.cc.drop S.fi) s ⊤).support, backedC S.seen (.head a) ∧
    a.signer.val = k.val ∧ a.slot = B.slot ∧ a.target.root = B.root

noncomputable instance (S : Sym) (s : Nat) (B : Blk) (k : Fin N) : Decidable (heldC S s B k) := by
  unfold heldC
  haveI : DecidablePred (fun a : HeadVote spH.n => backedC S.seen (.head a)) := fun a => by
    unfold backedC; infer_instance
  infer_instance

theorem heldHeads_ge (h : HKOk) (he : EndOk) {z : Nat} (hz : z < 19) (v : VH) (B : Blk)
    (h0 : heldC (worldH z v).S B.slot B k0) (h1 : heldC (worldH z v).S B.slot B k1) :
    2 ≤ (heldHeads epH RH v (z : Time) B).card := by
  have hok := (good_worldH h hz v).ok
  unfold heldHeads
  dsimp only
  rw [localAt_eq h he hz, hok.frame_loc, loc_ac]
  erw [headView_eq]
  have hsub : ({k0, k1} : Finset (Fin N)) ⊆ exactSigners B (RH.2.sel (.c1 B.slot))
      (fun w => Family.backed ((worldH z v).S.loc (worldH z v).rc).seen (.head w))
      (headViewC (worldH z v).S.ac ((worldH z v).S.cc.drop (worldH z v).S.fi) B.slot ⊤).support :=
      by
    intro k hk
    simp only [exactSigners, Finset.mem_filter]
    refine ⟨sel_univ (fun _ h => by cases h) k, ?_⟩
    rcases Finset.mem_insert.1 hk with rfl | hk
    · obtain ⟨a, ha, hb, hs, hsl, hr⟩ := h0; exact ⟨a, ha, hb, Fin.ext hs, hsl, hr⟩
    · rw [Finset.mem_singleton] at hk; subst hk
      obtain ⟨a, ha, hb, hs, hsl, hr⟩ := h1; exact ⟨a, ha, hb, Fin.ext hs, hsl, hr⟩
  exact le_trans (by decide) (Finset.card_le_card hsub)

/-! ## Settlement -/

variable {n : Nat}

theorem spent_pay {L : Ledger n} {B : Beacon n} {b : Bid n} (h : b ∈ L.spent) :
    b ∈ (L.pay B).spent := by
  unfold Ledger.pay; dsimp only; split
  · exact h
  · exact Finset.mem_insert_of_mem h

theorem mem_pay (L : Ledger n) {B : Beacon n} (hne : B.acPayload.bid.builder ≠ B.proposer) :
    B.acPayload.bid ∈ (L.pay B).spent := by
  unfold Ledger.pay; dsimp only; split
  · rename_i hc; exact hc.resolve_right hne
  · exact Finset.mem_insert_self _ _

theorem spent_foldl_pay {α : Type} (f : Ledger n → α → Ledger n)
    (hf : ∀ L x b, b ∈ L.spent → b ∈ (f L x).spent) :
    ∀ (l : List α) (L : Ledger n) b, b ∈ L.spent → b ∈ (l.foldl f L).spent
  | [], _, _, h => h
  | x :: l, L, b, h => spent_foldl_pay f hf l (f L x) b (hf L x b h)

open Classical in
/-- A FULL block of the folded chain whose envelope is held is paid. -/
theorem spent_of_full (opening : Fin n → Int) (signed : Envelope n → Prop) (digest : Nat → Nat)
    (committee : Nat → Finset (Fin n)) (verified : HeadVote n → Prop)
    (evidence : Nat → List (PaymentEvidence n)) {chain : List (Beacon n × Status)} {B : Beacon n}
    (hB : (B, .full) ∈ chain) (hf : FullHeld signed digest B)
    (hne : B.acPayload.bid.builder ≠ B.proposer) :
    B.acPayload.bid ∈
      (ledgerFold opening signed digest committee verified evidence chain).spent := by
  unfold ledgerFold
  generalize (⟨opening, ∅, []⟩ : Ledger n) = L0
  let f : Ledger n → Beacon n × Status → Ledger n := fun L x =>
    let L' := L.emptyBids.foldl (fun acc B' =>
      let seats := committee B'.slot
      if B'.slot < x.1.slot ∧ x.1.slot ≤ B'.slot + 2 ∧ seats.Nonempty ∧
          ∃ e ∈ evidence x.1.root, e.root = B'.root ∧
            paymentCount seats.card ≤ (exactSigners B' seats verified e.votes).card
      then acc.pay B' else acc) L
    match x.2 with
    | .pending => L'
    | .empty => {L' with emptyBids := x.1 :: L'.emptyBids}
    | .full => if FullHeld signed digest x.1 then L'.pay x.1 else L'
  have hinner : ∀ (L : Ledger n) (x : Beacon n × Status) b, b ∈ L.spent →
      b ∈ (L.emptyBids.foldl (fun acc B' =>
        let seats := committee B'.slot
        if B'.slot < x.1.slot ∧ x.1.slot ≤ B'.slot + 2 ∧ seats.Nonempty ∧
          ∃ e ∈ evidence x.1.root, e.root = B'.root ∧
            paymentCount seats.card ≤ (exactSigners B' seats verified e.votes).card
        then acc.pay B' else acc) L).spent := by
    intro L x b hb
    refine spent_foldl_pay _ (fun L' B' b' hb' => ?_) _ _ _ hb
    dsimp only; split
    · exact spent_pay hb'
    · exact hb'
  have hmono : ∀ L x b, b ∈ L.spent → b ∈ (f L x).spent := by
    intro L x b hb
    have := hinner L x b hb
    obtain ⟨C, st⟩ := x
    cases st with
    | pending => exact this
    | empty => exact this
    | full => dsimp only [f]; split
              · exact spent_pay this
              · exact this
  change B.acPayload.bid ∈ (chain.foldl f L0).spent
  induction chain generalizing L0 with
  | nil => cases hB
  | cons x l ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hB with rfl | hl
    · refine spent_foldl_pay f hmono l _ _ ?_
      dsimp only [f]
      rw [ite_eq_left hf]
      exact mem_pay _ hne
    · exact ih hl _

end Consensus.EpbsGoldilocks.Healthy

end
