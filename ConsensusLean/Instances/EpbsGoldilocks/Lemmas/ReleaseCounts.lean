module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Reads

public section

/-! # Waiting release counts

Release observes distinct, resolved exact-root signatures. In a fork-choice view these
signers count for the root even when they also signed a conflict, but the same wildcard
credit then counts for its rivals too. -/

namespace Consensus.EpbsGoldilocks

/-- Below one fifth, the release intersection and both payment margins are strict where
needed: a builder one short of release cannot reach payment through late faulty signatures. -/
theorem release_payment_margins {N f : Nat} (hf : 5 * f < N) :
    N + f < 2 * releaseCount N ∧ releaseCount N + f ≤ paymentCount N ∧
    paymentCount N ≤ N - f ∧ releaseCount N - 1 + f < paymentCount N := by
  simp only [releaseCount, paymentCount]
  omega

/-- At the boundary the strict intersection margin is lost. -/
theorem release_margin_fails_at_fifth (f : Nat) :
    2 * releaseCount (5 * f) = 5 * f + f := by
  simp only [releaseCount]
  omega

/-- At the cutoff, any key signing both siblings must be among the cutoff faults. If the
fault set is smaller than one fifth, two exact-signature sets cannot both reach release. -/
theorem not_two_release_quorums {α : Type} [DecidableEq α]
    {seats faults left right : Finset α} (hf : 5 * faults.card < seats.card)
    (hl : left ⊆ seats) (hr : right ⊆ seats) (hdouble : left ∩ right ⊆ faults)
    (hleft : releaseCount seats.card ≤ left.card) : right.card < releaseCount seats.card := by
  have hu := Finset.card_le_card (Finset.union_subset hl hr)
  have hi := Finset.card_le_card hdouble
  have h := Finset.card_union_add_card_inter left right
  have hm := (release_payment_margins hf).1
  omega

/-- One double signer suffices for two exact release quorums at the one-fifth boundary. -/
theorem two_release_quorums_at_fifth :
    ∃ left right faults : Finset (Fin 5), 5 * faults.card = 5 ∧ left ∩ right = faults ∧
      releaseCount 5 ≤ left.card ∧ releaseCount 5 ≤ right.card := by
  exact ⟨{0, 1, 2}, {0, 3, 4}, {0}, by decide⟩

open Classical in
/-- Resolved signers whose vote names this root are counted by the beacon's wildcard score,
provided these targets extend it (e.g. the admitted beacon's pending target). -/
theorem release_signers_le_score {n : Nat} (V : Declaration n Node) (root : Nat)
    (positive : Node → Prop) (hheld : V.support ⊆ V.held)
    (hpositive : ∀ a ∈ V.support, a.target.root = root → positive a.target) :
    ((V.support.filter fun a => a.target.root = root).image Ballot.signer).card ≤
      V.score positive true := by
  rw [Declaration.score]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨hs, hr⟩ := Finset.mem_filter.mp ha
  simp only [Finset.mem_filter]
  refine ⟨Finset.mem_image.mpr ⟨a, hheld hs, rfl⟩, ?_⟩
  by_cases h : 1 < (V.held.filter fun v => v.signer = a.signer).card
  · simp [h]
  · simp only [ite_eq_right h]
    exact ⟨a, ⟨hheld hs, rfl⟩, hs, hpositive a hs hr⟩

open Classical in
/-- A released root wins the strict relative HEAD margin and beats every disjoint rival
predicate, counting conflicting signers as wildcards on both sides. -/
theorem release_head_margin {n : Nat} (V : Declaration n Node) (seats faults : Finset (Fin n))
    (positive rival : Node → Prop) (hf : 5 * faults.card < seats.card)
    (hseats : V.participants ⊆ seats)
    (hequiv : ∀ i ∈ V.participants, 1 < (V.held.filter fun a => a.signer = i).card → i ∈ faults)
    (hdisjoint : ∀ x, positive x → ¬ rival x)
    (hR : releaseCount seats.card ≤ V.score positive true) :
    V.participants.card < 2 * V.score positive true ∧
      V.score rival true < V.score positive true := by
  have hm := (release_payment_margins hf).1
  have hp := Finset.card_le_card hseats
  refine ⟨by omega, ?_⟩
  let scoreKeys (p : Node → Prop) := V.participants.filter fun i =>
    let own := V.held.filter fun a => a.signer = i
    if 1 < own.card then true = true else ∃ a ∈ own, a ∈ V.support ∧ p a.target
  let S := scoreKeys positive
  let T := scoreKeys rival
  have score_eq (p : Node → Prop) : V.score p true = (scoreKeys p).card := by
    rw [Declaration.score]
    congr 1
    ext i
    simp only [scoreKeys, Finset.mem_filter]
  rw [score_eq] at hR
  rw [score_eq, score_eq]
  change releaseCount seats.card ≤ S.card at hR
  change T.card < S.card
  have hu : (S ∪ T).card ≤ seats.card := by
    apply Finset.card_le_card
    exact Finset.union_subset (fun _ hm => hseats (Finset.mem_filter.mp hm).1)
      (fun _ hm => hseats (Finset.mem_filter.mp hm).1)
  have hi : (S ∩ T).card ≤ faults.card := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hs, ht⟩ := Finset.mem_inter.mp hi
    obtain ⟨hp, hs⟩ := Finset.mem_filter.mp hs
    have ht := (Finset.mem_filter.mp ht).2
    by_cases h : 1 < (V.held.filter fun a => a.signer = i).card
    · exact hequiv i hp h
    · simp only [ite_eq_right h] at hs ht
      obtain ⟨a, ha, _, hpos⟩ := hs
      obtain ⟨b, hb, _, hrival⟩ := ht
      have hab := Finset.card_le_one.mp (by omega) a ha b hb
      subst b
      exact (hdisjoint a.target hpos hrival).elim
  have h := Finset.card_union_add_card_inter S T
  omega

open Classical in
/-- If the exact-root release signers are incompatible with an older lock target, that
target fails the opponent test in `AC.unlock`. Compatible locks need not move. -/
theorem release_rejects_unlock_target {n : Nat} (Φ : Frame n) (V : Declaration n Node)
    (x : Node) (root N : Nat) (hN : 0 < N) (hheld : V.support ⊆ V.held)
    (hR : releaseCount N ≤ ((V.support.filter fun a => a.target.root = root).image
      Ballot.signer).card)
    (hopp : ∀ a ∈ V.support, a.target.root = root → ¬ Extends Φ x a.target ∧
      ¬ Extends Φ a.target x) :
    N ≤ 2 * (V.participants.filter fun i =>
      1 < (V.held.filter fun a => a.signer = i).card ∨ ∃ a ∈ V.support, a.signer = i ∧
        ¬ Extends Φ x a.target ∧ ¬ Extends Φ a.target x).card := by
  have h : ((V.support.filter fun a => a.target.root = root).image Ballot.signer).card ≤
      (V.participants.filter fun i =>
        1 < (V.held.filter fun a => a.signer = i).card ∨ ∃ a ∈ V.support, a.signer = i ∧
          ¬ Extends Φ x a.target ∧ ¬ Extends Φ a.target x).card := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hs, hr⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, hheld hs, rfl⟩,
      Or.inr ⟨a, hs, rfl, hopp a hs hr⟩⟩
  have hm := (release_payment_margins (f := 0) (by simpa only [Nat.mul_zero] using hN)).1
  omega

open Classical in
/-- The unlock pass cannot retain an incompatible target on an older lock, except for
the finalized pending fallback. Newer locks are unchanged by this pass. -/
theorem unlock_excludes_release_opposed_target (sp : Goldilocks.AC.ACParams)
    (A : State sp.n) (Φ : Frame sp.n) (t : Time) (V : Declaration sp.n Node)
    (batch root : Nat) (x : Node) (hx : x ≠ ⟨Φ.F.root, .pending⟩)
    (hN : 0 < sp.committeeSize) (hheld : V.support ⊆ V.held)
    (hR : releaseCount sp.committeeSize ≤ ((V.support.filter fun a => a.target.root = root).image
      Ballot.signer).card)
    (hopp : ∀ a ∈ V.support, a.target.root = root → ¬ Extends Φ x a.target ∧
      ¬ Extends Φ a.target x) {l : Lock} (hl : l ∈ (AC.unlock sp A Φ t V batch).locks)
    (hold : l.slot < batch) : l.target ≠ x := by
  simp only [AC.unlock, List.mem_map] at hl
  obtain ⟨l₀, _, rfl⟩ := hl
  have hslot : l₀.slot < batch := by split at hold <;> assumption
  simp only [ite_eq_left hslot]
  intro heq
  simp only [Option.getD_eq_iff] at heq
  obtain h | ⟨_, h⟩ := heq
  · rw [Confirmation.deepest] at h
    split at h
    · injection h with htarget
      subst x
      rename_i witness
      exact (Nat.not_lt_of_ge (release_rejects_unlock_target Φ V _ root _ hN hheld hR hopp))
        witness.choose_spec.1.2.2
    · contradiction
  · exact hx h.symm

open Classical in
/-- Every check added by one release call records the same time and batch and exactly the
resolved signers for its root. The result also includes checks suppressed by the slot guard. -/
theorem release_check_signers {ep : EpbsParams} {p : Model.Public} (L : Family.Local ep p)
    {q : Family.ReleaseCheck p.n}
    (hq : q ∈ ((Family.release L).releaseChecks.take
      ((Family.release L).releaseChecks.length - L.releaseChecks.length)).reverse) :
    let s := (Family.params L).slot L.time
    let V := L.node.ac.headView (Goldilocks.Node.frame L.node) s ⊤
    q.slot = s ∧ q.time = L.time ∧
      q.signers = (V.support.filter fun a => a.target.root = q.root).image Ballot.signer := by
  simp only [Family.release] at hq
  split at hq <;>
    simp only [List.length_append, Nat.add_sub_cancel, List.take_append_length,
      List.reverse_reverse, List.mem_map] at hq <;>
    obtain ⟨B, _, rfl⟩ := hq <;> exact ⟨rfl, rfl, rfl⟩

open Classical in
/-- At the state of a recorded check, adding the same-slot, assigned and wire-backing
requirements of the economics reader cannot increase the check's exact signer count. -/
theorem exact_signers_le_release_check {ep : EpbsParams} {p : Model.Public}
    (L : Family.Local ep p) (B : Beacon p.n) (seats : Finset (Fin p.n))
    (verified : HeadVote p.n → Prop) {q : Family.ReleaseCheck p.n}
    (hslot : q.slot = B.slot) (hroot : q.root = B.root)
    (hq : q ∈ ((Family.release L).releaseChecks.take
      ((Family.release L).releaseChecks.length - L.releaseChecks.length)).reverse) :
    let view := L.node.ac.headView (Goldilocks.Node.frame L.node) B.slot ⊤
    (exactSigners B seats verified view.support).card ≤ q.signers.card := by
  dsimp only
  obtain ⟨hs, _, hkeys⟩ := release_check_signers L hq
  rw [hkeys, hroot, ← hs, hslot]
  apply Finset.card_le_card
  intro k hk
  simp only [exactSigners, Finset.mem_filter] at hk
  obtain ⟨_, a, ha, _, rfl, _, hr⟩ := hk
  exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hr⟩, rfl⟩

open Classical in
/-- A waiting builder's fired external check has actually reached the threshold by the
inclusive release deadline. The check marks queueing, not a wire signature. -/
theorem waiting_release_check_qualifies {ep : EpbsParams} {p : Model.Public}
    (L : Family.Local ep p) (hwait : ep.eager L.key.val = false)
    (hunique : ∀ B ∈ L.node.ac.blocks.map Prod.fst, ∀ C ∈ L.node.ac.blocks.map Prod.fst,
      B.root = C.root → B = C)
    {B : Beacon p.n} (hB : B ∈ L.node.ac.blocks.map Prod.fst) (hext : B.proposer ≠ L.key)
    {q : Family.ReleaseCheck p.n} (hroot : q.root = B.root) (hfired : q.fired = true)
    (hq : q ∈ ((Family.release L).releaseChecks.take
      ((Family.release L).releaseChecks.length - L.releaseChecks.length)).reverse) :
    q.time ≤ (Family.params L).ts q.slot + p.ΔAC + min p.ΔAC (ep.builderDelay : Time) ∧
      releaseCount (Family.params L).committeeSize ≤ q.signers.card := by
  simp only [Family.release] at hq
  split at hq
  all_goals
    simp only [List.length_append, Nat.add_sub_cancel, List.take_append_length,
      List.reverse_reverse, List.mem_map] at hq
    obtain ⟨C, hC, rfl⟩ := hq
    rename_i hchosen
    simp only [hchosen] at hfired
  · contradiction
  · rename_i _ picked
    have hcroot := beq_iff_eq.mp hfired
    cases hg : L.released.any (·.slot == (Family.params L).slot L.time)
    · simp only [hg, Bool.false_eq_true, ite_false] at hchosen
      have hmem := (List.mem_filter.mp (List.mem_of_find?_eq_some hchosen)).1
      have heq := hunique picked hmem B hB (hcroot.trans hroot)
      have heligible := List.find?_some hchosen
      simp only [decide_eq_true_eq] at heligible
      simp only [heq, hext, false_or, hwait, Bool.false_eq_true, ite_false] at heligible
      change C.root = B.root at hroot
      refine ⟨heligible.2.1, heligible.2.2.trans ?_⟩
      apply Finset.card_le_card
      apply Finset.image_subset_image
      intro a ha
      simp only [Finset.mem_filter, hroot] at ha ⊢
      exact ha
    · simp [hg] at hchosen

/-- Apply cutoff intersection to two recorded checks. An overlap bound for signatures
observed by the cutoff is essential; a fault bound at an earlier time does not suffice. -/
theorem not_two_qualified_release_checks {n : Nat} {left right : Family.ReleaseCheck n}
    {seats cutoffFaults : Finset (Fin n)} (hf : 5 * cutoffFaults.card < seats.card)
    (hl : left.signers ⊆ seats) (hr : right.signers ⊆ seats)
    (hdouble : left.signers ∩ right.signers ⊆ cutoffFaults)
    (hleft : releaseCount seats.card ≤ left.signers.card) :
    right.signers.card < releaseCount seats.card :=
  not_two_release_quorums hf hl hr hdouble hleft

end Consensus.EpbsGoldilocks

end
