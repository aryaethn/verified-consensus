module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCastService

/-! # Pieces of the first-late-event induction

* `declaration_no_majority`: a declaration whose participants split into `H` (each with one held
  ballot, none positive) and fewer others gives no strict majority to the positive side, even
  with wildcard credit.
-/

public section

namespace Consensus.EpbsGoldilocks

open Classical in
/-- **No strict majority without the holders.** If every participant is in `H` or `O`, every
member of `H` participates with exactly one held ballot that is not positive, and `|O| < |H|`, the
positive score (with wildcard credit for equivocators) is not a strict majority of the
participants. -/
theorem declaration_no_majority {n : Nat} {α : Type} {d : Declaration n α} {pos : α → Prop}
    {H O : Finset (Fin n)} (hc : O.card < H.card) (hH : H ⊆ d.participants)
    (hPO : d.participants ⊆ H ∪ O)
    (hone : ∀ i ∈ H, ∀ u ∈ d.held, ∀ u' ∈ d.held, u.signer = i → u'.signer = i → u = u')
    (hneg : ∀ u ∈ d.held, u.signer ∈ H → ¬ pos u.target) :
    ¬ d.participants.card < 2 * d.score pos true := by
  have hsub : (d.participants.filter fun i =>
      let own := d.held.filter fun v => v.signer = i
      if 1 < own.card then true = true
      else ∃ v ∈ own, v ∈ d.support ∧ pos v.target) ⊆ d.participants \ H := by
    intro i hi
    obtain ⟨hip, hown⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_sdiff.mpr ⟨hip, fun hiH => ?_⟩
    have hle : (d.held.filter fun v => v.signer = i).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun u hu u' hu' => ?_
      obtain ⟨hu, hus⟩ := Finset.mem_filter.mp hu
      obtain ⟨hu', hus'⟩ := Finset.mem_filter.mp hu'
      exact hone i hiH u hu u' hu' hus hus'
    simp only [show ¬ 1 < (d.held.filter fun v => v.signer = i).card by omega,
      ↓reduceIte] at hown
    obtain ⟨v, hv, -, hpos⟩ := hown
    obtain ⟨hvh, hvs⟩ := Finset.mem_filter.mp hv
    exact hneg v hvh (hvs ▸ hiH) hpos
  have hs : d.score pos true ≤ (d.participants \ H).card := Finset.card_le_card hsub
  have hO : (d.participants \ H).card ≤ O.card := Finset.card_le_card fun i hi => by
    obtain ⟨hip, hiH⟩ := Finset.mem_sdiff.mp hi
    rcases Finset.mem_union.mp (hPO hip) with h | h
    · exact (hiH h).elim
    · exact h
  have hsplit := Finset.card_sdiff_add_card_inter d.participants H
  have hinter : (d.participants ∩ H).card = H.card := by
    rw [Finset.inter_eq_right.mpr hH]
  omega

open Classical in
/-- **A cast above a block its anchor is not above crossed into it eligibly.** The head walk
moves from the anchor's beacon to an eligible child at each step, and the cast's target is the
head or a ready node below it; so the walk stepped from `C`'s parent `B` to `C`, which needs `B`
not a viable head, `C` of the walk's slot, or a strict majority for `C`. -/
theorem cast_crosses_into {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {w : HeadVote (Fintype.card V)} {k : Nat} {qw : Tally (Fintype.card V)}
    (hq : qw ∈ Reads.talliesAt r (r.2.key w.signer) k) (hqw : qw.emittedHead = some w)
    {a : Node} {d : Node → Prop} (hwd : qw.walkDomain = some (a, d))
    {B C : Beacon (Fintype.card V)} (hC : C ∈ qw.frame.tree) (hpar : C.parent = some B.root)
    (hCa : ¬ Extends qw.frame ⟨C.root, .pending⟩ a)
    (hCw : Extends qw.frame ⟨C.root, .pending⟩ w.target) :
    B ∈ qw.frame.tree ∧ (B ∉ qw.frame.viableHeads ∨ C.slot = w.slot ∨
      qw.heads.participants.card <
        2 * qw.heads.score (Extends qw.frame ⟨C.root, .pending⟩) true) := by
  sorry

end Consensus.EpbsGoldilocks

end
