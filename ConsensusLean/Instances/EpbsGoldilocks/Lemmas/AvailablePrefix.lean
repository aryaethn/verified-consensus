module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol

/-! # Availability at a confirming tally

Both confirmation thresholds convert to actual extending HEAD signatures for each FULL
ancestor, including a status bound implicitly by a beacon header. Carrying these facts
through records, locks and the FG projection is a separate run invariant. -/

public section

namespace Consensus.EpbsGoldilocks

namespace Confirmation

variable {n : Nat}

private theorem deepest_mem {Φ : Frame n} {p : Node → Prop} {x : Node}
    (h : deepest Φ p = some x) : p x := by
  classical
  simp only [deepest] at h
  split at h
  · rename_i hex
    cases h
    exact hex.choose_spec.1
  · contradiction

/-- Actual extending signatures for a descendant are also signatures for its ancestor. -/
theorem actual_subset_of_extends {Φ : Frame n} (V : Declaration n Node) {a x : Node}
    (h : Extends Φ a x) : actual Φ V x ⊆ actual Φ V a := by
  classical
  intro i hi
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨hv, hx, hRoot⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, h.trans hx, hRoot⟩, rfl⟩

/-- The regular score does not count wildcards. The support stamp supplies frame membership
for each resolved target; hence every counted signer also has an actual signature. -/
theorem score_le_actual {Φ : Frame n} (V : Declaration n Node) (x : Node)
    (hResolved : ∀ v ∈ V.support, ∃ B ∈ Φ.tree, B.root = v.target.root) :
    V.score (Extends Φ x) ≤ (actual Φ V x).card := by
  classical
  let _ : DecidableEq Node := Classical.decEq _
  unfold Declaration.score
  apply Finset.card_le_card
  intro i hi
  rw [@Finset.mem_filter _ _ _ _ _] at hi
  obtain ⟨-, hs⟩ := hi
  let own := V.held.filter fun v => v.signer = i
  change (if 1 < own.card then false = true
    else ∃ v ∈ own, v ∈ V.support ∧ Extends Φ x v.target) at hs
  split at hs
  · contradiction
  · obtain ⟨v, hv, hSup, hExt⟩ := hs
    obtain ⟨hHeld, hSigner⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hHeld, hExt, hResolved v hSup⟩, hSigner⟩

/-- Regular confirmation provides a strict actual majority for every refined ancestor. -/
theorem actual_majority_of_getConfirmation {Φ : Frame n} {s : Nat} {V : Declaration n Node}
    {a x : Node} (hConfirmed : getConfirmation Φ s V = some x)
    (hResolved : ∀ v ∈ V.support, ∃ B ∈ Φ.tree, B.root = v.target.root)
    (hAncestor : Extends Φ a x) : V.participants.card < 2 * (actual Φ V a).card := by
  have h := (deepest_mem hConfirmed).2
  have hCount := (score_le_actual V x hResolved).trans
    (Finset.card_le_card (actual_subset_of_extends V hAncestor))
  omega

/-- Optimistic confirmation counts three quarters of assigned signatures for every refined
ancestor, whether explicitly voted or reached through a binding header. -/
theorem actual_quorum_of_optimisticSelect {sp : Goldilocks.AC.ACParams} {Φ : Frame sp.n}
    {t : Time} {joined : Prop} {veto : Node → Prop} {V : Declaration sp.n Node} {a x : Node}
    (hConfirmed : optimisticSelect sp Φ t joined veto V = some x)
    (hAncestor : Extends Φ a x) : 3 * sp.committeeSize ≤ 4 * (actual Φ V a).card := by
  classical
  simp only [optimisticSelect] at hConfirmed
  split at hConfirmed
  · have h := (deepest_mem hConfirmed).2.2
    have hCount := Finset.card_le_card (actual_subset_of_extends V hAncestor)
    omega
  · contradiction

end Confirmation

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run} {avail : PayloadId → Time → Prop} {v : V} {i : Nat}
  {q : Tally (Fintype.card V)}

/-- The regular source of G5(a): every FULL ancestor in the confirming frame is available
at the prescribed honest regular tally. -/
theorem available_of_regular_tally (hOracle : HeadOracle r avail)
    (hi : i < r.2.events.length) (hq : q ∈ Reads.talliesAt r v i)
    (hHonest : r.2.point.HonestAt v q.time) {x : Node}
    (hConfirmed : Confirmation.getConfirmation q.frame q.slot q.heads = some x)
    (hResolved : ∀ a ∈ q.heads.support, ∃ B ∈ q.frame.tree, B.root = a.target.root)
    {B : Beacon (Fintype.card V)} (hB : B ∈ q.frame.tree)
    (hAncestor : Extends q.frame ⟨B.root, .full⟩ x) : avail (payloadId B) q.time :=
  hOracle v i hi q hq hHonest B hB <| Or.inl <|
    Confirmation.actual_majority_of_getConfirmation hConfirmed hResolved hAncestor

/-- The optimistic source of G5(a), at the recorded optimistic read and with its actual
assigned committee size. -/
theorem available_of_optimistic_tally (hOracle : HeadOracle r avail)
    (hi : i < r.2.events.length) (hq : q ∈ Reads.talliesAt r v i)
    (hHonest : r.2.point.HonestAt v q.time) {x : Node}
    (hn : 0 < (Fintype.card V)) {joined : Prop} {veto : Node → Prop}
    (hConfirmed : Confirmation.optimisticSelect (clock ep (Model.pubOf r.1) hn)
      q.frame q.time joined veto q.heads = some x)
    (hSeats : (clock ep (Model.pubOf r.1) hn).committeeSize = (r.2.sel (.c1 q.slot)).card)
    (hPos : 0 < (r.2.sel (.c1 q.slot)).card)
    {B : Beacon (Fintype.card V)} (hB : B ∈ q.frame.tree)
    (hAncestor : Extends q.frame ⟨B.root, .full⟩ x) : avail (payloadId B) q.time := by
  refine hOracle v i hi q hq hHonest B hB (Or.inr (Or.inl ⟨hPos, ?_⟩))
  rw [← hSeats]
  exact Confirmation.actual_quorum_of_optimisticSelect hConfirmed hAncestor

/-- The direct source of G5(b): in a proposal tally for the origin batch, a self-build
uses the HEAD oracle and an external build uses the PTC oracle. No PTC honesty bound is needed. -/
theorem available_of_direct_split (hHead : HeadOracle r avail) (hPtc : PtcOracle r avail)
    (hi : i < r.2.events.length) (hq : q ∈ Reads.talliesAt r v i)
    (hHonest : r.2.point.HonestAt v q.time) {B : Beacon (Fintype.card V)}
    (hB : B ∈ q.frame.tree) (hSlot : B.slot = q.slot) {p : PtcDeclaration (Fintype.card V)}
    (hView : q.ptc = some p) {dom : Node → Prop} {signed : Envelope (Fintype.card V) → Prop}
    (hSplit : ForkChoice.directSplit B q.heads p dom signed id) : avail (payloadId B) q.time := by
  have h := hSplit.2.2
  unfold directMajority at h
  split at h
  · rename_i hSelf
    exact hHead v i hi q hq hHonest B hB (Or.inr (Or.inr ⟨hSelf.symm, hSlot, h⟩))
  · exact hPtc v i hi q hq hHonest p hView B hB hSlot h

end Consensus.EpbsGoldilocks

end
