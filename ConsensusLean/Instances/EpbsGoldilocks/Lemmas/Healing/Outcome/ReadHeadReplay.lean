module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Carry

/-! # Exact raw head coverage at a read cut

The live-lock and vote cases use the stored local clock, frame and state of the read.
Neither case asserts that its inputs persist or that the cut has collected a quorum. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

private theorem read_head_frame (r : (epbsSystem ep V).Run) (y : V) (k : Nat) :
    let Φ := Goldilocks.Node.frame (Reads.atCut r y k).node
    Φ.tree.Finite ∧ Set.InjOn (fun C => C.root) Φ.tree ∧ Φ.F ∈ Φ.tree := by
  classical
  have held := Family.frame_header_retained r y k
  let retained := ((Reads.atCut r y k).node.ac.blocks.map Prod.fst).toFinset
  exact ⟨(Finset.finite_toSet retained).subset (fun C hC => List.mem_toFinset.mpr (held C hC)),
    fun _ hC _ hD he => (Family.retained_headers r y k).2 _ (held _ hC) _ (held _ hD) he,
    ⟨(blockCorrespondence_iff.mp (blockCorrespondence_atCut r y k)).2.2.2, .refl⟩⟩

/-- A domain prefix of an unexpired stored lock is below the raw output if every live target
is comparable with that prefix. This does not require the reader to have any votes. -/
theorem headReadAtCut_extends_of_live_lock {y : V} {k : Nat} {x : Node} {l₀ : Lock}
    (h : let L := Reads.atCut r y k
      let sp := Family.params L
      let Φ := Goldilocks.Node.frame L.node
      AC.domain sp L.node.ac Φ Φ.tree x ∧ l₀ ∈ L.node.ac.locks ∧ sp.slot L.time ≤ l₀.expiry ∧
        (∃ C ∈ Φ.tree, C.root = l₀.target.root) ∧ Extends Φ x l₀.target ∧
        ∀ l ∈ AC.live sp L.node.ac Φ L.time, Extends Φ x l.target ∨ Extends Φ l.target x) :
    Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) x (headReadAtCut r y k) := by
  obtain ⟨hTree, hRoot, hF⟩ := read_head_frame r y k
  obtain ⟨hDom, hStored, hExpiry, hHeld, hPath, hAll⟩ := h
  obtain ⟨l, hl, -, -, -, hxl⟩ := AC.exists_live hTree hRoot hStored hExpiry hHeld hDom hPath
  exact (AC.extends_anchor hTree hRoot hAll hl hxl).trans (outputHead_extends_anchor hF)

open Classical in
/-- A strict majority of unique resolved votes for an exact refined prefix forces the raw
walk along that prefix. Only splits the walk may read need domain and age evidence; a fresh
FULL split additionally needs its held payload. A PENDING endpoint needs no terminal split. -/
theorem headReadAtCut_extends_of_majority {y : V} {k : Nat} {x : Node}
    (h : let L := Reads.atCut r y k
      let sp := Family.params L
      let Φ := Goldilocks.Node.frame L.node
      let s := sp.slot L.time
      let W := if sp.ts s + 2 * sp.Δ ≤ L.time then L.node.ac.headView Φ s ⊤
        else AC.views sp L.node.ac Φ L.time true
      let a := AC.anchor sp L.node.ac Φ L.time
      (Extends Φ x a ∨ Extends Φ a x) ∧
        (∀ u, Extends Φ a u → Extends Φ u x → AC.domain sp L.node.ac Φ Φ.tree u) ∧
        (∀ C ∈ Φ.tree, ∀ st, st ≠ .pending → Extends Φ a ⟨C.root, st⟩ →
          Extends Φ ⟨C.root, st⟩ x → C.slot < s ∧
            (s = C.slot + 1 → st = .full → FullHeld L.node.ac.holds id C)) ∧
        ∃ S : Finset (Fin sp.n), S ⊆ W.participants ∧ W.participants.card < 2 * S.card ∧
          ∀ v ∈ S, ∃ c ∈ W.held, c.signer = v ∧ c ∈ W.support ∧ Extends Φ x c.target ∧
            ∀ d ∈ W.held, d.signer = v → d = c) :
    Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) x (headReadAtCut r y k) := by
  let L := Reads.atCut r y k
  let sp := Family.params L
  let Φ := Goldilocks.Node.frame L.node
  let s := sp.slot L.time
  let W := if sp.ts s + 2 * sp.Δ ≤ L.time then L.node.ac.headView Φ s ⊤
    else AC.views sp L.node.ac Φ L.time true
  let a := AC.anchor sp L.node.ac Φ L.time
  let H := AC.views sp L.node.ac Φ L.time false
  let P := AC.splitCount sp L.node.ac Φ s false
  let dom := AC.domain sp L.node.ac Φ Φ.tree
  obtain ⟨hTree, hRoot, hF⟩ := read_head_frame r y k
  obtain ⟨hCmp, hDom, hSplit, S, hPart, hMaj, hVotes⟩ := h
  change S ⊆ W.participants at hPart
  change W.participants.card < 2 * S.card at hMaj
  rcases hCmp with hxa | hax
  · exact hxa.trans (outputHead_extends_anchor hF)
  have ha := AC.anchor_root (sp := sp) (A := L.node.ac) (t := L.time) hF
  obtain ⟨b, hb, hbx⟩ := root_of_extends ha hax
  obtain ⟨hA, hAr⟩ := AC.beacon_spec (sp := sp) ha
  have hAn : (⟨(AC.beacon sp Φ a).root, a.status⟩ : Node) = a := by rw [hAr]
  have hCover : ∀ v ∈ S, v ∈ W.participants ∧
      (1 < (W.held.filter fun c => c.signer = v).card ∨
        ∃ c ∈ W.held, c.signer = v ∧ c ∈ W.support ∧ Extends Φ x c.target) := by
    intro v hv
    obtain ⟨c, hc, hcv, hsup, hxc, _⟩ := hVotes v hv
    exact ⟨hPart hv, Or.inr ⟨c, hc, hcv, hsup, hxc⟩⟩
  have hBad : (W.participants.filter fun v => v ∉ S ∨
      1 < (W.held.filter fun c => c.signer = v).card).card < S.card := by
    have hsub : (W.participants.filter fun v => v ∉ S ∨
        1 < (W.held.filter fun c => c.signer = v).card) ⊆ W.participants \ S := by
      intro v hv
      obtain ⟨hp, h | h⟩ := Finset.mem_filter.mp hv
      · exact Finset.mem_sdiff.mpr ⟨hp, h⟩
      refine Finset.mem_sdiff.mpr ⟨hp, fun hvS => ?_⟩
      obtain ⟨c, -, -, -, -, hu⟩ := hVotes v hvS
      exact (not_lt_of_ge (Finset.card_le_one.mpr fun d hd e he =>
        (hu d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2).trans
          (hu e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2).symm)) h
    have hc := Finset.card_sdiff_add_card_eq_card hPart
    have hl := Finset.card_le_card hsub
    omega
  have up {u : Node} (hu : Extends Φ u x) : S.card ≤ W.score (Extends Φ u) true :=
    (AC.score_bounds_cover (sp := sp) hRoot S hCover).1 hu
  have down {u : Node} (hux : ¬ Extends Φ u x) (hxu : ¬ Extends Φ x u) :
      W.score (Extends Φ u) true < S.card :=
    ((AC.score_bounds_cover (sp := sp) hRoot S hCover).2 hux hxu).trans_lt hBad
  have pick (C : Beacon sp.n) (hC : C ∈ Φ.tree) (st : Status) (hst : st ≠ .pending)
      (hac : Extends Φ a ⟨C.root, st⟩) (hcx : Extends Φ ⟨C.root, st⟩ x) :
      chooseStatus Φ a s C H (P C) dom L.node.ac.holds id W = st := by
    obtain ⟨hs, hHeld⟩ := hSplit C hC st hst hac hcx
    have hD := hDom _ hac hcx
    have own := up hcx
    have other (u : Status) (hu : u ≠ .pending) (hne : u ≠ st) :
        W.score (Extends Φ ⟨C.root, u⟩) true < S.card :=
      down (fun h => hne (split_exclusive hRoot hC hu h hcx hst))
        (fun h => hne (split_exclusive hRoot hC hu .refl (hcx.trans h) hst))
    unfold chooseStatus
    rw [ite_eq_right (not_le_of_gt hs)]
    cases st with
    | pending => exact (hst rfl).elim
    | full =>
      have ho := other .empty (by decide) (by decide)
      have hlt : W.score (Extends Φ ⟨C.root, .empty⟩) true <
          W.score (Extends Φ ⟨C.root, .full⟩) true := ho.trans_le own
      split
      · rename_i hFresh
        rw [ite_eq_left ⟨hD, hHeld hFresh rfl⟩, ite_eq_left (Or.inr (Or.inl hlt))]
      · unfold ForkChoice.olderStatus
        exact ite_eq_left ⟨⟨hD, Or.inr (by omega)⟩, Or.inr hlt.le⟩
    | empty =>
      have ho := other .full (by decide) (by decide)
      have hlt : W.score (Extends Φ ⟨C.root, .full⟩) true <
          W.score (Extends Φ ⟨C.root, .empty⟩) true := ho.trans_le own
      split
      · by_cases hf : dom ⟨C.root, .full⟩ ∧ FullHeld L.node.ac.holds id C
        · rw [ite_eq_left hf, ite_eq_right ?_]
          rintro (hn | hl | ⟨he, _⟩)
          · exact hn hD
          · exact hlt.asymm hl
          · exact hlt.ne he.symm
        · rw [ite_eq_right hf, ite_eq_left hD]
      · unfold ForkChoice.olderStatus
        rw [ite_eq_right ?_, ite_eq_left hD]
        rintro ⟨-, hn | he⟩
        · exact hn hD
        · exact hlt.not_ge he
  change Extends Φ x (headWalk Φ a s H P W dom L.node.ac.holds id Φ.tree.ncard
    (AC.beacon sp Φ a) a.status)
  refine headWalk_through_edges (Φ := Φ) hTree hRoot (a₀ := a) hb hbx.symm ?_ ?_ ?_ _ _ _ hA
    (by rw [hAn]) (by rwa [hAn]) ?_
  · intro C D st hC hD hCD hac hdx
    have hcd : Extends Φ ⟨C.root, st⟩ ⟨D.root, .pending⟩ :=
      .single ⟨C, hC, rfl, Or.inr ⟨rfl, D, hD, rfl, hCD⟩⟩
    have hst : st ≠ .pending := fun h => by rw [h] at hCD; exact hCD.2.2
    exact pick C hC st hst hac (hcd.trans hdx)
  · intro C D st hC hD hCD hac hdx
    have hcd : Extends Φ ⟨C.root, st⟩ ⟨D.root, .pending⟩ :=
      .single ⟨C, hC, rfl, Or.inr ⟨rfl, D, hD, rfl, hCD⟩⟩
    have hs := up hdx
    refine ⟨⟨hDom _ (hac.trans hcd) hdx, Or.inr (Or.inr (by omega))⟩, fun E hE hCE hne => ?_⟩
    exact (down (fun h => hne (child_unique hRoot hC hE hD hCE hCD h hdx))
      (fun h => hne (child_unique hRoot hC hE hD hCE hCD .refl (hdx.trans h)))).trans_le hs
  · intro hs
    have hx : (⟨b.root, x.status⟩ : Node) = x := by rw [hbx]
    exact pick b hb x.status hs (hx.symm ▸ hax) (hx.symm ▸ .refl)
  · exact (AC.rank_pending_le (sp := sp) (Φ := Φ) hTree b).trans (Nat.le_add_left _ _)

end Consensus.EpbsGoldilocks
