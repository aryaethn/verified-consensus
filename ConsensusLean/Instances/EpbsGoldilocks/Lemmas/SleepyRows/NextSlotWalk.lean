module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.VoterDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.MajorityThrough
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable

/-! # The next-slot voter's walk and emitted HEAD stay above a held proposal

Pieces (4) and (5) of the proposal-shaped next-slot carry. (5): a voter whose walk head is at
or above a PENDING node `x` above its finalized root, with every FULL ancestor of `x` sampled
before its voting deadline, emits a HEAD at or above `x` (`tryHead_target_of_walk`): the
timeout retreat stops at or above the ready `x` (`retreat_extends`) and presenting moves only
down the refined tree (`extends_present`). (4): the recorded cast walk's head is at or above
`x` when its anchor is comparable with `x` (`walk_extends_of_comparable`): from an anchor below
`x` the majority carries the walk through `x` (`walk_through_of_majority`); from an anchor at or
above `x` every walk head extends the anchor. The voter's restricted domain set is viable on the
line to a previous-slot block `B` stamped before the freeze as soon as the whole frame has a
viable head above `B` (`viable_voterDomainSet_of_witness`): that head is `B` itself, or of the
current slot, so it is in the restricted set either way. -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams ETime)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

open Classical in
/-- **The emitted HEAD is at or above a ready node below the walk head** (piece (5)). -/
theorem tryHead_target_of_walk (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (hF : Φ.F ∈ Φ.tree) {x : Node}
    (hFx : Extends Φ ⟨Φ.F.root, .pending⟩ x) (hH : Extends Φ x (walk sp A Φ t false).2.1)
    (hReady : ∀ C ∈ Φ.tree, Extends Φ ⟨C.root, .full⟩ x →
      ReadyPayload C A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
        (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id)
    (self : Fin sp.n) :
    ∀ e ∈ (tryHead sp A Φ t self).2, ∀ a, e.msg = .head a → Extends Φ x a.target := by
  unfold tryHead
  dsimp only
  split
  · intro e he; exact (List.not_mem_nil he).elim
  generalize walk sp A Φ t false = w at hH ⊢
  obtain ⟨U, H, d⟩ := w
  dsimp only at hH ⊢
  split
  · intro e he; exact (List.not_mem_nil he).elim
  split
  · intro e he; exact (List.not_mem_nil he).elim
  intro e he a ha
  obtain rfl := List.mem_singleton.mp he
  cases ha
  dsimp only
  have hx := retreat_extends hTree hRoot hF (ready := fun x => ∀ C ∈ Φ.tree,
    Extends Φ ⟨C.root, .full⟩ x → ReadyPayload C A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
      (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id) hFx hH hReady
  exact hx.trans (extends_present (root_of_extends (root_of_extends ⟨Φ.F, hF, rfl⟩ hFx) hx) _)

end Consensus.EpbsGoldilocks.AC

namespace Consensus.EpbsGoldilocks

variable {sp : Goldilocks.AC.ACParams}

/-- **The recorded cast walk's head is at or above a node comparable with its anchor**
(piece (4), frame level), under the majority interface of `walk_through_of_majority`. -/
theorem walk_extends_of_comparable {q : Tally sp.n} {A : State sp.n}
    (hA : WalkInput sp q false A) {aq : Node} {dq : Node → Prop}
    (hq : q.walkDomain = some (aq, dq)) (hTree : q.frame.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) q.frame.tree)
    (hF : q.frame.F ∈ q.frame.tree)
    {x : Node} {b : Beacon sp.n} (hb : b ∈ q.frame.tree) (hxb : x.root = b.root)
    (hcmp : Extends q.frame aq x ∨ Extends q.frame x aq) (H K : Finset (Fin sp.n))
    (hHK : H ⊆ K) (hPK : q.heads.participants ⊆ K) (hMaj : K.card < 2 * H.card)
    (hVotes : ∀ k ∈ H, ∃ a ∈ q.heads.held, a.signer = k ∧ a ∈ q.heads.support ∧
      Extends q.frame x a.target ∧ ∀ a' ∈ q.heads.held, a'.signer = k → a' = a)
    (hDom : ∀ B C st, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C st →
      Extends q.frame aq ⟨B.root, st⟩ → Extends q.frame ⟨C.root, .pending⟩ x →
      dq ⟨C.root, .pending⟩ ∧ dq ⟨B.root, st⟩ ∧ B.slot + 2 ≤ sp.slot q.time)
    (hHere : x.status ≠ .pending → dq x ∧ b.slot + 2 ≤ sp.slot q.time) :
    Extends q.frame x (AC.walk sp A q.frame q.time false).2.1 := by
  rcases hcmp with hax | hxa
  · exact walk_through_of_majority hA hq hTree hRoot hb hxb hax H K hHK hPK hMaj hVotes hDom hHere
  have haq : ∃ B ∈ q.frame.tree, B.root = aq.root := by
    rw [walkInput_anchor hA hq]
    exact AC.anchor_root hF
  obtain ⟨hB, hBr⟩ := AC.beacon_spec (sp := sp) haq
  have hw := headWalk_extends aq (sp.slot q.time) q.heads q.heads
    (AC.splitCount sp A q.frame (sp.slot q.time) false) dq A.holds q.frame.tree.ncard
    (AC.beacon sp q.frame aq) aq.status hB
  have ha : (⟨(AC.beacon sp q.frame aq).root, aq.status⟩ : Node) = aq := by rw [hBr]
  rw [ha] at hw
  rw [(walk_head_eq hA hq).2.2]
  exact hxa.trans hw

open Classical in
/-- **The voter's domain set is viable on the line to a previous-slot block** with its line
stamped before the freeze, given a viable head of the whole frame above it: every frame block
has slot at most the current one, so a strict descendant of `B` is of the current slot. -/
theorem viable_voterDomainSet_of_witness {A : State sp.n} {Φ : Frame sp.n} {t : Time}
    (hAncSlot : ∀ X Y, Φ.Anc X Y → X = Y ∨ X.slot < Y.slot)
    (hslot : ∀ X ∈ Φ.tree, X.slot ≤ sp.slot t) {B : Beacon sp.n} (hBs : B.slot + 1 = sp.slot t)
    (hstamp : ∀ B' ∈ Φ.tree, Φ.Anc B' B →
      A.targetStamp ⟨B'.root, .pending⟩ <
        Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot t)))
    {W : Beacon sp.n} (hW : W ∈ Φ.tree) (hWv : W ∈ Φ.viableHeads) (hBW : Φ.Anc B W) :
    ∀ B' ∈ Φ.tree, Φ.Anc Φ.F B' → Φ.Anc B' B →
      B' ∈ Φ.viableTree (voterDomainSet sp A Φ t) := by
  intro B' hB' hFB' hB'B
  have hWS : W ∈ voterSet sp A Φ t := by
    refine voterSet_iff.mpr ⟨hW, ?_⟩
    rcases hAncSlot B W hBW with rfl | hlt
    · exact Or.inl (hstamp _ hW .refl)
    · have := hslot W hW
      exact Or.inr ⟨W, hW, by omega, .refl⟩
  have hv : B' ∈ Φ.viableTree (voterSet sp A Φ t) :=
    ⟨voterSet_iff.mpr ⟨hB', Or.inl (hstamp B' hB' hB'B)⟩, hFB', W, hWS, hWv, hB'B.trans hBW⟩
  rw [voterDomainSet_eq]
  split
  · rename_i h
    rw [h] at hv
    exact (Set.notMem_empty _ hv).elim
  · exact hv

end Consensus.EpbsGoldilocks

end
