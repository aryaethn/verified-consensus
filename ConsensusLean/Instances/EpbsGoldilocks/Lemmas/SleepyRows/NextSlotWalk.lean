module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.VoterDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.MajorityThrough
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain

/-! # The next-slot voter's walk stays above a held proposal

Piece (4) of the proposal-shaped next-slot carry (piece (5), the emitted HEAD, is
`AC.tryHead_target_of_walk` in `Healing.Compat.Carry`). The recorded cast walk's head is at or
above `x` when its anchor is comparable with `x` (`walk_extends_of_comparable`): from an anchor
below `x` the majority carries the walk through `x` (`walk_through_of_majority`); from an anchor
at or above `x` every walk head extends the anchor. The voter's restricted domain set is viable
on the line to a previous-slot block `B` stamped before the freeze as soon as the whole frame has
a viable head above `B` (`viable_voterDomainSet_of_witness`): that head is `B` itself, or of the
current slot, so it is in the restricted set either way. The recorded anchor is comparable with
`x` when every unexpired rooted lock of the walk input is (`walk_anchor_comparable`): unlocking
and the live projection only move targets down. -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams ETime)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

open Classical in
/-- **The emitted HEAD is at or above a ready node below the walk head**, for any node `x` above
the frame root (Carry's `AC.tryHead_target_of_walk` is the PENDING-node case). -/
theorem tryHead_target_of_walk_le (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (hF : Φ.F ∈ Φ.tree) {x : Node}
    (hFx : Extends Φ ⟨Φ.F.root, .pending⟩ x) (hH : Extends Φ x (walk sp A Φ t false).2.1)
    (hReady : ∀ C ∈ Φ.tree, Extends Φ ⟨C.root, .full⟩ x →
      ReadyPayload C A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
        (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id)
    (hxe : x.status = .empty → ∃ a d,
      (walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) ∧ d x)
    (self : Fin sp.n) :
    ∀ e ∈ (tryHead sp A Φ t self).2, ∀ a, e.msg = .head a → Extends Φ x a.target := by
  unfold tryHead
  dsimp only
  split
  · intro e he; exact (List.not_mem_nil he).elim
  generalize walk sp A Φ t false = w at hH hxe ⊢
  obtain ⟨U, H, d⟩ := w
  dsimp only at hH hxe ⊢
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
  have hxr := root_of_extends ⟨Φ.F, hF, rfl⟩ hFx
  refine extends_relabel hRoot hxr ?_ (hx.trans (extends_present (root_of_extends hxr hx) _))
    fun h => h.1
  intro hP hr hxs
  obtain ⟨a', d', hq, hd⟩ := hxe hxs
  refine hP.2 ⟨a', d', hq, Or.inl ?_⟩
  have hxeq : x = ⟨x.root, .empty⟩ := by rw [← hxs]
  rw [hxeq, hr] at hd
  exact hd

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

/-- **The anchor after an unlock is comparable with `b`** when every unexpired lock of the state,
rooted in the frame, is: the anchor is the root or a live target of the unlocked state, below an
unlocked target, below a live target of the state, below one of its locks. -/
theorem anchor_unlock_comparable {A : State sp.n} {Φ : Frame sp.n} {t : Time}
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) {b : Node}
    (hFb : Extends Φ ⟨Φ.F.root, .pending⟩ b)
    (h : ∀ l ∈ A.locks, sp.slot t ≤ l.expiry → (∃ B ∈ Φ.tree, B.root = l.target.root) →
      Extends Φ b l.target ∨ Extends Φ l.target b)
    (V : Declaration sp.n Node) (batch : Nat) :
    Extends Φ b (AC.anchor sp (AC.unlock sp A Φ t V batch) Φ t) ∨
      Extends Φ (AC.anchor sp (AC.unlock sp A Φ t V batch) Φ t) b := by
  refine AC.anchor_comparable hFb fun l hl => ?_
  obtain ⟨l₀, h₀, -, -, -, -, -, -, hx⟩ := AC.mem_live hl
  obtain ⟨l₁, h₁, hl₀⟩ := AC.unlock_target h₀
  have hc₁ := AC.live_comparable hRoot h h₁
  rcases hl₀ with hF | h₀₁
  · rw [hF] at hx
    exact Or.inr (hx.trans hFb)
  · exact comparable_of_extends hRoot (comparable_of_extends hRoot hc₁ h₀₁) hx

/-- **The recorded cast anchor is comparable with `b`** (`anchor_unlock_comparable` at the walk
input). -/
theorem walk_anchor_comparable {q : Tally sp.n} {A : State sp.n} (hA : WalkInput sp q false A)
    {aq : Node} {dq : Node → Prop} (hq : q.walkDomain = some (aq, dq))
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) q.frame.tree) {b : Node}
    (hFb : Extends q.frame ⟨q.frame.F.root, .pending⟩ b)
    (h : ∀ l ∈ A.locks, sp.slot q.time ≤ l.expiry → (∃ B ∈ q.frame.tree, B.root = l.target.root) →
      Extends q.frame b l.target ∨ Extends q.frame l.target b) :
    Extends q.frame aq b ∨ Extends q.frame b aq := by
  rw [walkInput_anchor hA hq]
  exact (anchor_unlock_comparable hRoot hFb h _ _).symm

end Consensus.EpbsGoldilocks

end
