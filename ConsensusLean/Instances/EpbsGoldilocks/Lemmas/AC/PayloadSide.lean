module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WalkStable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree

/-! # A payload message of a current-slot block leaves the head quiet: the side conditions

At a node with the lock-slot bound `LockSlot s` at a time of slot `s`, for a held block `X` of
slot `s`, no lock target, no unlocked lock target and no walk head extends `⟨X, FULL⟩`, and every
frame block with `X`'s root has slot at least `s`. These are the hypotheses `hX`, `hz`, `hzU` and
`hH` of `AC.settled_payload_quiet`, read at the node's erased AC state and frame. A refined node
named below `s` cannot extend the FULL child of a slot-`s` block, and the walk refines only the
anchor and blocks of a slot below the current one. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

namespace AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams}

/-- The erased tree of a node with the bound, as the call-level setting of `SlotOk`. -/
private theorem erased_setting' {c : Nat} {nd : Goldilocks.NodeState (epbsAC sp)}
    (hn : NodeChain nd) (h : LockSlot c nd) :
    (eraseFrame (Goldilocks.Node.frame nd)).tree ⊆ eraseBlock '' nd.fg.tree ∧
    Set.InjOn (fun B : Beacon sp.n => B.root) (eraseBlock '' nd.fg.tree) ∧
    (∀ X ∈ eraseBlock '' nd.fg.tree, X.slot ≤ c) ∧
    (eraseFrame (Goldilocks.Node.frame nd)).F ∈ (eraseFrame (Goldilocks.Node.frame nd)).tree ∧
    ∀ l ∈ nd.ac.locks, SlotOk (eraseBlock '' nd.fg.tree) c l := by
  obtain ⟨hr, -, -, -⟩ := nodeChain_iff.mp hn
  obtain ⟨hT, hL⟩ := lockSlot_iff.mp h
  have hcoh := (Store.accepted_tree _ _ _ nd.fg hr).2.1
  refine ⟨?_, ?_, ?_, erase_F_mem hr, fun l hl =>
    slotOk_iff.mpr ⟨(hL l hl).1, refinedBelow_iff.mpr fun hp => ?_⟩⟩
  · rintro _ ⟨X, hX, rfl⟩
    exact ⟨X, hX.1, rfl⟩
  · rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ he
    rw [hcoh.1 hX hY he]
  · rintro _ ⟨X, hX, rfl⟩
    exact hT X hX
  · obtain ⟨X, hX, hr', hs⟩ := (hL l hl).2 hp
    exact ⟨eraseBlock X, ⟨X, hX, rfl⟩, hr', hs⟩

/-- A node named below `c` does not extend the FULL child of a block of slot `c`; nor does a
PENDING node with a block of slot at most `c`. -/
theorem not_extends_full_of_refinedBelow {Φ : Frame sp.n} {T : Set (Beacon sp.n)} {c : Nat}
    (hsub : Φ.tree ⊆ T) (hRT : Set.InjOn (fun B : Beacon sp.n => B.root) T)
    (hTc : ∀ X ∈ T, X.slot ≤ c) {X : Beacon sp.n} (hX : X ∈ T) (hXc : X.slot = c)
    {y : Node} (hy : RefinedBelow T c y) : ¬ Extends Φ ⟨X.root, .full⟩ y := by
  intro h
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨z, he, -⟩
  · obtain ⟨Y, hY, hYy, hYc⟩ := refinedBelow_iff.mp hy (by simp)
    obtain rfl := hRT hY hX hYy
    omega
  · obtain ⟨B₀, hB₀, hB₀r, -⟩ := he
    obtain rfl := hRT (hsub hB₀) hX hB₀r
    obtain ⟨B, hB, hBy, hXB⟩ :=
      slot_lt_of_extends_refined (hRT.mono hsub) h (by simp) hB₀ rfl
    rcases hXB with hlt | ⟨hle, hyp⟩
    · exact absurd (hTc B (hsub hB)) (by omega)
    · obtain ⟨Y, hY, hYy, hYc⟩ := refinedBelow_iff.mp hy hyp
      obtain rfl := hRT (hsub hB) hY (hBy.trans hYy.symm)
      omega

/-- The status chooser refines only blocks below the slot. -/
private theorem chooseStatus_slot {Φ : Frame sp.n} {a : Node} {slot : Nat} {B : Beacon sp.n}
    {heads : Declaration sp.n Node} {ptc : PtcCount sp.n} {viable : Node → Prop}
    {signed : Envelope sp.n → Prop} {digest : Nat → Nat} {votes : Declaration sp.n Node}
    (h : chooseStatus Φ a slot B heads ptc viable signed digest votes ≠ .pending) :
    B.slot < slot := by
  by_contra hs
  exact h (by unfold chooseStatus; exact ite_eq_left_of_eq_true _ _ (eq_true (Nat.le_of_not_lt hs)))

/-- **The walk refines only its start and blocks below the slot.** -/
theorem headWalk_refinedBelow {Φ : Frame sp.n} {T : Set (Beacon sp.n)} {c : Nat}
    (hsub : Φ.tree ⊆ T) {a : Node} {heads : Declaration sp.n Node}
    {ptc : Beacon sp.n → PtcCount sp.n} {votes : Declaration sp.n Node} {dom : Node → Prop}
    {signed : Envelope sp.n → Prop} {digest : Nat → Nat} :
    ∀ fuel (B : Beacon sp.n) (initial : Status), B ∈ T →
      RefinedBelow T c ⟨B.root, initial⟩ →
      RefinedBelow T c (headWalk Φ a c heads ptc votes dom signed digest fuel B initial) := by
  intro fuel B initial hB hi
  have here : RefinedBelow T c ⟨B.root, if initial = .pending then
      chooseStatus Φ a c B heads (ptc B) dom signed digest votes else initial⟩ := by
    rw [refinedBelow_iff]
    intro hp
    by_cases h : initial = .pending
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)] at hp
      exact ⟨B, hB, rfl, chooseStatus_slot (a := a) (heads := heads) hp⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h)] at hp ⊢
      exact refinedBelow_iff.mp hi hp
  induction fuel generalizing B initial with
  | zero => exact here
  | succ k ih =>
    have hnext : ∀ C, C ∈ Φ.tree → RefinedBelow T c
        (headWalk Φ a c heads ptc votes dom signed digest k C .pending) := fun C hC =>
      ih C .pending (hsub hC) (refinedBelow_iff.mpr fun hp => (hp rfl).elim) (by
        rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        exact refinedBelow_iff.mpr fun hp =>
          ⟨C, hsub hC, rfl, chooseStatus_slot (a := a) (heads := heads) hp⟩)
    unfold headWalk
    dsimp only
    generalize (if initial = .pending then
      chooseStatus Φ a c B heads (ptc B) dom signed digest votes else initial) = st at here ⊢
    split
    · rename_i h2
      exact hnext _ h2.choose_spec.1.1
    · exact here

variable {s : Nat} {nd : Goldilocks.NodeState (epbsAC sp)} {t : Time}

/-- **The side conditions of a quiet payload message of a current-slot block.** At a node with
the lock-slot bound `LockSlot s` at a time of slot `s`, for a held block `X` of slot `s`: every
frame block with `X`'s root has slot at least `s` (`hX`); no lock target (`hz`), no unlocked lock
target (`hzU`) and no walk head (`hH`) extends `⟨X, FULL⟩`. -/
theorem payload_side_conditions (hn : NodeChain nd) (hls : LockSlot s nd)
    (hs : sp.slot t = s) {X} (hX : X ∈ nd.fg.tree) (hXs : X.slot = s) :
    let Φ := eraseFrame (Goldilocks.Node.frame nd)
    let A := eraseState nd.ac
    (∀ C ∈ Φ.tree, C.root = X.root → sp.slot t ≤ C.slot) ∧
    (∀ l ∈ A.locks, ¬ Extends Φ ⟨X.root, .full⟩ l.target) ∧
    (∀ l ∈ (unlock sp A Φ t (views sp A Φ t false) (sp.slot t - 1)).locks,
      ¬ Extends Φ ⟨X.root, .full⟩ l.target) ∧
    (∀ C ∈ Φ.tree, C.root = X.root → ¬ Extends Φ ⟨C.root, .full⟩ (walk sp A Φ t false).2.1) := by
  intro Φ A
  obtain ⟨hsub, hRT, hTc, hFt, hA⟩ := erased_setting' hn hls
  subst hs
  have hXT : eraseBlock X ∈ eraseBlock '' nd.fg.tree := ⟨X, hX, rfl⟩
  have hXc : (eraseBlock X).slot = sp.slot t := hXs
  have key := fun {y : Node} (hy : RefinedBelow (eraseBlock '' nd.fg.tree) (sp.slot t) y) =>
    not_extends_full_of_refinedBelow (Φ := Φ) hsub hRT hTc hXT hXc hy
  have hCX : ∀ C ∈ Φ.tree, C.root = X.root → C = eraseBlock X := fun C hC hr =>
    hRT (hsub hC) hXT hr
  have hU : ∀ l ∈ (unlock sp A Φ t (views sp A Φ t false) (sp.slot t - 1)).locks,
      SlotOk (eraseBlock '' nd.fg.tree) (sp.slot t) l := fun l hl =>
    unlock_slotOk hsub hRT hTc hFt hA hl
  refine ⟨fun C hC hr => (hCX C hC hr ▸ hXc).ge, fun l hl => key (slotOk_iff.mp (hA l hl)).2,
    fun l hl => key (slotOk_iff.mp (hU l hl)).2, fun C hC hr => ?_⟩
  rw [hr]
  apply key
  obtain ⟨B, hB, hBr⟩ := anchor_root (sp := sp)
    (A := unlock sp A Φ t (views sp A Φ t false) (sp.slot t - 1)) (t := t) hFt
  unfold walk
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine headWalk_refinedBelow hsub _ _ _ (hsub (beacon_mem_of_F hFt _)) ?_
  rw [beacon_of_root sp (fun _ h₁ _ h₂ he => hRT (hsub h₁) (hsub h₂) he) hB hBr, hBr]
  exact anchor_refinedBelow hsub hRT hTc hU

end AC

end Consensus.EpbsGoldilocks

end
