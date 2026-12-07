module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ReadPoint
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockKeepStep
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Chain
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Locks
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.ConfirmationLocks

public section

/-! # Goldilocks AC: a lock floor that every lock function keeps

The floor form of the AC lock step. Fix a block `B₀` of the tree
that is its own viable ancestor, and a slot `j`. The floor of a lock set `L` is a lock `l ∈ L`
of slot `j` with expiry `≥ m` on a block `B ⪰ B₀` of the tree. Locks may move:
`live_locks` moves `l` to the viable ancestor of `B`, which is still `⪰ B₀`
(`anc_viableAncestor_of_floor`); `unlock` moves `l` to the `unlockTarget` of its block, which is
still `⪰ B₀` when `unlockTarget` keeps `B₀` (`anc_unlockTarget_of_floor`). Both keep the slot
and the expiry. So when `slot(t) ≤ m` (the floor lock is live) and `unlock` at the call's
view keeps `B₀` (or `slot(t) − 1 ≤ j`), every AC call keeps the floor
(`exists_step_locks_floor`), and the read point of a cast holds a live lock block `⪰ B₀`
(`exists_readPoint_liveLockBlocks_floor`). -/

namespace Consensus.Goldilocks.AC

/-- **`viable_ancestor` is monotone above a candidate.** In a well-formed frame, if `B₀` is its
own viable ancestor and `B₀ ⪯ B ∈ Φ.tree`, then `B₀ ⪯ viable_ancestor(Φ, B)`. -/
theorem anc_viableAncestor_of_floor {n : Nat} {FGP : Type} {Φ : Frm n FGP} (hΦ : FrameOK Φ)
    {B₀ B : Blk n FGP} (hB0 : B₀ ∈ Φ.tree) (hva0 : Φ.viableAncestor B₀ = B₀)
    (hB : B ∈ Φ.tree) (h : Φ.Anc B₀ B) : Φ.Anc B₀ (Φ.viableAncestor B) := by
  have hc := (viableAncestor_spec hΦ hB0).2.1
  rw [hva0] at hc
  exact (viableAncestor_spec hΦ hB).2.2 B₀ h hc

/-- `anc_viableAncestor_of_floor` for a candidate `B₀`: viable or at or below `F`. -/
theorem anc_viableAncestor_of_candidate {n : Nat} {FGP : Type} {Φ : Frm n FGP}
    (hΦ : FrameOK Φ) {B₀ B : Blk n FGP}
    (hc : B₀ ∈ Φ.viableTree Φ.tree ∨ Φ.Anc B₀ Φ.F) (hB : B ∈ Φ.tree)
    (h : Φ.Anc B₀ B) : Φ.Anc B₀ (Φ.viableAncestor B) :=
  (Frame.isViableAncestor_iff.mp (viableAncestor_spec hΦ hB)).2.2 B₀ h
    (hc.elim (fun hv => Frame.ancestorCandidate_iff.mpr (Or.inr hv))
      (Frame.ancestorCandidate_of_anc_finalized hΦ))

variable {FGP : Type} {sp : ACParams} {Φ : Frm sp.n FGP} {t : Time} {j m : Nat}
  {B₀ : Blk sp.n FGP} {ini : Fin sp.n → ACState sp.n}

/-- **`unlock_target` is monotone above a kept block.** In a well-formed frame, if
`unlockTarget(Φ, V, s, B₀) = B₀` and `B₀ ⪯ B ∈ Φ.tree`, then `B₀ ⪯ unlockTarget(Φ, V, s, B)`
(`B₀` is `Φ.F` or has fewer than half of the committee as opponents). -/
theorem anc_unlockTarget_of_floor (hΦ : FrameOK Φ) (V : View sp.n) (s : Int)
    {B : Blk sp.n FGP} (hB0 : B₀ ∈ Φ.tree) (hB : B ∈ Φ.tree) (h : Φ.Anc B₀ B)
    (hu : unlockTarget sp Φ V s B₀ = B₀) : Φ.Anc B₀ (unlockTarget sp Φ V s B) := by
  have key := unlockTarget_eq_F_or_few sp Φ V s B₀
  rw [hu] at key
  rcases key with rfl | hopp
  · exact hΦ.rooted.2 _ (unlockTarget_anc sp hΦ V s hB).1
  · exact anc_unlockTarget_of_few hΦ hB0 h hopp

private abbrev FloorWith (P : Bool → Prop) (Φ : Frm sp.n FGP) (B₀ : Blk sp.n FGP)
    (j m : Nat) (L : Set Lock) : Prop :=
  ∃ l ∈ L, l.slot = j ∧ P l.fast ∧ m ≤ l.expiry ∧
    ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B

section preservation
variable {P : Bool → Prop} (hΦ : FrameOK Φ) (hB0 : B₀ ∈ Φ.tree)
  (hva0 : Φ.viableAncestor B₀ = B₀) (hk : sp.slot t ≤ m)
include hΦ hB0 hva0 hk

private theorem floorWith_liveLocks {L : Set Lock} (h : FloorWith P Φ B₀ j m L) :
    FloorWith P Φ B₀ j m (liveLocks sp L Φ t) := by
  obtain ⟨l, hl, hj, hf, he, B, hB, hBr, hB0B⟩ := h
  exact ⟨_, ⟨l, hl, B, hB, hBr, hk.trans he, rfl⟩, hj, hf, he, _,
    (viableAncestor_anc hΦ hB).1, rfl, anc_viableAncestor_of_floor hΦ hB0 hva0 hB hB0B⟩

private theorem floorWith_addLocks {L : Set Lock} {s : Nat} {N : Set (Nat × Bool × Nat)}
    (h : FloorWith P Φ B₀ j m L) : FloorWith P Φ B₀ j m (addLocks sp L Φ t s N) := by
  obtain ⟨l, hl, h⟩ := h
  exact floorWith_liveLocks hΦ hB0 hva0 hk ⟨l, Set.subset_union_left hl, h⟩

private theorem floorWith_unlock {L : Set Lock} {s : Int} {V : View sp.n}
    (hu : s ≤ j ∨ unlockTarget sp Φ V s B₀ = B₀) (h : FloorWith P Φ B₀ j m L) :
    FloorWith P Φ B₀ j m (unlock sp L Φ t s V) := by
  obtain ⟨l, hl, hj, hf, he, B, hB, hBr, hB0B⟩ := floorWith_liveLocks hΦ hB0 hva0 hk h
  subst hj
  by_cases hs : (l.slot : Int) < s
  · have hu' := hu.resolve_left (by omega)
    exact ⟨⟨(unlockTarget sp Φ V s B).root, l.slot, l.fast, l.expiry⟩,
      ⟨l, hl, B, hB, hBr, by simp only [hs, ↓reduceIte]⟩, rfl, hf, he, _,
      (unlockTarget_anc sp hΦ V s hB).1, rfl, anc_unlockTarget_of_floor hΦ V s hB0 hB hB0B hu'⟩
  · exact ⟨l, ⟨l, hl, B, hB, hBr, by simp only [hs, ↓reduceIte]⟩, rfl, hf, he, B, hB, hBr, hB0B⟩

private theorem floorWith_optimisticConfirmation {A : ACState sp.n}
    (h : FloorWith P Φ B₀ j m A.locks) :
    FloorWith P Φ B₀ j m (optimisticConfirmation sp A Φ t).locks := by
  cases hsel : optimisticSelect sp A Φ t with
  | none => rwa [optimisticConfirmation_locks_of_none hsel]
  | some B =>
    rw [optimisticConfirmation_locks_of_some hsel]
    exact floorWith_addLocks hΦ hB0 hva0 hk h

private theorem floorWith_updateConfirmation {A : ACState sp.n} {s : Nat}
    (h : FloorWith P Φ B₀ j m A.locks) :
    FloorWith P Φ B₀ j m (updateConfirmation sp A Φ t s).locks := by
  rcases hC : getConfirmation sp A Φ s with _ | C
  · rwa [updateConfirmation_locks_of_none hC]
  · rw [updateConfirmation_locks_of_some hC]
    exact floorWith_addLocks hΦ hB0 hva0 hk h

variable (self : Fin sp.n)

private theorem floorWith_tryVote {A : ACState sp.n}
    (hu : (sp.slot t : Int) - 1 ≤ j ∨
      unlockTarget sp Φ (mergedVoteView sp A Φ (sp.slot t)) ((sp.slot t : Int) - 1) B₀ = B₀)
    (h : FloorWith P Φ B₀ j m A.locks) : FloorWith P Φ B₀ j m (tryVote sp self A Φ t).1.locks := by
  unfold tryVote
  dsimp only
  split_ifs <;> first
    | exact h
    | exact floorWith_unlock hΦ hB0 hva0 hk hu h
    | (apply floorWith_optimisticConfirmation hΦ hB0 hva0 hk
       rw [admitVote_locks_eq]
       exact floorWith_unlock hΦ hB0 hva0 hk hu h)
    | exact floorWith_optimisticConfirmation hΦ hB0 hva0 hk (by rwa [admitVote_locks_eq])

private theorem floorWith_receipt {A R : ACState sp.n} (he : R.locks = A.locks)
    (hu : (sp.slot t : Int) - 1 ≤ j ∨ unlockTarget sp Φ
      (mergedVoteView sp (optimisticConfirmation sp R Φ t) Φ (sp.slot t))
      ((sp.slot t : Int) - 1) B₀ = B₀)
    (h : FloorWith P Φ B₀ j m A.locks) :
    FloorWith P Φ B₀ j m (tryVote sp self (optimisticConfirmation sp R Φ t) Φ t).1.locks :=
  floorWith_tryVote hΦ hB0 hva0 hk self hu
    (floorWith_optimisticConfirmation hΦ hB0 hva0 hk (he.symm ▸ h))

private theorem floorWith_acOnTick {A : ACState sp.n}
    (hu : (sp.slot t : Int) - 1 ≤ j ∨
      unlockTarget sp Φ (mergedVoteView sp A Φ (sp.slot t)) ((sp.slot t : Int) - 1) B₀ = B₀)
    (h : FloorWith P Φ B₀ j m A.locks) : FloorWith P Φ B₀ j m (acOnTick sp self A Φ t).1.locks := by
  have hv := floorWith_tryVote hΦ hB0 hva0 hk self hu h
  rw [acOnTick_state_eq_phases]
  dsimp only
  split_ifs <;> first
    | exact h
    | exact hv
    | exact floorWith_updateConfirmation hΦ hB0 hva0 hk h
    | exact floorWith_updateConfirmation hΦ hB0 hva0 hk hv

end preservation

/-- An AC call preserves the floor with any predicate on the carried lock's fast bit. -/
theorem exists_step_locks_floorWith (P : Bool → Prop) (self : Fin sp.n)
    {A : ACState sp.n} (c : (goldilocksAC sp FGP).Call) (hΦ : FrameOK Φ) (ht : 0 ≤ t)
    (hB0 : B₀ ∈ Φ.tree) (hva0 : Φ.viableAncestor B₀ = B₀) (hk : sp.slot t ≤ m)
    (hu : (sp.slot t : Int) - 1 ≤ j ∨
      unlockTarget sp Φ (unlockView A Φ t c) ((sp.slot t : Int) - 1) B₀ = B₀)
    (h : ∃ l ∈ A.locks, l.slot = j ∧ P l.fast ∧ m ≤ l.expiry ∧
      ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B) :
    ∃ l ∈ ((goldilocksAC sp FGP).step self A Φ t c).1.locks, l.slot = j ∧ P l.fast ∧
      m ≤ l.expiry ∧ ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B := by
  cases c with
  | tick =>
    rw [unlockView_tick] at hu
    exact floorWith_acOnTick hΦ hB0 hva0 hk self hu h
  | proposal =>
    change FloorWith P Φ B₀ j m (acProposal sp A Φ t).1.locks
    simpa only [acProposal_state] using h
  | toFG =>
    have he : ((goldilocksAC sp FGP).step self A Φ t .toFG).1.locks = A.locks :=
      acToFG_locks_eq A
    rwa [he]
  | message v =>
    rw [unlockView_message] at hu
    exact floorWith_receipt hΦ hB0 hva0 hk self (admitVote_locks_eq A t v) hu h
  | block C =>
    rw [unlockView_block] at hu
    exact floorWith_receipt hΦ hB0 hva0 hk self (blockReceipt_locks A t C) hu h
  | restart =>
    have he : ((goldilocksAC sp FGP).step self A Φ t .restart).1.locks = A.locks :=
      ((restart_state sp) FGP self A Φ t hΦ ht).2.1
    rwa [he]

/-- The floor grows with the lock set. -/
theorem floor_mono {L L' : Set Lock} (hL : L ⊆ L')
    (h : ∃ l ∈ L, l.slot = j ∧ m ≤ l.expiry ∧ ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B) :
    ∃ l ∈ L', l.slot = j ∧ m ≤ l.expiry ∧ ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B := by
  obtain ⟨l, hl, hj⟩ := h
  exact ⟨l, hL hl, hj⟩

/-- `live_locks` keeps the floor (the lock moves to its viable ancestor, still `⪰ B₀`). -/
theorem floor_liveLocks {L : Set Lock} (hΦ : FrameOK Φ) (hB0 : B₀ ∈ Φ.tree)
    (hva0 : Φ.viableAncestor B₀ = B₀) (hk : sp.slot t ≤ m)
    (h : ∃ l ∈ L, l.slot = j ∧ m ≤ l.expiry ∧ ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B) :
    ∃ l ∈ liveLocks sp L Φ t, l.slot = j ∧ m ≤ l.expiry ∧
      ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B := by
  simpa only [FloorWith, true_and] using floorWith_liveLocks (P := fun _ => True) hΦ hB0 hva0 hk
    (by simpa only [FloorWith, true_and] using h)

/-- `add_locks` keeps the floor. -/
theorem floor_addLocks {L : Set Lock} {s : Nat} {N : Set (Nat × Bool × Nat)} (hΦ : FrameOK Φ)
    (hB0 : B₀ ∈ Φ.tree) (hva0 : Φ.viableAncestor B₀ = B₀) (hk : sp.slot t ≤ m)
    (h : ∃ l ∈ L, l.slot = j ∧ m ≤ l.expiry ∧ ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B) :
    ∃ l ∈ addLocks sp L Φ t s N, l.slot = j ∧ m ≤ l.expiry ∧
      ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B := by
  simpa only [FloorWith, true_and] using floorWith_addLocks (P := fun _ => True) (s := s)
    (N := N) hΦ hB0 hva0 hk (by simpa only [FloorWith, true_and] using h)

/-- `unlock` against the slot-`s` votes of `V` keeps the floor when `s ≤ j` or the unlock
target of `B₀` is `B₀`. -/
theorem floor_unlock {L : Set Lock} {s : Int} {V : View sp.n} (hΦ : FrameOK Φ)
    (hB0 : B₀ ∈ Φ.tree) (hva0 : Φ.viableAncestor B₀ = B₀) (hk : sp.slot t ≤ m)
    (hu : s ≤ j ∨ unlockTarget sp Φ V s B₀ = B₀)
    (h : ∃ l ∈ L, l.slot = j ∧ m ≤ l.expiry ∧ ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B) :
    ∃ l ∈ unlock sp L Φ t s V, l.slot = j ∧ m ≤ l.expiry ∧
      ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B := by
  simpa only [FloorWith, true_and] using floorWith_unlock (P := fun _ => True) hΦ hB0 hva0 hk hu
    (by simpa only [FloorWith, true_and] using h)

/-- The optimistic confirmation keeps the floor. -/
theorem floor_optimisticConfirmation {A : ACState sp.n} (hΦ : FrameOK Φ) (hB0 : B₀ ∈ Φ.tree)
    (hva0 : Φ.viableAncestor B₀ = B₀) (hk : sp.slot t ≤ m)
    (h : ∃ l ∈ A.locks, l.slot = j ∧ m ≤ l.expiry ∧
      ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B) :
    ∃ l ∈ (optimisticConfirmation sp A Φ t).locks, l.slot = j ∧ m ≤ l.expiry ∧
      ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B := by
  simpa only [FloorWith, true_and] using floorWith_optimisticConfirmation (P := fun _ => True)
    hΦ hB0 hva0 hk (by simpa only [FloorWith, true_and] using h)

/-- The confirmation update keeps the floor. -/
theorem floor_updateConfirmation {A : ACState sp.n} {s : Nat} (hΦ : FrameOK Φ)
    (hB0 : B₀ ∈ Φ.tree) (hva0 : Φ.viableAncestor B₀ = B₀) (hk : sp.slot t ≤ m)
    (h : ∃ l ∈ A.locks, l.slot = j ∧ m ≤ l.expiry ∧
      ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B) :
    ∃ l ∈ (updateConfirmation sp A Φ t s).locks, l.slot = j ∧ m ≤ l.expiry ∧
      ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B := by
  simpa only [FloorWith, true_and] using floorWith_updateConfirmation (P := fun _ => True)
    (s := s) hΦ hB0 hva0 hk (by simpa only [FloorWith, true_and] using h)

/-- `try_vote` keeps the floor when `unlock` at the merged vote view of its input keeps `B₀`. -/
theorem floor_tryVote (self : Fin sp.n) {A : ACState sp.n} (hΦ : FrameOK Φ)
    (hB0 : B₀ ∈ Φ.tree) (hva0 : Φ.viableAncestor B₀ = B₀) (hk : sp.slot t ≤ m)
    (hu : (sp.slot t : Int) - 1 ≤ j ∨
      unlockTarget sp Φ (mergedVoteView sp A Φ (sp.slot t)) ((sp.slot t : Int) - 1) B₀ = B₀)
    (h : ∃ l ∈ A.locks, l.slot = j ∧ m ≤ l.expiry ∧
      ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B) :
    ∃ l ∈ (tryVote sp self A Φ t).1.locks, l.slot = j ∧ m ≤ l.expiry ∧
      ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B := by
  simpa only [FloorWith, true_and] using floorWith_tryVote (P := fun _ => True) hΦ hB0 hva0 hk
    self hu (by simpa only [FloorWith, true_and] using h)

/-- `ac_on_message` keeps the floor (the view of the state after the admission). -/
theorem floor_acOnMessage (self : Fin sp.n) {A : ACState sp.n} (v : Vote sp.n)
    (hΦ : FrameOK Φ) (hB0 : B₀ ∈ Φ.tree) (hva0 : Φ.viableAncestor B₀ = B₀)
    (hk : sp.slot t ≤ m)
    (hu : (sp.slot t : Int) - 1 ≤ j ∨ unlockTarget sp Φ
      (mergedVoteView sp (optimisticConfirmation sp (admitVote sp A t v) Φ t) Φ (sp.slot t))
      ((sp.slot t : Int) - 1) B₀ = B₀)
    (h : ∃ l ∈ A.locks, l.slot = j ∧ m ≤ l.expiry ∧
      ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B) :
    ∃ l ∈ (acOnMessage sp self A Φ t v).1.locks, l.slot = j ∧ m ≤ l.expiry ∧
      ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B := by
  simpa only [acOnMessage, FloorWith, true_and] using
    floorWith_receipt (P := fun _ => True) hΦ hB0 hva0 hk
    self (admitVote_locks_eq A t v) hu (by simpa only [FloorWith, true_and] using h)

/-- `ac_on_block` keeps the floor (the view of the state after the block receipt). -/
theorem floor_acOnBlock (self : Fin sp.n) {A : ACState sp.n} (C : Blk sp.n FGP)
    (hΦ : FrameOK Φ) (hB0 : B₀ ∈ Φ.tree) (hva0 : Φ.viableAncestor B₀ = B₀)
    (hk : sp.slot t ≤ m)
    (hu : (sp.slot t : Int) - 1 ≤ j ∨ unlockTarget sp Φ
      (mergedVoteView sp (optimisticConfirmation sp (blockReceipt sp A t C) Φ t) Φ (sp.slot t))
      ((sp.slot t : Int) - 1) B₀ = B₀)
    (h : ∃ l ∈ A.locks, l.slot = j ∧ m ≤ l.expiry ∧
      ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B) :
    ∃ l ∈ (acOnBlock sp self A Φ t C).1.locks, l.slot = j ∧ m ≤ l.expiry ∧
      ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B := by
  simpa only [acOnBlock, FloorWith, true_and] using
    floorWith_receipt (P := fun _ => True) hΦ hB0 hva0 hk
    self (blockReceipt_locks A t C) hu (by simpa only [FloorWith, true_and] using h)

/-- `ac_on_tick` keeps the floor (the view of the state before the call). -/
theorem floor_acOnTick (self : Fin sp.n) {A : ACState sp.n} (hΦ : FrameOK Φ)
    (hB0 : B₀ ∈ Φ.tree) (hva0 : Φ.viableAncestor B₀ = B₀) (hk : sp.slot t ≤ m)
    (hu : (sp.slot t : Int) - 1 ≤ j ∨
      unlockTarget sp Φ (mergedVoteView sp A Φ (sp.slot t)) ((sp.slot t : Int) - 1) B₀ = B₀)
    (h : ∃ l ∈ A.locks, l.slot = j ∧ m ≤ l.expiry ∧
      ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B) :
    ∃ l ∈ (acOnTick sp self A Φ t).1.locks, l.slot = j ∧ m ≤ l.expiry ∧
      ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B := by
  simpa only [FloorWith, true_and] using floorWith_acOnTick (P := fun _ => True) hΦ hB0 hva0 hk
    self hu (by simpa only [FloorWith, true_and] using h)

/-- `ac_proposal` keeps the floor by leaving the stored state unchanged; its unlock is
confined to the working copy used for the parent and anchor. -/
theorem floor_acProposal {A : ACState sp.n}
    (h : ∃ l ∈ A.locks, l.slot = j ∧ m ≤ l.expiry ∧
      ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B) :
    ∃ l ∈ (acProposal sp A Φ t).1.locks, l.slot = j ∧ m ≤ l.expiry ∧
      ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B := by
  simpa only [acProposal_state] using h

/-- **The floor lemma of an AC call.** A call of the AC at time `t ≥ 0` with a well-formed frame
`Φ` keeps the floor: if `A.locks` holds a lock of slot `j` and expiry `≥ m` on a block `⪰ B₀`
of the tree, with
`B₀ ∈ Φ.tree` its own viable ancestor, `slot(t) ≤ m`, and `unlock` at the call's view
keeping `B₀` (or `slot(t) − 1 ≤ j`), then the new locks hold a lock of slot `j` on a block
`⪰ B₀` of the tree (the moved lock), which keeps its expiry `≥ m`. -/
theorem exists_step_locks_floor (self : Fin sp.n)
    {A : ACState sp.n} (c : (goldilocksAC sp FGP).Call) (hΦ : FrameOK Φ) (ht : 0 ≤ t)
    (hB0 : B₀ ∈ Φ.tree) (hva0 : Φ.viableAncestor B₀ = B₀) (hk : sp.slot t ≤ m)
    (hu : (sp.slot t : Int) - 1 ≤ j ∨
      unlockTarget sp Φ (unlockView A Φ t c) ((sp.slot t : Int) - 1) B₀ = B₀)
    (h : ∃ l ∈ A.locks, l.slot = j ∧ m ≤ l.expiry ∧
      ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B) :
    ∃ l ∈ ((goldilocksAC sp FGP).step self A Φ t c).1.locks, l.slot = j ∧ m ≤ l.expiry ∧
      ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B := by
  simpa only [true_and] using exists_step_locks_floorWith (fun _ => True) self c hΦ ht hB0 hva0 hk
    hu (by simpa only [true_and] using h)

/-- **The fast floor lemma of an AC call**: `exists_step_locks_floor` with the fast bit kept. -/
theorem exists_step_locks_fastFloor (self : Fin sp.n)
    {A : ACState sp.n} (c : (goldilocksAC sp FGP).Call) (hΦ : FrameOK Φ) (ht : 0 ≤ t)
    (hB0 : B₀ ∈ Φ.tree) (hva0 : Φ.viableAncestor B₀ = B₀) (hk : sp.slot t ≤ m)
    (hu : (sp.slot t : Int) - 1 ≤ j ∨
      unlockTarget sp Φ (unlockView A Φ t c) ((sp.slot t : Int) - 1) B₀ = B₀)
    (h : ∃ l ∈ A.locks, l.slot = j ∧ l.fast = true ∧ m ≤ l.expiry ∧
      ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B) :
    ∃ l ∈ ((goldilocksAC sp FGP).step self A Φ t c).1.locks, l.slot = j ∧ l.fast = true ∧
      m ≤ l.expiry ∧ ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B :=
  exists_step_locks_floorWith (· = true) self c hΦ ht hB0 hva0 hk hu h

/-! ## The read point of a cast -/

section readPoint
variable {H : Set (Fin sp.n)} {U : Set (Blk sp.n FGP)}
  {tr : GTrace sp FGP}

/-- `try_vote` keeps the floor in its read point. -/
private theorem floor_tryVote_readPoint {x : Fin sp.n} {P : ACState sp.n} {e : Em sp FGP}
    (he : e ∈ (tryVote sp x P Φ t).2) (hΦ : FrameOK Φ) (hB0 : B₀ ∈ Φ.tree)
    (hva0 : Φ.viableAncestor B₀ = B₀) (hk : sp.slot t ≤ m)
    (hu : (sp.slot t : Int) - 1 ≤ j ∨
      unlockTarget sp Φ (mergedVoteView sp P Φ (sp.slot t)) ((sp.slot t : Int) - 1) B₀ = B₀)
    (h : ∃ l ∈ P.locks, l.slot = j ∧ m ≤ l.expiry ∧
      ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B) :
    ∃ l ∈ e.readPoint.locks, l.slot = j ∧ m ≤ l.expiry ∧
      ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B := by
  rw [tryVote_readPoint_locks_eq he]
  split_ifs
  · exact floor_unlock hΦ hB0 hva0 hk hu h
  · exact h

/-- **The floor is in the read point of a cast.** -/
theorem floor_readPoint_locks (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)}
    {e : Em sp FGP} (hc : CastAt tr y i ℓ e) (hB0 : B₀ ∈ ℓ.frame.tree)
    (hva0 : ℓ.frame.viableAncestor B₀ = B₀) (hk : sp.slot (tr.time i) ≤ m)
    (hu : (sp.slot (tr.time i) : Int) - 1 ≤ j ∨
      unlockTarget sp ℓ.frame (unlockView (tr.state y i) ℓ.frame (tr.time i) ℓ.call)
        ((sp.slot (tr.time i) : Int) - 1) B₀ = B₀)
    (h : ∃ l ∈ (tr.state y i).locks, l.slot = j ∧ m ≤ l.expiry ∧
      ∃ B ∈ ℓ.frame.tree, B.root = l.block ∧ ℓ.frame.Anc B₀ B) :
    ∃ l ∈ e.readPoint.locks, l.slot = j ∧ m ≤ l.expiry ∧
      ∃ B ∈ ℓ.frame.tree, B.root = l.block ∧ ℓ.frame.Anc B₀ B := by
  obtain ⟨hc, he⟩ := hc
  have hΦ := (frameIn_of_callAt hr hy hc).1
  have hx := hr.exec i ℓ hc.2 (hc.1 ▸ hy)
  rw [hc.1] at hx
  have he' : e ∈ ((goldilocksAC sp FGP).step y (tr.state y i) ℓ.frame (tr.time i)
      ℓ.call).2 := by
    rw [hx]
    exact he
  clear hx he
  cases hcall : ℓ.call with
  | tick =>
    rw [hcall] at he' hu
    rw [unlockView_tick] at hu
    change e ∈ (acOnTick sp y _ ℓ.frame _).2 at he'
    unfold acOnTick at he'
    dsimp only at he'
    split_ifs at he' <;>
      first
      | exact floor_tryVote_readPoint he' hΦ hB0 hva0 hk hu h
      | simp at he'
  | proposal =>
    rw [hcall] at he'
    simp [ACInterface.step] at he'
  | toFG =>
    rw [hcall] at he'
    simp [ACInterface.step] at he'
  | message m =>
    rw [hcall] at he' hu
    rw [unlockView_message] at hu
    refine floor_tryVote_readPoint he' hΦ hB0 hva0 hk hu
      (floor_optimisticConfirmation hΦ hB0 hva0 hk ?_)
    rw [admitVote_locks_eq]
    exact h
  | block C =>
    rw [hcall] at he' hu
    rw [unlockView_block] at hu
    refine floor_tryVote_readPoint he' hΦ hB0 hva0 hk hu
      (floor_optimisticConfirmation hΦ hB0 hva0 hk ?_)
    rw [blockReceipt_locks]
    exact h
  | restart =>
    rw [hcall] at he'
    change e ∈ (acRestart sp y _ ℓ.frame (tr.time i)).2 at he'
    rw [((restart_state sp) FGP y _ ℓ.frame (tr.time i) hΦ (hr.time_nonneg i)).1] at he'
    simp at he'

/-- **The read point of a cast holds a live lock block `⪰ B₀`.** -/
theorem exists_readPoint_liveLockBlocks_floor
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP} (hc : CastAt tr y i ℓ e)
    (hB0 : B₀ ∈ ℓ.frame.tree) (hva0 : ℓ.frame.viableAncestor B₀ = B₀)
    (hk : sp.slot (tr.time i) ≤ m)
    (hu : (sp.slot (tr.time i) : Int) - 1 ≤ j ∨
      unlockTarget sp ℓ.frame (unlockView (tr.state y i) ℓ.frame (tr.time i) ℓ.call)
        ((sp.slot (tr.time i) : Int) - 1) B₀ = B₀)
    (h : ∃ l ∈ (tr.state y i).locks, l.slot = j ∧ m ≤ l.expiry ∧
      ∃ B ∈ ℓ.frame.tree, B.root = l.block ∧ ℓ.frame.Anc B₀ B) :
    ∃ C ∈ liveLockBlocks sp e.readPoint.locks ℓ.frame (tr.time i), ℓ.frame.Anc B₀ C := by
  have hΦ := (frameIn_of_callAt hr hy hc.1).1
  obtain ⟨l, hl, -, -, B, hB, hBr, hB0B⟩ := floor_liveLocks hΦ hB0 hva0 hk
    (floor_readPoint_locks hr hy hc hB0 hva0 hk hu h)
  exact ⟨B, ⟨hB, l, hl, hBr.symm⟩, hB0B⟩

end readPoint

end Consensus.Goldilocks.AC

end
