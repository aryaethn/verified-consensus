module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # An honest HEAD's target block is of its slot or earlier, PENDING in its own slot

`BlockSlots`: every AC block entry of a node is of a slot at most the slot of its stamp. A block
enters only through the AC block call of an accepted item, stamped at the node's clock, and an
item of a later slot is ignored on receipt (`Family.futureSlot`); erasure keeps the slot. So the
target block of an honest cast, held by the caster at the cast, is of the cast's slot or earlier.
-/

public section

namespace Consensus.EpbsGoldilocks

open Model Family Wire

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- `slot` is monotone up to a nonnegative time; before time `0` it is `0`. -/
private theorem slot_le_of_le (sp : Goldilocks.AC.ACParams) {u τ : Time} (h : u ≤ τ) :
    sp.slot u ≤ sp.slot τ := by
  rcases le_or_gt 0 u with hu | hu
  · exact ProtocolBlocks.slot_mono sp hu h
  · have h0 : sp.slot u = 0 := by
      change Nat.findGreatest _ u.toNat = 0
      rw [Int.toNat_of_nonpos hu.le, Nat.findGreatest_zero]
    omega

variable {r : (epbsSystem ep V).Run}

/-- **An honest HEAD's target block is of its slot or earlier.** The caster holds the target
block after its cast (`emitted_target_held`), with an AC block entry stamped by the cast, whose
slot bounds the block's (`blockSlots_atCut`); the cast is in its slot's voting window. -/
theorem emitted_target_slot_le (hv : (epbsSystem ep V).Valid r) {a : HeadVote (Fintype.card V)}
    {j : Nat} (hE : EmittedAt r a j) :
    ∃ T ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree,
      T.root = a.target.root ∧ T.slot ≤ a.slot := by
  have hΔ := r.1.ΔAC_pos
  obtain ⟨q, hq, hqa, -⟩ := emittedAt_iff.mp hE
  obtain ⟨-, -, hlo, hhi⟩ := head_cast_sends hv hq hqa
  obtain ⟨e0, he0, -⟩ := cast_event r hv hq hqa
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he0).1
  let x := r.2.key a.signer
  obtain ⟨T, hT, hTr⟩ := emitted_target_held hv hq hqa
  obtain ⟨u, hu, hut⟩ := Family.stored_block_entry hv x hjl le_rfl hT
  have hs := blockSlots_iff.mp (blockSlots_atCut r x (j + 1)) _ hu
  have h0 : (0 : Time) ≤ 4 * r.1.ΔAC * a.slot := by positivity
  have hsj := slot_le_of_le (params (Reads.atCut r x (j + 1))) hut
  have hτ : (params (Reads.atCut r x (j + 1))).slot (evtTime r j) ≤ a.slot := by
    by_contra hc
    have h1 := (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r x (j + 1)))
      (h0.trans hlo) ((a.slot : Int) + 1)).2 (by omega)
    change 4 * r.1.ΔAC * ((a.slot : Int) + 1) ≤ evtTime r j at h1
    linarith
  exact ⟨T, hT, hTr, (hs.trans hsj).trans hτ⟩


/-! ### Lock targets are PENDING on a current-slot block -/

/-- A node is PENDING, or every frame block of its root is of a slot before `s`. -/
def GoodTarget {n : Nat} (Φ : Frame n) (s : Nat) (x : Node) : Prop :=
  x.status ≠ .pending → ∀ X ∈ Φ.tree, X.root = x.root → X.slot < s

theorem goodTarget_iff {n : Nat} {Φ : Frame n} {s : Nat} {x : Node} : GoodTarget Φ s x ↔
    (x.status ≠ .pending → ∀ X ∈ Φ.tree, X.root = x.root → X.slot < s) := Iff.rfl

section Good

variable {n : Nat} {Φ : Frame n} {s : Nat}
  (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree)
include hRoot

/-- **Below a good node, in a frame of blocks of slot at most `s`, every node is good**: a
non-PENDING node leaves its block only to a strictly later child. -/
theorem goodTarget_down (hS : ∀ X ∈ Φ.tree, X.slot ≤ s) {x y : Node} (h : Extends Φ x y)
    (hy : GoodTarget Φ s y) : GoodTarget Φ s x := by
  intro hx X hX hXr
  rcases h.cases_head with rfl | ⟨b, hb, hby⟩
  · exact hy hx X hX hXr
  obtain ⟨B, hB, hBr, he | ⟨-, C, hC, hCr, hBC⟩⟩ := hb
  · exact absurd he.1 hx
  obtain rfl : B = X := hRoot hB hX (hBr.trans hXr.symm)
  obtain ⟨Y, hY, hYr, hCY⟩ := slot_le_of_extends hRoot hby hC hCr
  have hlt : B.slot < C.slot := hBC.2.1
  by_cases hyp : y.status = .pending
  · have := hS Y hY; omega
  · have := hy hyp Y hY hYr; omega

/-- A candidate at a slot at most `s` is good. -/
theorem goodTarget_candidate {s' : Nat} {x : Node} (h : Confirmation.Candidate Φ s' x)
    (hs : s' ≤ s) : GoodTarget Φ s x := by
  intro hx X hX hXr
  obtain ⟨B, hB, -, hBr, hst⟩ := h
  obtain rfl : B = X := hRoot hB hX (hBr.trans hXr.symm)
  rcases hst with h | h
  · exact absurd h hx
  · omega

end Good

/-- A node below a rooted node is rooted. -/
theorem rooted_of_extends {n : Nat} {Φ : Frame n} {x y : Node} (h : Extends Φ x y)
    (hy : ∃ Y ∈ Φ.tree, Y.root = y.root) : ∃ X ∈ Φ.tree, X.root = x.root := by
  rcases h.cases_head with rfl | ⟨b, ⟨B, hB, hBr, -⟩, -⟩
  · exact hy
  · exact ⟨B, hB, hBr⟩

namespace AC

open Goldilocks.AC (ACParams)

section Step

variable {sp : ACParams} {Φ : Frame sp.n} {t : Time}

/-- A lock is old, PENDING, or rooted in the frame. -/
def LockCls (Φ : Frame sp.n) (A : State sp.n) (l : Lock) : Prop :=
  l ∈ A.locks ∨ l.target.status = .pending ∨ ∃ X ∈ Φ.tree, X.root = l.target.root

theorem lockCls_iff {A : State sp.n} {l : Lock} : LockCls Φ A l ↔
    l ∈ A.locks ∨ l.target.status = .pending ∨ ∃ X ∈ Φ.tree, X.root = l.target.root := Iff.rfl

/-- Every lock of `B` has a good target and is old in `A`, PENDING or rooted. -/
def LockPost (Φ : Frame sp.n) (t : Time) (A B : State sp.n) : Prop :=
  ∀ l ∈ B.locks, GoodTarget Φ (sp.slot t) l.target ∧ LockCls Φ A l

theorem lockPost_iff {A B : State sp.n} : LockPost Φ t A B ↔
    ∀ l ∈ B.locks, GoodTarget Φ (sp.slot t) l.target ∧ LockCls Φ A l := Iff.rfl

theorem LockPost.trans {A B C : State sp.n} (h₁ : LockPost Φ t A B) (h₂ : LockPost Φ t B C) :
    LockPost Φ t A C := fun l hl => ⟨(h₂ l hl).1, by
  rcases (h₂ l hl).2 with h | h | h
  · exact (h₁ l h).2
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)⟩

theorem LockPost.good {A B : State sp.n} (h : LockPost Φ t A B) :
    ∀ l ∈ B.locks, GoodTarget Φ (sp.slot t) l.target := fun l hl => (h l hl).1

theorem lockPost_of_locks_eq {A B : State sp.n} (h : B.locks = A.locks)
    (hA : ∀ l ∈ A.locks, GoodTarget Φ (sp.slot t) l.target) : LockPost Φ t A B :=
  fun l hl => ⟨hA l (h ▸ hl), Or.inl (h ▸ hl)⟩

variable (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
  (hS : ∀ X ∈ Φ.tree, X.slot ≤ sp.slot t)
include hRoot hS

private theorem live_good {A : State sp.n}
    (hA : ∀ l ∈ A.locks, GoodTarget Φ (sp.slot t) l.target) {l : Lock}
    (hl : l ∈ live sp A Φ t) :
    GoodTarget Φ (sp.slot t) l.target ∧ ∃ X ∈ Φ.tree, X.root = l.target.root := by
  obtain ⟨l₀, h₀, -, -, -, -, -, -, hext⟩ := mem_live hl
  exact ⟨goodTarget_down hRoot hS hext (hA l₀ h₀), live_root hl⟩

omit hS in
private theorem select_good {jn : Prop} {ve : Node → Prop} {V : Declaration sp.n Node}
    {x : Node} (hx : Confirmation.optimisticSelect sp Φ t jn ve V = some x) :
    GoodTarget Φ (sp.slot t) x ∧ ∃ X ∈ Φ.tree, X.root = x.root := by
  unfold Confirmation.optimisticSelect at hx
  dsimp only at hx
  split at hx
  · have hc := (Confirmation.deepest_spec hx).1.1
    have hg := goodTarget_candidate hRoot hc le_rfl
    obtain ⟨X, hX, -, hr, -⟩ := hc
    exact ⟨hg, X, hX, hr⟩
  · contradiction

theorem lockPost_optimistic {A : State sp.n}
    (hA : ∀ l ∈ A.locks, GoodTarget Φ (sp.slot t) l.target) :
    LockPost Φ t A (optimistic sp A Φ t) := by
  intro l hl
  rcases optimistic_locks hl with h | h | ⟨-, h⟩
  · exact ⟨hA l h, Or.inl h⟩
  · obtain ⟨g, r⟩ := live_good hRoot hS hA h
    exact ⟨g, Or.inr (Or.inr r)⟩
  · obtain ⟨g, r⟩ := select_good hRoot h
    exact ⟨g, Or.inr (Or.inr r)⟩

theorem lockPost_unlock {A : State sp.n}
    (hA : ∀ l ∈ A.locks, GoodTarget Φ (sp.slot t) l.target) (V : Declaration sp.n Node)
    (batch : Nat) : LockPost Φ t A (unlock sp A Φ t V batch) := by
  intro l hl
  obtain ⟨l₀, hl₀, -, -, -, hk, hd⟩ := unlock_locks hl
  obtain ⟨g₀, r₀⟩ := live_good hRoot hS hA hl₀
  by_cases hs : l₀.slot < batch
  · rcases hd hs with h | ⟨x, hx, -, hxl⟩
    · have hp : l.target.status = .pending := by rw [h]
      exact ⟨fun hn => absurd hp hn, Or.inr (Or.inl hp)⟩
    · rw [lockCls_iff, hx]
      exact ⟨goodTarget_down hRoot hS hxl.1 g₀, Or.inr (Or.inr (rooted_of_extends hxl.1 r₀))⟩
  · rw [hk (Nat.le_of_not_lt hs)]
    exact ⟨g₀, Or.inr (Or.inr r₀)⟩

theorem lockPost_regular {A : State sp.n}
    (hA : ∀ l ∈ A.locks, GoodTarget Φ (sp.slot t) l.target) {s' : Nat} (hs : s' ≤ sp.slot t) :
    LockPost Φ t A (regular sp A Φ t s') := by
  classical
  intro l hl
  unfold regular at hl
  dsimp only at hl
  split at hl
  · exact ⟨hA l hl, Or.inl hl⟩
  · rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_append.mp hl with hl | hl <;>
      · simp only [Option.mem_toList, Option.map_eq_some_iff] at hl
        obtain ⟨y, hy, rfl⟩ := hl
        have hc := (Confirmation.deepest_spec hy).1.1.1
        have hg := goodTarget_candidate hRoot hc hs
        obtain ⟨X, hX, -, hr, -⟩ := hc
        exact ⟨hg, Or.inr (Or.inr ⟨X, hX, hr⟩)⟩
    · obtain ⟨g, r⟩ := live_good hRoot hS hA hl
      exact ⟨g, Or.inr (Or.inr r)⟩

theorem lockPost_tryHead {A : State sp.n}
    (hA : ∀ l ∈ A.locks, GoodTarget Φ (sp.slot t) l.target) (self : Fin sp.n) :
    LockPost Φ t A (tryHead sp A Φ t self).1 := by
  intro l hl
  rcases tryHead_locks self hl with h | ⟨U, hU, h | h | ⟨-, h⟩⟩
  · exact ⟨hA l h, Or.inl h⟩
  · exact lockPost_unlock hRoot hS hA _ _ l (hU ▸ h)
  · have hUg : ∀ l ∈ U.locks, GoodTarget Φ (sp.slot t) l.target :=
      fun l hl => (lockPost_unlock hRoot hS hA _ _ l (hU ▸ hl)).1
    obtain ⟨g, r⟩ := live_good hRoot hS hUg h
    exact ⟨g, Or.inr (Or.inr r)⟩
  · obtain ⟨g, r⟩ := select_good hRoot h
    exact ⟨g, Or.inr (Or.inr r)⟩

theorem lockPost_tick {A : State sp.n}
    (hA : ∀ l ∈ A.locks, GoodTarget Φ (sp.slot t) l.target) (self : Fin sp.n) :
    LockPost Φ t A (tick sp A Φ t self).1 := by
  intro l hl
  rcases tick_locks self hl with h | h | ⟨-, -, h⟩
  · exact ⟨hA l h, Or.inl h⟩
  · exact lockPost_tryHead hRoot hS hA self l h
  · exact lockPost_regular hRoot hS hA (Nat.sub_le _ _) l h

end Step

/-- **Every AC call keeps lock targets good**, each lock old, PENDING or rooted in the erased
frame, for a frame of blocks of slot at most the clock's. -/
theorem lockPost_step {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) (eraseFrame Φ).tree)
    (hS : ∀ X ∈ (eraseFrame Φ).tree, X.slot ≤ sp.slot t)
    (hA : ∀ l ∈ A.locks, GoodTarget (eraseFrame Φ) (sp.slot t) l.target) (self : Fin sp.n)
    (c : (epbsAC sp).Call) :
    LockPost (eraseFrame Φ) t A ((epbsAC sp).step self A Φ t c).1 := by
  classical
  have hE : ∀ l ∈ (eraseState A).locks, GoodTarget (eraseFrame Φ) (sp.slot t) l.target := hA
  have base : LockPost (eraseFrame Φ) t A (eraseState A) := lockPost_of_locks_eq rfl hA
  cases c with
  | tick => exact base.trans (lockPost_tick hRoot hS hE self)
  | proposal => exact base.trans (lockPost_of_locks_eq proposal_locks hE)
  | toFG => exact base
  | message m =>
    have h1 := base.trans (lockPost_of_locks_eq
      (receive_locks (sp := sp) (A := eraseState A) (t := t) m).1 hE)
    have h2 := h1.trans (lockPost_optimistic hRoot hS h1.good)
    exact h2.trans (lockPost_tryHead hRoot hS h2.good self)
  | block B =>
    have h1 : LockPost (eraseFrame Φ) t A
        (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧ C.root = (eraseBlock B).root then eraseState A
          else {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks}) := by
      split
      · exact base
      · exact base.trans (lockPost_of_locks_eq rfl hE)
    have h2 := h1.trans (lockPost_optimistic hRoot hS h1.good)
    exact h2.trans (lockPost_tryHead hRoot hS h2.good self)
  | restart => exact base.trans (lockPost_of_locks_eq rfl hE)

end AC

/-- **An honest HEAD's target is PENDING when its block is of the HEAD's slot.** The walk keeps a
block of the current slot PENDING (`chooseStatus`) except at its anchor, a live lock target or the
finalized root; and `present` keeps the status of a current-slot target. -/
theorem emitted_target_pending (hv : (epbsSystem ep V).Valid r) {a : HeadVote (Fintype.card V)}
    {j : Nat} (hE : EmittedAt r a j) {T : Beacon (Fintype.card V)}
    (hT : T ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree)
    (hTr : T.root = a.target.root) (hslot : T.slot = a.slot) : a.target.status = .pending := by
  sorry

end Consensus.EpbsGoldilocks

end
