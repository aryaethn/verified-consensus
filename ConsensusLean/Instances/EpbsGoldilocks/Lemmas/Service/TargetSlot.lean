module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockMove
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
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


/-! ### Emitted HEADs are PENDING on a block of their slot -/

/-- `y` is PENDING whenever a frame block of its root is of slot `s`. -/
def PendingAt {n : Nat} (Φ : Frame n) (s : Nat) (y : Node) : Prop :=
  ∀ X ∈ Φ.tree, X.root = y.root → X.slot = s → y.status = .pending

theorem pendingAt_iff {n : Nat} {Φ : Frame n} {s : Nat} {y : Node} : PendingAt Φ s y ↔
    ∀ X ∈ Φ.tree, X.root = y.root → X.slot = s → y.status = .pending := Iff.rfl

/-- Relabelling a node to its own PENDING split keeps it PENDING at its slot. -/
theorem pendingAt_relabel {n : Nat} {Φ : Frame n} {s : Nat} {y : Node} {P : Prop} [Decidable P]
    (h : PendingAt Φ s y) : PendingAt Φ s (if P then ⟨y.root, .pending⟩ else y) := by
  split
  · exact fun _ _ _ _ => rfl
  · exact h

namespace AC

open Goldilocks.AC (ACParams)

/-- A tally's emitted HEAD, if any, is PENDING on a block of the tally's slot. -/
def TallyOK (sp : ACParams) (q : Tally sp.n) : Prop :=
  ∀ a, q.emittedHead = some a → PendingAt q.frame (sp.slot q.time) a.target

theorem tallyOK_iff {sp : ACParams} {q : Tally sp.n} : TallyOK sp q ↔
    ∀ a, q.emittedHead = some a → PendingAt q.frame (sp.slot q.time) a.target := Iff.rfl

/-- Every tally of `B` is a tally of `A` or OK. -/
def TallyStep (sp : ACParams) (A B : State sp.n) : Prop :=
  ∀ q ∈ B.tallies, q ∈ A.tallies ∨ TallyOK sp q

theorem tallyStep_iff {sp : ACParams} {A B : State sp.n} : TallyStep sp A B ↔
    ∀ q ∈ B.tallies, q ∈ A.tallies ∨ TallyOK sp q := Iff.rfl

section Tally

variable {sp : ACParams}

theorem TallyStep.trans {A B C : State sp.n} (h₁ : TallyStep sp A B) (h₂ : TallyStep sp B C) :
    TallyStep sp A C := fun q hq => (h₂ q hq).elim (h₁ q) Or.inr

theorem tallyStep_prefix {A B : State sp.n} {qs : List (Tally sp.n)}
    (h : B.tallies = qs ++ A.tallies) (hn : ∀ q ∈ qs, q.emittedHead = none) : TallyStep sp A B := by
  intro q hq
  rw [h] at hq
  rcases List.mem_append.mp hq with hq | hq
  · exact Or.inr fun a ha => by rw [hn q hq] at ha; cases ha
  · exact Or.inl hq

theorem tallyStep_of_eq {A B : State sp.n} (h : B.tallies = A.tallies) : TallyStep sp A B :=
  tallyStep_prefix (qs := []) h (by simp)

theorem tallyStep_optimistic (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    TallyStep sp A (optimistic sp A Φ t) := by
  classical
  have record (U : State sp.n) (x : Node) : (record sp U Φ x).tallies = U.tallies := by
    unfold record
    split <;> rfl
  unfold optimistic
  dsimp only
  split <;> split_ifs <;> first
    | exact tallyStep_prefix (qs := []) rfl (by simp)
    | exact tallyStep_prefix (qs := [_]) rfl (by simp)
    | (simp only [record]; first
        | exact tallyStep_prefix (qs := []) rfl (by simp)
        | exact tallyStep_prefix (qs := [_]) rfl (by simp))

theorem receive_tallies_none (A : State sp.n) (t : Time) (m : Message sp.n) :
    (receive sp A t m).tallies = A.tallies := by
  cases m <;> simp only [receive] <;> (try split) <;> rfl

theorem regular_tally_none (A : State sp.n) (Φ : Frame sp.n) (t : Time) (s : Nat) :
    ∃ q, (regular sp A Φ t s).tallies = q :: A.tallies ∧ q.emittedHead = none := by
  classical
  unfold regular
  dsimp only
  split
  · exact ⟨_, rfl, rfl⟩
  · dsimp only
    split <;> (try unfold record) <;> (try split) <;> exact ⟨_, rfl, rfl⟩

/-- The walk's tally: of the frame and time, with no emitted HEAD. -/
theorem walk_tally_none (A : State sp.n) (Φ : Frame sp.n) (t : Time) (proposer atPtc : Bool) :
    ∃ q, (walk sp A Φ t proposer atPtc).1.tallies = q :: A.tallies ∧ q.emittedHead = none ∧
      q.frame = Φ ∧ q.time = t := by
  classical
  unfold walk
  exact ⟨_, rfl, rfl, rfl, rfl⟩

variable {Φ : Frame sp.n} {t : Time}

/-- A node presented at a HEAD is PENDING on a block of the slot when it is good. -/
theorem present_pendingAt (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    {x : Node} (hx : GoodTarget Φ (sp.slot t) x) :
    PendingAt Φ (sp.slot t) (present x ((beacon sp Φ x).slot == sp.slot t)) := by
  classical
  intro X hX hXr hXs
  have hrt : ∃ B ∈ Φ.tree, B.root = x.root := ⟨X, hX, hXr⟩
  have hb : beacon sp Φ x = X := by
    unfold beacon
    simp only [hrt, ↓reduceDIte]
    exact hRoot hrt.choose_spec.1 hX (hrt.choose_spec.2.trans hXr.symm)
  have hk : ((beacon sp Φ x).slot == sp.slot t) = true := by rw [hb, hXs]; exact beq_self_eq_true _
  unfold present
  rw [hk]
  simp only [Bool.not_true, Bool.false_eq_true, and_false, ↓reduceIte]
  by_contra hne
  exact absurd hXs (hx hne X hX hXr).ne

private theorem dite_good {c : Prop} [Decidable c] {s : Nat} {a : c → Node} {b : Node}
    (ha : ∀ h, GoodTarget Φ s (a h)) (hb : GoodTarget Φ s b) :
    GoodTarget Φ s (if h : c then a h else b) := by
  split
  · exact ha _
  · exact hb

private theorem ite_good {c : Prop} [Decidable c] {s : Nat} {a b : Node}
    (ha : GoodTarget Φ s a) (hb : GoodTarget Φ s b) : GoodTarget Φ s (if c then a else b) := by
  split <;> assumption

variable (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
  (hS : ∀ X ∈ Φ.tree, X.slot ≤ sp.slot t) (hFt : Φ.F ∈ Φ.tree)
include hRoot

/-- **The fork-choice walk from a good beacon keeps the current slot's blocks PENDING.** -/
theorem headWalk_good {anc : Node} {heads bv : Declaration sp.n Node}
    {ptc : Beacon sp.n → PtcCount sp.n} {dom : Node → Prop} {signed : Envelope sp.n → Prop}
    {dig : Nat → Nat} {s : Nat} : ∀ (fuel : Nat) (B : Beacon sp.n) (init : Status), B ∈ Φ.tree →
      (init ≠ .pending → B.slot < s) →
      GoodTarget Φ s (headWalk Φ anc s heads ptc bv dom signed dig fuel B init) := by
  classical
  have here : ∀ (B : Beacon sp.n) (init : Status), B ∈ Φ.tree → (init ≠ .pending → B.slot < s) →
      GoodTarget Φ s ⟨B.root, if init = .pending then
        chooseStatus Φ anc s B heads (ptc B) dom signed dig bv else init⟩ := by
    intro B init hB hinit hst X hX hXr
    obtain rfl : X = B := hRoot hX hB hXr
    dsimp only at hst
    split at hst
    · unfold chooseStatus at hst
      split at hst
      · exact absurd rfl hst
      · omega
    · exact hinit hst
  intro fuel
  induction fuel with
  | zero =>
    intro B init hB hinit
    unfold headWalk
    exact here B init hB hinit
  | succ k ih =>
    intro B init hB hinit
    unfold headWalk
    dsimp only
    exact dite_good (fun h => ih _ _ h.choose_spec.1.1 (fun h => absurd rfl h))
      (here B init hB hinit)

include hS hFt in
/-- **The walk's head is good**, from good lock targets. -/
theorem walk_head_good {A : State sp.n}
    (hA : ∀ l ∈ A.locks, GoodTarget Φ (sp.slot t) l.target) :
    GoodTarget Φ (sp.slot t) (walk sp A Φ t false).2.1 := by
  classical
  let U := unlock sp A Φ t (views sp A Φ t false) (sp.slot t - 1)
  have hU : ∀ l ∈ U.locks, GoodTarget Φ (sp.slot t) l.target :=
    (lockPost_unlock hRoot hS hA _ _).good
  have ha : GoodTarget Φ (sp.slot t) (anchor sp U Φ t) ∧
      ((anchor sp U Φ t).status ≠ .pending → ∃ X ∈ Φ.tree, X.root = (anchor sp U Φ t).root) := by
    unfold anchor
    cases hd : Confirmation.deepest Φ (fun x => ∃ l ∈ live sp U Φ t, l.target = x) with
    | none => exact ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩
    | some x =>
      obtain ⟨l, hl, rfl⟩ := (Confirmation.deepest_spec hd).1
      obtain ⟨l₀, h₀, -, -, -, -, -, -, hext⟩ := mem_live hl
      exact ⟨goodTarget_down hRoot hS hext (hU l₀ h₀), fun _ => live_root hl⟩
  have hbm : beacon sp Φ (anchor sp U Φ t) ∈ Φ.tree := by
    unfold beacon
    split
    · rename_i h; exact h.choose_spec.1
    · exact hFt
  have hbs : (anchor sp U Φ t).status ≠ .pending →
      (beacon sp Φ (anchor sp U Φ t)).slot < sp.slot t := by
    intro hst
    obtain hrt := ha.2 hst
    have hb := hbm
    unfold beacon at hb ⊢
    simp only [hrt, ↓reduceDIte] at hb ⊢
    exact ha.1 hst _ hb hrt.choose_spec.2
  unfold walk
  dsimp only
  exact headWalk_good hRoot _ _ _ hbm hbs

include hS hFt in
/-- **A HEAD attempt records only OK emitted HEADs**, from good lock targets. -/
theorem tallyStep_tryHead {A : State sp.n}
    (hA : ∀ l ∈ A.locks, GoodTarget Φ (sp.slot t) l.target) (self : Fin sp.n) :
    TallyStep sp A (tryHead sp A Φ t self).1 := by
  classical
  have hH := walk_head_good hRoot hS hFt hA
  obtain ⟨q₀, hq₀, hqn, hqf, hqt⟩ := walk_tally_none A Φ t false false
  unfold tryHead
  dsimp only
  split
  · exact tallyStep_of_eq rfl
  generalize hw : walk sp A Φ t false = w at hH hq₀
  obtain ⟨U, H, d⟩ := w
  dsimp only at hH hq₀ ⊢
  split
  · exact tallyStep_of_eq rfl
  split
  · exact tallyStep_prefix (qs := [q₀]) hq₀ (by simp [hqn])
  refine TallyStep.trans ?_ (tallyStep_optimistic _ Φ t)
  intro q hq
  rw [receive_tallies_none] at hq
  change q ∈ U.tallies.modifyHead _ at hq
  rw [hq₀] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · refine Or.inr fun a ha => ?_
    simp only [Option.some.injEq] at ha
    subst ha
    change PendingAt q₀.frame (sp.slot q₀.time) _
    rw [hqf, hqt]
    refine pendingAt_relabel (present_pendingAt hRoot (ite_good hH ?_))
    cases hd : Confirmation.deepest Φ _ with
    | none => exact fun h => absurd rfl h
    | some y => exact goodTarget_down hRoot hS (Confirmation.deepest_spec hd).1.2.1 hH
  · exact Or.inl hq

include hS hFt in
/-- **A tick records only OK emitted HEADs.** -/
theorem tallyStep_tick {A : State sp.n}
    (hA : ∀ l ∈ A.locks, GoodTarget Φ (sp.slot t) l.target) (self : Fin sp.n) :
    TallyStep sp A (tick sp A Φ t self).1 := by
  classical
  unfold tick
  dsimp only
  split
  · exact tallyStep_of_eq rfl
  split
  · exact tallyStep_tryHead hRoot hS hFt hA self
  split
  · have hU : TallyStep sp A (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)) := by
      split
      · exact tallyStep_of_eq rfl
      · obtain ⟨q, hq, hqn⟩ := regular_tally_none A Φ t (sp.slot t - 1)
        exact tallyStep_prefix (qs := [q]) hq (by simp [hqn])
    generalize (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)) = U at hU
    split
    · obtain ⟨q, hq, hqn, -⟩ := walk_tally_none U Φ t false true
      refine hU.trans (tallyStep_prefix (qs := [q]) ?_ (by simp [hqn]))
      change (walk sp U Φ t false true).1.tallies = _
      rw [hq]; rfl
    · exact hU
  · exact tallyStep_of_eq rfl

end Tally

/-- **Every AC call records only OK emitted HEADs**, from good lock targets in a frame of blocks
of slot at most the clock's. -/
theorem tallyStep_step {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) (eraseFrame Φ).tree)
    (hS : ∀ X ∈ (eraseFrame Φ).tree, X.slot ≤ sp.slot t)
    (hFt : (eraseFrame Φ).F ∈ (eraseFrame Φ).tree)
    (hA : ∀ l ∈ A.locks, GoodTarget (eraseFrame Φ) (sp.slot t) l.target) (self : Fin sp.n)
    (c : (epbsAC sp).Call) :
    TallyStep sp A ((epbsAC sp).step self A Φ t c).1 := by
  classical
  have hE : ∀ l ∈ (eraseState A).locks, GoodTarget (eraseFrame Φ) (sp.slot t) l.target := hA
  have base : TallyStep sp A (eraseState A) := tallyStep_of_eq rfl
  cases c with
  | tick => exact base.trans (tallyStep_tick hRoot hS hFt hE self)
  | proposal =>
    refine base.trans ?_
    change TallyStep sp (eraseState A) (proposal sp (eraseState A) (eraseFrame Φ) t).1
    obtain ⟨q, hq, hqn, -⟩ := walk_tally_none (eraseState A) (eraseFrame Φ) t true false
    unfold proposal
    dsimp only
    split
    · exact tallyStep_of_eq rfl
    · generalize hw : walk sp (eraseState A) (eraseFrame Φ) t true = w at hq
      obtain ⟨sc, _, _⟩ := w
      exact tallyStep_prefix (qs := [q]) hq (by simp [hqn])
  | toFG => exact base
  | message m =>
    have h1 : LockPost (eraseFrame Φ) t A (receive sp (eraseState A) t m) :=
      (lockPost_of_locks_eq rfl hA).trans
        (lockPost_of_locks_eq (receive_locks (sp := sp) (A := eraseState A) (t := t) m).1 hE)
    have h2 := h1.trans (lockPost_optimistic hRoot hS h1.good)
    exact ((base.trans (tallyStep_of_eq (receive_tallies_none _ t m))).trans
      (tallyStep_optimistic _ _ t)).trans (tallyStep_tryHead hRoot hS hFt h2.good self)
  | block B =>
    have h1 : LockPost (eraseFrame Φ) t A
        (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧ C.root = (eraseBlock B).root then eraseState A
          else {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks}) := by
      split
      · exact lockPost_of_locks_eq rfl hA
      · exact lockPost_of_locks_eq rfl hA
    have t1 : TallyStep sp A
        (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧ C.root = (eraseBlock B).root then eraseState A
          else {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks}) := by
      split <;> exact tallyStep_of_eq rfl
    have h2 := h1.trans (lockPost_optimistic hRoot hS h1.good)
    exact (t1.trans (tallyStep_optimistic _ _ t)).trans
      (tallyStep_tryHead hRoot hS hFt h2.good self)
  | restart => exact base.trans (tallyStep_of_eq rfl)

end AC


/-! ### At every cut -/

section Node

open Goldilocks.AC (ACParams)

/-- A node's non-PENDING lock targets are on blocks of slots before `s`, and its recorded HEADs
are OK. -/
def NodeTargets {sp : ACParams} (nd : Goldilocks.NodeState (epbsAC sp)) (s : Nat) : Prop :=
  (∀ l ∈ nd.ac.locks, l.target.status ≠ .pending →
    ∀ X ∈ nd.fg.tree, X.root = l.target.root → X.slot < s) ∧ ∀ q ∈ nd.ac.tallies, AC.TallyOK sp q

theorem nodeTargets_iff {sp : ACParams} {nd : Goldilocks.NodeState (epbsAC sp)} {s : Nat} :
    NodeTargets nd s ↔ (∀ l ∈ nd.ac.locks, l.target.status ≠ .pending →
      ∀ X ∈ nd.fg.tree, X.root = l.target.root → X.slot < s) ∧
      ∀ q ∈ nd.ac.tallies, AC.TallyOK sp q := Iff.rfl

theorem NodeTargets.mono {sp : ACParams} {nd : Goldilocks.NodeState (epbsAC sp)} {s s' : Nat}
    (h : NodeTargets nd s) (hs : s ≤ s') : NodeTargets nd s' :=
  ⟨fun l hl hp X hX hr => lt_of_lt_of_le (h.1 l hl hp X hX hr) hs, h.2⟩

/-- **An AC call keeps `NodeTargets`** at the clock's slot, in a store of blocks of slot at most
it. -/
theorem acCall_nodeTargets {sp : ACParams} {nd : Goldilocks.NodeState (epbsAC sp)}
    (hc : AC.NodeChain nd) {s : Nat} (hT : ∀ X ∈ nd.fg.tree, X.slot ≤ s)
    (h : NodeTargets nd s) (self : Fin sp.n) {t : Time} (ht : sp.slot t = s)
    (c : (epbsAC sp).Call) : NodeTargets (Goldilocks.Node.acCall self nd t c).1 s := by
  obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp hc
  have hinj : ∀ X ∈ nd.fg.tree, ∀ Y ∈ nd.fg.tree, X.root = Y.root → X = Y := by
    intro X hX Y hY he
    have h1 : nd.fg.blocks X.root = some X := hX
    have h2 : nd.fg.blocks Y.root = some Y := hY
    rw [he, h2] at h1
    exact (Option.some.inj h1).symm
  have hA : ∀ l ∈ nd.ac.locks,
      GoodTarget (eraseFrame (Goldilocks.Node.frame nd)) (sp.slot t) l.target := by
    rintro l hl hp _ ⟨X, hX, rfl⟩ hr'
    rw [ht]
    exact h.1 l hl hp X hX.1 hr'
  have hS : ∀ X ∈ (eraseFrame (Goldilocks.Node.frame nd)).tree, X.slot ≤ sp.slot t := by
    rintro _ ⟨X, hX, rfl⟩
    rw [ht]
    exact hT X hX.1
  have hpost := AC.lockPost_step (AC.erase_injOn hr) hS hA self c
  have htal := AC.tallyStep_step (AC.erase_injOn hr) hS (AC.erase_F_mem hr) hA self c
  refine ⟨fun l hl hp X hX hXr => ?_, fun q hq => (htal q hq).elim (h.2 q) id⟩
  obtain ⟨hg, hcl⟩ := hpost l hl
  rcases hcl with hold | hpend | ⟨_, ⟨Y, hY, rfl⟩, hYr⟩
  · exact h.1 l hold hp X hX hXr
  · exact absurd hpend hp
  · obtain rfl := hinj X hX Y hY.1 (hXr.trans hYr.symm)
    have := hg hp _ ⟨X, hY, rfl⟩ hYr
    rwa [ht] at this

end Node

section Run

variable {ep : EpbsParams} {p : Public}

/-- **`NodeTargets` lifts through the node events at time `T`**, for a store bounded by `Final`. -/
theorem nodeTargets_step (ok : Wire.Object p.n → Prop) (T : Time) (s : Nat)
    (hs : ∀ L : Local ep p, (params L).slot T = s) (Final : Set (Beacon p.n))
    (hF : ∀ X ∈ Final, X.slot ≤ s) :
    Family.NodeStepOn ok (fun τ => τ = T)
      (fun L : Local ep p => L.node.fg.tree ⊆ Final → NodeTargets L.node s) := by
  refine ⟨fun L U _ _ hq _ hn => ?_, fun L U _ _ hq _ hfg hac => ?_,
    fun L m hc _ hq hG _ => ?_, fun L B hc _ hq hG hbind => ?_, fun L a _ _ hq _ => ?_,
    fun L t hc _ hq hG => ?_⟩
  · intro hsub
    rw [hn] at hsub ⊢
    exact hq hsub
  · intro hsub
    obtain ⟨tal, dec, rcp, inp, blk, ha⟩ := hac
    rw [hfg] at hsub
    have h := hq hsub
    refine ⟨fun l hl => ?_, fun q hq' => ?_⟩
    · rw [ha] at hl
      rw [hfg]
      exact h.1 l hl
    · rw [ha] at hq'
      rcases List.mem_append.mp hq' with hq' | hq'
      · obtain ⟨q', -, rfl⟩ := List.mem_map.mp hq'
        exact fun a ha => by cases ha
      · exact h.2 q hq'
  · intro hsub
    exact acCall_nodeTargets hc (fun X hX => hF X (hsub hX)) (hq hsub) _ (by rw [hG]; exact hs L) _
  · classical
    unfold Goldilocks.Node.onBlock
    by_cases hfut : (params L).toParams.slotOf L.time < B.slot
    · simp only [hfut, ↓reduceIte]
      exact hq
    simp only [hfut, ↓reduceIte]
    cases hf : L.node.fg.onBlock B with
    | none => exact hq
    | some fg' =>
      intro hsub
      have hc' := AC.nodeChain_fgBlock hc hf hbind
      have hgrow : fg'.tree = insert B L.node.fg.tree :=
        (Goldilocks.Store.tree_grows _ _ _ L.node.fg (AC.nodeChain_iff.mp hc).1).1 B fg' hf
      have hsub' : fg'.tree ⊆ Final := hsub
      have h0 := hq fun X hX => hsub' (hgrow ▸ Set.mem_insert_of_mem _ hX)
      have hnew := (store_onBlock_blocks hf).1
      have hN : NodeTargets { L.node with fg := fg' } s := by
        refine ⟨fun l hl hp X hX hXr => ?_, h0.2⟩
        change X ∈ fg'.tree at hX
        rw [hgrow] at hX
        rcases hX with rfl | hX
        · exfalso
          obtain ⟨Y, hY, hYr⟩ := (AC.nodeChain_iff.mp hc).2.2.1 l hl
          have hY' : L.node.fg.blocks Y.root = some Y := hY
          rw [hYr, ← hXr, hnew] at hY'
          cases hY'
        · exact h0.1 l hl hp X hX hXr
      exact acCall_nodeTargets hc' (fun X hX => hF X (hsub' hX)) hN _ (by rw [hG]; exact hs L) _
  · intro hsub
    have hb : (L.node.fg.onAttestation a).blocks = L.node.fg.blocks := by
      unfold Goldilocks.Store.onAttestation
      split <;> rfl
    have htr : ∀ X, X ∈ (L.node.fg.onAttestation a).tree ↔ X ∈ L.node.fg.tree := by
      intro X
      change (L.node.fg.onAttestation a).blocks X.root = some X ↔ L.node.fg.blocks X.root = some X
      rw [hb]
    have h := hq fun X hX => hsub ((htr X).mpr hX)
    exact ⟨fun l hl hp X hX hXr => h.1 l hl hp X ((htr X).mp hX) hXr, h.2⟩
  · intro hsub
    exact acCall_nodeTargets hc (fun X hX => hF X (hsub hX)) (hq hsub) _ (by rw [hG]; exact hs L) _

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **At every cut, a node's non-PENDING lock targets are on blocks of slots before the cut's,
and its recorded HEADs are OK.** -/
theorem nodeTargets_atCut (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r) (v : V) :
    ∀ i, i ≤ r.2.events.length → NodeTargets (Reads.atCut r v i).node
      ((params (Reads.atCut r v i)).slot (r.2.cutTime i)) := by
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨fun l hl => ?_, fun q hq => ?_⟩
    · change l ∈ ([] : List Lock) at hl; cases hl
    · change q ∈ ([] : List _) at hq; cases hq
  | succ j ih =>
    intro hj
    have hjl : j < r.2.events.length := hj
    have h0 := ih hjl.le
    let T := r.2.cutTime (j + 1)
    let s := (params (Reads.atCut r v j)).slot T
    have hsl : (params (Reads.atCut r v j)).slot (r.2.cutTime j) ≤ s := by
      have h1 := hl.cutTime_mono j (j + 1) (Nat.le_succ j) hj
      exact slot_le_of_le _ h1
    by_cases hr : ∃ t, r.2.events[j]? = some (.restart v t)
    · obtain ⟨t, he⟩ := hr
      obtain ⟨-, hn⟩ := Compat.atCut_succ_restart he
      have h1 := h0.mono hsl
      rw [hn]
      exact h1
    · let Final := (Reads.atCut r v (j + 1)).node.fg.tree
      have hF : ∀ X ∈ Final, X.slot ≤ s := by
        intro X hX
        obtain ⟨u, hu, hut⟩ := Family.stored_block_entry hv v hjl le_rfl hX
        have hb := blockSlots_iff.mp (blockSlots_atCut r v (j + 1)) _ hu
        exact hb.trans (slot_le_of_le _ hut)
      have hstep := Family.nodeStepOn_succ_exact r hv
        (nodeTargets_step _ T s (fun _ => rfl) Final hF) v j
        (fun e he _ => by
          change e.time = r.2.cutTime (j + 1); simp only [Model.Run.cutTime, he])
        (fun t h => hr ⟨t, h⟩)
        (fun _ => h0.mono hsl)
      exact hstep subset_rfl

end Run

/-- **An honest HEAD's target is PENDING when its block is of the HEAD's slot.** The walk keeps a
block of the current slot PENDING (`chooseStatus`) except at its anchor, a live lock target or the
finalized root; every lock writer keeps targets PENDING on current-slot blocks (`nodeTargets_atCut`:
optimistic and regular writes are candidates, moves and unlocks go to ancestors), so the anchor is
too; and `present` keeps the status of a current-slot target. -/
theorem emitted_target_pending (hv : (epbsSystem ep V).Valid r) {a : HeadVote (Fintype.card V)}
    {j : Nat} (hE : EmittedAt r a j) {T : Beacon (Fintype.card V)}
    (hT : T ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree)
    (hTr : T.root = a.target.root) (hslot : T.slot = a.slot) : a.target.status = .pending := by
  obtain ⟨q, hq, hqa, -⟩ := emittedAt_iff.mp hE
  obtain ⟨e0, he0, -⟩ := cast_event r hv hq hqa
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he0).1
  let x := r.2.key a.signer
  have hN := nodeTargets_atCut r hv x (j + 1) hjl
  have hqm : q ∈ (Reads.atCut r x (j + 1)).node.ac.tallies := by
    unfold Reads.talliesAt at hq
    dsimp only at hq
    exact List.mem_of_mem_take (List.mem_reverse.mp hq)
  have hok := hN.2 q hqm a hqa
  have hF := cast_frame_F_mem r hv hq hqa
  obtain ⟨A, -, hs, -, -, -, -, -, -, -, -, ⟨self, e, he, hm⟩, -⟩ :=
    walkInput_of_head_cast r hv hq hqa
  obtain ⟨B, hB, hBr⟩ := tryHead_target_root A q.frame q.time self hF e he a hm
  obtain ⟨D, hD, rfl⟩ := (tally_frame_retained r.2 hv x j hjl q hq).2 hB
  have hDT : D = T := by
    have h1 : (Reads.atCut r x (j + 1)).node.fg.blocks D.root = some D := hD
    have h2 : (Reads.atCut r x (j + 1)).node.fg.blocks T.root = some T := hT
    have hr : D.root = T.root := hBr.trans hTr.symm
    rw [hr, h2] at h1
    exact (Option.some.inj h1).symm
  subst hDT
  exact hok _ hB hBr (hslot.trans hs)

end Consensus.EpbsGoldilocks

end
