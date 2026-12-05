module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

/-! # Locks on a candidate's line

The per-call state steps of obligation O1 of G4(b), in one frame. `LocksOnLine Φ b lo A`: every
rooted stored lock of slot at least `lo` is comparable with the candidate node `b`. Every AC call
keeps it, when an optimistic step of a slot at least `lo` reads a pool whose honest ballots of
that slot are on `b`'s line, and an unlock against a batch supporting `b` extends it to every
slot. The lift through node events is separate. -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams ETime)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- Every rooted stored lock of slot at least `lo` is on `b`'s line. -/
def LocksOnLine (Φ : Frame sp.n) (b : Node) (lo : Nat) (A : State sp.n) : Prop :=
  ∀ l ∈ A.locks, lo ≤ l.slot → (∃ B ∈ Φ.tree, B.root = l.target.root) →
    Extends Φ b l.target ∨ Extends Φ l.target b

/-- The ballots of a slot in a pool are assigned, and the honest ones are on `b`'s line. -/
def PoolOnLine (Φ : Frame sp.n) (b : Node) (σ : Nat) (seats F : Finset (Fin sp.n))
    (pool : Pool sp.n Node) : Prop :=
  ∀ e ∈ pool, e.1.slot = σ → e.1.signer ∈ seats ∧
    (e.1.signer ∉ F → (∃ B ∈ Φ.tree, B.root = e.1.target.root) →
      Extends Φ b e.1.target ∨ Extends Φ e.1.target b)

theorem locksOnLine_iff {Φ : Frame sp.n} {b : Node} {lo : Nat} {A : State sp.n} :
    LocksOnLine Φ b lo A ↔ ∀ l ∈ A.locks, lo ≤ l.slot → (∃ B ∈ Φ.tree, B.root = l.target.root) →
      Extends Φ b l.target ∨ Extends Φ l.target b := Iff.rfl

theorem poolOnLine_iff {Φ : Frame sp.n} {b : Node} {σ : Nat} {seats F : Finset (Fin sp.n)}
    {pool : Pool sp.n Node} : PoolOnLine Φ b σ seats F pool ↔
      ∀ e ∈ pool, e.1.slot = σ → e.1.signer ∈ seats ∧
        (e.1.signer ∉ F → (∃ B ∈ Φ.tree, B.root = e.1.target.root) →
          Extends Φ b e.1.target ∨ Extends Φ e.1.target b) := Iff.rfl

theorem locksOnLine_of_locks_eq {B : State sp.n} {b : Node} {lo : Nat} (h : B.locks = A.locks)
    (hA : LocksOnLine Φ b lo A) : LocksOnLine Φ b lo B := by
  unfold LocksOnLine; rw [h]; exact hA

/-- A held ballot of a pool view is a pool entry of that slot. -/
theorem mem_headView_held {s : Nat} {cut : ETime} {a : HeadVote sp.n}
    (h : a ∈ (A.headView Φ s cut).held) : ∃ u, (a, u) ∈ A.heads ∧ a.slot = s := by
  classical
  unfold State.headView Pool.read at h
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at h
  obtain ⟨⟨a', u⟩, ⟨hm, hc⟩, rfl⟩ := h
  exact ⟨u, hm, (of_decide_eq_true hc).1⟩

/-- A received ballot enters the pool or the pool is unchanged. -/
theorem pool_receive_sub {α : Type} (pool : Pool sp.n α) (τ : Time) (ok : Ballot sp.n α → Prop)
    (v : Ballot sp.n α) {e : Ballot sp.n α × Time} (he : e ∈ pool.receive sp τ ok v) :
    e ∈ pool ∨ e.1 = v := by
  classical
  unfold Pool.receive at he
  dsimp only at he
  split at he
  · rcases List.mem_cons.mp he with rfl | he
    · exact Or.inr rfl
    · exact Or.inl he
  · exact Or.inl he

section Frame

variable (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) {b : Node}
  (hFb : Extends Φ ⟨Φ.F.root, .pending⟩ b)
include hRoot

/-- Live locks of slot at least `lo` are on the line. -/
theorem live_onLine {lo : Nat} (hA : LocksOnLine Φ b lo A) {l : Lock} (hl : l ∈ live sp A Φ t)
    (hs : lo ≤ l.slot) : Extends Φ b l.target ∨ Extends Φ l.target b := by
  obtain ⟨l₀, h₀, -, hr, hsl, -, -, -, hx⟩ := mem_live hl
  exact comparable_of_extends hRoot (hA l₀ h₀ (hsl ▸ hs) hr) hx

include hFb in
/-- **An unlock keeps the line.** -/
theorem onLine_unlock {lo : Nat} (hA : LocksOnLine Φ b lo A) (V : Declaration sp.n Node)
    (batch : Nat) : LocksOnLine Φ b lo (unlock sp A Φ t V batch) := by
  intro l hl hs _
  obtain ⟨l₀, h₀, hsl, -, -, hkeep, hmove⟩ := unlock_locks hl
  have h₀l := live_onLine hRoot hA h₀ (hsl ▸ hs)
  by_cases hb : l₀.slot < batch
  · rcases hmove hb with h | ⟨x, hx, -, hxl, -⟩
    · rw [h]; exact Or.inr hFb
    · rw [hx]; exact comparable_of_extends hRoot h₀l hxl
  · rw [hkeep (Nat.le_of_not_lt hb)]; exact h₀l

include hFb in
/-- **An unlock against a supporting batch puts every lock on the line.** -/
theorem onLine_unlock_all {V : Declaration sp.n Node} {batch : Nat}
    (hA : LocksOnLine Φ b batch A) (H : Finset (Fin sp.n))
    (hH : sp.committeeSize ≤ 2 * H.card)
    (hVotes : ∀ k ∈ H, ∃ v ∈ V.support, v ∈ V.held ∧ v.signer = k ∧ Extends Φ b v.target) :
    LocksOnLine Φ b 0 (unlock sp A Φ t V batch) := by
  intro l hl _ hr
  by_cases hs : l.slot < batch
  · exact unlock_comparable hRoot hFb H hH hVotes hl hs
  · exact onLine_unlock hRoot hFb hA V batch l hl (Nat.le_of_not_lt hs) hr

/-- **An optimistic step keeps the line** when its pool is on the line for a slot at least
`lo`, with fewer than three quarters of the seats faulty. -/
theorem onLine_optimistic {lo : Nat} (hA : LocksOnLine Φ b lo A) (seats F : Finset (Fin sp.n))
    (hseats : seats.card = sp.committeeSize) (hFault : 4 * (seats ∩ F).card < 3 * seats.card)
    (hPool : lo ≤ sp.slot t → PoolOnLine Φ b (sp.slot t) seats F A.heads) :
    LocksOnLine Φ b lo (optimistic sp A Φ t) := by
  intro l hl hs hr
  rcases optimistic_locks hl with h | h | ⟨hsl, hx⟩
  · exact hA l h hs hr
  · exact live_onLine hRoot hA h hs
  · have hP := hPool (hsl ▸ hs)
    refine optimisticSelect_comparable hRoot seats F hseats hFault ?_ ?_ hx
    · intro a ha
      obtain ⟨u, hu, has⟩ := mem_headView_held (A := A) (Φ := Φ) (cut := ⊤)
        (s := sp.slot t) (Finset.mem_filter.mp ha).1
      exact (hP (a, u) hu has).1
    · intro a ha hF
      obtain ⟨u, hu, has⟩ := mem_headView_held (A := A) (Φ := Φ) (cut := ⊤)
        (s := sp.slot t) (Finset.mem_filter.mp ha).1
      exact (hP (a, u) hu has).2 hF

omit hRoot in
/-- The locks after a regular confirmation: old, live, or of the confirmed slot. -/
theorem regular_locks_mem {s : Nat} {l : Lock} (hl : l ∈ (regular sp A Φ t s).locks) :
    l ∈ A.locks ∨ l ∈ live sp A Φ t ∨ l.slot = s := by
  classical
  unfold regular at hl
  dsimp only at hl
  split at hl
  · exact Or.inl hl
  · rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_append.mp hl with hl | hl
      · cases hf : Confirmation.deepest Φ _ with
        | none => rw [hf] at hl; simp at hl
        | some y =>
          rw [hf] at hl
          obtain rfl := List.mem_singleton.mp hl
          exact Or.inr (Or.inr rfl)
      · cases hz : Confirmation.deepest Φ _ with
        | none => rw [hz] at hl; simp at hl
        | some y =>
          rw [hz] at hl
          obtain rfl := List.mem_singleton.mp hl
          exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl hl)

/-- A regular confirmation of a slot below `lo` keeps the line. -/
theorem onLine_regular_below {lo s : Nat} (hA : LocksOnLine Φ b lo A) (hs : s < lo) :
    LocksOnLine Φ b lo (regular sp A Φ t s) := by
  intro l hl hls hr
  rcases regular_locks_mem hl with h | h | h
  · exact hA l h hls hr
  · exact live_onLine hRoot hA h hls
  · omega

omit hRoot in
/-- A received message keeps the line. -/
theorem onLine_receive {lo : Nat} (hA : LocksOnLine Φ b lo A) (m : Message sp.n) :
    LocksOnLine Φ b lo (receive sp A t m) :=
  locksOnLine_of_locks_eq (receive_locks m).1 hA

omit hRoot in
/-- A received HEAD ballot of the slot, assigned and on the line if honest, keeps the pool. -/
theorem poolOnLine_receive {σ : Nat} {seats F : Finset (Fin sp.n)} {pool : Pool sp.n Node}
    (hP : PoolOnLine Φ b σ seats F pool) (τ : Time) (ok : HeadVote sp.n → Prop)
    {v : HeadVote sp.n} (hv : v.slot = σ → v.signer ∈ seats ∧
      (v.signer ∉ F → (∃ B ∈ Φ.tree, B.root = v.target.root) →
        Extends Φ b v.target ∨ Extends Φ v.target b)) :
    PoolOnLine Φ b σ seats F (pool.receive sp τ ok v) := by
  intro e he hs
  rcases pool_receive_sub pool τ ok v he with he | he
  · exact hP e he hs
  · rw [he] at hs ⊢; exact hv hs

include hFb in
/-- **A HEAD attempt keeps the line**, with its own ballot assigned and on the line. -/
theorem onLine_tryHead {lo : Nat} (hA : LocksOnLine Φ b lo A) (seats F : Finset (Fin sp.n))
    (hseats : seats.card = sp.committeeSize) (hFault : 4 * (seats ∩ F).card < 3 * seats.card)
    (hPool : lo ≤ sp.slot t → PoolOnLine Φ b (sp.slot t) seats F A.heads) (self : Fin sp.n)
    (hOwn : lo ≤ sp.slot t → ∀ e ∈ (tryHead sp A Φ t self).2, ∀ a, e.msg = .head a →
      a.signer ∈ seats ∧ (a.signer ∉ F → (∃ B ∈ Φ.tree, B.root = a.target.root) →
        Extends Φ b a.target ∨ Extends Φ a.target b)) :
    LocksOnLine Φ b lo (tryHead sp A Φ t self).1 := by
  revert hOwn
  unfold tryHead
  dsimp only
  split
  · intro _; exact hA
  have hw : LocksOnLine Φ b lo (walk sp A Φ t false).1 :=
    locksOnLine_of_locks_eq (walk_locks false false) (onLine_unlock hRoot hFb hA _ _)
  have hh : (walk sp A Φ t false).1.heads = A.heads := rfl
  generalize walk sp A Φ t false = w at hw hh ⊢
  obtain ⟨U, H, d⟩ := w
  dsimp only at hw hh ⊢
  split
  · intro _; exact hA
  split
  · intro _; exact locksOnLine_of_locks_eq rfl hw
  intro hOwn
  refine onLine_optimistic hRoot ?_ seats F hseats hFault ?_
  · exact locksOnLine_of_locks_eq (receive_locks _).1 (locksOnLine_of_locks_eq rfl hw)
  · intro hs
    have hU : PoolOnLine Φ b (sp.slot t) seats F U.heads := by rw [hh]; exact hPool hs
    unfold receive
    dsimp only
    exact poolOnLine_receive hU t _ (fun _ => hOwn hs _ (List.mem_singleton_self _) _ rfl)

include hFb in
/-- **A tick keeps the line** unless it confirms a slot of at least `lo`. -/
theorem onLine_tick {lo : Nat} (hA : LocksOnLine Φ b lo A) (seats F : Finset (Fin sp.n))
    (hseats : seats.card = sp.committeeSize) (hFault : 4 * (seats ∩ F).card < 3 * seats.card)
    (hPool : lo ≤ sp.slot t → PoolOnLine Φ b (sp.slot t) seats F A.heads) (self : Fin sp.n)
    (hOwn : lo ≤ sp.slot t → ∀ e ∈ (tick sp A Φ t self).2, ∀ a, e.msg = .head a →
      a.signer ∈ seats ∧ (a.signer ∉ F → (∃ B ∈ Φ.tree, B.root = a.target.root) →
        Extends Φ b a.target ∨ Extends Φ a.target b))
    (hReg : t = sp.ts (sp.slot t) + 2 * sp.Δ → sp.slot t - 1 < lo) :
    LocksOnLine Φ b lo (tick sp A Φ t self).1 := by
  classical
  revert hOwn
  unfold tick
  dsimp only
  split
  · intro _; exact hA
  split
  · intro hOwn
    exact onLine_tryHead hRoot hFb hA seats F hseats hFault hPool self hOwn
  split
  · rename_i ht
    intro _
    generalize hU : (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)) = U
    have hUc : LocksOnLine Φ b lo U := by
      rw [← hU]
      split
      · exact hA
      · exact onLine_regular_below hRoot hA (hReg ht)
    split
    · exact locksOnLine_of_locks_eq (receive_locks _).1 (locksOnLine_of_locks_eq rfl hUc)
    · exact hUc
  · intro _; exact hA

include hFb in
/-- With every lock on the line, so is the anchor. -/
theorem anchor_onLine (hA : LocksOnLine Φ b 0 A) :
    Extends Φ b (anchor sp A Φ t) ∨ Extends Φ (anchor sp A Φ t) b :=
  anchor_comparable hFb fun _ hl => live_onLine hRoot hA hl (Nat.zero_le _)

end Frame

/-- An optimistic step keeps the HEAD pool. -/
theorem optimistic_pool : (optimistic sp A Φ t).heads = A.heads := by
  classical
  unfold optimistic record
  dsimp only
  split <;> split_ifs <;> rfl

section Node

variable (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) (eraseFrame Φ).tree) {b : Node}
  (hFb : Extends (eraseFrame Φ) ⟨(eraseFrame Φ).F.root, .pending⟩ b)
include hRoot hFb

/-- **Every AC call keeps the line** in the erased frame it is given, inside a window that
confirms no slot of at least `lo`: the pool of the current slot is on the line, a received HEAD
ballot of that slot is assigned and on the line if honest, and so is the node's own ballot. -/
theorem onLine_step {lo : Nat} (hA : LocksOnLine (eraseFrame Φ) b lo A)
    (seats F : Finset (Fin sp.n)) (hseats : seats.card = sp.committeeSize)
    (hFault : 4 * (seats ∩ F).card < 3 * seats.card)
    (hPool : lo ≤ sp.slot t → PoolOnLine (eraseFrame Φ) b (sp.slot t) seats F A.heads)
    (self : Fin sp.n) (c : (epbsAC sp).Call)
    (hMsg : lo ≤ sp.slot t → ∀ v, c = .message (.head v) → v.slot = sp.slot t →
      v.signer ∈ seats ∧ (v.signer ∉ F → (∃ B ∈ (eraseFrame Φ).tree, B.root = v.target.root) →
        Extends (eraseFrame Φ) b v.target ∨ Extends (eraseFrame Φ) v.target b))
    (hOwn : lo ≤ sp.slot t → ∀ e ∈ ((epbsAC sp).step self A Φ t c).2, ∀ a, e.msg = .head a →
      a.signer ∈ seats ∧ (a.signer ∉ F → (∃ B ∈ (eraseFrame Φ).tree, B.root = a.target.root) →
        Extends (eraseFrame Φ) b a.target ∨ Extends (eraseFrame Φ) a.target b))
    (hReg : t = sp.ts (sp.slot t) + 2 * sp.Δ → sp.slot t - 1 < lo) :
    LocksOnLine (eraseFrame Φ) b lo ((epbsAC sp).step self A Φ t c).1 := by
  classical
  have hE : LocksOnLine (eraseFrame Φ) b lo (eraseState A) := locksOnLine_of_locks_eq rfl hA
  have hEP : lo ≤ sp.slot t → PoolOnLine (eraseFrame Φ) b (sp.slot t) seats F
      (eraseState A).heads := hPool
  cases c with
  | tick => exact onLine_tick hRoot hFb hE seats F hseats hFault hEP self hOwn hReg
  | proposal => exact locksOnLine_of_locks_eq proposal_locks hE
  | toFG => exact hE
  | message m =>
    have hR := onLine_receive (t := t) hE m
    refine onLine_tryHead hRoot hFb (onLine_optimistic hRoot hR seats F hseats hFault ?_)
      seats F hseats hFault ?_ self hOwn
    all_goals
      intro hs
      have hP : PoolOnLine (eraseFrame Φ) b (sp.slot t) seats F
          (receive sp (eraseState A) t m).heads := by
        cases m with
        | head v =>
          unfold receive
          dsimp only
          exact poolOnLine_receive (hEP hs) t _ (fun hv => hMsg hs v rfl hv)
        | _ => unfold receive; dsimp only; (try split_ifs) <;> exact hEP hs
      first
      | exact hP
      | rw [optimistic_pool]; exact hP
  | block B =>
    have hB : LocksOnLine (eraseFrame Φ) b lo
        (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧ C.root = (eraseBlock B).root then eraseState A
          else {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks}) := by
      split
      · exact hE
      · exact locksOnLine_of_locks_eq rfl hE
    refine onLine_tryHead hRoot hFb (onLine_optimistic hRoot hB seats F hseats hFault ?_)
      seats F hseats hFault ?_ self hOwn
    all_goals
      intro hs
      have hP : PoolOnLine (eraseFrame Φ) b (sp.slot t) seats F
          (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧ C.root = (eraseBlock B).root then
            eraseState A
          else {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks}).heads := by
        split
        · exact hEP hs
        · exact hEP hs
      first
      | exact hP
      | rw [optimistic_pool]; exact hP
  | restart => exact locksOnLine_of_locks_eq rfl hE

end Node

end Consensus.EpbsGoldilocks.AC

end
