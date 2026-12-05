module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

/-! # Locks of older slots across one AC call

Obligation O1 of G4(b), slots below `s`. Inside the window `[ts(s+1), ts(s+1) + 2Δ)` an AC call
writes no lock of a slot below `s`: every such lock after the call is a lock of the same slot
before it, moved to a refined ancestor (`live`, `unlock`). A HEAD attempt of slot `s + 1`
unlocks against its views `V` and records them in the voter tally it appends; every older lock
after the call is then below an admissible unlock destination against that tally's views
(`UnlockOk`), which a half-committee batch supporting `b` puts on `b`'s line
(`unlockOk_comparable`). -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams}

open Classical in
/-- `x` is an admissible unlock destination against the declaration `V` in `Φ`: the fallback
`⟨F, PENDING⟩`, or fewer than half of the committee equivocate or support off `x`'s line. -/
def UnlockOk (Φ : Frame sp.n) (V : Declaration sp.n Node) (x : Node) : Prop :=
  x = ⟨Φ.F.root, .pending⟩ ∨ 2 * (V.participants.filter fun i =>
    1 < (V.held.filter fun (v : HeadVote sp.n) => v.signer = i).card ∨
      ∃ v ∈ V.support, v.signer = i ∧ ¬Extends Φ x v.target ∧ ¬Extends Φ v.target x).card <
    sp.committeeSize

open Classical in
theorem unlockOk_iff {Φ : Frame sp.n} {V : Declaration sp.n Node} {x : Node} :
    UnlockOk Φ V x ↔ x = ⟨Φ.F.root, .pending⟩ ∨ 2 * (V.participants.filter fun i =>
      1 < (V.held.filter fun (v : HeadVote sp.n) => v.signer = i).card ∨
        ∃ v ∈ V.support, v.signer = i ∧ ¬Extends Φ x v.target ∧ ¬Extends Φ v.target x).card <
      sp.committeeSize := Iff.rfl

open Classical in
/-- **An admissible unlock destination against a supported candidate is on its line.** -/
theorem unlockOk_comparable {Φ : Frame sp.n}
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    {V : Declaration sp.n Node} {b : Node}
    (hFb : Extends Φ ⟨Φ.F.root, .pending⟩ b) (H : Finset (Fin sp.n))
    (hH : sp.committeeSize ≤ 2 * H.card)
    (hVotes : ∀ k ∈ H, ∃ v ∈ V.support, v ∈ V.held ∧ v.signer = k ∧ Extends Φ b v.target)
    {x : Node} (hx : UnlockOk Φ V x) : Extends Φ b x ∨ Extends Φ x b := by
  rcases unlockOk_iff.mp hx with h | hcount
  · rw [h]; exact Or.inr hFb
  by_contra hx
  push Not at hx
  have hsub : H ⊆ V.participants.filter fun i =>
      1 < (V.held.filter fun (v : HeadVote sp.n) => v.signer = i).card ∨
        ∃ v ∈ V.support, v.signer = i ∧
        ¬Extends Φ x v.target ∧ ¬Extends Φ v.target x := by
    intro k hk
    obtain ⟨v, hv, hvh, rfl, hbv⟩ := hVotes k hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨v, hvh, rfl⟩, Or.inr ⟨v, hv, rfl, ?_⟩⟩
    exact incomparable_of_extends hRoot ⟨hx.1, hx.2⟩ hbv
  have := Finset.card_le_card hsub
  omega

/-- **Older locks across a step** from `A` to `A'` in `Φ`: tallies are prepended; every lock of
slot below `lo` after is a lock of that slot before, moved down; and when a prepended voter tally
reads slot `lo` or later, every such lock is below an admissible unlock destination against its
views. -/
def OldStep (lo : Nat) (Φ : Frame sp.n) (A A' : State sp.n) : Prop :=
  ∃ qs, A'.tallies = qs ++ A.tallies ∧
    (∀ l' ∈ A'.locks, l'.slot < lo →
      ∃ l ∈ A.locks, l.slot = l'.slot ∧ Extends Φ l'.target l.target) ∧
    ∀ q ∈ qs, q.kind = .voter → lo ≤ q.slot → ∀ l' ∈ A'.locks, l'.slot < lo →
      ∃ x, Extends Φ l'.target x ∧ q.frame = Φ ∧ UnlockOk Φ q.heads x

theorem oldStep_iff {lo : Nat} {Φ : Frame sp.n} {A A' : State sp.n} : OldStep lo Φ A A' ↔
    ∃ qs, A'.tallies = qs ++ A.tallies ∧
      (∀ l' ∈ A'.locks, l'.slot < lo →
        ∃ l ∈ A.locks, l.slot = l'.slot ∧ Extends Φ l'.target l.target) ∧
      ∀ q ∈ qs, q.kind = .voter → lo ≤ q.slot → ∀ l' ∈ A'.locks, l'.slot < lo →
        ∃ x, Extends Φ l'.target x ∧ q.frame = Φ ∧ UnlockOk Φ q.heads x := Iff.rfl

variable {lo : Nat} {Φ : Frame sp.n} {t : Time}

/-- A step that keeps the locks and appends no voter tally. -/
theorem OldStep.of_eq {A A' : State sp.n} (hl : A'.locks = A.locks) {qs : List (Tally sp.n)}
    (ht : A'.tallies = qs ++ A.tallies) (hq : ∀ q ∈ qs, q.kind ≠ .voter) : OldStep lo Φ A A' :=
  ⟨qs, ht, fun l' h _ => ⟨l', hl ▸ h, rfl, .refl⟩, fun q hq' hk => absurd hk (hq q hq')⟩

theorem OldStep.refl (A : State sp.n) : OldStep lo Φ A A :=
  .of_eq rfl (qs := []) rfl (fun _ h => by cases h)

theorem OldStep.trans {A B C : State sp.n} (h₁ : OldStep lo Φ A B) (h₂ : OldStep lo Φ B C) :
    OldStep lo Φ A C := by
  obtain ⟨qs₁, ht₁, hm₁, hu₁⟩ := h₁
  obtain ⟨qs₂, ht₂, hm₂, hu₂⟩ := h₂
  refine ⟨qs₂ ++ qs₁, by rw [ht₂, ht₁, List.append_assoc], fun l' hl hs => ?_, ?_⟩
  · obtain ⟨l, hlB, hsl, hx⟩ := hm₂ l' hl hs
    obtain ⟨l₀, hl₀, hs₀, hx₀⟩ := hm₁ l hlB (hsl ▸ hs)
    exact ⟨l₀, hl₀, hs₀.trans hsl, hx.trans hx₀⟩
  · intro q hq hk hqs l' hl hs
    rcases List.mem_append.mp hq with hq | hq
    · exact hu₂ q hq hk hqs l' hl hs
    · obtain ⟨l, hlB, hsl, hx⟩ := hm₂ l' hl hs
      obtain ⟨x, hx', hf, hok⟩ := hu₁ q hq hk hqs l hlB (hsl ▸ hs)
      exact ⟨x, hx.trans hx', hf, hok⟩

/-- A step that only changes the pools or blocks keeps the locks and tallies. -/
theorem oldStep_receive (A : State sp.n) (m : Message sp.n) :
    OldStep lo Φ A (receive sp A t m) := by
  refine .of_eq (receive_locks m).1 (qs := []) ?_ (fun _ h => by cases h)
  cases m <;> dsimp only [receive] <;> (try split_ifs) <;> rfl

/-- An optimistic step prepends at most its own optimistic tally. -/
theorem optimistic_tallies' (A : State sp.n) :
    ∃ qs, (optimistic sp A Φ t).tallies = qs ++ A.tallies ∧ ∀ q ∈ qs, q.kind = .optimistic := by
  classical
  unfold optimistic record
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;>
    first
    | exact ⟨[_], rfl, by simp⟩
    | exact ⟨[], rfl, by simp⟩

/-- **An optimistic step at a slot at least `lo`** moves older locks down and appends only an
optimistic tally. -/
theorem oldStep_optimistic (A : State sp.n) (hlo : lo ≤ sp.slot t) :
    OldStep lo Φ A (optimistic sp A Φ t) := by
  obtain ⟨qs, hqs, hk⟩ := optimistic_tallies' (Φ := Φ) (t := t) A
  refine ⟨qs, hqs, fun l' hl hs => ?_, fun q hq hv => absurd (hk q hq) (by rw [hv]; nofun)⟩
  rcases optimistic_locks hl with h | h | ⟨hsl, -⟩
  · exact ⟨l', h, rfl, .refl⟩
  · obtain ⟨l₀, h₀, -, -, hsl, -, -, -, hx⟩ := mem_live h
    exact ⟨l₀, h₀, hsl.symm, hx⟩
  · omega

/-- The voter walk's tally: its views, its frame and the read slot `slot t - 1`. -/
theorem walk_voterTally (A : State sp.n) :
    ∃ q, (walk sp A Φ t false).1.tallies = q :: A.tallies ∧ q.kind = .voter ∧
      q.slot = sp.slot t - 1 ∧ q.frame = Φ ∧ q.heads = views sp A Φ t false :=
  ⟨_, rfl, rfl, rfl, rfl, rfl⟩

variable (hanch : ∀ y : Node, (∃ B ∈ Φ.tree, B.root = y.root) →
  Extends Φ ⟨Φ.F.root, .pending⟩ y)
include hanch

/-- **The voter walk's unlock**: on top of `A`, a state with the unlocked locks and the walk's
tally (possibly carrying its emitted HEAD) is an older-lock step. -/
theorem oldStep_unlocked (A : State sp.n) {q : Tally sp.n}
    (hs : q.slot = sp.slot t - 1) (hf : q.frame = Φ) (hV : q.heads = views sp A Φ t false)
    {U : State sp.n}
    (hl : U.locks = (unlock sp A Φ t (views sp A Φ t false) (sp.slot t - 1)).locks)
    (ht : ∃ q', U.tallies = q' :: A.tallies ∧ q'.slot = q.slot ∧ q'.frame = q.frame ∧
      q'.heads = q.heads) : OldStep lo Φ A U := by
  obtain ⟨q₁, ht, hs₁, hf₁, hV₁⟩ := ht
  rw [← hs₁] at hs
  rw [← hf₁] at hf
  rw [← hV₁] at hV
  refine ⟨[q₁], ht, fun l' hl' _ => ?_, fun q' hq' _ hqs l' hl' hls => ?_⟩
  · obtain ⟨l₀, h₀, hsl, -, -, hkeep, hmove⟩ := unlock_locks (hl ▸ hl')
    obtain ⟨l₁, h₁, -, -, hsl₁, -, -, -, hx₁⟩ := mem_live h₀
    refine ⟨l₁, h₁, hsl₁.symm.trans hsl.symm, ?_⟩
    by_cases hb : sp.slot t - 1 ≤ l₀.slot
    · rw [hkeep hb]; exact hx₁
    · rcases hmove (Nat.lt_of_not_le hb) with h | ⟨x, rfl, -, hx, -⟩
      · rw [h]; exact (hanch _ (live_root h₀)).trans hx₁
      · exact hx.trans hx₁
  · obtain rfl := List.mem_singleton.mp hq'
    obtain ⟨l₀, -, hsl, -, -, -, hmove⟩ := unlock_locks (hl ▸ hl')
    refine ⟨l'.target, .refl, hf, ?_⟩
    rw [hV]
    rcases hmove (by omega) with h | ⟨x, hxe, -, -, hc⟩
    · exact Or.inl h
    · rw [hxe]; exact Or.inr hc

/-- **A HEAD attempt at a slot above `lo`** is an older-lock step. -/
theorem oldStep_tryHead (A : State sp.n) (self : Fin sp.n) (hlo : lo ≤ sp.slot t) :
    OldStep lo Φ A (tryHead sp A Φ t self).1 := by
  unfold tryHead
  dsimp only
  split
  · exact .refl _
  obtain ⟨q, hqt, -, hs, hf, hV⟩ := walk_voterTally (Φ := Φ) (t := t) A
  have hwl := walk_locks (sp := sp) (A := A) (Φ := Φ) (t := t) false false
  simp only [Bool.false_eq_true, ↓reduceIte] at hwl
  generalize walk sp A Φ t false = w at hqt hwl
  obtain ⟨U, H, d⟩ := w
  dsimp only at hqt hwl ⊢
  split
  · exact .refl _
  split
  · exact oldStep_unlocked hanch A hs hf hV hwl ⟨q, hqt, rfl, rfl, rfl⟩
  · refine OldStep.trans ?_ ((oldStep_receive _ _).trans (oldStep_optimistic _ hlo))
    refine oldStep_unlocked hanch A hs hf hV hwl ⟨?q', ?ht, ?_, ?_, ?_⟩
    case ht =>
      change (U.tallies.modifyHead _) = _
      rw [hqt]
      rfl
    all_goals rfl

omit hanch in
/-- A step of the erasure keeps locks and tallies. -/
theorem oldStep_erase (A : State sp.n) : OldStep lo Φ A (eraseState A) :=
  .of_eq rfl (qs := []) rfl (fun _ h => by cases h)

/-- **A tick before the support cutoff of a slot above `lo`** is an older-lock step. -/
theorem oldStep_tick (A : State sp.n) (self : Fin sp.n) (hlo : lo ≤ sp.slot t)
    (ht : t < sp.ts (sp.slot t) + 2 * sp.Δ) : OldStep lo Φ A (tick sp A Φ t self).1 := by
  unfold tick
  dsimp only
  split
  · exact .refl _
  split
  · exact oldStep_tryHead hanch A self hlo
  split
  · rename_i h; exact absurd h (ne_of_lt ht)
  · exact .refl _

/-- **Every AC call but a restart at a time of slot above `lo`, before its support cutoff,** is
an older-lock step in the erased frame. -/
theorem oldStep_step {Ψ : Frame sp.n} (hΨ : Φ = eraseFrame Ψ) (A : State sp.n)
    (self : Fin sp.n) (c : (epbsAC sp).Call) (hc : c ≠ .restart) (hlo : lo ≤ sp.slot t)
    (ht : t < sp.ts (sp.slot t) + 2 * sp.Δ) :
    OldStep lo Φ A ((epbsAC sp).step self A Ψ t c).1 := by
  subst hΨ
  have hE : OldStep lo (eraseFrame Ψ) A (eraseState A) := oldStep_erase A
  cases c with
  | tick => exact hE.trans (oldStep_tick hanch _ self hlo ht)
  | proposal =>
    change OldStep lo _ A (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1
    unfold AC.proposal
    dsimp only
    split
    · exact hE
    · exact hE.trans (.of_eq rfl (qs := [_]) rfl (fun q hq => by
        obtain rfl := List.mem_singleton.mp hq; nofun))
  | toFG => exact hE
  | message m =>
    exact hE.trans (((oldStep_receive _ m).trans (oldStep_optimistic _ hlo)).trans
      (oldStep_tryHead hanch _ self hlo))
  | block B =>
    refine hE.trans (OldStep.trans ?_ (oldStep_tryHead hanch _ self hlo))
    refine OldStep.trans ?_ (oldStep_optimistic _ hlo)
    split
    · exact .refl _
    · exact .of_eq rfl (qs := []) rfl (fun _ h => by cases h)
  | restart => exact absurd rfl hc

omit hanch in
/-- **The voting guard rises only through a voter walk**: tallies are prepended, and when the
guard passes a value `k`, a prepended voter tally reads a slot at least `k - 1`. -/
def VotedRise (A A' : State sp.n) : Prop :=
  ∃ qs, A'.tallies = qs ++ A.tallies ∧
    ∀ k : Int, A.voted < k → k ≤ A'.voted → ∃ q ∈ qs, q.kind = .voter ∧ k ≤ (q.slot : Int) + 1

omit hanch in
theorem votedRise_iff {A A' : State sp.n} : VotedRise A A' ↔
    ∃ qs, A'.tallies = qs ++ A.tallies ∧
      ∀ k : Int, A.voted < k → k ≤ A'.voted → ∃ q ∈ qs, q.kind = .voter ∧
        k ≤ (q.slot : Int) + 1 := Iff.rfl

omit hanch in
theorem VotedRise.of_eq {A A' : State sp.n} {qs : List (Tally sp.n)}
    (ht : A'.tallies = qs ++ A.tallies) (hv : A'.voted = A.voted) : VotedRise A A' :=
  ⟨qs, ht, fun _ h₁ h₂ => absurd (lt_of_lt_of_le h₁ (hv ▸ h₂)) (lt_irrefl _)⟩

omit hanch in
theorem VotedRise.trans {A B C : State sp.n} (h₁ : VotedRise A B) (h₂ : VotedRise B C) :
    VotedRise A C := by
  obtain ⟨qs₁, ht₁, hr₁⟩ := h₁
  obtain ⟨qs₂, ht₂, hr₂⟩ := h₂
  refine ⟨qs₂ ++ qs₁, by rw [ht₂, ht₁, List.append_assoc], fun k hA hC => ?_⟩
  by_cases hB : k ≤ B.voted
  · obtain ⟨q, hq, hk, hs⟩ := hr₁ k hA hB
    exact ⟨q, List.mem_append_right _ hq, hk, hs⟩
  · obtain ⟨q, hq, hk, hs⟩ := hr₂ k (lt_of_not_ge hB) hC
    exact ⟨q, List.mem_append_left _ hq, hk, hs⟩

omit hanch in
theorem votedRise_receive (A : State sp.n) (m : Message sp.n) :
    VotedRise A (receive sp A t m) := by
  refine .of_eq (qs := []) ?_ ?_ <;>
    (cases m <;> dsimp only [receive] <;> (try split_ifs) <;> rfl)

omit hanch in
theorem votedRise_optimistic (A : State sp.n) : VotedRise A (optimistic sp A Φ t) := by
  obtain ⟨qs, hqs, -⟩ := optimistic_tallies' (Φ := Φ) (t := t) A
  refine .of_eq hqs ?_
  classical
  unfold optimistic record
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> rfl

omit hanch in
theorem votedRise_tryHead (A : State sp.n) (self : Fin sp.n) :
    VotedRise A (tryHead sp A Φ t self).1 := by
  unfold tryHead
  dsimp only
  split
  · exact .of_eq (qs := []) rfl rfl
  obtain ⟨q, hqt, hk, hs, -, -⟩ := walk_voterTally (Φ := Φ) (t := t) A
  generalize walk sp A Φ t false = w at hqt
  obtain ⟨U, H, d⟩ := w
  dsimp only at hqt ⊢
  have hrise : ∀ {U' : State sp.n}, U'.voted = (sp.slot t : Int) →
      (∃ q', U'.tallies = q' :: A.tallies ∧ q'.kind = .voter ∧ q'.slot = q.slot) →
      VotedRise A U' := by
    rintro U' hv ⟨q', ht, hk', hs'⟩
    refine ⟨[q'], ht, fun k _ hk2 => ⟨q', List.mem_singleton_self _, hk', ?_⟩⟩
    rw [hv] at hk2
    rw [hs', hs]
    omega
  split
  · exact .of_eq (qs := []) rfl rfl
  split
  · exact hrise rfl ⟨q, hqt, hk, rfl⟩
  · refine VotedRise.trans ?_ ((votedRise_receive _ _).trans (votedRise_optimistic _))
    refine hrise rfl ⟨?q', ?ht, ?hk, ?hs⟩
    case ht =>
      change (U.tallies.modifyHead _) = _
      rw [hqt]
      rfl
    case hk => exact hk
    case hs => rfl

omit hanch in
theorem votedRise_tick (A : State sp.n) (self : Fin sp.n)
    (ht : t < sp.ts (sp.slot t) + 2 * sp.Δ) : VotedRise A (tick sp A Φ t self).1 := by
  unfold tick
  dsimp only
  split
  · exact .of_eq (qs := []) rfl rfl
  split
  · exact votedRise_tryHead A self
  split
  · rename_i h; exact absurd h (ne_of_lt ht)
  · exact .of_eq (qs := []) rfl rfl

omit hanch in
/-- **Every AC call but a restart, before its support cutoff,** raises the guard only through a
voter walk. -/
theorem votedRise_step {Ψ : Frame sp.n} (A : State sp.n) (self : Fin sp.n)
    (c : (epbsAC sp).Call) (hc : c ≠ .restart) (ht : t < sp.ts (sp.slot t) + 2 * sp.Δ) :
    VotedRise A ((epbsAC sp).step self A Ψ t c).1 := by
  have hE : VotedRise A (eraseState A) := .of_eq (qs := []) rfl rfl
  cases c with
  | tick => exact hE.trans (votedRise_tick _ self ht)
  | proposal =>
    change VotedRise A (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1
    unfold AC.proposal
    dsimp only
    split
    · exact hE
    · exact hE.trans (.of_eq (qs := [_]) rfl rfl)
  | toFG => exact hE
  | message m =>
    exact hE.trans (((votedRise_receive _ m).trans (votedRise_optimistic _)).trans
      (votedRise_tryHead _ self))
  | block B =>
    refine hE.trans (VotedRise.trans ?_ (votedRise_tryHead _ self))
    refine VotedRise.trans ?_ (votedRise_optimistic _)
    split
    · exact .of_eq (qs := []) rfl rfl
    · exact .of_eq (qs := []) rfl rfl
  | restart => exact absurd rfl hc

omit hanch in
/-- **The voter walk's anchor is on a supported candidate's line.** At a walk whose views hold a
half-committee batch supporting `b`, and whose state's locks of the read slot and later are on
`b`'s line, the recorded anchor (the anchor after the unlock) is on `b`'s line. -/
theorem walk_anchor_comparable (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (A : State sp.n) {b : Node} (hFb : Extends Φ ⟨Φ.F.root, .pending⟩ b) (H : Finset (Fin sp.n))
    (hH : sp.committeeSize ≤ 2 * H.card)
    (hVotes : ∀ k ∈ H, ∃ v ∈ (views sp A Φ t false).support, v ∈ (views sp A Φ t false).held ∧
      v.signer = k ∧ Extends Φ b v.target)
    (hRecent : ∀ l ∈ A.locks, sp.slot t - 1 ≤ l.slot →
      (∃ B ∈ Φ.tree, B.root = l.target.root) → Extends Φ b l.target ∨ Extends Φ l.target b) :
    ∀ a d, (walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
      Extends Φ b a ∨ Extends Φ a b := by
  intro a d hd
  obtain ⟨d', hd'⟩ : ∃ d', (walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain =
      some (anchor sp (unlock sp A Φ t (views sp A Φ t false) (sp.slot t - 1)) Φ t, d') :=
    ⟨_, rfl⟩
  obtain rfl : a = _ := congrArg Prod.fst (Option.some.inj (hd.symm.trans hd'))
  refine anchor_comparable hFb fun l hl => ?_
  obtain ⟨l₀, h₀, -, -, -, -, -, -, hx₀⟩ := mem_live hl
  refine comparable_of_extends hRoot ?_ hx₀
  obtain ⟨l₁, h₁, hs₁, -, -, hkeep, hmove⟩ := unlock_locks h₀
  by_cases hb : sp.slot t - 1 ≤ l₁.slot
  · rw [hkeep hb]
    obtain ⟨l₂, h₂, -, hr₂, hs₂, -, -, -, hx₂⟩ := mem_live h₁
    exact comparable_of_extends hRoot (hRecent l₂ h₂ (hs₂ ▸ hb) hr₂) hx₂
  · rcases hmove (Nat.lt_of_not_le hb) with h | ⟨x, hxe, -, -, hc⟩
    · rw [h]; exact Or.inr hFb
    · rw [hxe]
      exact unlockOk_comparable hRoot hFb H hH hVotes (Or.inr hc)

end Consensus.EpbsGoldilocks.AC

end
