module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC

/-! # Every tally an AC call appends records the call's frame

Each read an AC call records (optimistic, regular, voter, PTC and proposer tallies) carries the
erased frame the call is given. A cast's frame is therefore the erased frame of the voter's
store at the call (`Batch.CastStore`). -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams}

/-- The tallies appended from `A` to `A'` all record `Φ`. -/
def TallyFrames (Φ : Frame sp.n) (A A' : State sp.n) : Prop :=
  ∃ qs, A'.tallies = qs ++ A.tallies ∧ ∀ q ∈ qs, q.frame = Φ

theorem tallyFrames_iff {Φ : Frame sp.n} {A A' : State sp.n} : TallyFrames Φ A A' ↔
    ∃ qs, A'.tallies = qs ++ A.tallies ∧ ∀ q ∈ qs, q.frame = Φ := Iff.rfl

variable {Φ : Frame sp.n} {t : Time}

theorem TallyFrames.of_eq {A A' : State sp.n} (h : A'.tallies = A.tallies) :
    TallyFrames Φ A A' :=
  ⟨[], h, fun _ h => by cases h⟩

theorem TallyFrames.trans {A B C : State sp.n} (h₁ : TallyFrames Φ A B)
    (h₂ : TallyFrames Φ B C) : TallyFrames Φ A C := by
  obtain ⟨qs₁, ht₁, hf₁⟩ := h₁
  obtain ⟨qs₂, ht₂, hf₂⟩ := h₂
  refine ⟨qs₂ ++ qs₁, by rw [ht₂, ht₁, List.append_assoc], fun q hq => ?_⟩
  rcases List.mem_append.mp hq with hq | hq
  · exact hf₂ q hq
  · exact hf₁ q hq

theorem tallyFrames_receive (A : State sp.n) (m : Message sp.n) :
    TallyFrames Φ A (receive sp A t m) := by
  refine .of_eq ?_
  cases m <;> dsimp only [receive] <;> (try split_ifs) <;> rfl

theorem tallyFrames_optimistic (A : State sp.n) : TallyFrames Φ A (optimistic sp A Φ t) := by
  classical
  unfold optimistic record
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;>
    first
    | exact ⟨[_], rfl, by simp⟩
    | exact ⟨[], rfl, by simp⟩

theorem tallyFrames_walk (A : State sp.n) (proposer atPtc : Bool) :
    TallyFrames Φ A (walk sp A Φ t proposer atPtc).1 :=
  ⟨[_], rfl, by simp⟩

theorem tallyFrames_regular (A : State sp.n) (s : Nat) :
    TallyFrames Φ A (regular sp A Φ t s) := by
  classical
  unfold regular record
  dsimp only
  split <;> (try split_ifs) <;> exact ⟨[_], rfl, by simp⟩

theorem tallyFrames_tryHead (A : State sp.n) (self : Fin sp.n) :
    TallyFrames Φ A (tryHead sp A Φ t self).1 := by
  unfold tryHead
  dsimp only
  split
  · exact .of_eq rfl
  obtain ⟨q, hq, hf⟩ : ∃ q, (walk sp A Φ t false).1.tallies = q :: A.tallies ∧ q.frame = Φ :=
    ⟨_, rfl, rfl⟩
  generalize walk sp A Φ t false = w at hq
  obtain ⟨U, H, d⟩ := w
  dsimp only at hq ⊢
  split
  · exact .of_eq rfl
  split
  · exact ⟨[q], hq, by simpa using hf⟩
  · refine TallyFrames.trans ?_ ((tallyFrames_receive _ _).trans (tallyFrames_optimistic _))
    refine ⟨[?q'], ?ht, ?hf⟩
    case ht =>
      change (U.tallies.modifyHead _) = _
      rw [hq]
      rfl
    case hf =>
      intro q' hq'
      obtain rfl := List.mem_singleton.mp hq'
      exact hf

theorem tallyFrames_tick (A : State sp.n) (self : Fin sp.n) :
    TallyFrames Φ A (tick sp A Φ t self).1 := by
  classical
  unfold tick
  dsimp only
  split
  · exact .of_eq rfl
  split
  · exact tallyFrames_tryHead A self
  split
  · have hU : TallyFrames Φ A (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)) := by
      split
      · exact .of_eq rfl
      · exact tallyFrames_regular A _
    generalize (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)) = U at hU ⊢
    split
    · obtain ⟨qs, hqs, hf⟩ := tallyFrames_walk (Φ := Φ) (t := t) U false true
      generalize walk sp U Φ t false true = w at hqs
      obtain ⟨scratch, H, d⟩ := w
      dsimp only at hqs ⊢
      refine hU.trans (TallyFrames.trans ?_ (tallyFrames_receive _ _))
      exact ⟨qs, hqs, hf⟩
    · exact hU
  · exact .of_eq rfl

theorem tallyFrames_proposal (A : State sp.n) : TallyFrames Φ A (proposal sp A Φ t).1 := by
  unfold proposal
  dsimp only
  split
  · exact .of_eq rfl
  · exact tallyFrames_walk A true false

/-- **Every AC call's new tallies record the erased frame it is given.** -/
theorem tallyFrames_step (A : State sp.n) (Ψ : Frame sp.n) (self : Fin sp.n)
    (c : (epbsAC sp).Call) :
    TallyFrames (eraseFrame Ψ) A ((epbsAC sp).step self A Ψ t c).1 := by
  have hE : TallyFrames (eraseFrame Ψ) A (eraseState A) := .of_eq rfl
  cases c with
  | tick => exact hE.trans (tallyFrames_tick _ self)
  | proposal => exact hE.trans (tallyFrames_proposal _)
  | toFG => exact hE
  | message m =>
    exact hE.trans (((tallyFrames_receive _ m).trans (tallyFrames_optimistic _)).trans
      (tallyFrames_tryHead _ self))
  | block B =>
    refine hE.trans (TallyFrames.trans ?_ (tallyFrames_tryHead _ self))
    refine TallyFrames.trans ?_ (tallyFrames_optimistic _)
    split
    · exact .of_eq rfl
    · exact .of_eq rfl
  | restart => exact .of_eq rfl

end Consensus.EpbsGoldilocks.AC

end
