module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockMove
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Calls
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Blocked
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample

set_option linter.style.longFile 3000

public section

/-! # AC steps and call-log frames behind the head relay

The ePBS AC step keeps or grows the HEAD pool, the envelopes, the tallies and the block log
(`HeadStep`, `HeadIn`, the tally and envelope step lemmas). `HeadFrame` follows a node's local
actions through its call log: what the pool, envelopes, tallies, store and `seen` keep, and which
logged call admits each new entry. Part of `Lemmas/Healing/HeadRelay.lean`'s proof. -/

namespace Consensus.EpbsGoldilocks
namespace AC

variable {sp : Goldilocks.AC.ACParams}

/-- The pool holds `v` stamped at or before `T`, or two other ballots of its signer and slot so
stamped. -/
def HeadIn {n : Nat} (v : HeadVote n) (T : Time) (A : State n) : Prop :=
  (∃ u ≤ T, (v, u) ∈ A.heads) ∨ ∃ v₁ v₂ : HeadVote n, v₁ ≠ v₂ ∧ v₁ ≠ v ∧ v₂ ≠ v ∧
    v₁.signer = v.signer ∧ v₂.signer = v.signer ∧ v₁.slot = v.slot ∧ v₂.slot = v.slot ∧
    (∃ u ≤ T, (v₁, u) ∈ A.heads) ∧ ∃ u ≤ T, (v₂, u) ∈ A.heads


theorem headIn_iff {n : Nat} {v : HeadVote n} {T : Time} {A : State n} : HeadIn v T A ↔
    ((∃ u ≤ T, (v, u) ∈ A.heads) ∨ ∃ v₁ v₂ : HeadVote n, v₁ ≠ v₂ ∧ v₁ ≠ v ∧ v₂ ≠ v ∧
      v₁.signer = v.signer ∧ v₂.signer = v.signer ∧ v₁.slot = v.slot ∧ v₂.slot = v.slot ∧
      (∃ u ≤ T, (v₁, u) ∈ A.heads) ∧ ∃ u ≤ T, (v₂, u) ∈ A.heads) := Iff.rfl

theorem HeadIn.mono {n : Nat} {v : HeadVote n} {T : Time} {A B : State n} (h : HeadIn v T A)
    (hs : ∀ x ∈ A.heads, x ∈ B.heads) : HeadIn v T B := by
  rcases h with ⟨u, hu, hm⟩ | ⟨v₁, v₂, h1, h2, h3, h4, h5, h6, h7, ⟨u₁, hu₁, hm₁⟩, u₂, hu₂, hm₂⟩
  · exact Or.inl ⟨u, hu, hs _ hm⟩
  · exact Or.inr ⟨v₁, v₂, h1, h2, h3, h4, h5, h6, h7, ⟨u₁, hu₁, hs _ hm₁⟩, u₂, hu₂, hs _ hm₂⟩

/-- The pool's ballots are distinct. -/
def HeadsNodup {n : Nat} (A : State n) : Prop := (A.heads.map Prod.fst).Nodup

theorem headsNodup_iff {n : Nat} {A : State n} : HeadsNodup A ↔ (A.heads.map Prod.fst).Nodup :=
  Iff.rfl

/-- One AC step at time `t` from `A` to `B`: the pool grows; a new entry is stamped `t` with a
ballot of a slot at most `t`'s; distinctness is kept. -/
def HeadStep (t : Time) (A B : State sp.n) : Prop :=
  (∀ x ∈ A.heads, x ∈ B.heads) ∧
    (∀ x ∈ B.heads, x ∈ A.heads ∨ (x.2 = t ∧ x.1.slot ≤ sp.slot t)) ∧
    (HeadsNodup A → HeadsNodup B)



theorem headStep_iff {t : Time} {A B : State sp.n} : HeadStep (sp := sp) t A B ↔
    (∀ x ∈ A.heads, x ∈ B.heads) ∧
      (∀ x ∈ B.heads, x ∈ A.heads ∨ (x.2 = t ∧ x.1.slot ≤ sp.slot t)) ∧
      (HeadsNodup A → HeadsNodup B) := Iff.rfl

theorem HeadStep.of_eq {t : Time} {A B : State sp.n} (h : B.heads = A.heads) :
    HeadStep (sp := sp) t A B :=
  ⟨fun x hx => h ▸ hx, fun x hx => Or.inl (h ▸ hx), fun hn => by
    unfold HeadsNodup at hn ⊢; rw [h]; exact hn⟩

theorem HeadStep.trans {t : Time} {A B C : State sp.n} (h : HeadStep (sp := sp) t A B)
    (h' : HeadStep (sp := sp) t B C) : HeadStep (sp := sp) t A C :=
  ⟨fun x hx => h'.1 x (h.1 x hx), fun x hx => (h'.2.1 x hx).elim (h.2.1 x) Or.inr,
    fun hn => h'.2.2 (h.2.2 hn)⟩

private theorem optimistic_heads (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (optimistic sp A Φ t).heads = A.heads := by
  classical
  unfold optimistic record
  dsimp only
  split <;> split_ifs <;> rfl

private theorem receive_head_eq (A : State sp.n) (t : Time) (v : HeadVote sp.n) :
    (receive sp A t (.head v)).heads = A.heads.receive sp t (fun _ => True) v := rfl

/-- A receipt: a HEAD enters stamped `t` with its slot window; other messages keep the pool. -/
theorem headStep_receive (A : State sp.n) (t : Time) (m : Message sp.n) :
    HeadStep (sp := sp) t A (receive sp A t m) := by
  classical
  cases m with
  | head v =>
    rw [headStep_iff]
    unfold HeadsNodup
    rw [receive_head_eq]
    unfold Pool.receive
    dsimp only
    split_ifs with hc
    · refine ⟨fun x hx => List.mem_cons_of_mem _ hx, fun x hx => ?_, fun hn => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr ⟨rfl, hc.2.1⟩
        · exact Or.inl hx
      · rw [List.map_cons]
        refine List.nodup_cons.mpr ⟨fun hv => hc.2.2.2.1 ?_, hn⟩
        exact List.mem_filter.mpr ⟨hv, by simp⟩
    · exact ⟨fun x hx => hx, fun x hx => Or.inl hx, id⟩
  | ptc _ => exact HeadStep.of_eq rfl
  | bid _ => dsimp only [receive]; split <;> exact HeadStep.of_eq rfl
  | envelope _ => dsimp only [receive]; split <;> exact HeadStep.of_eq rfl
  | observation _ => dsimp only [receive]; split <;> exact HeadStep.of_eq rfl

/-- **A HEAD receipt in its window leaves it pooled or capped.** -/
theorem headIn_receive {A : State sp.n} {T t : Time} (hA : ∀ x ∈ A.heads, x.2 ≤ T) (ht : t ≤ T)
    (hn : HeadsNodup A) {v : HeadVote sp.n} (h1 : v.slot ≤ sp.slot t)
    (h2 : sp.slot t ≤ v.slot + 1) : HeadIn v T (receive sp A t (.head v)) := by
  classical
  rw [headIn_iff, receive_head_eq]
  unfold Pool.receive
  dsimp only
  split_ifs with hc
  · exact Or.inl ⟨t, ht, List.mem_cons_self⟩
  · simp only [true_and, h1, h2, not_and, not_lt] at hc
    by_cases hv : v ∈ (A.heads.map Prod.fst).filter fun w => w.slot = v.slot ∧ w.signer = v.signer
    · obtain ⟨hv, -⟩ := List.mem_filter.mp hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      exact Or.inl ⟨x.2, hA x hx, hx⟩
    · have hl := hc hv
      set prior := (A.heads.map Prod.fst).filter fun w => w.slot = v.slot ∧ w.signer = v.signer
      have hnd : prior.Nodup := hn.filter _
      obtain ⟨v₁, v₂, rest, hpre⟩ : ∃ v₁ v₂ rest, prior = v₁ :: v₂ :: rest := by
        rcases hp : prior with _ | ⟨v₁, _ | ⟨v₂, rest⟩⟩
        · rw [hp] at hl; simp at hl
        · rw [hp] at hl; simp at hl
        · exact ⟨v₁, v₂, rest, rfl⟩
      have hm₁ : v₁ ∈ prior := hpre ▸ List.mem_cons_self
      have hm₂ : v₂ ∈ prior := hpre ▸ List.mem_cons_of_mem _ List.mem_cons_self
      have hne : v₁ ≠ v₂ := by
        rw [hpre] at hnd
        exact fun he => (List.nodup_cons.mp hnd).1 (he ▸ List.mem_cons_self)
      obtain ⟨hm₁, hp₁⟩ := List.mem_filter.mp hm₁
      obtain ⟨hm₂, hp₂⟩ := List.mem_filter.mp hm₂
      simp only [decide_eq_true_eq] at hp₁ hp₂
      obtain ⟨x₁, hx₁, rfl⟩ := List.mem_map.mp hm₁
      obtain ⟨x₂, hx₂, rfl⟩ := List.mem_map.mp hm₂
      refine Or.inr ⟨x₁.1, x₂.1, hne, ?_, ?_, hp₁.2, hp₂.2, hp₁.1, hp₂.1,
        ⟨x₁.2, hA x₁ hx₁, hx₁⟩, x₂.2, hA x₂ hx₂, hx₂⟩
      · rintro rfl; exact hv (hpre ▸ List.mem_cons_self)
      · rintro rfl; exact hv (hpre ▸ List.mem_cons_of_mem _ List.mem_cons_self)

/-- A receipt then optimism, from a pool equal to `A`'s. -/
private theorem headStep_optimistic_receive {A U : State sp.n} (hU : U.heads = A.heads)
    (Φ : Frame sp.n) (t : Time) (v : HeadVote sp.n) :
    HeadStep (sp := sp) t A (optimistic sp (receive sp U t (.head v)) Φ t) :=
  ((HeadStep.of_eq hU).trans (headStep_receive U t (.head v))).trans
    (HeadStep.of_eq (optimistic_heads _ _ _))

/-- A HEAD attempt: the walk keeps the pool; the own ballot, if any, is received. Every emitted
HEAD is the received one, of the clock's slot. -/
theorem headStep_tryHead (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    HeadStep (sp := sp) t A (tryHead sp A Φ t i).1 ∧
      ∀ em ∈ (tryHead sp A Φ t i).2, ∀ v, em.msg = .head v → v.slot = sp.slot t ∧
        ∃ U : State sp.n, U.heads = A.heads ∧
          (tryHead sp A Φ t i).1.heads = (receive sp U t (.head v)).heads := by
  classical
  unfold tryHead
  dsimp only
  generalize hw : walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.heads = A.heads := by
    rw [← show (walk sp A Φ t false).1.heads = A.heads from rfl, hw]
  split
  · exact ⟨HeadStep.of_eq rfl, fun _ he => by cases he⟩
  split
  · exact ⟨HeadStep.of_eq rfl, fun _ he => by cases he⟩
  split
  · exact ⟨HeadStep.of_eq hU, fun _ he => by cases he⟩
  refine ⟨headStep_optimistic_receive (by exact hU) _ _ _, fun em hem v hv => ?_⟩
  obtain rfl := List.mem_singleton.mp hem
  cases hv
  refine ⟨rfl, _, ?_, by rw [optimistic_heads]⟩
  exact hU

/-- The AC tick: a HEAD attempt, a PTC ballot or nothing; its emitted HEADs are attempts'. -/
theorem headStep_tick (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    HeadStep (sp := sp) t A (tick sp A Φ t i).1 ∧
      ∀ em ∈ (tick sp A Φ t i).2, ∀ v, em.msg = .head v → v.slot = sp.slot t ∧
        ∃ U : State sp.n, U.heads = A.heads ∧
          (tick sp A Φ t i).1.heads = (receive sp U t (.head v)).heads := by
  classical
  unfold tick
  dsimp only
  split
  · exact ⟨HeadStep.of_eq rfl, fun _ he => by cases he⟩
  split
  · exact headStep_tryHead A Φ t i
  split
  · have hU : (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)).heads = A.heads := by
      split
      · rfl
      · unfold regular record
        dsimp only
        split <;> (try split_ifs) <;> rfl
    generalize (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)) = U at hU
    split
    · refine ⟨HeadStep.of_eq ?_, fun em hem v hv => ?_⟩
      · exact hU
      · obtain rfl := List.mem_singleton.mp hem
        cases hv
    · exact ⟨HeadStep.of_eq hU, fun _ he => by cases he⟩
  · exact ⟨HeadStep.of_eq rfl, fun _ he => by cases he⟩

/-- **Every AC call other than a restart** is a `HeadStep` at its time; its emitted HEADs are
received at that time, from a pool with the call's input pool. -/
theorem headStep_step (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) (hc : call ≠ .restart) :
    HeadStep (sp := sp) t A ((epbsAC sp).step i A Φ t call).1 ∧
      ∀ em ∈ ((epbsAC sp).step i A Φ t call).2, ∀ v, em.msg = .head v → v.slot = sp.slot t ∧
        ∃ U : State sp.n, (∀ x ∈ A.heads, x ∈ U.heads) ∧ HeadStep (sp := sp) t A U ∧
          ((epbsAC sp).step i A Φ t call).1.heads = (receive sp U t (.head v)).heads := by
  have msg (U : State sp.n) (hU : HeadStep (sp := sp) t A U) :
      HeadStep (sp := sp) t A
        (tryHead sp (optimistic sp U (eraseFrame Φ) t) (eraseFrame Φ) t i).1 ∧
      ∀ em ∈ (tryHead sp (optimistic sp U (eraseFrame Φ) t) (eraseFrame Φ) t i).2, ∀ v,
        em.msg = .head v → v.slot = sp.slot t ∧
        ∃ W : State sp.n, (∀ x ∈ A.heads, x ∈ W.heads) ∧ HeadStep (sp := sp) t A W ∧
          (tryHead sp (optimistic sp U (eraseFrame Φ) t) (eraseFrame Φ) t i).1.heads =
            (receive sp W t (.head v)).heads := by
    obtain ⟨h1, h2⟩ := headStep_tryHead (optimistic sp U (eraseFrame Φ) t) (eraseFrame Φ) t i
    have hO : HeadStep (sp := sp) t A (optimistic sp U (eraseFrame Φ) t) :=
      hU.trans (HeadStep.of_eq (optimistic_heads _ _ _))
    refine ⟨hO.trans h1, fun em hem v hv => ?_⟩
    obtain ⟨hs, W, hW, he⟩ := h2 em hem v hv
    have hW' : HeadStep (sp := sp) t A W := hO.trans (HeadStep.of_eq hW)
    exact ⟨hs, W, hW'.1, hW', he⟩
  have hE : (eraseState A).heads = A.heads := rfl
  cases call with
  | tick =>
    obtain ⟨h1, h2⟩ := headStep_tick (eraseState A) (eraseFrame Φ) t i
    refine ⟨(HeadStep.of_eq hE).trans h1, fun em hem v hv => ?_⟩
    obtain ⟨hs, W, hW, he⟩ := h2 em hem v hv
    exact ⟨hs, W, fun x hx => hW ▸ hx, HeadStep.of_eq hW, he⟩
  | proposal =>
    refine ⟨HeadStep.of_eq ?_, fun em hem => by cases hem⟩
    change (proposal sp (eraseState A) (eraseFrame Φ) t).1.heads = A.heads
    unfold proposal
    dsimp only
    split <;> rfl
  | toFG => exact ⟨HeadStep.of_eq rfl, fun em hem => by cases hem⟩
  | message m =>
    exact msg _ ((HeadStep.of_eq hE).trans (headStep_receive (eraseState A) t m))
  | block B =>
    refine msg _ (HeadStep.of_eq ?_)
    split <;> rfl
  | restart => exact absurd rfl hc

/-- A receipt adds to the pool only the received HEAD, stamped at the call. -/
private theorem receive_new (A : State sp.n) (t : Time) (m : Message sp.n) :
    ∀ x ∈ (receive sp A t m).heads, x ∉ A.heads → m = .head x.1 ∧ x.2 = t := by
  classical
  intro x hx hn
  cases m with
  | head v =>
    rw [receive_head_eq] at hx
    unfold Pool.receive at hx
    dsimp only at hx
    split_ifs at hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨rfl, rfl⟩
      · exact absurd hx hn
    · exact absurd hx hn
  | ptc _ => exact absurd hx hn
  | bid _ => dsimp only [receive] at hx; split at hx <;> exact absurd hx hn
  | envelope _ => dsimp only [receive] at hx; split at hx <;> exact absurd hx hn
  | observation _ => dsimp only [receive] at hx; split at hx <;> exact absurd hx hn

/-- A HEAD attempt adds to the pool only its emitted ballot, stamped at the call. -/
private theorem tryHead_new (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    ∀ x ∈ (tryHead sp A Φ t i).1.heads, x ∉ A.heads →
      (∃ em ∈ (tryHead sp A Φ t i).2, em.msg = .head x.1) ∧ x.2 = t := by
  intro x hx hn
  obtain ⟨h1, h2⟩ := headStep_tryHead A Φ t i
  rcases h1.2.1 x hx with h | -
  · exact absurd h hn
  -- the pool changed, so the attempt emitted
  classical
  revert hx h2
  unfold tryHead
  dsimp only
  generalize hw : walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.heads = A.heads := by
    rw [← show (walk sp A Φ t false).1.heads = A.heads from rfl, hw]
  split
  · exact fun hx => absurd hx hn
  split
  · exact fun hx => absurd hx hn
  split
  · exact fun hx => absurd (hU ▸ hx) hn
  intro hx _
  rw [optimistic_heads] at hx
  obtain ⟨hm, ht⟩ := receive_new _ t _ x hx (by
    change x ∉ U.heads; rw [hU]; exact hn)
  exact ⟨⟨_, List.mem_singleton_self _, (Message.head.inj hm) ▸ rfl⟩, ht⟩

/-- **A non-restart AC call adds to the pool only its received HEAD or an emitted one**, stamped
at the call. -/
theorem step_new_heads (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) (hc : call ≠ .restart) :
    ∀ x ∈ ((epbsAC sp).step i A Φ t call).1.heads, x ∉ A.heads → x.2 = t ∧
      (call = .message (.head x.1) ∨
        ∃ em ∈ ((epbsAC sp).step i A Φ t call).2, em.msg = .head x.1) := by
  classical
  intro x hx hn
  have hE : (eraseState A).heads = A.heads := rfl
  have msg (U : State sp.n) (hx : x ∈ (tryHead sp (optimistic sp U (eraseFrame Φ) t)
      (eraseFrame Φ) t i).1.heads) :
      x ∈ U.heads ∨ ((∃ em ∈ (tryHead sp (optimistic sp U (eraseFrame Φ) t)
        (eraseFrame Φ) t i).2, em.msg = .head x.1) ∧ x.2 = t) := by
    by_cases h : x ∈ U.heads
    · exact Or.inl h
    · exact Or.inr (tryHead_new _ _ _ _ x hx (by rw [optimistic_heads]; exact h))
  cases call with
  | tick =>
    change x ∈ (tick sp (eraseState A) (eraseFrame Φ) t i).1.heads at hx
    change x.2 = t ∧ (_ ∨ ∃ em ∈ (tick sp (eraseState A) (eraseFrame Φ) t i).2, _)
    revert hx
    unfold tick
    dsimp only
    split
    · exact fun hx => absurd hx hn
    split
    · intro hx
      obtain ⟨h1, h2⟩ := tryHead_new _ _ _ _ x hx (hE ▸ hn)
      exact ⟨h2, Or.inr h1⟩
    split
    · have hU : (if sp.slot t = 0 then eraseState A else
          regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)).heads = A.heads := by
        split
        · rfl
        · unfold regular record
          dsimp only
          split <;> (try split_ifs) <;> rfl
      generalize (if sp.slot t = 0 then eraseState A else
        regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)) = U at hU ⊢
      split
      · intro hx
        obtain ⟨hm, -⟩ := receive_new _ t _ x hx (by rw [hU]; exact hn)
        cases hm
      · exact fun hx => absurd (hU ▸ hx) hn
    · exact fun hx => absurd hx hn
  | proposal =>
    have : ((epbsAC sp).step i A Φ t .proposal).1.heads = A.heads := by
      change (proposal sp (eraseState A) (eraseFrame Φ) t).1.heads = A.heads
      unfold proposal
      dsimp only
      split <;> rfl
    exact absurd (this ▸ hx) hn
  | toFG => exact absurd hx hn
  | message m =>
    rcases msg _ hx with h | ⟨h1, h2⟩
    · obtain ⟨hm, ht⟩ := receive_new _ t m x h (hE ▸ hn)
      exact ⟨ht, Or.inl (by rw [hm])⟩
    · exact ⟨h2, Or.inr h1⟩
  | block B =>
    rcases msg _ hx with h | ⟨h1, h2⟩
    · refine absurd ?_ hn
      revert h
      split <;> exact id
    · exact ⟨h2, Or.inr h1⟩
  | restart => exact absurd rfl hc

/-- `step_message`: the pool a message call leaves contains the pool its receipt leaves. -/
theorem step_message_heads (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (m : Message sp.n) :
    ∀ x ∈ (receive sp (eraseState A) t m).heads,
      x ∈ ((epbsAC sp).step i A Φ t (.message m)).1.heads := by
  intro x hx
  have h := (headStep_tryHead (optimistic sp (receive sp (eraseState A) t m) (eraseFrame Φ) t)
    (eraseFrame Φ) t i).1.1 x
  rw [optimistic_heads] at h
  exact h hx

/-- A HEAD attempt emits only HEAD ballots. -/
private theorem tryHead_emits (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    ∀ em ∈ (tryHead sp A Φ t i).2, ∃ v, em.msg = .head v := by
  classical
  unfold tryHead
  dsimp only
  split
  · exact fun _ he => by cases he
  split
  · exact fun _ he => by cases he
  split
  · exact fun _ he => by cases he
  intro em hem
  obtain rfl := List.mem_singleton.mp hem
  exact ⟨_, rfl⟩

/-- **Every AC call other than a restart keeps the envelope receipts**; a received envelope is
held after the call unless it is rooted at genesis (which carries no payload, so its envelope is
dropped); no call emits an envelope. -/
theorem envelopes_step (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) (hc : call ≠ .restart) :
    (∀ x ∈ A.envelopes, x ∈ ((epbsAC sp).step i A Φ t call).1.envelopes) ∧
      (∀ P, call = .message (.envelope P) →
        (∃ u, (P, u) ∈ ((epbsAC sp).step i A Φ t call).1.envelopes) ∨ P.root = sp.genesisRoot) ∧
      ∀ em ∈ ((epbsAC sp).step i A Φ t call).2, ∀ P, em.msg ≠ .envelope P := by
  classical
  cases call with
  | tick =>
    refine ⟨fun x hx => ?_, fun P h => (nomatch h), fun em hem P hP => ?_⟩
    · change x ∈ (tick sp (eraseState A) (eraseFrame Φ) t i).1.envelopes
      rw [tick_envelopes]; exact hx
    · change em ∈ (tick sp (eraseState A) (eraseFrame Φ) t i).2 at hem
      unfold tick at hem
      dsimp only at hem
      split_ifs at hem
      · obtain ⟨v, hv⟩ := tryHead_emits _ _ _ _ em hem
        rw [hv] at hP; cases hP
      · cases hem with
        | head => cases hP
        | tail _ h => cases h
      · cases hem
      · cases hem with
        | head => cases hP
        | tail _ h => cases h
      all_goals cases hem
  | proposal =>
    refine ⟨fun x hx => ?_, fun P h => (nomatch h), fun em hem => (nomatch hem)⟩
    change x ∈ (proposal sp (eraseState A) (eraseFrame Φ) t).1.envelopes
    unfold proposal
    dsimp only
    split <;> exact hx
  | toFG => exact ⟨fun x hx => hx, fun P h => (nomatch h), fun em hem => (nomatch hem)⟩
  | message m =>
    have he : ((epbsAC sp).step i A Φ t (.message m)).1.envelopes =
        (receive sp (eraseState A) t m).envelopes :=
      (tryHead_envelopes ..).trans (optimistic_envelopes ..)
    refine ⟨fun x hx => ?_, fun P h => ?_, fun em hem P hP => ?_⟩
    · rw [he]
      cases m <;> dsimp only [receive] <;> (try split) <;> (try exact hx)
      · exact List.mem_cons_of_mem _ hx
    · cases h
      rw [he]
      dsimp only [receive]
      split
      · rename_i hh; exact hh
      · exact .inl ⟨t, List.mem_cons_self⟩
    · obtain ⟨v, hv⟩ := tryHead_emits _ _ _ _ em hem
      rw [hv] at hP; cases hP
  | block B =>
    refine ⟨fun x hx => ?_, fun P h => (nomatch h), fun em hem P hP => ?_⟩
    · change x ∈ (tryHead sp (optimistic sp _ (eraseFrame Φ) t) (eraseFrame Φ) t i).1.envelopes
      rw [tryHead_envelopes, optimistic_envelopes]
      split <;> exact hx
    · obtain ⟨v, hv⟩ := tryHead_emits _ _ _ _ em hem
      rw [hv] at hP; cases hP
  | restart => exact absurd rfl hc

/-- **A call adds only envelopes not rooted at genesis**: every envelope the call leaves was
held before it or is rooted away from genesis (genesis carries no payload, so its envelope is
dropped on receipt). -/
theorem envelopes_step_new (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) :
    ∀ x ∈ ((epbsAC sp).step i A Φ t call).1.envelopes,
      x ∈ A.envelopes ∨ x.1.root ≠ sp.genesisRoot := by
  classical
  intro x hx
  cases call with
  | tick =>
    change x ∈ (tick sp (eraseState A) (eraseFrame Φ) t i).1.envelopes at hx
    rw [tick_envelopes] at hx; exact .inl hx
  | proposal =>
    change x ∈ (proposal sp (eraseState A) (eraseFrame Φ) t).1.envelopes at hx
    unfold proposal at hx
    dsimp only at hx
    split at hx <;> exact .inl hx
  | toFG => exact .inl hx
  | message m =>
    have he : ((epbsAC sp).step i A Φ t (.message m)).1.envelopes =
        (receive sp (eraseState A) t m).envelopes :=
      (tryHead_envelopes ..).trans (optimistic_envelopes ..)
    rw [he] at hx
    cases m <;> dsimp only [receive] at hx <;> (try split at hx) <;> (try exact .inl hx)
    rename_i hn
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inr fun hg => hn (.inr hg)
    · exact .inl hx
  | block B =>
    change x ∈ (tryHead sp (optimistic sp _ (eraseFrame Φ) t) (eraseFrame Φ) t i).1.envelopes at hx
    rw [tryHead_envelopes, optimistic_envelopes] at hx
    split at hx <;> exact .inl hx
  | restart => exact .inl hx

/-- **An emitted FULL HEAD's target is ready at the attempt**: when the frame holds its root `F`,
the target names a frame block whose payload a held envelope binds. -/
theorem tryHead_full_ready (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (hF : Φ.F ∈ Φ.tree) : ∀ e ∈ (tryHead sp A Φ t self).2, ∀ h : HeadVote sp.n,
      e.msg = .head h → h.target.status = .full →
      ∃ B ∈ Φ.tree, B.root = h.target.root ∧ ∃ p, A.holds p ∧ p.Binds B id := by
  classical
  have hW : ∃ B ∈ Φ.tree, B.root = (walk sp A Φ t false).2.1.root := by
    unfold walk
    dsimp only
    have hb := fun x => (beacon_mem (sp := sp) (Φ := Φ) x).elim id (fun h => h ▸ hF)
    exact root_of_extends ⟨_, hb _, rfl⟩ (headWalk_extends _ _ _ _ _ _ _ _ _ _ (hb _))
  intro e he h hm hfull
  unfold tryHead at he
  dsimp only at he
  generalize walk sp A Φ t false = w at hW he
  obtain ⟨U, H, d⟩ := w
  dsimp only at hW he
  split at he
  · cases he
  split at he
  · cases he
  split at he
  · cases he
  rw [List.mem_singleton] at he
  subst he
  cases hm
  -- the presented target is FULL only if the chosen node is
  have hpres : ∀ (x : Node) (b : Bool), (present x b).status = .full → x.status = .full ∧
      (present x b).root = x.root := by
    intro x b hx
    unfold present at hx ⊢
    dsimp only at hx ⊢
    split_ifs at hx
    exact ⟨hx, rfl⟩
  -- a FULL ready node in the frame
  have use : ∀ x : Node, x.status = .full → (∃ B ∈ Φ.tree, B.root = x.root) →
      (∀ C ∈ Φ.tree, Extends Φ ⟨C.root, .full⟩ x → ReadyPayload C A.holds
        (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
          (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id) →
      ∃ B ∈ Φ.tree, B.root = x.root ∧ ∃ p, A.holds p ∧ p.Binds B id := by
    intro x hx ⟨B, hB, hr⟩ hready
    have hxe : (⟨B.root, .full⟩ : Node) = x := by
      cases x; simp only at hx hr; subst hx; rw [hr]
    obtain ⟨p, hp, hb, -⟩ := hready B hB (hxe ▸ .refl)
    exact ⟨B, hB, hr, p, hp, hb⟩
  obtain ⟨hxs, hxr⟩ := hpres _ _ hfull
  rw [hxr]
  split_ifs at hxs ⊢ with hready
  · exact use H hxs hW hready
  · generalize hy : Confirmation.deepest Φ _ = y at hxs ⊢
    cases y with
    | none => simp at hxs
    | some y =>
      have hspec := (Confirmation.deepest_spec hy).1
      exact use y hxs (root_of_extends ⟨Φ.F, hF, rfl⟩ hspec.1) hspec.2.2

/-- New tallies on top of `A`'s, none with an emitted HEAD. -/
private def NoneExt (A U : State sp.n) : Prop :=
  ∃ qs, U.tallies = qs ++ A.tallies ∧ ∀ q ∈ qs, q.emittedHead = none

private theorem NoneExt.trans {A U W : State sp.n} (h : NoneExt A U) (k : NoneExt U W) :
    NoneExt A W := by
  obtain ⟨xs, hx, hxs⟩ := h
  obtain ⟨ys, hy, hys⟩ := k
  exact ⟨ys ++ xs, by rw [hy, hx, List.append_assoc], fun q hq =>
    (List.mem_append.mp hq).elim (hys q) (hxs q)⟩

private theorem NoneExt.of_eq {A U : State sp.n} (h : U.tallies = A.tallies) : NoneExt A U :=
  ⟨[], h, by simp⟩

private theorem optimistic_noneExt (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    NoneExt A (optimistic sp A Φ t) ∧ (optimistic sp A Φ t).restartTime = A.restartTime := by
  classical
  have record (U : State sp.n) (x : Node) : (record sp U Φ x).tallies = U.tallies ∧
      (record sp U Φ x).restartTime = U.restartTime := by
    unfold record
    split <;> exact ⟨rfl, rfl⟩
  unfold optimistic
  dsimp only
  split <;> split_ifs <;> first
    | exact ⟨⟨[], rfl, by simp⟩, rfl⟩
    | exact ⟨⟨[_], rfl, by simp⟩, rfl⟩
    | exact ⟨⟨[], (record _ _).1, by simp⟩, (record _ _).2⟩
    | exact ⟨⟨[_], (record _ _).1, by simp⟩, (record _ _).2⟩

private theorem receive_state (A : State sp.n) (t : Time) (m : Message sp.n) :
    (receive sp A t m).tallies = A.tallies ∧ (receive sp A t m).restartTime = A.restartTime := by
  cases m <;> simp only [receive] <;> (try split) <;> simp

private theorem regular_noneExt (A : State sp.n) (Φ : Frame sp.n) (t : Time) (s : Nat) :
    NoneExt A (regular sp A Φ t s) ∧ (regular sp A Φ t s).restartTime = A.restartTime := by
  unfold regular
  dsimp only
  split
  · exact ⟨⟨[_], rfl, by simp⟩, rfl⟩
  · simp only [record]
    split_ifs <;> exact ⟨⟨[_], rfl, by simp⟩, rfl⟩

/-- An emitted HEAD `h` of the tally `q` with a FULL target names a block of the tally's frame
whose payload an envelope held in `U` binds, when the frame holds its root. -/
def FullReady (q : Tally sp.n) (h : HeadVote sp.n) (U : State sp.n) : Prop :=
  q.frame.F ∈ q.frame.tree → h.target.status = .full →
    ∃ B ∈ q.frame.tree, B.root = h.target.root ∧ ∃ p, U.holds p ∧ p.Binds B id

theorem fullReady_iff {q : Tally sp.n} {h : HeadVote sp.n} {U : State sp.n} :
    FullReady q h U ↔ q.frame.F ∈ q.frame.tree → h.target.status = .full →
    ∃ B ∈ q.frame.tree, B.root = h.target.root ∧ ∃ p, U.holds p ∧ p.Binds B id := Iff.rfl

theorem FullReady.mono {q : Tally sp.n} {h : HeadVote sp.n} {U W : State sp.n}
    (hr : FullReady q h U) (hUW : ∀ x ∈ U.envelopes, x ∈ W.envelopes) : FullReady q h W :=
  fun hF hf => let ⟨B, hB, hBr, p, ⟨u, hu⟩, hb⟩ := hr hF hf; ⟨B, hB, hBr, p, ⟨u, hUW _ hu⟩, hb⟩

/-- New tallies of a step on top of `A`'s, each with an emitted HEAD emitted by the step, at a
time where `A` is joined, ready when FULL. -/
private def CastLog (Φ : Frame sp.n) (A U : State sp.n) (es : List (Em sp)) : Prop :=
  ∃ qs, U.tallies = qs ++ A.tallies ∧ ∀ q ∈ qs, ∀ h, q.emittedHead = some h →
    (∃ em ∈ es, em.msg = .head h) ∧ joined sp A q.time ∧ FullReady q h U ∧ q.frame = Φ

private theorem CastLog.of_noneExt {Φ : Frame sp.n} {A U : State sp.n} {es : List (Em sp)}
    (h : NoneExt A U) : CastLog Φ A U es :=
  let ⟨qs, hq, hn⟩ := h
  ⟨qs, hq, fun q hm h' hh => by rw [hn q hm] at hh; cases hh⟩

private theorem joined_congr {A A' : State sp.n} {t : Time} (h : A'.restartTime = A.restartTime)
    (hj : joined sp A' t) : joined sp A t := by
  unfold joined at hj ⊢; rwa [h] at hj

private theorem tryHead_castLog (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    CastLog Φ A (tryHead sp A Φ t k).1 (tryHead sp A Φ t k).2 := by
  obtain ⟨qs, hqs, hcast⟩ := tryHead_cast sp A Φ t k
  refine ⟨qs, hqs, fun q hq h hh => ?_⟩
  obtain ⟨-, hfr, ht, -, -, hj, -, e, he, hm⟩ := hcast q hq h hh
  refine ⟨⟨e, he, hm⟩, ht ▸ hj, fun hF hfull => ?_, hfr⟩
  rw [hfr] at hF ⊢
  obtain ⟨B, hB, hBr, p, hp, hb⟩ := tryHead_full_ready A Φ t k hF e he h hm hfull
  exact ⟨B, hB, hBr, p, by unfold State.holds; rw [tryHead_envelopes]; exact hp, hb⟩

private theorem tryHead_restart (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (tryHead sp A Φ t k).1.restartTime = A.restartTime := by
  unfold tryHead
  dsimp only
  generalize hw : walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hr : U.restartTime = A.restartTime := by
    rw [← show (walk sp A Φ t false).1.restartTime = A.restartTime from rfl, hw]
  split
  · rfl
  split
  · rfl
  split
  · exact hr
  rw [(optimistic_noneExt _ _ _).2, (receive_state _ _ _).2, hr]

private theorem tick_castLog (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    CastLog Φ A (tick sp A Φ t k).1 (tick sp A Φ t k).2 ∧
      (tick sp A Φ t k).1.restartTime = A.restartTime := by
  classical
  unfold tick
  dsimp only
  split
  · exact ⟨.of_noneExt (.of_eq rfl), rfl⟩
  split
  · exact ⟨tryHead_castLog .., tryHead_restart ..⟩
  split
  · generalize hU : (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)) = U
    have h₀ : NoneExt A U ∧ U.restartTime = A.restartTime := by
      rw [← hU]
      split
      · exact ⟨.of_eq rfl, rfl⟩
      · exact regular_noneExt ..
    split
    · refine ⟨.of_noneExt (h₀.1.trans ⟨[_], (receive_state _ _ _).1, by simp⟩),
        (receive_state _ _ _).2.trans h₀.2⟩
    · exact ⟨.of_noneExt h₀.1, h₀.2⟩
  · exact ⟨.of_noneExt (.of_eq rfl), rfl⟩

/-- The regular tally of the tick at `ts(s+1) + 2Δ` on `A`: it reads exactly `A`'s slot-`s`
pool, and supports exactly the entries stamped before the early cut `ts s + 2Δ` whose target is
resolved before it; `A` is joined then. -/
def RegTally (A : State sp.n) (q : Tally sp.n) : Prop :=
  q.time = sp.ts (q.slot + 1 : Nat) + 2 * sp.Δ ∧ joined sp A q.time ∧
    (∀ a u, (a, u) ∈ A.heads → a.slot = q.slot → a ∈ q.heads.held) ∧
    (∀ a ∈ q.heads.support, ∃ u < sp.ts q.slot + 2 * sp.Δ,
      (a, u) ∈ A.heads ∧ a.slot = q.slot) ∧
    (∀ a ∈ q.heads.held, ∃ u, (a, u) ∈ A.heads ∧ a.slot = q.slot) ∧
    ∀ a u, (a, u) ∈ A.heads → a.slot = q.slot → u < sp.ts q.slot + 2 * sp.Δ →
      (eraseState A).headStamp q.frame a < Goldilocks.AC.ETime.of (sp.ts q.slot + 2 * sp.Δ) →
      a ∈ q.heads.support

theorem regTally_iff {A : State sp.n} {q : Tally sp.n} :
    RegTally A q ↔ q.time = sp.ts (q.slot + 1 : Nat) + 2 * sp.Δ ∧ joined sp A q.time ∧
      (∀ a u, (a, u) ∈ A.heads → a.slot = q.slot → a ∈ q.heads.held) ∧
      (∀ a ∈ q.heads.support, ∃ u < sp.ts q.slot + 2 * sp.Δ,
        (a, u) ∈ A.heads ∧ a.slot = q.slot) ∧
      (∀ a ∈ q.heads.held, ∃ u, (a, u) ∈ A.heads ∧ a.slot = q.slot) ∧
      ∀ a u, (a, u) ∈ A.heads → a.slot = q.slot → u < sp.ts q.slot + 2 * sp.Δ →
        (eraseState A).headStamp q.frame a < Goldilocks.AC.ETime.of (sp.ts q.slot + 2 * sp.Δ) →
        a ∈ q.heads.support :=
  Iff.rfl

/-- New tallies on top of `A`'s, none regular. -/
private def NoReg (A U : State sp.n) : Prop :=
  ∃ qs, U.tallies = qs ++ A.tallies ∧ ∀ q ∈ qs, q.kind ≠ .regular

private theorem NoReg.trans {A U W : State sp.n} (h : NoReg A U) (k : NoReg U W) :
    NoReg A W := by
  obtain ⟨xs, hx, hxs⟩ := h
  obtain ⟨ys, hy, hys⟩ := k
  exact ⟨ys ++ xs, by rw [hy, hx, List.append_assoc], fun q hq =>
    (List.mem_append.mp hq).elim (hys q) (hxs q)⟩

private theorem NoReg.of_eq {A U : State sp.n} (h : U.tallies = A.tallies) : NoReg A U :=
  ⟨[], h, by simp⟩

private theorem optimistic_noReg (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    NoReg A (optimistic sp A Φ t) := by
  classical
  have record (U : State sp.n) (x : Node) : (record sp U Φ x).tallies = U.tallies := by
    unfold record
    split <;> rfl
  unfold optimistic
  dsimp only
  split <;> split_ifs <;> first
    | exact ⟨[], rfl, by simp⟩
    | exact ⟨[_], rfl, by simp⟩
    | exact ⟨[], record _ _, by simp⟩
    | exact ⟨[_], record _ _, by simp⟩

private theorem walk_noReg (A : State sp.n) (Φ : Frame sp.n) (t : Time) (b c : Bool) :
    NoReg A (walk sp A Φ t b c).1 := by
  refine ⟨[_], rfl, ?_⟩
  simp only [List.mem_singleton]
  rintro q rfl
  dsimp only
  split <;> simp

private theorem tryHead_noReg (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    NoReg A (tryHead sp A Φ t i).1 := by
  classical
  unfold tryHead
  dsimp only
  split
  · exact .of_eq rfl
  generalize hw : walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hT := congrArg (fun w : State sp.n × Node × _ => w.1.tallies) hw
  have hshape : ∃ q, U.tallies = q :: A.tallies ∧ q.kind = .voter := by
    rw [← hT]; exact ⟨_, rfl, rfl⟩
  obtain ⟨q₀, hU, hk⟩ := hshape
  dsimp only
  split
  · exact .of_eq rfl
  split
  · exact ⟨[q₀], hU, by simp [hk]⟩
  refine NoReg.trans ?_ (optimistic_noReg _ _ _)
  refine NoReg.trans ?_ (NoReg.of_eq (receive_state _ _ _).1)
  refine ⟨[?q], ?h1, ?h2⟩
  case h1 =>
    change List.modifyHead _ U.tallies = _
    rw [hU]; rfl
  case h2 => simp [hk]

private theorem regular_tallies_eq (A : State sp.n) (Φ : Frame sp.n) (t : Time) (s : Nat) :
    (regular sp A Φ t s).tallies = ⟨.regular, Φ, t, s,
      {A.headView Φ s ⊤ with support :=
        (A.headView Φ s (Goldilocks.AC.ETime.of (sp.ts s + 2 * sp.Δ))).support},
      none, none, none⟩ :: A.tallies := by
  unfold regular
  dsimp only
  split
  · rfl
  · simp only [record]
    split_ifs <;> rfl

private theorem regTally_of (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (hj : joined sp A t) (ht : t = sp.ts (sp.slot t) + 2 * sp.Δ) (h0 : sp.slot t ≠ 0) :
    RegTally (sp := sp) A ⟨.regular, Φ, t, sp.slot t - 1,
      {(eraseState A).headView Φ (sp.slot t - 1) ⊤ with support :=
        ((eraseState A).headView Φ (sp.slot t - 1)
          (Goldilocks.AC.ETime.of (sp.ts (sp.slot t - 1 : Nat) + 2 * sp.Δ))).support},
      none, none, none⟩ := by
  classical
  have hs : sp.slot t - 1 + 1 = sp.slot t := by omega
  refine ⟨by dsimp only; rw [hs]; exact ht, hj, fun a u hu ha => ?_, fun a ha => ?_,
    fun a ha => ?_, fun a u hu ha hut hst => ?_⟩
  · dsimp only
    unfold State.headView Pool.read
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
    exact ⟨(a, u), ⟨hu, decide_eq_true ⟨ha, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top u)⟩⟩,
      rfl⟩
  · dsimp only at ha
    unfold State.headView Pool.read at ha
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter] at ha
    obtain ⟨⟨⟨a', u⟩, ⟨hm, hc⟩, rfl⟩, -⟩ := ha
    obtain ⟨hsl, hlt⟩ := of_decide_eq_true hc
    exact ⟨u, WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp hlt), hm, hsl⟩
  · dsimp only at ha
    unfold State.headView Pool.read at ha
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at ha
    obtain ⟨⟨a', u⟩, ⟨hm, hc⟩, rfl⟩ := ha
    exact ⟨u, hm, (of_decide_eq_true hc).1⟩
  · dsimp only
    unfold State.headView Pool.read
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter]
    refine ⟨⟨(a, u), ⟨hu, decide_eq_true ⟨ha, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr
      hut)⟩⟩, rfl⟩, hst⟩

/-- A regular tally added by an AC call reads the pre-call pool and records the call's frame. -/
theorem regular_step_with_frame (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) (hc : call ≠ .restart) :
    ∃ qs, ((epbsAC sp).step i A Φ t call).1.tallies = qs ++ A.tallies ∧
      ∀ q ∈ qs, q.kind = .regular → call = .tick ∧ q.time = t ∧ RegTally (sp := sp) A q ∧
        q.frame = eraseFrame Φ := by
  classical
  have ofNo {U : State sp.n} (h : NoReg A U) : ∃ qs, U.tallies = qs ++ A.tallies ∧
      ∀ q ∈ qs, q.kind = .regular → call = .tick ∧ q.time = t ∧ RegTally (sp := sp) A q ∧
        q.frame = eraseFrame Φ :=
    let ⟨qs, hq, hn⟩ := h
    ⟨qs, hq, fun q hm hk => absurd hk (hn q hm)⟩
  cases call with
  | tick =>
    change ∃ qs, (tick sp (eraseState A) (eraseFrame Φ) t i).1.tallies = qs ++ A.tallies ∧ _
    unfold tick
    dsimp only
    split
    · exact ⟨[], rfl, by simp⟩
    rename_i hj
    split
    · exact ofNo (tryHead_noReg _ _ _ _)
    split
    · rename_i ht
      by_cases h0 : sp.slot t = 0
      · have hU : (if sp.slot t = 0 then eraseState A else
            regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)) = eraseState A := by
          simp only [h0, ↓reduceIte]
        rw [hU]
        split
        · obtain ⟨xs, hx, hxs⟩ := walk_noReg (eraseState A) (eraseFrame Φ) t false true
          exact ⟨xs, by change (walk sp _ _ t false true).1.tallies = _; exact hx,
            fun q hm hk => absurd hk (hxs q hm)⟩
        · exact ⟨[], rfl, by simp⟩
      · have hU : (if sp.slot t = 0 then eraseState A else
            regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)) =
            regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1) := by
          simp only [h0, ↓reduceIte]
        rw [hU]
        obtain ⟨qr, hR, hRT, hRt, hRf⟩ : ∃ qr,
            (regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)).tallies =
              qr :: A.tallies ∧ RegTally (sp := sp) A qr ∧ qr.time = t ∧ qr.frame = eraseFrame Φ :=
          ⟨_, regular_tallies_eq (eraseState A) (eraseFrame Φ) t (sp.slot t - 1),
            regTally_of A (eraseFrame Φ) t (not_not.mp hj) ht h0, rfl, rfl⟩
        split
        · obtain ⟨xs, hx, hxs⟩ := walk_noReg
            (regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)) (eraseFrame Φ) t false true
          refine ⟨xs ++ [qr], ?_, fun q hm hk => ?_⟩
          · change (walk sp _ _ t false true).1.tallies = _
            rw [hx, hR, List.append_assoc]; rfl
          · rcases List.mem_append.mp hm with hm | hm
            · exact absurd hk (hxs q hm)
            · obtain rfl := List.mem_singleton.mp hm
              exact ⟨rfl, hRt, hRT, hRf⟩
        · refine ⟨[qr], hR, fun q hm _ => ?_⟩
          obtain rfl := List.mem_singleton.mp hm
          exact ⟨rfl, hRt, hRT, hRf⟩
    · exact ⟨[], rfl, by simp⟩
  | proposal =>
    change ∃ qs, (proposal sp (eraseState A) (eraseFrame Φ) t).1.tallies = qs ++ A.tallies ∧ _
    unfold proposal
    dsimp only
    split
    · exact ⟨[], rfl, by simp⟩
    · exact ofNo (walk_noReg _ _ _ _ _)
  | toFG => exact ⟨[], rfl, by simp⟩
  | message m =>
    exact ofNo (((NoReg.of_eq (receive_state (eraseState A) t m).1).trans
      (optimistic_noReg _ _ _)).trans (tryHead_noReg _ _ _ _))
  | block B =>
    have hU : (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧ C.root = (eraseBlock B).root then
        eraseState A else
        {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks}).tallies =
        A.tallies := by split <;> rfl
    exact ofNo (((NoReg.of_eq hU).trans (optimistic_noReg _ _ _)).trans (tryHead_noReg _ _ _ _))
  | restart => exact absurd rfl hc

/-- **The regular tallies of an AC call** are its tick's at `ts(s+1) + 2Δ`, read from the
pre-call pool (`RegTally`). -/
theorem regular_step (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) (hc : call ≠ .restart) :
    ∃ qs, ((epbsAC sp).step i A Φ t call).1.tallies = qs ++ A.tallies ∧
      ∀ q ∈ qs, q.kind = .regular → call = .tick ∧ q.time = t ∧ RegTally (sp := sp) A q := by
  obtain ⟨qs, hqs, hreg⟩ := regular_step_with_frame A Φ t i call hc
  refine ⟨qs, hqs, fun q hm hk => ?_⟩
  obtain ⟨hcall, ht, hq, -⟩ := hreg q hm hk
  exact ⟨hcall, ht, hq⟩

/-- An optimistic tally read in its slot before `ts s + 2Δ`, whose supporters are pooled in
`P`. -/
def OptTally (P : State sp.n) (q : Tally sp.n) : Prop :=
  q.slot = sp.slot q.time ∧ q.time < sp.ts q.slot + 2 * sp.Δ ∧
    ∀ a ∈ q.heads.support, ∃ u, (a, u) ∈ P.heads ∧ a.slot = q.slot

theorem optTally_iff {P : State sp.n} {q : Tally sp.n} :
    OptTally P q ↔ q.slot = sp.slot q.time ∧ q.time < sp.ts q.slot + 2 * sp.Δ ∧
    ∀ a ∈ q.heads.support, ∃ u, (a, u) ∈ P.heads ∧ a.slot = q.slot := Iff.rfl

/-- New tallies on top of `A`'s; the optimistic ones are `OptTally U`. -/
private def OptLog (A U : State sp.n) : Prop :=
  ∃ qs, U.tallies = qs ++ A.tallies ∧ ∀ q ∈ qs, q.kind = .optimistic → OptTally (sp := sp) U q

private theorem OptLog.trans {A U W : State sp.n} (h : OptLog A U) (k : OptLog U W)
    (hh : ∀ x ∈ U.heads, x ∈ W.heads) : OptLog A W := by
  obtain ⟨xs, hx, hxs⟩ := h
  obtain ⟨ys, hy, hys⟩ := k
  refine ⟨ys ++ xs, by rw [hy, hx, List.append_assoc], fun q hq hk => ?_⟩
  rcases List.mem_append.mp hq with hq | hq
  · exact hys q hq hk
  · obtain ⟨h1, h2, h3⟩ := hxs q hq hk
    exact ⟨h1, h2, fun a ha => let ⟨u, hu, hs⟩ := h3 a ha; ⟨u, hh _ hu, hs⟩⟩

private theorem OptLog.of_eq {A U : State sp.n} (h : U.tallies = A.tallies) : OptLog A U :=
  ⟨[], h, by simp⟩

/-- New tallies of no given kind. -/
private def NoKind (k : TallyKind) (A U : State sp.n) : Prop :=
  ∃ qs, U.tallies = qs ++ A.tallies ∧ ∀ q ∈ qs, q.kind ≠ k

private theorem OptLog.of_noKind {A U : State sp.n} (h : NoKind .optimistic A U) : OptLog A U :=
  let ⟨qs, hq, hn⟩ := h
  ⟨qs, hq, fun q hm hk => absurd hk (hn q hm)⟩

private theorem optimistic_optLog (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    OptLog A (optimistic sp A Φ t) := by
  classical
  have record (U : State sp.n) (x : Node) : (record sp U Φ x).tallies = U.tallies := by
    unfold record
    split <;> rfl
  have hO : ∀ (_ : joined sp A t ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ),
      OptTally (sp := sp) A
        ⟨.optimistic, Φ, t, sp.slot t, A.headView Φ (sp.slot t) ⊤, none, none, none⟩ := by
    intro h
    refine ⟨rfl, h.2.2, fun a ha => ?_⟩
    have ha' : a ∈ (A.headView Φ (sp.slot t) ⊤).support := ha
    unfold State.headView Pool.read at ha'
    exact mem_headView_held (Φ := Φ) (Finset.mem_of_mem_filter _ ha')
  suffices h : ∃ qs, (optimistic sp A Φ t).tallies = qs ++ A.tallies ∧
      ∀ q ∈ qs, q.kind = .optimistic → OptTally (sp := sp) A q by
    obtain ⟨qs, hq, hqs⟩ := h
    refine ⟨qs, hq, fun q hm hk => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hqs q hm hk
    exact ⟨h1, h2, fun a ha => by rw [optimistic_heads]; exact h3 a ha⟩
  unfold optimistic
  dsimp only
  split <;> split_ifs with hc <;> first
    | exact ⟨[], rfl, by simp⟩
    | exact ⟨[], record _ _, by simp⟩
    | exact ⟨[_], rfl, fun q hq _ => by obtain rfl := List.mem_singleton.mp hq; exact hO hc⟩
    | exact ⟨[_], (record _ _).trans rfl, fun q hq _ => by
        obtain rfl := List.mem_singleton.mp hq; exact hO hc⟩

private theorem walk_noKind (A : State sp.n) (Φ : Frame sp.n) (t : Time) (b c : Bool) :
    NoKind .optimistic A (walk sp A Φ t b c).1 := by
  refine ⟨[_], rfl, ?_⟩
  simp only [List.mem_singleton]
  rintro q rfl
  dsimp only
  split <;> simp

private theorem tryHead_optLog (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    OptLog A (tryHead sp A Φ t i).1 := by
  classical
  unfold tryHead
  dsimp only
  split
  · exact .of_eq rfl
  generalize hw : walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hT := congrArg (fun w : State sp.n × Node × _ => w.1.tallies) hw
  have hshape : ∃ q, U.tallies = q :: A.tallies ∧ q.kind = .voter := by
    rw [← hT]; exact ⟨_, rfl, rfl⟩
  have hU : U.heads = A.heads := by
    rw [← show (walk sp A Φ t false).1.heads = A.heads from rfl, hw]
  obtain ⟨q₀, hUt, hk⟩ := hshape
  dsimp only
  split
  · exact .of_eq rfl
  split
  · exact .of_noKind ⟨[q₀], hUt, by simp [hk]⟩
  refine OptLog.trans ?_ (optimistic_optLog _ _ _) (fun x hx => by rw [optimistic_heads]; exact hx)
  refine OptLog.trans ?_ (OptLog.of_eq (receive_state _ _ _).1)
    (headStep_iff.mp (headStep_receive _ t _)).1
  refine OptLog.of_noKind ⟨[?q], ?h1, ?h2⟩
  case h1 =>
    change List.modifyHead _ U.tallies = _
    rw [hUt]; rfl
  case h2 => simp [hk]

/-- **The optimistic tallies of an AC call** read in their slot before `ts s + 2Δ`, with their
supporters pooled after the call. -/
theorem optimistic_step (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) (hc : call ≠ .restart) :
    ∃ qs, ((epbsAC sp).step i A Φ t call).1.tallies = qs ++ A.tallies ∧
      ∀ q ∈ qs, q.kind = .optimistic →
        OptTally (sp := sp) ((epbsAC sp).step i A Φ t call).1 q := by
  classical
  cases call with
  | tick =>
    change OptLog A (tick sp (eraseState A) (eraseFrame Φ) t i).1
    unfold tick
    dsimp only
    split
    · exact .of_eq rfl
    split
    · exact tryHead_optLog _ _ _ _
    split
    · have hU : NoKind .optimistic A (if sp.slot t = 0 then eraseState A else
          regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)) := by
        split
        · exact ⟨[], rfl, by simp⟩
        · exact ⟨[_], regular_tallies_eq _ _ _ _, by simp⟩
      generalize (if sp.slot t = 0 then eraseState A else
        regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)) = U at hU ⊢
      obtain ⟨xs, hx, hxs⟩ := hU
      split
      · obtain ⟨ys, hy, hys⟩ := walk_noKind U (eraseFrame Φ) t false true
        refine .of_noKind ⟨ys ++ xs, ?_, fun q hq => ?_⟩
        · change (walk sp _ _ t false true).1.tallies = _
          rw [hy, hx, List.append_assoc]
        · exact (List.mem_append.mp hq).elim (hys q) (hxs q)
      · exact .of_noKind ⟨xs, hx, hxs⟩
    · exact .of_eq rfl
  | proposal =>
    change OptLog A (proposal sp (eraseState A) (eraseFrame Φ) t).1
    unfold proposal
    dsimp only
    split
    · exact .of_eq rfl
    · exact .of_noKind (walk_noKind _ _ _ _ _)
  | toFG => exact ⟨[], rfl, by simp⟩
  | message m =>
    change OptLog A (tryHead sp (optimistic sp (receive sp (eraseState A) t m) (eraseFrame Φ) t)
      (eraseFrame Φ) t i).1
    have h1 := (headStep_iff.mp (headStep_tryHead (optimistic sp (receive sp (eraseState A) t m)
      (eraseFrame Φ) t) (eraseFrame Φ) t i).1).1
    exact ((OptLog.of_eq (receive_state (eraseState A) t m).1).trans (optimistic_optLog _ _ _)
      (fun x hx => by rw [optimistic_heads]; exact hx)).trans (tryHead_optLog _ _ _ _) h1
  | block B =>
    have h1 := (headStep_iff.mp (headStep_tryHead (optimistic sp (if ∃ C u,
      (C, u) ∈ (eraseState A).blocks ∧
      C.root = (eraseBlock B).root then eraseState A else
      {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks}) (eraseFrame Φ) t)
      (eraseFrame Φ) t i).1).1
    have hU : (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧ C.root = (eraseBlock B).root then
        eraseState A else
        {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks}).tallies =
        A.tallies := by split <;> rfl
    exact ((OptLog.of_eq hU).trans (optimistic_optLog _ _ _)
      (fun x hx => by rw [optimistic_heads]; exact hx)).trans (tryHead_optLog _ _ _ _) h1
  | restart => exact absurd rfl hc

/-- Observations grow and blocks are kept. -/
private def OB (A U : State sp.n) : Prop :=
  (∀ x ∈ A.observations, x ∈ U.observations) ∧ U.blocks = A.blocks

private theorem OB.trans {A U W : State sp.n} (h : OB A U) (k : OB U W) : OB A W :=
  ⟨fun x hx => k.1 x (h.1 x hx), k.2.trans h.2⟩

private theorem OB.of_eq {A U : State sp.n} (ho : U.observations = A.observations)
    (hb : U.blocks = A.blocks) : OB A U :=
  ⟨fun _ hx => ho ▸ hx, hb⟩

private theorem receive_ob (A : State sp.n) (t : Time) (m : Message sp.n) :
    OB A (receive sp A t m) := by
  cases m <;> simp only [receive] <;> (try split) <;>
    first | exact OB.of_eq rfl rfl | exact ⟨fun x hx => List.mem_cons_of_mem _ hx, rfl⟩

private theorem optimistic_ob (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    OB A (optimistic sp A Φ t) := by
  classical
  unfold optimistic record
  dsimp only
  split <;> split_ifs <;> exact OB.of_eq rfl rfl

private theorem regular_ob (A : State sp.n) (Φ : Frame sp.n) (t : Time) (s : Nat) :
    OB A (regular sp A Φ t s) := by
  unfold regular record
  dsimp only
  split <;> (try split_ifs) <;> exact OB.of_eq rfl rfl

private theorem tryHead_ob (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    OB A (tryHead sp A Φ t i).1 := by
  unfold tryHead
  dsimp only
  generalize hw : walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : OB A U := by
    have h := OB.of_eq (A := A) (U := (walk sp A Φ t false).1) rfl rfl
    rwa [hw] at h
  split
  · exact OB.of_eq rfl rfl
  split
  · exact OB.of_eq rfl rfl
  split
  · exact ⟨hU.1, hU.2⟩
  refine OB.trans ?_ (optimistic_ob _ _ _)
  refine OB.trans ?_ (receive_ob _ _ _)
  exact ⟨hU.1, hU.2⟩

private theorem tick_ob (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    OB A (tick sp A Φ t i).1 := by
  classical
  unfold tick
  dsimp only
  split
  · exact OB.of_eq rfl rfl
  split
  · exact tryHead_ob _ _ _ _
  split
  · have hU : OB A (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)) := by
      split
      · exact OB.of_eq rfl rfl
      · exact regular_ob _ _ _ _
    generalize (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)) = U at hU ⊢
    split
    · refine hU.trans ⟨fun x hx => (receive_ob _ _ _).1 x hx, (receive_ob _ _ _).2⟩
    · exact hU
  · exact OB.of_eq rfl rfl

theorem eraseState_blocks {A : State sp.n} (hE : ∀ x ∈ A.blocks, eraseBlock x.1 = x.1) :
    (eraseState A).blocks = A.blocks := by
  change A.blocks.map (Prod.map eraseBlock id) = A.blocks
  conv_rhs => rw [← List.map_id A.blocks]
  exact List.map_congr_left fun x hx => by
    obtain ⟨B, u⟩ := x
    simp only [Prod.map, id]
    rw [hE _ hx]

/-- A non-restart AC call keeps the observations. -/
theorem obs_step (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) (hc : call ≠ .restart) :
    ∀ x ∈ A.observations, x ∈ ((epbsAC sp).step i A Φ t call).1.observations := by
  classical
  cases call with
  | tick =>
    change ∀ x ∈ (eraseState A).observations,
      x ∈ (tick sp (eraseState A) (eraseFrame Φ) t i).1.observations
    exact (tick_ob (eraseState A) (eraseFrame Φ) t i).1
  | proposal =>
    change ∀ x ∈ A.observations, x ∈ (proposal sp (eraseState A) (eraseFrame Φ) t).1.observations
    unfold proposal
    dsimp only
    split <;> exact fun x hx => hx
  | toFG => exact fun x hx => hx
  | message m =>
    change ∀ x ∈ (eraseState A).observations, x ∈ (tryHead sp (optimistic sp
      (receive sp (eraseState A) t m) (eraseFrame Φ) t) (eraseFrame Φ) t i).1.observations
    exact (((receive_ob (eraseState A) t m).trans (optimistic_ob _ (eraseFrame Φ) t)).trans
      (tryHead_ob _ (eraseFrame Φ) t i)).1
  | block B =>
    let U := if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧ C.root = (eraseBlock B).root then
      eraseState A else {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks}
    change ∀ x ∈ A.observations, x ∈
      (tryHead sp (optimistic sp U (eraseFrame Φ) t) (eraseFrame Φ) t i).1.observations
    have hUo : U.observations = A.observations := by dsimp only [U]; split <;> rfl
    exact fun x hx => ((optimistic_ob U (eraseFrame Φ) t).trans
      (tryHead_ob _ (eraseFrame Φ) t i)).1 x (hUo ▸ hx)
  | restart => exact absurd rfl hc

/-- **A non-restart AC call keeps the observations and, on erased blocks, the blocks**; a new
block entry is erased and stamped at the call. -/
theorem ob_step (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) (hc : call ≠ .restart) (hE : ∀ x ∈ A.blocks, eraseBlock x.1 = x.1) :
    (∀ x ∈ A.observations, x ∈ ((epbsAC sp).step i A Φ t call).1.observations) ∧
      (∀ x ∈ A.blocks, x ∈ ((epbsAC sp).step i A Φ t call).1.blocks) ∧
      ∀ x ∈ ((epbsAC sp).step i A Φ t call).1.blocks, eraseBlock x.1 = x.1 ∧
        (x ∈ A.blocks ∨ x.2 = t) := by
  classical
  have hEB := eraseState_blocks hE
  have conclude {U : State sp.n} (h : OB (eraseState A) U) :
      (∀ x ∈ A.observations, x ∈ U.observations) ∧ (∀ x ∈ A.blocks, x ∈ U.blocks) ∧
        ∀ x ∈ U.blocks, eraseBlock x.1 = x.1 ∧ (x ∈ A.blocks ∨ x.2 = t) := by
    rw [h.2, hEB]
    exact ⟨h.1, fun x hx => hx, fun x hx => ⟨hE x hx, Or.inl hx⟩⟩
  cases call with
  | tick => exact conclude (tick_ob _ _ _ _)
  | proposal =>
    refine conclude ?_
    change OB _ (proposal sp (eraseState A) (eraseFrame Φ) t).1
    unfold proposal
    dsimp only
    split <;> exact OB.of_eq rfl rfl
  | toFG => exact conclude (OB.of_eq rfl rfl)
  | message m =>
    exact conclude (((receive_ob _ _ _).trans (optimistic_ob _ _ _)).trans (tryHead_ob _ _ _ _))
  | block B =>
    let U := if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧ C.root = (eraseBlock B).root then
      eraseState A else {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks}
    change (∀ x ∈ A.observations, x ∈
        (tryHead sp (optimistic sp U (eraseFrame Φ) t) (eraseFrame Φ) t i).1.observations) ∧
      (∀ x ∈ A.blocks, x ∈
        (tryHead sp (optimistic sp U (eraseFrame Φ) t) (eraseFrame Φ) t i).1.blocks) ∧
      ∀ x ∈ (tryHead sp (optimistic sp U (eraseFrame Φ) t) (eraseFrame Φ) t i).1.blocks,
        eraseBlock x.1 = x.1 ∧ (x ∈ A.blocks ∨ x.2 = t)
    obtain ⟨ho, hb⟩ := (optimistic_ob U (eraseFrame Φ) t).trans (tryHead_ob _ (eraseFrame Φ) t i)
    rw [hb]
    have hUo : U.observations = A.observations := by dsimp only [U]; split <;> rfl
    refine ⟨fun x hx => ho x (hUo ▸ hx), ?_, ?_⟩
    · intro x hx
      dsimp only [U]
      split
      · rw [hEB]; exact hx
      · exact List.mem_cons_of_mem _ (hEB ▸ hx)
    · intro x hx
      dsimp only [U] at hx
      split at hx
      · rw [hEB] at hx; exact ⟨hE x hx, Or.inl hx⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨rfl, Or.inr rfl⟩
        · rw [hEB] at hx; exact ⟨hE x hx, Or.inl hx⟩
  | restart => exact absurd rfl hc

/-- New tallies on top of `A`'s, none with an emitted HEAD, none regular, optimistic or voter. -/
private def Ext (A U : State sp.n) : Prop :=
  NoneExt A U ∧ NoReg A U ∧ NoKind .optimistic A U ∧ NoKind .voter A U

private theorem Ext.of_eq {A U : State sp.n} (h : U.tallies = A.tallies) : Ext A U :=
  ⟨.of_eq h, .of_eq h, ⟨[], h, by simp⟩, ⟨[], h, by simp⟩⟩

/-- **New tallies of an AC call carry its emissions.** A non-restart call keeps the restart
time, and every new tally with an emitted HEAD has it among the call's emissions, at a time
where the pre-call state is joined. -/
theorem tallies_step (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) (hc : call ≠ .restart) :
    ((epbsAC sp).step i A Φ t call).1.restartTime = A.restartTime ∧
      ∃ qs, ((epbsAC sp).step i A Φ t call).1.tallies = qs ++ A.tallies ∧
        ∀ q ∈ qs, ∀ h, q.emittedHead = some h →
          (∃ em ∈ ((epbsAC sp).step i A Φ t call).2, em.msg = .head h) ∧
            joined sp A q.time ∧ FullReady q h ((epbsAC sp).step i A Φ t call).1 ∧
              q.frame = eraseFrame Φ := by
  classical
  cases call with
  | tick =>
    obtain ⟨⟨qs, hq, hc⟩, hr⟩ := tick_castLog (eraseState A) (eraseFrame Φ) t i
    exact ⟨hr, qs, hq, hc⟩
  | proposal =>
    change (proposal sp (eraseState A) (eraseFrame Φ) t).1.restartTime = _ ∧
      ∃ qs, (proposal sp (eraseState A) (eraseFrame Φ) t).1.tallies = qs ++ A.tallies ∧ _
    unfold proposal
    dsimp only
    split
    · exact ⟨rfl, [], rfl, by simp⟩
    · exact ⟨rfl, [_], rfl, fun q hq h hh => by
        obtain rfl := List.mem_singleton.mp hq; cases hh⟩
  | toFG => exact ⟨rfl, [], rfl, by simp⟩
  | message m =>
    have hO := optimistic_noneExt (receive sp (eraseState A) t m) (eraseFrame Φ) t
    have hR := receive_state (eraseState A) t m
    obtain ⟨xs, hx, hxs⟩ := hO.1
    obtain ⟨ys, hy, hys⟩ := tryHead_castLog (optimistic sp (receive sp (eraseState A) t m)
      (eraseFrame Φ) t) (eraseFrame Φ) t i
    refine ⟨(tryHead_restart ..).trans (hO.2.trans hR.2), ys ++ xs, ?_, fun q hq h hh => ?_⟩
    · change (tryHead sp _ _ t i).1.tallies = _
      rw [hy, hx, hR.1, List.append_assoc]; rfl
    · rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨he, hj, hfr, hΦ⟩ := hys q hq h hh
        exact ⟨he, joined_congr (hO.2.trans hR.2) hj, hfr, hΦ⟩
      · rw [hxs q hq] at hh; cases hh
  | block B =>
    let A' := eraseState A
    let U := if ∃ C u, (C,u) ∈ A'.blocks ∧ C.root = (eraseBlock B).root then A' else
        {A' with blocks := (eraseBlock B,t) :: A'.blocks}
    have hU : U.tallies = A.tallies ∧ U.restartTime = A.restartTime := by
      dsimp only [U]; split <;> exact ⟨rfl, rfl⟩
    have hO := optimistic_noneExt U (eraseFrame Φ) t
    obtain ⟨xs, hx, hxs⟩ := hO.1
    obtain ⟨ys, hy, hys⟩ := tryHead_castLog (optimistic sp U (eraseFrame Φ) t) (eraseFrame Φ) t i
    refine ⟨(tryHead_restart ..).trans (hO.2.trans hU.2), ys ++ xs, ?_, fun q hq h hh => ?_⟩
    · change (tryHead sp _ _ t i).1.tallies = _
      rw [hy, hx, hU.1, List.append_assoc]
    · rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨he, hj, hfr, hΦ⟩ := hys q hq h hh
        exact ⟨he, joined_congr (hO.2.trans hU.2) hj, hfr, hΦ⟩
      · rw [hxs q hq] at hh; cases hh
  | restart => exact absurd rfl hc

/-- A voter tally `q` read by a walk on `W`: its heads are `W`'s voter views at its time and
frame, of the slot before its time's, where `W` is joined. -/
def VoterTally (W : State sp.n) (q : Tally sp.n) : Prop :=
  q.heads = views sp W q.frame q.time false ∧ q.slot = sp.slot q.time - 1 ∧ joined sp W q.time

theorem voterTally_iff {W : State sp.n} {q : Tally sp.n} : VoterTally (sp := sp) W q ↔
    q.heads = views sp W q.frame q.time false ∧ q.slot = sp.slot q.time - 1 ∧
      joined sp W q.time := Iff.rfl

private theorem optimistic_keeps (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (optimistic sp A Φ t).heads = A.heads ∧ (optimistic sp A Φ t).envelopes = A.envelopes ∧
      (optimistic sp A Φ t).blocks = A.blocks ∧
      (optimistic sp A Φ t).restartTime = A.restartTime := by
  classical
  unfold optimistic record
  dsimp only
  split <;> split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem optimistic_noVoter (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    NoKind .voter A (optimistic sp A Φ t) := by
  classical
  have record (U : State sp.n) (x : Node) : (record sp U Φ x).tallies = U.tallies := by
    unfold record
    split <;> rfl
  unfold optimistic
  dsimp only
  split <;> split_ifs <;> first
    | exact ⟨[], rfl, by simp⟩
    | exact ⟨[_], rfl, by simp⟩
    | exact ⟨[], record _ _, by simp⟩
    | exact ⟨[_], (record _ _).trans rfl, by simp⟩

private theorem receive_keeps (A : State sp.n) (t : Time) (m : Message sp.n) :
    (∀ x ∈ A.envelopes, x ∈ (receive sp A t m).envelopes) ∧
      (receive sp A t m).blocks = A.blocks := by
  cases m <;> dsimp only [receive] <;> (try split) <;>
    exact ⟨fun x hx => by first | exact hx | exact List.mem_cons_of_mem _ hx, rfl⟩

private theorem regular_keeps (A : State sp.n) (Φ : Frame sp.n) (t : Time) (s : Nat) :
    (regular sp A Φ t s).heads = A.heads ∧ (regular sp A Φ t s).envelopes = A.envelopes ∧
      (regular sp A Φ t s).blocks = A.blocks := by
  unfold regular
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl⟩
  · simp only [record]
    split_ifs <;> exact ⟨rfl, rfl, rfl⟩

/-- New tallies from `U`, each voter one read by a walk on `A` at `Φ` and `t`. -/
private def VLog (Φ : Frame sp.n) (t : Time) (A B U : State sp.n) : Prop :=
  ∃ qs, U.tallies = qs ++ B.tallies ∧ ∀ q ∈ qs, q.kind = .voter →
    q.frame = Φ ∧ q.time = t ∧ VoterTally (sp := sp) A q

private theorem VLog.noKind {Φ : Frame sp.n} {t : Time} {A B U W : State sp.n}
    (h : VLog Φ t A B U) (k : NoKind .voter U W) : VLog Φ t A B W := by
  obtain ⟨xs, hx, hxs⟩ := h
  obtain ⟨ys, hy, hys⟩ := k
  exact ⟨ys ++ xs, by rw [hy, hx, List.append_assoc], fun q hq hk =>
    (List.mem_append.mp hq).elim (fun h => absurd hk (hys q h)) (fun h => hxs q h hk)⟩

/-- The walk's tally: a voter tally of its input when not a proposer's. -/
private theorem walk_voter (A : State sp.n) (Φ : Frame sp.n) (t : Time) (c : Bool)
    (hj : joined sp A t) : ∃ q, (walk sp A Φ t false c).1.tallies = q :: A.tallies ∧
      q.kind = .voter ∧ q.frame = Φ ∧ q.time = t ∧ VoterTally (sp := sp) A q :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, hj⟩

/-- **The voter tallies of a HEAD attempt** are its walk's, on the attempt's input. -/
private theorem tryHead_voter (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    VLog Φ t A A (tryHead sp A Φ t i).1 := by
  classical
  unfold tryHead
  dsimp only
  split
  · exact ⟨[], rfl, by simp⟩
  rename_i hgate
  have hj : joined sp A t := not_not.mp (not_or.mp hgate).1
  have hW := walk_voter A Φ t false hj
  generalize hw : walk sp A Φ t false = w at hW
  obtain ⟨U, H, d⟩ := w
  obtain ⟨q₀, hU, -, hf, ht, hV⟩ := hW
  dsimp only
  split
  · exact ⟨[], rfl, by simp⟩
  split
  · exact ⟨[q₀], hU, fun q hq _ => by
      obtain rfl := List.mem_singleton.mp hq; exact ⟨hf, ht, hV⟩⟩
  refine VLog.noKind ?_ (optimistic_noVoter _ _ _)
  refine VLog.noKind ?_ ⟨[], by rw [List.nil_append, (receive_state _ _ _).1], by simp⟩
  refine ⟨[?q], ?h1, ?h2⟩
  case h1 =>
    change List.modifyHead _ U.tallies = _
    rw [hU]; rfl
  case h2 =>
    intro q hq _
    obtain rfl := List.mem_singleton.mp hq
    exact ⟨hf, ht, hV⟩

/-- New tallies from `A` to `post`, each voter one read at `t` on `Φ`'s erased frame by a walk on a
state with `A`'s pool, envelopes, erased blocks and restart time, whose pool `post` keeps. -/
private def VStep (A : State sp.n) (Φ : Frame sp.n) (t : Time) (post : State sp.n) : Prop :=
  ∃ qs, post.tallies = qs ++ A.tallies ∧
    ∀ q ∈ qs, q.kind = .voter → q.frame = eraseFrame Φ ∧ q.time = t ∧
      ∃ W : State sp.n, VoterTally (sp := sp) W q ∧ W.restartTime = A.restartTime ∧
        (∀ x ∈ A.heads, x ∈ W.heads) ∧ (∀ x ∈ W.heads, x ∈ post.heads) ∧
        (∀ x ∈ A.envelopes, x ∈ W.envelopes) ∧ (∀ x ∈ (eraseState A).blocks, x ∈ W.blocks)

/-- **The voter tallies of an AC call** are read by a walk on a state `W` with the pre-call
pool, envelopes, erased blocks and restart time, whose pool the call keeps; at the call's time,
on its erased frame. -/
theorem voter_step (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) (hc : call ≠ .restart) :
    ∃ qs, ((epbsAC sp).step i A Φ t call).1.tallies = qs ++ A.tallies ∧
      ∀ q ∈ qs, q.kind = .voter → q.frame = eraseFrame Φ ∧ q.time = t ∧
        ∃ W : State sp.n, VoterTally (sp := sp) W q ∧ W.restartTime = A.restartTime ∧
          (∀ x ∈ A.heads, x ∈ W.heads) ∧
          (∀ x ∈ W.heads, x ∈ ((epbsAC sp).step i A Φ t call).1.heads) ∧
          (∀ x ∈ A.envelopes, x ∈ W.envelopes) ∧ (∀ x ∈ (eraseState A).blocks, x ∈ W.blocks) := by
  classical
  change VStep A Φ t _
  -- a HEAD attempt on `W`, whose voter tallies are read on `W`
  have attempt : ∀ W : State sp.n, (∃ xs, W.tallies = xs ++ A.tallies ∧
      ∀ q ∈ xs, q.kind ≠ .voter) → W.restartTime = A.restartTime →
      (∀ x ∈ A.heads, x ∈ W.heads) → (∀ x ∈ A.envelopes, x ∈ W.envelopes) →
      (∀ x ∈ (eraseState A).blocks, x ∈ W.blocks) →
      VStep A Φ t (tryHead sp W (eraseFrame Φ) t i).1 := by
    intro W ⟨xs, hWt, hxs⟩ hWr hWh hWe hWb
    obtain ⟨qs, hq, hqs⟩ := tryHead_voter W (eraseFrame Φ) t i
    refine ⟨qs ++ xs, by rw [hq, hWt, List.append_assoc], fun q hm hk => ?_⟩
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨hf, ht, hV⟩ := hqs q hm hk
      exact ⟨hf, ht, W, hV, hWr, hWh, (headStep_iff.mp (headStep_tryHead W (eraseFrame Φ) t i).1).1,
        hWe, hWb⟩
    · exact absurd hk (hxs q hm)
  cases call with
  | tick =>
    change VStep A Φ t (tick sp (eraseState A) (eraseFrame Φ) t i).1
    unfold tick
    dsimp only
    split
    · exact ⟨[], rfl, by simp⟩
    rename_i hj
    split
    · exact attempt (eraseState A) ⟨[], rfl, by simp⟩ rfl (fun x hx => hx) (fun x hx => hx)
        (fun x hx => hx)
    split
    · have hU : ∃ xs, (if sp.slot t = 0 then eraseState A else
            regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)).tallies =
            xs ++ A.tallies ∧ (∀ q ∈ xs, q.kind ≠ .voter) := by
        split
        · exact ⟨[], rfl, by simp⟩
        · exact ⟨[_], regular_tallies_eq _ _ _ _, by simp⟩
      have hK : (if sp.slot t = 0 then eraseState A else
            regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)).heads = A.heads ∧
          (if sp.slot t = 0 then eraseState A else
            regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)).envelopes =
            A.envelopes ∧
          (if sp.slot t = 0 then eraseState A else
            regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)).blocks =
            (eraseState A).blocks ∧
          (if sp.slot t = 0 then eraseState A else
            regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)).restartTime =
            A.restartTime := by
        split
        · exact ⟨rfl, rfl, rfl, rfl⟩
        · exact ⟨(regular_keeps _ _ _ _).1, (regular_keeps _ _ _ _).2.1,
            (regular_keeps _ _ _ _).2.2, (regular_noneExt _ _ _ _).2⟩
      generalize (if sp.slot t = 0 then eraseState A else
        regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)) = U at hU hK ⊢
      obtain ⟨xs, hx, hxs⟩ := hU
      obtain ⟨hKh, hKe, hKb, hKr⟩ := hK
      split
      · have hjU : joined sp U t := by unfold joined; rw [hKr]; exact not_not.mp hj
        obtain ⟨q₀, hy, -, hf₀, ht₀, hV₀⟩ := walk_voter U (eraseFrame Φ) t true hjU
        refine ⟨q₀ :: xs, ?_, fun q hq hk => ?_⟩
        · change (walk sp _ _ t false true).1.tallies = _
          rw [hy, hx]; rfl
        · rcases List.mem_cons.mp hq with rfl | hq
          · obtain ⟨hf, ht, hV⟩ : q.frame = eraseFrame Φ ∧ q.time = t ∧ VoterTally (sp := sp) U q :=
              ⟨hf₀, ht₀, hV₀⟩
            refine ⟨hf, ht, U, hV, hKr, fun x hx => hKh ▸ hx, fun x hx => ?_,
              fun x hx => hKe ▸ hx, fun x hx => hKb ▸ hx⟩
            change x ∈ (receive sp _ t _).heads
            exact (headStep_iff.mp (headStep_receive _ t _)).1 x hx
          · exact absurd hk (hxs q hq)
      · exact ⟨xs, hx, fun q hq hk => absurd hk (hxs q hq)⟩
    · exact ⟨[], rfl, by simp⟩
  | proposal =>
    change VStep A Φ t (proposal sp (eraseState A) (eraseFrame Φ) t).1
    unfold proposal
    dsimp only
    split
    · exact ⟨[], rfl, by simp⟩
    · refine ⟨[_], rfl, fun q hq hk => ?_⟩
      obtain rfl := List.mem_singleton.mp hq
      simp at hk
  | toFG => exact ⟨[], rfl, by simp⟩
  | message m =>
    change VStep A Φ t (tryHead sp (optimistic sp (receive sp (eraseState A) t m) (eraseFrame Φ) t)
      (eraseFrame Φ) t i).1
    have hR := receive_state (eraseState A) t m
    have hRk := receive_keeps (eraseState A) t m
    have hO := optimistic_keeps (receive sp (eraseState A) t m) (eraseFrame Φ) t
    obtain ⟨xs, hx, hxs⟩ := optimistic_noVoter (receive sp (eraseState A) t m) (eraseFrame Φ) t
    exact attempt _ ⟨xs, by rw [hx, hR.1]; rfl, hxs⟩ (hO.2.2.2.trans hR.2)
      (fun x hx => hO.1 ▸ (headStep_iff.mp (headStep_receive _ t m)).1 x hx)
      (fun x hx => hO.2.1 ▸ hRk.1 x hx)
      (fun x hx => by rw [hO.2.2.1, hRk.2]; exact hx)
  | block B =>
    let A' := eraseState A
    let U := if ∃ C u, (C,u) ∈ A'.blocks ∧ C.root = (eraseBlock B).root then A' else
        {A' with blocks := (eraseBlock B,t) :: A'.blocks}
    have hU : U.tallies = A.tallies ∧ U.restartTime = A.restartTime ∧ U.heads = A.heads ∧
        U.envelopes = A.envelopes ∧ ∀ x ∈ A'.blocks, x ∈ U.blocks := by
      dsimp only [U]; split
      · exact ⟨rfl, rfl, rfl, rfl, fun x hx => hx⟩
      · exact ⟨rfl, rfl, rfl, rfl, fun x hx => List.mem_cons_of_mem _ hx⟩
    change VStep A Φ t (tryHead sp (optimistic sp U (eraseFrame Φ) t) (eraseFrame Φ) t i).1
    have hO := optimistic_keeps U (eraseFrame Φ) t
    obtain ⟨xs, hx, hxs⟩ := optimistic_noVoter U (eraseFrame Φ) t
    exact attempt _ ⟨xs, by rw [hx, hU.1], hxs⟩ (hO.2.2.2.trans hU.2.1)
      (fun x hx => by rw [hO.1, hU.2.2.1]; exact hx)
      (fun x hx => by rw [hO.2.1, hU.2.2.2.1]; exact hx)
      (fun x hx => by rw [hO.2.2.1]; exact hU.2.2.2.2 x hx)
  | restart => exact absurd rfl hc

end AC

namespace Family

open AC Model Wire

variable {ep : EpbsParams} {p : Public}

/-- The node's clock is in `[0, t]`, and every stamp of its pool is at most `t`. -/
def PoolBound (t : Time) (L : Local ep p) : Prop :=
  0 ≤ L.time ∧ L.time ≤ t ∧ ∀ x ∈ L.node.ac.heads, x.2 ≤ t

theorem poolBound_iff {t : Time} {L : Local ep p} :
    PoolBound t L ↔ 0 ≤ L.time ∧ L.time ≤ t ∧ ∀ x ∈ L.node.ac.heads, x.2 ≤ t := Iff.rfl

/-- Every pooled ballot has a stamp from time `0` on, and a slot at most its stamp's. -/
def SlotOk (L : Local ep p) : Prop :=
  ∀ x ∈ L.node.ac.heads, 0 ≤ x.2 ∧ x.1.slot ≤ (params L).slot x.2

theorem slotOk_iff {L : Local ep p} :
    SlotOk L ↔ ∀ x ∈ L.node.ac.heads, 0 ≤ x.2 ∧ x.1.slot ≤ (params L).slot x.2 := Iff.rfl

/-- A logged AC call that receives or emits the ballot `a`. -/
def HeadEntry {sp : Goldilocks.AC.ACParams} (a : HeadVote sp.n) (e : LogEntry sp) : Prop :=
  ∃ ℓ, e.cut = .ac ℓ ∧ (ℓ.call = .message (.head a) ∨ ∃ em ∈ ℓ.emits, em.msg = .head a)

theorem headEntry_iff {sp : Goldilocks.AC.ACParams} {a : HeadVote sp.n} {e : LogEntry sp} :
    HeadEntry a e ↔
      ∃ ℓ, e.cut = .ac ℓ ∧ (ℓ.call = .message (.head a) ∨ ∃ em ∈ ℓ.emits, em.msg = .head a) :=
  Iff.rfl

/-- A logged AC call that receives or emits the envelope `P`. -/
def EnvEntry {sp : Goldilocks.AC.ACParams} (P : Envelope sp.n) (e : LogEntry sp) : Prop :=
  ∃ ℓ, e.cut = .ac ℓ ∧ (ℓ.call = .message (.envelope P) ∨ ∃ em ∈ ℓ.emits, em.msg = .envelope P)

theorem envEntry_iff {sp : Goldilocks.AC.ACParams} {P : Envelope sp.n} {e : LogEntry sp} :
    EnvEntry P e ↔
      ∃ ℓ, e.cut = .ac ℓ ∧
        (ℓ.call = .message (.envelope P) ∨ ∃ em ∈ ℓ.emits, em.msg = .envelope P) :=
  Iff.rfl

/-- A logged entry that is no AC message call and emits nothing. -/
def Silent {sp : Goldilocks.AC.ACParams} (e : LogEntry sp) : Prop :=
  ∀ ℓ, e.cut = .ac ℓ → (∀ m, ℓ.call ≠ .message m) ∧ ℓ.emits = []

theorem silent_iff {sp : Goldilocks.AC.ACParams} {e : LogEntry sp} :
    Silent e ↔ ∀ ℓ, e.cut = .ac ℓ → (∀ m, ℓ.call ≠ .message m) ∧ ℓ.emits = [] := Iff.rfl

theorem Silent.head {sp : Goldilocks.AC.ACParams} {e : LogEntry sp} (h : Silent e) (a) :
    ¬ HeadEntry a e := by
  rintro ⟨ℓ, hℓ, hcall | ⟨em, hem, -⟩⟩
  · exact (h ℓ hℓ).1 _ hcall
  · rw [(h ℓ hℓ).2] at hem; cases hem

theorem Silent.env {sp : Goldilocks.AC.ACParams} {e : LogEntry sp} (h : Silent e) (P) :
    ¬ EnvEntry P e := by
  rintro ⟨ℓ, hℓ, hcall | ⟨em, hem, -⟩⟩
  · exact (h ℓ hℓ).1 _ hcall
  · rw [(h ℓ hℓ).2] at hem; cases hem

private theorem silent_fg {sp : Goldilocks.AC.ACParams} {e : LogEntry sp}
    {f : Goldilocks.FGLabel sp.toParams (epbsAC sp).Payload} (he : e.cut = .fg f) : Silent e :=
  fun ℓ hℓ => by rw [he] at hℓ; cases hℓ

theorem silent_ac {sp : Goldilocks.AC.ACParams} {e : LogEntry sp}
    {ℓ : Goldilocks.ACLabel (epbsAC sp)} (he : e.cut = .ac ℓ)
    (hc : ∀ m, ℓ.call ≠ .message m) (hm : ℓ.emits = []) : Silent e :=
  fun ℓ' hℓ' => by rw [he] at hℓ'; cases hℓ'; exact ⟨hc, hm⟩

/-- A logged AC call that emits the HEAD `a`, or admits it: a non-restart call after which the
pool holds `a`, which it did not before (`SendOrAdmitAt`'s entry). -/
def AdmitEntry {sp : Goldilocks.AC.ACParams} (a : HeadVote sp.n) (e : LogEntry sp) :
    Prop :=
  ∃ ℓ, e.cut = .ac ℓ ∧ ((∃ em ∈ ℓ.emits, em.msg = .head a) ∨ (ℓ.call ≠ .restart ∧
    ¬ (∃ u, (a, u) ∈ e.acPre.heads) ∧ ∃ u, (a, u) ∈ e.acPost.heads))

theorem admitEntry_iff {sp : Goldilocks.AC.ACParams} {a : HeadVote sp.n} {e : LogEntry sp} :
    AdmitEntry a e ↔ ∃ ℓ, e.cut = .ac ℓ ∧ ((∃ em ∈ ℓ.emits, em.msg = .head a) ∨ (ℓ.call ≠ .restart ∧
    ¬ (∃ u, (a, u) ∈ e.acPre.heads) ∧ ∃ u, (a, u) ∈ e.acPost.heads)) := Iff.rfl

/-- A logged AC call, other than a restart, that admits the envelope `P`: not held before it,
held after it (`SendOrAdmitAt`'s entry). -/
def EnvAdmit {sp : Goldilocks.AC.ACParams} (P : Envelope sp.n) (e : LogEntry sp) :
    Prop :=
  ∃ ℓ, e.cut = .ac ℓ ∧ ℓ.call ≠ .restart ∧ ¬ e.acPre.holds P ∧ e.acPost.holds P

theorem envAdmit_iff {sp : Goldilocks.AC.ACParams} {P : Envelope sp.n} {e : LogEntry sp} :
    EnvAdmit P e ↔
      ∃ ℓ, e.cut = .ac ℓ ∧ ℓ.call ≠ .restart ∧ ¬ e.acPre.holds P ∧ e.acPost.holds P := Iff.rfl

/-- A silent entry that is no restart call either. -/
def Mute {sp : Goldilocks.AC.ACParams} (e : LogEntry sp) : Prop :=
  Silent e ∧ (∀ ℓ, e.cut = .ac ℓ → ℓ.call ≠ .restart) ∧ ∀ D, e.cut ≠ .fg (.block D true)

theorem mute_iff {sp : Goldilocks.AC.ACParams} {e : LogEntry sp} :
    Mute e ↔
      Silent e ∧ (∀ ℓ, e.cut = .ac ℓ → ℓ.call ≠ .restart) ∧ ∀ D, e.cut ≠ .fg (.block D true) :=
  Iff.rfl

private theorem mute_fg {sp : Goldilocks.AC.ACParams} {e : LogEntry sp}
    {f : Goldilocks.FGLabel sp.toParams (epbsAC sp).Payload} (he : e.cut = .fg f)
    (hf : ∀ D, f ≠ .block D true := by intro _ h; cases h) : Mute e := by
  refine ⟨silent_fg he, fun ℓ hℓ => ?_, fun D h => ?_⟩
  · rw [he] at hℓ; cases hℓ
  · rw [he] at h; exact hf D (Goldilocks.Cut.fg.inj h)

private theorem mute_ac {sp : Goldilocks.AC.ACParams} {e : LogEntry sp}
    {ℓ : Goldilocks.ACLabel (epbsAC sp)} (he : e.cut = .ac ℓ)
    (hc : ∀ m, ℓ.call ≠ .message m) (hr : ℓ.call ≠ .restart) (hm : ℓ.emits = []) : Mute e :=
  ⟨silent_ac he hc hm, fun ℓ' hℓ' => by rw [he] at hℓ'; cases hℓ'; exact hr,
    fun D h => by rw [he] at h; cases h⟩

/-- The tally `q` reads the erased frame of a store whose blocks `U` holds, whose finalized
block descends, in `U`'s store, from `L`'s, whose block map extends `L`'s, and which is
reachable when `L`'s store is. -/
def FrameAbove (L U : Local ep p) (q : Tally (params L).n) : Prop :=
  ∃ st : Goldilocks.Store (params L).toParams (epbsAC (params L)).Payload,
    q.frame = eraseFrame st.toFrame ∧ (∀ X ∈ st.tree, X ∈ U.node.fg.tree) ∧
      Goldilocks.Anc U.node.fg.tree L.node.fg.F st.F ∧
      (∀ ρ X, L.node.fg.blocks ρ = some X → st.blocks ρ = some X) ∧
      ∀ g, L.node.fg.Reachable g → st.Reachable g

theorem frameAbove_iff {L U : Local ep p} {q : Tally (params L).n} : FrameAbove L U q ↔
    ∃ st : Goldilocks.Store (params L).toParams (epbsAC (params L)).Payload,
      q.frame = eraseFrame st.toFrame ∧ (∀ X ∈ st.tree, X ∈ U.node.fg.tree) ∧
        Goldilocks.Anc U.node.fg.tree L.node.fg.F st.F ∧
        (∀ ρ X, L.node.fg.blocks ρ = some X → st.blocks ρ = some X) ∧
        ∀ g, L.node.fg.Reachable g → st.Reachable g := Iff.rfl

/-- New tallies from `L` to `U`, each with an emitted HEAD emitted by a logged AC call on whose
erased frame it reads, at a time where `L` is joined, ready when FULL, on a frame above `L`'s
finalized block. -/
def TallyLog (L U : Local ep p) (log : List (LogEntry (params L))) : Prop :=
  ∃ qs, U.node.ac.tallies = qs ++ L.node.ac.tallies ∧ ∀ q ∈ qs, ∀ h, q.emittedHead = some h →
    (∃ e ∈ log, ∃ ℓ, e.cut = .ac ℓ ∧ (∃ em ∈ ℓ.emits, em.msg = .head h) ∧
      q.frame = eraseFrame ℓ.frame) ∧
      AC.joined (params L) L.node.ac q.time ∧ AC.FullReady q h U.node.ac ∧ FrameAbove L U q

theorem tallyLog_iff {L U : Local ep p} {log : List (LogEntry (params L))} :
    TallyLog L U log ↔
      ∃ qs, U.node.ac.tallies = qs ++ L.node.ac.tallies ∧ ∀ q ∈ qs, ∀ h, q.emittedHead = some h →
    (∃ e ∈ log, ∃ ℓ, e.cut = .ac ℓ ∧ (∃ em ∈ ℓ.emits, em.msg = .head h) ∧
      q.frame = eraseFrame ℓ.frame) ∧
    AC.joined (params L) L.node.ac q.time ∧ AC.FullReady q h U.node.ac ∧ FrameAbove L U q :=
  Iff.rfl

private theorem TallyLog.of_noneExt {L U : Local ep p} {log : List (LogEntry (params L))}
    (h : AC.NoneExt L.node.ac U.node.ac) : TallyLog L U log :=
  let ⟨qs, hq, hn⟩ := h
  ⟨qs, hq, fun q hm h' hh => by rw [hn q hm] at hh; cases hh⟩

/-- A regular tally `q` read on `A`, from `L` to `U`: `A` keeps `L`'s envelopes and erased AC
block entries, and `q`'s frame is the erased frame of a store holding `L`'s tree whose finalized
block is below `U`'s. -/
def RegFrame (L U : Local ep p) (A : State (params L).n) (q : Tally (params L).n) : Prop :=
  (∀ x ∈ L.node.ac.envelopes, x ∈ A.envelopes) ∧
  ((∀ x ∈ L.node.ac.blocks, eraseBlock x.1 = x.1) → ∀ x ∈ L.node.ac.blocks, x ∈ A.blocks) ∧
  ∃ st : Goldilocks.Store (params L).toParams (epbsAC (params L)).Payload,
    q.frame = eraseFrame st.toFrame ∧ (∀ X ∈ L.node.fg.tree, X ∈ st.tree) ∧
      Goldilocks.Anc U.node.fg.tree st.F U.node.fg.F

theorem regFrame_iff {L U : Local ep p} {A : State (params L).n} {q : Tally (params L).n} :
    RegFrame L U A q ↔ (∀ x ∈ L.node.ac.envelopes, x ∈ A.envelopes) ∧
      ((∀ x ∈ L.node.ac.blocks, eraseBlock x.1 = x.1) → ∀ x ∈ L.node.ac.blocks, x ∈ A.blocks) ∧
      ∃ st : Goldilocks.Store (params L).toParams (epbsAC (params L)).Payload,
        q.frame = eraseFrame st.toFrame ∧ (∀ X ∈ L.node.fg.tree, X ∈ st.tree) ∧
          Goldilocks.Anc U.node.fg.tree st.F U.node.fg.F := Iff.rfl

/-- New regular tallies from `L` to `U`, each from a logged tick on a state `A` whose pool lies
between `L`'s and `U`'s, with `L`'s restart time, at a time at most `t`. -/
def RegLog (t : Time) (L U : Local ep p) (log : List (LogEntry (params L))) : Prop :=
  ∃ qs, U.node.ac.tallies = qs ++ L.node.ac.tallies ∧ ∀ q ∈ qs, q.kind = .regular →
    ∃ e ∈ log, ∃ ℓ, e.cut = .ac ℓ ∧ ℓ.call = .tick ∧ AC.RegTally (sp := params L) e.acPre q ∧
      (∀ x ∈ L.node.ac.heads, x ∈ e.acPre.heads) ∧ (∀ x ∈ e.acPre.heads, x ∈ U.node.ac.heads) ∧
      e.acPre.restartTime = L.node.ac.restartTime ∧ (PoolBound t L → q.time ≤ t) ∧
      RegFrame L U e.acPre q

theorem regLog_iff {t : Time} {L U : Local ep p} {log : List (LogEntry (params L))} :
    RegLog t L U log ↔
      ∃ qs, U.node.ac.tallies = qs ++ L.node.ac.tallies ∧ ∀ q ∈ qs, q.kind = .regular →
    ∃ e ∈ log, ∃ ℓ, e.cut = .ac ℓ ∧ ℓ.call = .tick ∧ AC.RegTally (sp := params L) e.acPre q ∧
    (∀ x ∈ L.node.ac.heads, x ∈ e.acPre.heads) ∧ (∀ x ∈ e.acPre.heads, x ∈ U.node.ac.heads) ∧
    e.acPre.restartTime = L.node.ac.restartTime ∧ (PoolBound t L → q.time ≤ t) ∧
    RegFrame L U e.acPre q := Iff.rfl

/-- New optimistic tallies from `L` to `U` read in their slot before `ts s + 2Δ`, with their
supporters pooled in `U`. -/
def OptFrame (L U : Local ep p) : Prop :=
  ∃ qs, U.node.ac.tallies = qs ++ L.node.ac.tallies ∧ ∀ q ∈ qs, q.kind = .optimistic →
    AC.OptTally (sp := params L) U.node.ac q

theorem optFrame_iff {L U : Local ep p} :
    OptFrame L U ↔
      ∃ qs, U.node.ac.tallies = qs ++ L.node.ac.tallies ∧ ∀ q ∈ qs, q.kind = .optimistic →
    AC.OptTally (sp := params L) U.node.ac q := Iff.rfl

private theorem OptFrame.of_noKind {L U : Local ep p}
    (h : AC.NoKind .optimistic L.node.ac U.node.ac) : OptFrame L U :=
  let ⟨qs, hq, hn⟩ := h
  ⟨qs, hq, fun q hm hk => absurd hk (hn q hm)⟩

private theorem RegLog.of_noReg {t : Time} {L U : Local ep p} {log : List (LogEntry (params L))}
    (h : AC.NoReg L.node.ac U.node.ac) : RegLog t L U log :=
  let ⟨qs, hq, hn⟩ := h
  ⟨qs, hq, fun q hm hk => absurd hk (hn q hm)⟩

/-- New voter tallies from `L` to `U`, each read by a walk on a state `W` with `L`'s pool and
restart time, whose pool `U` keeps, at a time at most `t`, with `RegFrame`'s frame and stores. -/
def VoterLog (t : Time) (L U : Local ep p) (log : List (LogEntry (params L))) : Prop :=
  ∃ qs, U.node.ac.tallies = qs ++ L.node.ac.tallies ∧ ∀ q ∈ qs, q.kind = .voter →
    (∃ e ∈ log, ∃ ℓ, e.cut = .ac ℓ) ∧ ∃ W : State (params L).n, AC.VoterTally (sp := params L) W q ∧
      W.restartTime = L.node.ac.restartTime ∧ (∀ x ∈ L.node.ac.heads, x ∈ W.heads) ∧
      (∀ x ∈ W.heads, x ∈ U.node.ac.heads) ∧ (PoolBound t L → q.time ≤ t) ∧ RegFrame L U W q

theorem voterLog_iff {t : Time} {L U : Local ep p} {log : List (LogEntry (params L))} :
    VoterLog t L U log ↔
    ∃ qs, U.node.ac.tallies = qs ++ L.node.ac.tallies ∧ ∀ q ∈ qs, q.kind = .voter →
      (∃ e ∈ log, ∃ ℓ, e.cut = .ac ℓ) ∧
      ∃ W : State (params L).n, AC.VoterTally (sp := params L) W q ∧
        W.restartTime = L.node.ac.restartTime ∧ (∀ x ∈ L.node.ac.heads, x ∈ W.heads) ∧
        (∀ x ∈ W.heads, x ∈ U.node.ac.heads) ∧ (PoolBound t L → q.time ≤ t) ∧
        RegFrame L U W q := Iff.rfl

private theorem VoterLog.of_noKind {t : Time} {L U : Local ep p}
    {log : List (LogEntry (params L))}
    (h : AC.NoKind .voter L.node.ac U.node.ac) : VoterLog t L U log :=
  let ⟨qs, hq, hn⟩ := h
  ⟨qs, hq, fun q hm hk => absurd hk (hn q hm)⟩

/-- `C`'s payload is ready at `A`: a held envelope binds it, and its payload is sampled. -/
private theorem ReadyPayload.mono {n : Nat} {C : Beacon n} {A B : State n}
    (h : ReadyPayload C A.holds A.sampled id) (he : ∀ x ∈ A.envelopes, x ∈ B.envelopes)
    (ho : ∀ x ∈ A.observations, x ∈ B.observations) : ReadyPayload C B.holds B.sampled id :=
  let ⟨P, ⟨u, hu⟩, hb, ⟨w, hw⟩⟩ := h
  ⟨P, ⟨u, he _ hu⟩, hb, ⟨w, ho _ hw⟩⟩

/-- The store and AC block log from `L` to `U`: the store's block map grows; each new block is a
logged acceptance whose parent is stored, with its payload ready when the block binds it FULL;
each logged acceptance is stored; observations grow; and erased AC block entries are kept, new
ones erased, with stamps at most `t`. -/
def StoreLog (t : Time) (L U : Local ep p) (log : List (LogEntry (params L))) : Prop :=
  (∀ ρ X, L.node.fg.blocks ρ = some X → U.node.fg.blocks ρ = some X) ∧
  (∀ D ∈ U.node.fg.tree, D ∉ L.node.fg.tree → (∃ e ∈ log, e.cut = .fg (.block D true)) ∧
    ∃ ρ C, D.parent = some ρ ∧ U.node.fg.blocks ρ = some C ∧
      (D.acPayload.parentPayload = some C.acPayload.bid.digest →
        ReadyPayload C U.node.ac.holds U.node.ac.sampled id)) ∧
  (∀ D, (∃ e ∈ log, e.cut = .fg (.block D true)) → D ∈ U.node.fg.tree) ∧
  (∀ x ∈ L.node.ac.observations, x ∈ U.node.ac.observations) ∧
  ((∀ x ∈ L.node.ac.blocks, eraseBlock x.1 = x.1) →
    (∀ x ∈ L.node.ac.blocks, x ∈ U.node.ac.blocks) ∧
    (∀ x ∈ U.node.ac.blocks, eraseBlock x.1 = x.1) ∧
    (PoolBound t L → (∀ x ∈ L.node.ac.blocks, x.2 ≤ t) → ∀ x ∈ U.node.ac.blocks, x.2 ≤ t))

theorem storeLog_iff {t : Time} {L U : Local ep p} {log : List (LogEntry (params L))} :
    StoreLog t L U log ↔ (∀ ρ X, L.node.fg.blocks ρ = some X → U.node.fg.blocks ρ = some X) ∧
    (∀ D ∈ U.node.fg.tree, D ∉ L.node.fg.tree → (∃ e ∈ log, e.cut = .fg (.block D true)) ∧
    ∃ ρ C, D.parent = some ρ ∧ U.node.fg.blocks ρ = some C ∧
    (D.acPayload.parentPayload = some C.acPayload.bid.digest →
    ReadyPayload C U.node.ac.holds U.node.ac.sampled id)) ∧
    (∀ D, (∃ e ∈ log, e.cut = .fg (.block D true)) → D ∈ U.node.fg.tree) ∧
    (∀ x ∈ L.node.ac.observations, x ∈ U.node.ac.observations) ∧
    ((∀ x ∈ L.node.ac.blocks, eraseBlock x.1 = x.1) →
    (∀ x ∈ L.node.ac.blocks, x ∈ U.node.ac.blocks) ∧
    (∀ x ∈ U.node.ac.blocks, eraseBlock x.1 = x.1) ∧
    (PoolBound t L → (∀ x ∈ L.node.ac.blocks, x.2 ≤ t) → ∀ x ∈ U.node.ac.blocks, x.2 ≤ t)) :=
  Iff.rfl

/-- **Readiness at acceptance, per entry**: every block new in the fragment is accepted by a
logged entry, and a FULL-binding parent's payload is ready in that entry's own pre-state (not
only after the fragment, as in `StoreLog`). -/
def AcceptLog (L U : Local ep p) (log : List (LogEntry (params L))) : Prop :=
  ∀ D ∈ U.node.fg.tree, D ∉ L.node.fg.tree → ∃ e ∈ log, e.cut = .fg (.block D true) ∧
    ∃ ρ C, D.parent = some ρ ∧ U.node.fg.blocks ρ = some C ∧
      (D.acPayload.parentPayload = some C.acPayload.bid.digest →
        ReadyPayload C e.acPre.holds e.acPre.sampled id)

theorem acceptLog_iff {L U : Local ep p} {log : List (LogEntry (params L))} :
    AcceptLog L U log ↔ ∀ D ∈ U.node.fg.tree, D ∉ L.node.fg.tree →
      ∃ e ∈ log, e.cut = .fg (.block D true) ∧ ∃ ρ C, D.parent = some ρ ∧
        U.node.fg.blocks ρ = some C ∧ (D.acPayload.parentPayload = some C.acPayload.bid.digest →
          ReadyPayload C e.acPre.holds e.acPre.sampled id) := Iff.rfl

theorem AcceptLog.of_eq {L U : Local ep p} {log : List (LogEntry (params L))}
    (hf : ∀ ρ, U.node.fg.blocks ρ = L.node.fg.blocks ρ) : AcceptLog L U log :=
  fun D hD hn => absurd ((hf D.root).symm.trans hD) hn

theorem StoreLog.of_eq {t : Time} {L U : Local ep p} {log : List (LogEntry (params L))}
    (hf : ∀ ρ, U.node.fg.blocks ρ = L.node.fg.blocks ρ)
    (ho : U.node.ac.observations = L.node.ac.observations)
    (hb : (∀ x ∈ L.node.ac.blocks, eraseBlock x.1 = x.1) → U.node.ac.blocks = L.node.ac.blocks)
    (hlog : ∀ e ∈ log, ∀ D, e.cut ≠ .fg (.block D true)) : StoreLog t L U log := by
  refine ⟨fun ρ X h => (hf ρ).trans h, fun D hD hn => absurd ((hf D.root).symm.trans hD) hn,
    fun D ⟨e, he, hc⟩ => absurd hc (hlog e he D), fun x hx => ho ▸ hx, fun hE => ?_⟩
  have h := hb hE
  exact ⟨fun x hx => h ▸ hx, fun x hx => hE x (h ▸ hx), fun _ hs x hx => hs x (h ▸ hx)⟩

private theorem seen_rel (L : Local ep p) : (Family.release L).seen = L.seen :=
  FGProjection.Calls.seen_release L

/-- `x` is a signed proposal object whose beacon is `D`: the object an acceptance of `D`
ingests. -/
def AcceptSource (e : EpbsParams) (D : Beacon p.n) (x : Object p.n) : Prop :=
  ∃ i k s digest, x.msg = .item i ∧ x.auth = .signed k (.proposer s) ∧
    i.beacon e.genesisRoot digest k = D

theorem acceptSource_iff {e : EpbsParams} {D : Beacon p.n} {x : Object p.n} :
    AcceptSource e D x ↔ ∃ i k s digest, x.msg = .item i ∧ x.auth = .signed k (.proposer s) ∧
    i.beacon e.genesisRoot digest k = D := Iff.rfl

/-- A logged fragment from `L` to `U`: the pool grows with stamps and slots in bound and stays
distinct, and every logged receipt or emission of a ballot leaves it pooled or capped. -/
structure HeadFrame (t : Time) (L U : Local ep p) (log : List (LogEntry (params L))) :
    Prop where
  grow : ∀ x ∈ L.node.ac.heads, x ∈ U.node.ac.heads
  bound : PoolBound t L → PoolBound t U
  slot : PoolBound t L → SlotOk L → SlotOk U
  nodup : HeadsNodup L.node.ac → HeadsNodup U.node.ac
  hit : PoolBound t L → HeadsNodup L.node.ac → ∀ a : HeadVote p.n, (params L).slot t ≤ a.slot + 1 →
    ∀ e ∈ log, HeadEntry a e → HeadIn a t U.node.ac
  egrow : ∀ x ∈ L.node.ac.envelopes, x ∈ U.node.ac.envelopes
  ehit : ∀ P : Envelope p.n, ∀ e ∈ log, EnvEntry P e →
    (∃ u, (P, u) ∈ U.node.ac.envelopes) ∨ P.root = ep.genesisRoot
  rst : U.node.ac.restartTime = L.node.ac.restartTime
  nores : ∀ e ∈ log, ∀ ℓ, e.cut = .ac ℓ → ℓ.call ≠ .restart
  tal : TallyLog L U log
  admit : HeadsNodup L.node.ac → ∀ x ∈ U.node.ac.heads, x ∉ L.node.ac.heads →
    ∃ e ∈ log, AdmitEntry x.1 e
  reg : RegLog t L U log
  opt : OptFrame L U
  store : StoreLog t L U log
  eadm : ∀ P, U.node.ac.holds P → ¬ L.node.ac.holds P → ∃ e ∈ log, EnvAdmit P e
  sgrow : ∀ z ∈ L.seen, z ∈ U.seen
  asrc : ∀ D, (∃ e ∈ log, e.cut = .fg (.block D true)) → ∃ x ∈ U.seen, AcceptSource ep D x
  fmono : Goldilocks.Anc U.node.fg.tree L.node.fg.F U.node.fg.F
  voter : VoterLog t L U log
  reach : ∀ g, L.node.fg.Reachable g → U.node.fg.Reachable g
  accept : AcceptLog L U log

private theorem HeadFrame.empty {t : Time} {L U : Local ep p}
    (h : U.node.ac.heads = L.node.ac.heads) (ht : U.time = L.time)
    (hev : U.node.ac.envelopes = L.node.ac.envelopes := by rfl)
    (htl : AC.Ext L.node.ac U.node.ac := by exact AC.Ext.of_eq rfl)
    (hrt : U.node.ac.restartTime = L.node.ac.restartTime := by rfl)
    (hfg : ∀ ρ, U.node.fg.blocks ρ = L.node.fg.blocks ρ := by exact fun _ => rfl)
    (hob : U.node.ac.observations = L.node.ac.observations := by rfl)
    (hbl : (∀ x ∈ L.node.ac.blocks, eraseBlock x.1 = x.1) →
      U.node.ac.blocks = L.node.ac.blocks := by exact fun _ => rfl)
    (hsg : ∀ z ∈ L.seen, z ∈ U.seen := by
      intro z hz; first | exact hz | exact List.mem_cons_of_mem _ hz | (rw [seen_rel]; exact hz))
    (hF : U.node.fg.F = L.node.fg.F := by
      first | rfl | (rw [(FGProjection.Calls.release_node _).1]))
    (hreach : ∀ g, L.node.fg.Reachable g → U.node.fg.Reachable g := by
      first
      | exact fun _ h => h
      | (rw [(FGProjection.Calls.release_node _).1]; exact fun _ h => h)) :
    HeadFrame t L U [] :=
  ⟨fun x hx => h ▸ hx, fun hb => ⟨ht ▸ hb.1, ht ▸ hb.2.1, fun x hx => hb.2.2 x (h ▸ hx)⟩,
    fun _ hs x hx => hs x (h ▸ hx), fun hn => by unfold HeadsNodup at hn ⊢; rw [h]; exact hn,
    fun _ _ _ _ _ he => (nomatch he), fun x hx => hev ▸ hx, fun _ _ he => (nomatch he), hrt,
    fun _ he => (nomatch he), .of_noneExt htl.1, fun _ _ hx hn => absurd (h ▸ hx) hn,
    .of_noReg htl.2.1, .of_noKind htl.2.2.1, .of_eq hfg hob hbl fun _ he => (nomatch he),
    fun _ hP hn => absurd (by unfold State.holds at hP ⊢; rw [hev] at hP; exact hP) hn, hsg,
    fun _ ⟨_, he, _⟩ => (nomatch he), hF ▸ Relation.ReflTransGen.refl, .of_noKind htl.2.2.2, hreach,
    .of_eq hfg⟩

theorem HeadFrame.treeSub {t : Time} {L U : Local ep p} {log : List (LogEntry (params L))}
    (h : HeadFrame t L U log) : ∀ X ∈ L.node.fg.tree, X ∈ U.node.fg.tree :=
  fun X hX => h.store.1 X.root X hX

private theorem HeadFrame.storeAppend {t : Time} {L U W : Local ep p}
    {pre : List (LogEntry (params L))} {post : List (LogEntry (params U))}
    (h : HeadFrame t L U pre) (k : HeadFrame t U W post) : StoreLog t L W (pre ++ post) := by
  obtain ⟨f1, n1, a1, o1, b1⟩ := h.store
  obtain ⟨f2, n2, a2, o2, b2⟩ := k.store
  refine ⟨fun ρ X hX => f2 ρ X (f1 ρ X hX), fun D hD hn => ?_, fun D ⟨e, he, hc⟩ => ?_,
    fun x hx => o2 x (o1 x hx), fun hE => ?_⟩
  · by_cases hU : D ∈ U.node.fg.tree
    · obtain ⟨⟨e, he, hc⟩, ρ, C, hp, hC, hr⟩ := n1 D hU hn
      exact ⟨⟨e, List.mem_append_left _ he, hc⟩, ρ, C, hp, f2 ρ C hC,
        fun hf => ReadyPayload.mono (hr hf) k.egrow o2⟩
    · obtain ⟨⟨e, he, hc⟩, rest⟩ := n2 D hD hU
      exact ⟨⟨e, List.mem_append_right _ he, hc⟩, rest⟩
  · rcases List.mem_append.mp he with he | he
    · exact f2 _ _ (a1 D ⟨e, he, hc⟩)
    · exact a2 D ⟨e, he, hc⟩
  · obtain ⟨g1, e1, s1⟩ := b1 hE
    obtain ⟨g2, e2, s2⟩ := b2 e1
    exact ⟨fun x hx => g2 x (g1 x hx), e2, fun hb hs => s2 (h.bound hb) (s1 hb hs)⟩

private theorem HeadFrame.acceptAppend {t : Time} {L U W : Local ep p}
    {pre : List (LogEntry (params L))} {post : List (LogEntry (params U))}
    (h : HeadFrame t L U pre) (k : HeadFrame t U W post) : AcceptLog L W (pre ++ post) := by
  intro D hD hL
  by_cases hU : D ∈ U.node.fg.tree
  · obtain ⟨e, he, hc, ρ, C, hp, hC, hr⟩ := h.accept D hU hL
    exact ⟨e, List.mem_append_left _ he, hc, ρ, C, hp, k.store.1 ρ C hC, hr⟩
  · obtain ⟨e, he, hc, rest⟩ := k.accept D hD hU
    exact ⟨e, List.mem_append_right _ he, hc, rest⟩

private theorem HeadFrame.append {t : Time} {L U W : Local ep p}
    {pre : List (LogEntry (params L))} {post : List (LogEntry (params U))}
    (h : HeadFrame t L U pre) (k : HeadFrame t U W post) : HeadFrame t L W (pre ++ post) :=
  ⟨fun x hx => k.grow x (h.grow x hx), k.bound ∘ h.bound,
    fun hb hs => k.slot (h.bound hb) (h.slot hb hs), k.nodup ∘ h.nodup,
    fun hb hn a ha e he hE => (List.mem_append.mp he).elim
      (fun he => (h.hit hb hn a ha e he hE).mono k.grow)
      (fun he => k.hit (h.bound hb) (h.nodup hn) a ha e he hE),
    fun x hx => k.egrow x (h.egrow x hx),
    fun P e he hE => (List.mem_append.mp he).elim
      (fun he => (h.ehit P e he hE).imp_left fun ⟨u, hu⟩ => ⟨u, k.egrow _ hu⟩)
      (fun he => k.ehit P e he hE),
    k.rst.trans h.rst,
    fun e he => (List.mem_append.mp he).elim (h.nores e) (k.nores e),
    let ⟨xs, hx, hxs⟩ := h.tal
    let ⟨ys, hy, hys⟩ := k.tal
    ⟨ys ++ xs, by rw [hy, hx, List.append_assoc], fun q hq a ha =>
      (List.mem_append.mp hq).elim
        (fun hq => let ⟨⟨e, he, hE⟩, hj, hr, st, hst, hT, hA, hσ, hρ⟩ := hys q hq a ha
          ⟨⟨e, List.mem_append_right _ he, hE⟩, AC.joined_congr h.rst hj, hr, st, hst, hT,
            (h.fmono.mono fun X hX => HeadFrame.treeSub k X hX).trans hA,
            fun ρ X hX => hσ ρ X (h.store.1 ρ X hX), fun g hg => hρ g (h.reach g hg)⟩)
        (fun hq => let ⟨⟨e, he, hE⟩, hj, hr, st, hst, hT, hA, hσ, hρ⟩ := hxs q hq a ha
          ⟨⟨e, List.mem_append_left _ he, hE⟩, hj, hr.mono k.egrow, st, hst,
            fun X hX => HeadFrame.treeSub k X (hT X hX),
            hA.mono fun X hX => HeadFrame.treeSub k X hX, hσ, hρ⟩)⟩,
    fun hn x hx hxL => by
      by_cases hxU : x ∈ U.node.ac.heads
      · obtain ⟨e, he, hE⟩ := h.admit hn x hxU hxL
        exact ⟨e, List.mem_append_left _ he, hE⟩
      · obtain ⟨e, he, hE⟩ := k.admit (h.nodup hn) x hx hxU
        exact ⟨e, List.mem_append_right _ he, hE⟩,
    let ⟨xs, hx, hxs⟩ := h.reg
    let ⟨ys, hy, hys⟩ := k.reg
    ⟨ys ++ xs, by rw [hy, hx, List.append_assoc], fun q hq hk =>
      (List.mem_append.mp hq).elim
        (fun hq => let ⟨e, he, ℓ, hℓ, hc, hR, h1, h2, h3, h4, f1, f2, f⟩ := hys q hq hk
          let ⟨st, f3, f4, f5⟩ := f
          ⟨e, List.mem_append_right _ he, ℓ, hℓ, hc, hR, fun x hx => h1 x (h.grow x hx), h2,
            h3.trans h.rst, fun hb => h4 (h.bound hb), fun x hx => f1 x (h.egrow x hx),
            fun hE x hx => f2 (h.store.2.2.2.2 hE).2.1 x ((h.store.2.2.2.2 hE).1 x hx), st, f3,
            fun X hX => f4 X (HeadFrame.treeSub h X hX), f5⟩)
        (fun hq => let ⟨e, he, ℓ, hℓ, hc, hR, h1, h2, h3, h4, f1, f2, f⟩ := hxs q hq hk
          let ⟨st, f3, f4, f5⟩ := f
          ⟨e, List.mem_append_left _ he, ℓ, hℓ, hc, hR, h1, fun x hx => k.grow x (h2 x hx), h3,
            h4, f1, f2, st, f3, f4, (f5.mono fun X hX => HeadFrame.treeSub k X hX).trans k.fmono⟩)⟩,
    let ⟨xs, hx, hxs⟩ := h.opt
    let ⟨ys, hy, hys⟩ := k.opt
    ⟨ys ++ xs, by rw [hy, hx, List.append_assoc], fun q hq hk =>
      (List.mem_append.mp hq).elim (fun hq => hys q hq hk)
        (fun hq => let ⟨h1, h2, h3⟩ := hxs q hq hk
          ⟨h1, h2, fun a ha => let ⟨u, hu, hs⟩ := h3 a ha; ⟨u, k.grow _ hu, hs⟩⟩)⟩,
    HeadFrame.storeAppend h k,
    fun P hP hn => by
      by_cases hU : U.node.ac.holds P
      · obtain ⟨e, he, hE⟩ := h.eadm P hU hn
        exact ⟨e, List.mem_append_left _ he, hE⟩
      · obtain ⟨e, he, hE⟩ := k.eadm P hP hU
        exact ⟨e, List.mem_append_right _ he, hE⟩,
    fun z hz => k.sgrow z (h.sgrow z hz),
    fun D ⟨e, he, hc⟩ => (List.mem_append.mp he).elim
      (fun he => let ⟨x, hx, hs⟩ := h.asrc D ⟨e, he, hc⟩; ⟨x, k.sgrow x hx, hs⟩)
      (fun he => k.asrc D ⟨e, he, hc⟩),
    (h.fmono.mono fun X hX => HeadFrame.treeSub k X hX).trans k.fmono,
    let ⟨xs, hx, hxs⟩ := h.voter
    let ⟨ys, hy, hys⟩ := k.voter
    ⟨ys ++ xs, by rw [hy, hx, List.append_assoc], fun q hq hk =>
      (List.mem_append.mp hq).elim
        (fun hq => let ⟨⟨e, he, hE⟩, W, hV, h1, h2, h3, h4, f1, f2, f⟩ := hys q hq hk
          let ⟨st, f3, f4, f5⟩ := f
          ⟨⟨e, List.mem_append_right _ he, hE⟩, W, hV, h1.trans h.rst,
            fun x hx => h2 x (h.grow x hx), h3, fun hb => h4 (h.bound hb),
            fun x hx => f1 x (h.egrow x hx),
            fun hE x hx => f2 (h.store.2.2.2.2 hE).2.1 x ((h.store.2.2.2.2 hE).1 x hx), st, f3,
            fun X hX => f4 X (HeadFrame.treeSub h X hX), f5⟩)
        (fun hq => let ⟨⟨e, he, hE⟩, W, hV, h1, h2, h3, h4, f1, f2, f⟩ := hxs q hq hk
          let ⟨st, f3, f4, f5⟩ := f
          ⟨⟨e, List.mem_append_left _ he, hE⟩, W, hV, h1, h2, fun x hx => k.grow x (h3 x hx), h4,
            f1, f2, st, f3, f4,
            (f5.mono fun X hX => HeadFrame.treeSub k X hX).trans k.fmono⟩)⟩,
    fun g hg => k.reach g (h.reach g hg), HeadFrame.acceptAppend h k⟩

/-- A fragment whose log receives or emits no HEAD and whose pool and clock are unchanged. -/
private theorem HeadFrame.quiet {t : Time} {L U : Local ep p} {log : List (LogEntry (params L))}
    (h : U.node.ac.heads = L.node.ac.heads) (ht : U.time = L.time)
    (hlog : ∀ e ∈ log, Mute e) (he : U.node.ac.envelopes = L.node.ac.envelopes := by rfl)
    (htl : AC.Ext L.node.ac U.node.ac := by exact AC.Ext.of_eq rfl)
    (hrt : U.node.ac.restartTime = L.node.ac.restartTime := by rfl)
    (hfg : ∀ ρ, U.node.fg.blocks ρ = L.node.fg.blocks ρ := by exact fun _ => rfl)
    (hob : U.node.ac.observations = L.node.ac.observations := by rfl)
    (hbl : (∀ x ∈ L.node.ac.blocks, eraseBlock x.1 = x.1) →
      U.node.ac.blocks = L.node.ac.blocks := by exact fun _ => rfl)
    (hsg : ∀ z ∈ L.seen, z ∈ U.seen := by
      intro z hz; first | exact hz | exact List.mem_cons_of_mem _ hz | (rw [seen_rel]; exact hz))
    (hF : U.node.fg.F = L.node.fg.F := by
      first | rfl | (rw [(FGProjection.Calls.release_node _).1]))
    (hreach : ∀ g, L.node.fg.Reachable g → U.node.fg.Reachable g := by exact fun _ h => h) :
    HeadFrame t L U log :=
  have h0 := HeadFrame.empty (t := t) h ht he htl hrt hfg hob hbl hsg hF hreach
  ⟨h0.grow, h0.bound, h0.slot, h0.nodup, fun _ _ a _ e he hE => ((hlog e he).1.head a hE).elim,
    h0.egrow, fun P e he hE => ((hlog e he).1.env P hE).elim, hrt,
    fun e he => (hlog e he).2.1, .of_noneExt htl.1, fun _ _ hx hn => absurd (h ▸ hx) hn,
    .of_noReg htl.2.1, .of_noKind htl.2.2.1, .of_eq hfg hob hbl fun e he => (hlog e he).2.2,
    fun P hP hn => absurd (by unfold State.holds at hP ⊢; rw [he] at hP; exact hP) hn, hsg,
    fun D ⟨e, he, hc⟩ => absurd hc ((hlog e he).2.2 D), h0.fmono, .of_noKind htl.2.2.2, hreach,
    .of_eq hfg⟩

/-- A fragment ends at any state with its end's node and clock, such as `publish` of the same
call result. -/
private theorem HeadFrame.congr {t : Time} {L U U' : Local ep p} {log : List (LogEntry (params L))}
    (h : HeadFrame t L U log) (hn : U'.node = U.node) (ht : U'.time = U.time)
    (hsg : ∀ z ∈ U.seen, z ∈ U'.seen := by
      intro z hz; first | exact hz | exact List.mem_cons_of_mem _ hz | (rw [seen_rel]; exact hz)) :
    HeadFrame t L U' log := by
  have hb : ∀ x, PoolBound x U' ↔ PoolBound x U := fun x => by unfold PoolBound; rw [hn, ht]
  have hs : SlotOk U' ↔ SlotOk U := by unfold SlotOk; rw [hn]
  have hd : HeadsNodup U'.node.ac ↔ HeadsNodup U.node.ac := by rw [hn]
  obtain ⟨xs, hx, hxs⟩ := h.tal
  exact ⟨fun x hx => hn ▸ h.grow x hx, fun hb' => (hb t).2 (h.bound hb'),
    fun hb' hs' => hs.2 (h.slot hb' hs'), fun hn' => hd.2 (h.nodup hn'),
    fun hb' hn' a ha e he hE => hn ▸ h.hit hb' hn' a ha e he hE,
    fun x hx => hn ▸ h.egrow x hx, fun P e he hE => hn ▸ h.ehit P e he hE, hn ▸ h.rst, h.nores,
    ⟨xs, hn ▸ hx, fun q hq a ha => let ⟨h1, h2, h3, st, hs, hT, hA, hσ, hρ⟩ := hxs q hq a ha
      ⟨h1, h2, hn ▸ h3, st, hs, fun X hX => hn ▸ hT X hX, hn ▸ hA, hσ, hρ⟩⟩,
    fun hd' x hx' hxL => h.admit hd' x (hn ▸ hx') hxL,
    let ⟨ys, hy, hys⟩ := h.reg
    ⟨ys, hn ▸ hy, fun q hq hk =>
      let ⟨e, he, ℓ, hℓ, hc, hR, h1, h2, h3, h4, f1, f2, f⟩ := hys q hq hk
      let ⟨st, f3, f4, f5⟩ := f
      ⟨e, he, ℓ, hℓ, hc, hR, h1, fun x hx => hn ▸ h2 x hx, h3, h4, f1, f2, st, f3, f4, hn ▸ f5⟩⟩,
    let ⟨ys, hy, hys⟩ := h.opt
    ⟨ys, hn ▸ hy, fun q hq hk => hn ▸ hys q hq hk⟩,
    by unfold StoreLog; rw [hn]; exact h.store, fun P hP => h.eadm P (hn ▸ hP),
    fun z hz => hsg z (h.sgrow z hz),
    fun D hD => let ⟨x, hx, hs⟩ := h.asrc D hD; ⟨x, hsg x hx, hs⟩, hn ▸ h.fmono,
    let ⟨ys, hy, hys⟩ := h.voter
    ⟨ys, hn ▸ hy, fun q hq hk =>
      let ⟨hE, W, hV, h1, h2, h3, h4, f1, f2, f⟩ := hys q hq hk
      let ⟨st, f3, f4, f5⟩ := f
      ⟨hE, W, hV, h1, h2, fun x hx => hn ▸ h3 x hx, h4, f1, f2, st, f3, f4, hn ▸ f5⟩⟩,
    fun g hg => hn ▸ h.reach g hg, by unfold AcceptLog; rw [hn]; exact h.accept⟩

/-- An AC call at time `τ ∈ [0, t]`, other than a restart, on a node with `L`'s AC state, after
FG cuts `cs`. -/
private theorem HeadFrame.acCall {t : Time} (L : Local ep p) (origin : Origin p.n)
    (nd : Goldilocks.NodeState (epbsAC (params L))) (hnd : nd.ac = L.node.ac) (τ : Time)
    (hτ : 0 ≤ L.time → L.time ≤ t → 0 ≤ τ ∧ τ ≤ t) (c : (epbsAC (params L)).Call)
    (hc : c ≠ .restart) (hwin : ∀ a, c = .message (.head a) → a.slot ≤ (params L).slot τ)
    (cs : List (Goldilocks.Cut (epbsAC (params L)))) (hcs : ∀ x ∈ cs, ∀ ℓ, x ≠ .ac ℓ)
    (hfg : ∀ ρ X, L.node.fg.blocks ρ = some X → nd.fg.blocks ρ = some X := by
      exact fun _ _ h => h)
    (hfgn : ∀ D ∈ nd.fg.tree, D ∉ L.node.fg.tree → .fg (.block D true) ∈ cs ∧
      ∃ ρ C, D.parent = some ρ ∧ nd.fg.blocks ρ = some C ∧
        (D.acPayload.parentPayload = some C.acPayload.bid.digest →
          ReadyPayload C L.node.ac.holds L.node.ac.sampled id) := by
      exact fun _ hD hn => absurd hD hn)
    (hacc : ∀ D, .fg (.block D true) ∈ cs → D ∈ nd.fg.tree := by
      exact fun _ h => by simp at h)
    (hsrc : ∀ D, .fg (.block D true) ∈ cs → ∃ x ∈ L.seen, AcceptSource ep D x := by
      exact fun _ h => by simp at h)
    (hFanc : Goldilocks.Anc nd.fg.tree L.node.fg.F nd.fg.F := by exact Relation.ReflTransGen.refl)
    (hreach : ∀ g, L.node.fg.Reachable g → nd.fg.Reachable g := by exact fun _ h => h) :
    HeadFrame t L (transition L ((Goldilocks.Node.acCall L.key nd τ c).1,
      cs ++ [(Goldilocks.Node.acCall L.key nd τ c).2]))
      (CallLog.entries L origin ((Goldilocks.Node.acCall L.key nd τ c).1,
        cs ++ [(Goldilocks.Node.acCall L.key nd τ c).2])) := by
  obtain ⟨hS, hE⟩ := headStep_step (sp := params L) nd.ac (Goldilocks.Node.frame nd) τ
    L.key c hc
  rw [hnd] at hS hE
  have hS := headStep_iff.mp hS
  have hac : (transition L ((Goldilocks.Node.acCall L.key nd τ c).1,
      cs ++ [(Goldilocks.Node.acCall L.key nd τ c).2])).node.ac =
      ((epbsAC (params L)).step L.key nd.ac (Goldilocks.Node.frame nd) τ c).1 := rfl
  rw [hnd] at hac
  have hV := envelopes_step (sp := params L) nd.ac (Goldilocks.Node.frame nd) τ L.key c hc
  rw [hnd] at hV
  have hT := AC.tallies_step (sp := params L) nd.ac (Goldilocks.Node.frame nd) τ L.key c hc
  rw [hnd] at hT
  have hmem : (⟨origin, (Goldilocks.Node.acCall L.key nd τ c).2, L.node.ac,
      ((Goldilocks.Node.acCall L.key nd τ c).1).ac⟩ : LogEntry (params L)) ∈
      CallLog.entries L origin ((Goldilocks.Node.acCall L.key nd τ c).1,
        cs ++ [(Goldilocks.Node.acCall L.key nd τ c).2]) := by
    simp only [CallLog.entries, List.map_append, List.map_cons, List.map_nil]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  refine ⟨fun x hx => hac ▸ hS.1 x hx, fun hb => ⟨hb.1, hb.2.1, fun x hx => ?_⟩,
    fun hb hs x hx => ?_, fun hn => hac ▸ hS.2.2 hn, ?_, fun x hx => hac ▸ hV.1 x hx, ?_,
    by rw [hac]; exact hT.1, ?_, ?_, ?_, ?_, ?_, ?_, fun P hP hn => ⟨_, hmem, _, rfl, hc, hn, hP⟩,
    fun z hz => hz, fun D ⟨e, he, hce⟩ => hsrc D (by
      simp only [CallLog.entries, List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_singleton] at he
      rcases he with he | rfl
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
        rw [← hce]; exact hx
      · simp only [Goldilocks.Node.acCall] at hce; cases hce), hFanc, ?voter, hreach, ?accept⟩
  case accept =>
    intro D hD hn
    have hfgU : (transition L ((Goldilocks.Node.acCall L.key nd τ c).1,
        cs ++ [(Goldilocks.Node.acCall L.key nd τ c).2])).node.fg = nd.fg := rfl
    rw [hfgU] at hD ⊢
    obtain ⟨hcs', ρ, C, hp, hC, hr⟩ := hfgn D hD hn
    refine ⟨⟨origin, .fg (.block D true), L.node.ac, L.node.ac⟩, ?_, rfl, ρ, C, hp, hC, hr⟩
    simp only [CallLog.entries, List.map_append, List.map_cons, List.map_nil]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hcs', rfl⟩)
  case voter =>
    have hW := AC.voter_step (sp := params L) nd.ac (Goldilocks.Node.frame nd) τ L.key c hc
    rw [hnd] at hW
    obtain ⟨qs, hq, hqs⟩ := hW
    refine ⟨qs, by rw [hac]; exact hq, fun q hm hk => ?_⟩
    obtain ⟨hf, ht, W, hV, hWr, hWh, hWU, hWe, hWb⟩ := hqs q hm hk
    exact ⟨⟨_, hmem, _, rfl⟩, W, hV, hWr, hWh, fun x hx => hac ▸ hWU x hx,
      fun hb => ht ▸ (hτ hb.1 hb.2.1).2,
      hWe, fun hE x hx => hWb x (by rw [AC.eraseState_blocks hE]; exact hx), nd.fg, hf,
      fun X hX => hfg X.root X hX, Relation.ReflTransGen.refl⟩
  rotate_right 1
  · -- the store and the AC block log
    have hO := AC.ob_step (sp := params L) nd.ac (Goldilocks.Node.frame nd) τ L.key c hc
    rw [hnd] at hO
    have hfgU : (transition L ((Goldilocks.Node.acCall L.key nd τ c).1,
        cs ++ [(Goldilocks.Node.acCall L.key nd τ c).2])).node.fg = nd.fg := rfl
    have hobs := AC.obs_step (sp := params L) nd.ac (Goldilocks.Node.frame nd) τ L.key c hc
    rw [hnd] at hobs
    refine ⟨fun ρ X hX => by rw [hfgU]; exact hfg ρ X hX, fun D hD hn => ?_,
      fun D ⟨e, he, hc'⟩ => ?_, fun x hx => hac ▸ hobs x hx, fun hE => ?_⟩
    · rw [hfgU] at hD ⊢
      obtain ⟨hcs', ρ, C, hp, hC, hr⟩ := hfgn D hD hn
      refine ⟨⟨⟨origin, .fg (.block D true), L.node.ac, L.node.ac⟩, ?_, rfl⟩, ρ, C, hp, hC,
        fun hf => ?_⟩
      · simp only [CallLog.entries, List.map_append, List.map_cons, List.map_nil]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hcs', rfl⟩)
      · exact ReadyPayload.mono (hr hf) (fun x hx => hac ▸ hV.1 x hx)
          (fun x hx => hac ▸ hobs x hx)
    · rw [hfgU]
      simp only [CallLog.entries, List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_singleton] at he
      rcases he with he | he
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
        change x = .fg (.block D true) at hc'
        subst hc'
        exact hacc D hx
      · subst he
        simp only [Goldilocks.Node.acCall] at hc'
        cases hc'
    · obtain ⟨h1, h2, h3⟩ := hO hE
      rw [hac]
      refine ⟨h2, fun x hx => (h3 x hx).1, fun hb hs x hx => ?_⟩
      rcases (h3 x hx).2 with hx | hx
      · exact hs x hx
      · rw [hx]; exact (hτ hb.1 hb.2.1).2
  · rw [hac] at hx
    rcases hS.2.1 x hx with hx | ⟨he, -⟩
    · exact hb.2.2 x hx
    · rw [he]; exact (hτ hb.1 hb.2.1).2
  · rw [hac] at hx
    rcases hS.2.1 x hx with hx | ⟨he, hsl⟩
    · exact hs x hx
    · rw [he]; exact ⟨(hτ hb.1 hb.2.1).1, hsl⟩
  · intro hb hn a ha e he hE
    simp only [CallLog.entries, List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_singleton] at he
    obtain ⟨ℓ, hℓ, hcall⟩ := hE
    rcases he with he | he
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      exact absurd hℓ (hcs x hx ℓ)
    subst he
    simp only [Goldilocks.Node.acCall, Goldilocks.Cut.ac.injEq] at hℓ
    subst hℓ
    obtain ⟨hτ0, hτt⟩ := hτ hb.1 hb.2.1
    have hslot : (params L).slot τ ≤ (params L).slot t :=
      ProtocolBlocks.slot_mono (params L) hτ0 hτt
    rw [hac]
    rcases hcall with hcall | ⟨em, hem, hm⟩
    · change c = _ at hcall
      subst hcall
      have hin := headIn_receive (sp := params L) (A := eraseState L.node.ac) (T := t)
        hb.2.2 hτt hn (hwin a rfl) (hslot.trans ha)
      have hsub := step_message_heads (sp := params L) L.node.ac (Goldilocks.Node.frame nd) τ L.key
        (.head a)
      exact hin.mono hsub
    · change em ∈ ((epbsAC (params L)).step L.key nd.ac (Goldilocks.Node.frame nd) τ c).2 at hem
      rw [hnd] at hem
      obtain ⟨hsa, W, -, hSW, heq⟩ := hE em hem a hm
      have hin := headIn_receive (sp := params L) (A := W) (T := t)
        (fun x hx => (hSW.2.1 x hx).elim (hb.2.2 x) fun h => h.1 ▸ hτt) hτt (hSW.2.2 hn)
        (le_of_eq hsa) (hsa ▸ hslot.trans ha)
      exact hin.mono fun x hx => by rw [heq]; exact hx
  · intro P e he hE
    simp only [CallLog.entries, List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_singleton] at he
    obtain ⟨ℓ, hℓ, hcall⟩ := hE
    rcases he with he | he
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      exact absurd hℓ (hcs x hx ℓ)
    subst he
    simp only [Goldilocks.Node.acCall, Goldilocks.Cut.ac.injEq] at hℓ
    subst hℓ
    rw [hac]
    rcases hcall with hcall | ⟨em, hem, hm⟩
    · exact hV.2.1 P hcall
    · change em ∈ ((epbsAC (params L)).step L.key nd.ac (Goldilocks.Node.frame nd) τ c).2 at hem
      rw [hnd] at hem
      exact absurd hm (hV.2.2 em hem P)
  · intro e he ℓ hℓ
    simp only [CallLog.entries, List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_singleton] at he
    rcases he with he | he
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      exact absurd hℓ (hcs x hx ℓ)
    subst he
    simp only [Goldilocks.Node.acCall, Goldilocks.Cut.ac.injEq] at hℓ
    subst hℓ
    exact hc
  · obtain ⟨qs, hq, hqs⟩ := hT.2
    refine ⟨qs, by rw [hac]; exact hq, fun q hm a ha => ?_⟩
    obtain ⟨⟨em, hem, hm'⟩, hj, hr, hΦ⟩ := hqs q hm a ha
    refine ⟨⟨_, hmem, _, rfl, ⟨em, ?_, hm'⟩, hΦ⟩, hj, hac ▸ hr, nd.fg, hΦ, fun X hX => hX,
      hFanc, hfg, hreach⟩
    change em ∈ ((epbsAC (params L)).step L.key nd.ac (Goldilocks.Node.frame nd) τ c).2
    rw [hnd]; exact hem
  · intro hn x hx hxL
    have hx0 := hx
    rw [hac] at hx
    have hN := step_new_heads (sp := params L) nd.ac (Goldilocks.Node.frame nd) τ L.key c hc
    rw [hnd] at hN
    obtain ⟨-, hcase⟩ := hN x hx hxL
    refine ⟨_, hmem, _, rfl, ?_⟩
    rcases hcase with hcall | ⟨em, hem, hm⟩
    · refine Or.inr ⟨hc, ?_, x.2, ?_⟩
      · rintro ⟨u, hu⟩
        -- `x.1` held before with another stamp would be pooled twice after the call
        have hnd' := hS.2.2 hn
        have hu' := hS.1 _ hu
        have hne : (x.1, u) ≠ x := fun he => hxL (he ▸ hu)
        unfold HeadsNodup at hnd'
        exact hne (List.inj_on_of_nodup_map hnd' hu' hx rfl)
      · exact hx0
    · refine Or.inl ⟨em, ?_, hm⟩
      change em ∈ ((epbsAC (params L)).step L.key nd.ac (Goldilocks.Node.frame nd) τ c).2
      rw [hnd]; exact hem
  · have hR := AC.regular_step_with_frame (sp := params L) nd.ac (Goldilocks.Node.frame nd) τ
      L.key c hc
    rw [hnd] at hR
    obtain ⟨qs, hq, hqs⟩ := hR
    refine ⟨qs, by rw [hac]; exact hq, fun q hm hk => ?_⟩
    obtain ⟨hct, hqt, hRT, hqf⟩ := hqs q hm hk
    refine ⟨_, hmem, _, rfl, hct, hRT, fun x hx => hx, fun x hx => hac ▸ hS.1 x hx, rfl,
      fun hb => hqt ▸ (hτ hb.1 hb.2.1).2, fun x hx => hx, fun _ x hx => hx, nd.fg, hqf,
      fun X hX => hfg X.root X hX, Relation.ReflTransGen.refl⟩
  · have hO := AC.optimistic_step (sp := params L) nd.ac (Goldilocks.Node.frame nd) τ L.key c hc
    rw [hnd] at hO
    obtain ⟨qs, hq, hqs⟩ := hO
    exact ⟨qs, by rw [hac]; exact hq, fun q hm hk => hac ▸ hqs q hm hk⟩

private theorem fg_ne_ac {sp : Goldilocks.AC.ACParams} (f : Goldilocks.FGLabel sp.toParams
    (epbsAC sp).Payload) : ∀ ℓ, (Goldilocks.Cut.fg f : Goldilocks.Cut (epbsAC sp)) ≠ .ac ℓ :=
  fun _ h => by cases h

/-- The finalizing write of `update_finality`, on a store with `s₁`'s blocks and finalized
block, moves the finalized block only to a descendant of it. -/
private theorem finalize_F_anc {P : Goldilocks.Params} {ACP : Type}
    {s₁ st₂ : Goldilocks.Store P ACP} (hb : st₂.blocks = s₁.blocks) (hF : st₂.F = s₁.F)
    (r : Nat) (R : Goldilocks.NodeBlock P ACP → Prop)
    [inst : ∀ X, Decidable (st₂.Anc st₂.F X ∧ R X)] :
    Goldilocks.Anc s₁.tree s₁.F (match st₂.blocks r with
      | some X => if st₂.Anc st₂.F X ∧ R X then { st₂ with F := X } else st₂
      | none => st₂).F := by
  have ht : st₂.tree = s₁.tree := by unfold Goldilocks.Store.tree; rw [hb]
  split
  · split_ifs with h
    · rw [← ht, ← hF]; exact h.1
    · rw [hF]; exact Relation.ReflTransGen.refl
  · rw [hF]; exact Relation.ReflTransGen.refl

/-- `update_finality` and the block's attestations move the finalized block only to a
descendant of the old one. -/
private theorem updateFinality_addAtts_F_anc {P : Goldilocks.Params} {ACP : Type}
    (s₁ : Goldilocks.Store P ACP) (σ : Goldilocks.FG.ChainState P.n)
    (l : List (Goldilocks.FG.Att P.n)) {F : Goldilocks.NodeBlock P ACP} (hF : s₁.F = F) :
    Goldilocks.Anc ((s₁.updateFinality σ).addAtts l).tree F
      ((s₁.updateFinality σ).addAtts l).F := by
  obtain ⟨hFa, hBa⟩ := addAtts_F_blocks (s₁.updateFinality σ) l
  have htree : ((s₁.updateFinality σ).addAtts l).tree = s₁.tree := by
    unfold Goldilocks.Store.tree
    rw [hBa, (updateFinality_F_blocks s₁ σ).1]
  rw [htree, hFa, ← hF]
  unfold Goldilocks.Store.updateFinality
  dsimp only
  refine @finalize_F_anc _ _ s₁ _ ?_ ?_ _ _ ?_ <;> (try (split <;> (try split_ifs) <;> rfl))

/-- `fg_on_block` moves the finalized block only to a descendant of the old one. -/
private theorem onBlock_F_anc {P : Goldilocks.Params} {ACP : Type}
    {st st' : Goldilocks.Store P ACP} {B : Goldilocks.NodeBlock P ACP}
    (h : st.onBlock B = some st') : Goldilocks.Anc st'.tree st.F st'.F := by
  unfold Goldilocks.Store.onBlock at h
  split at h
  · cases h
  split_ifs at h
  split at h
  · cases h
  obtain rfl := Option.some.inj h
  exact updateFinality_addAtts_F_anc _ _ _ rfl


/-- `on_block` at the node's clock. -/
private theorem HeadFrame.onBlock {t : Time} (L : Local ep p) (origin : Origin p.n)
    (B : Beacon p.n)
    (hready : ∀ ρ X, B.parent = some ρ → L.node.fg.blocks ρ = some X →
      B.acPayload.parentPayload = some X.acPayload.bid.digest →
      ReadyPayload X L.node.ac.holds L.node.ac.sampled id)
    (hsrc : ∃ x ∈ L.seen, AcceptSource ep B x) :
    HeadFrame t L (transition L (Goldilocks.Node.onBlock L.key L.node L.time B))
      (CallLog.entries L origin (Goldilocks.Node.onBlock L.key L.node L.time B)) := by
  unfold Goldilocks.Node.onBlock
  split
  · exact HeadFrame.quiet rfl rfl (by simp [CallLog.entries])
  split
  · refine HeadFrame.quiet rfl rfl ?_
    simp only [CallLog.entries, List.map_cons, List.map_nil, List.mem_singleton]
    rintro e rfl
    exact mute_fg rfl
  · rename_i fg' hfg'
    obtain ⟨pr, σ', hnone, hpr, hpar, -, hbl, -, -⟩ := Goldilocks.Store.onBlock_fields hfg'
    obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp hpr
    have hne : pr ≠ B.root := fun h => by rw [h, hnone] at hX; cases hX
    refine HeadFrame.acCall L origin {L.node with fg := fg'} rfl L.time (fun h0 ht => ⟨h0, ht⟩)
      (.block B) (by intro h; cases h) (by intro a h; cases h) [.fg (.block B true)]
      (by simp only [List.mem_singleton]; rintro x rfl ℓ; exact fg_ne_ac _ ℓ)
      (fun ρ Y hY => ?_) (fun D hD hn => ?_) (fun D hD => ?_) (fun D hD => ?_)
      (onBlock_F_anc hfg') (fun _ hg => hg.tail (Or.inl ⟨B, hfg'⟩))
    · change fg'.blocks ρ = some Y
      rw [hbl]
      have : ρ ≠ B.root := fun h => by rw [h, hnone] at hY; cases hY
      rw [Function.update_of_ne this]; exact hY
    · change fg'.blocks D.root = some D at hD
      rw [hbl] at hD
      by_cases hDB : D.root = B.root
      · rw [hDB, Function.update_self] at hD
        obtain rfl := (Option.some.inj hD).symm
        refine ⟨List.mem_singleton_self _, pr, X, hpar, ?_, hready pr X hpar hX⟩
        change fg'.blocks pr = some X
        rw [hbl, Function.update_of_ne hne]; exact hX
      · rw [Function.update_of_ne hDB] at hD; exact absurd hD hn
    · simp only [List.mem_singleton, Goldilocks.Cut.fg.injEq] at hD
      cases hD
      change fg'.blocks B.root = some B
      rw [hbl, Function.update_self]
      rfl
    · simp only [List.mem_singleton, Goldilocks.Cut.fg.injEq] at hD
      cases hD
      exact hsrc


/-- `on_ac_message` at the node's clock, of a message whose HEAD, if any, is not of a later
slot. -/
private theorem HeadFrame.onMessage {t : Time} (L : Local ep p) (origin : Origin p.n)
    (m : Message p.n) (hwin : ∀ a, m = .head a → a.slot ≤ (params L).slot L.time) :
    HeadFrame t L (transition L (Goldilocks.Node.onMessage L.key L.node L.time m))
      (CallLog.entries L origin (Goldilocks.Node.onMessage L.key L.node L.time m)) :=
  HeadFrame.acCall L origin L.node rfl L.time (fun h0 ht => ⟨h0, ht⟩) (.message m)
    (by intro h; cases h) (fun a h => hwin a (by cases h; rfl)) [] (by simp)

/-- A quiet change of local fields, then a fragment. -/
private theorem HeadFrame.pre {t : Time} {L M U : Local ep p}
    (hh : M.node.ac.heads = L.node.ac.heads) (ht : M.time = L.time)
    {log : List (LogEntry (params M))} (k : HeadFrame t M U log)
    (he : M.node.ac.envelopes = L.node.ac.envelopes := by rfl)
    (htl : AC.Ext L.node.ac M.node.ac := by exact AC.Ext.of_eq rfl)
    (hrt : M.node.ac.restartTime = L.node.ac.restartTime := by rfl)
    (hfg : ∀ ρ, M.node.fg.blocks ρ = L.node.fg.blocks ρ := by exact fun _ => rfl)
    (hob : M.node.ac.observations = L.node.ac.observations := by rfl)
    (hbl : (∀ x ∈ L.node.ac.blocks, eraseBlock x.1 = x.1) →
      M.node.ac.blocks = L.node.ac.blocks := by exact fun _ => rfl)
    (hsg : ∀ z ∈ L.seen, z ∈ M.seen := by
      intro z hz; first | exact hz | exact List.mem_cons_of_mem _ hz | (rw [seen_rel]; exact hz))
    (hF : M.node.fg.F = L.node.fg.F := by
      first | rfl | (rw [(FGProjection.Calls.release_node _).1]))
    (hreach : ∀ g, L.node.fg.Reachable g → M.node.fg.Reachable g := by
      first
      | exact fun _ h => h
      | (rw [(FGProjection.Calls.release_node _).1]; exact fun _ h => h)) :
    HeadFrame t L U log := by
  have h := (HeadFrame.empty (t := t) (L := L) (U := M) hh ht he htl hrt hfg hob hbl hsg hF
    hreach).append
    k
  exact h

private theorem HeadFrame.ingest {t : Time} (L : Local ep p) (o : Object p.n) (ds)
    (origin : Origin p.n) :
    HeadFrame t L (CallLog.ingestLog L o ds origin).1 (CallLog.ingestLog L o ds origin).2 := by
  classical
  unfold CallLog.ingestLog
  split
  · exact HeadFrame.empty rfl rfl rfl
  split
  · exact HeadFrame.empty rfl rfl rfl
  split
  · exact HeadFrame.empty rfl rfl rfl
  rename_i hfut
  split
  · exact HeadFrame.empty rfl rfl rfl
  rename_i hdep
  dsimp only
  split
  · rename_i m hm
    split
    · let M : Local ep p := {L with
        seen := o :: L.seen
        relay := if ∀ x, m ≠ .observation x then o :: L.relay else L.relay}
      refine HeadFrame.pre (L := L) (M := M) rfl rfl
        ((HeadFrame.onMessage M origin m ?_).congr rfl rfl)
      intro a ha
      subst ha
      exact Nat.le_of_not_lt fun hlt => hfut (Or.inl ⟨a, hm, hlt⟩)
    · exact HeadFrame.empty rfl rfl rfl
  · split
    · refine HeadFrame.quiet rfl rfl ?_
        (hfg := fun ρ => congrFun (Goldilocks.Store.onAttestation_fields _ _).1 ρ)
        (hF := by
          change (Goldilocks.Store.onAttestation _ _).F = _
          unfold Goldilocks.Store.onAttestation; split <;> rfl)
        (hreach := fun _ hg => hg.tail (Or.inr ⟨_, rfl⟩))
      simp only [CallLog.entries, Goldilocks.Node.onAttestation, List.map_cons, List.map_nil,
        List.mem_singleton]
      rintro e rfl
      exact mute_fg rfl
    · exact HeadFrame.empty rfl rfl rfl
  · exact HeadFrame.empty rfl rfl rfl
  · split <;> try exact HeadFrame.empty rfl rfl rfl
    split
    · rename_i i _ _ _ k s digest _ _ _
      let B := i.beacon ep.genesisRoot digest k
      let held := i.header.heads.held.filter fun v => v.slot + 1 = s
      let decl : Nat → Declaration p.n Node := Function.update L.node.ac.declarations B.root
        ⟨held, i.header.heads.support ∩ held⟩
      let M : Local ep p := {L with
        seen := o :: L.seen
        node := {L.node with ac := {L.node.ac with declarations := decl}}}
      have hready : ∀ ρ X, B.parent = some ρ → M.node.fg.blocks ρ = some X →
          B.acPayload.parentPayload = some X.acPayload.bid.digest →
          ReadyPayload X M.node.ac.holds M.node.ac.sampled id := by
        intro ρ X hp hX hf
        by_contra hn
        apply hdep
        have hρ : parentRoot ep.genesisRoot i.parent = ρ := Option.some.inj hp
        subst hρ
        refine ⟨i, by assumption, ?_⟩
        change match L.node.fg.blocks (parentRoot ep.genesisRoot i.parent) with
          | none => True
          | some P => i.header.parentPayload = some P.acPayload.bid.digest ∧
              ¬ ReadyPayload P L.node.ac.holds L.node.ac.sampled id
        rw [show L.node.fg.blocks (parentRoot ep.genesisRoot i.parent) = some X from hX]
        exact ⟨hf, hn⟩
      have h := HeadFrame.pre (t := t) (L := L) (M := M) rfl rfl
        ((HeadFrame.onBlock M origin B hready
          ⟨o, List.mem_cons_self .., i, k, s, digest, by assumption, by assumption, rfl⟩).congr
          (U' := Family.publish M (some o) _) rfl rfl)
      by_cases hc : (Family.publish M (some o)
          (Goldilocks.Node.onBlock M.key M.node M.time B)).node.fg.blocks
          B.root = some B
      · repeat erw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
        exact ⟨h.grow, h.bound, h.slot, h.nodup, h.hit, h.egrow, h.ehit, h.rst, h.nores, h.tal,
          h.admit, h.reg, h.opt, h.store, h.eadm, h.sgrow, h.asrc, h.fmono, h.voter, h.reach,
          h.accept⟩
      · repeat erw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
        exact h
    · exact HeadFrame.empty rfl rfl rfl

private theorem HeadFrame.release {t : Time} (L : Local ep p) :
    HeadFrame t L (Family.release L) [] :=
  HeadFrame.empty (by rw [(FGProjection.Calls.release_node L).1])
    (FGProjection.Calls.release_node L).2.2 (by rw [(FGProjection.Calls.release_node L).1])
    (.of_eq (by rw [(FGProjection.Calls.release_node L).1]))
    (by rw [(FGProjection.Calls.release_node L).1])
    (fun _ => by rw [(FGProjection.Calls.release_node L).1])
    (by rw [(FGProjection.Calls.release_node L).1])
    (fun _ => by rw [(FGProjection.Calls.release_node L).1])

private theorem HeadFrame.retry {t : Time} (k : Nat) (L : Local ep p) :
    HeadFrame t L (CallLog.retryLog k L).1 (CallLog.retryLog k L).2 := by
  classical
  induction k generalizing L with
  | zero => exact HeadFrame.empty rfl rfl rfl
  | succ k ih =>
    unfold CallLog.retryLog
    split
    · exact HeadFrame.empty rfl rfl rfl
    · rename_i e he
      let M := {L with pending := L.pending.erase e}
      let a := CallLog.ingestLog M e.1 e.2 (.retry e.1)
      exact HeadFrame.pre (L := L) (M := M) rfl rfl
        ((HeadFrame.ingest M e.1 e.2 (.retry e.1)).append
          (HeadFrame.pre (L := a.1) (M := Family.release a.1)
            (by rw [(FGProjection.Calls.release_node a.1).1])
            (FGProjection.Calls.release_node a.1).2.2 (ih (Family.release a.1))
            (he := by rw [(FGProjection.Calls.release_node a.1).1])
            (htl := .of_eq (by rw [(FGProjection.Calls.release_node a.1).1]))
            (hrt := by rw [(FGProjection.Calls.release_node a.1).1])
            (hfg := fun _ => by rw [(FGProjection.Calls.release_node a.1).1])
            (hob := by rw [(FGProjection.Calls.release_node a.1).1])
            (hbl := fun _ => by rw [(FGProjection.Calls.release_node a.1).1])))

private theorem HeadFrame.fold {t : Time} {α β : Type} (state : β → Local ep p) (b : β)
    (f : β → α → β × List (LogEntry (params (state b))))
    (xs : List α) (hf : ∀ b, ∀ a ∈ xs, HeadFrame t (state b) (state (f b a).1) (f b a).2) :
    HeadFrame t (state b) (state (CallLog.foldLog f b xs).1) (CallLog.foldLog f b xs).2 := by
  let step := fun (u : β × _) a => let v := f u.1 a; (v.1, u.2 ++ v.2)
  suffices ∀ u, HeadFrame t (state b) (state u.1) u.2 →
      HeadFrame t (state b) (state (xs.foldl step u).1) (xs.foldl step u).2 from
    this (b, []) (HeadFrame.empty rfl rfl)
  induction xs with
  | nil => intro u hu; exact hu
  | cons a xs ih =>
    intro u hu
    rw [List.foldl_cons]
    exact ih (fun b a ha => hf b a (List.mem_cons_of_mem _ ha)) (step u a)
      (hu.append (hf u.1 a List.mem_cons_self))

private theorem HeadFrame.process {t : Time} (L : Local ep p) (o : Object p.n) (ds)
    (origin : Origin p.n) :
    HeadFrame t L (CallLog.processLog L o ds origin).1 (CallLog.processLog L o ds origin).2 := by
  unfold CallLog.processLog
  let M := Family.noteProposals L o.parts ds
  let f := fun (U : Local ep p) (x : Object p.n) =>
    let a := CallLog.ingestLog U x ds origin
    let b := Family.release a.1
    let c := CallLog.retryLog b.pending.length b
    (c.1, a.2 ++ c.2)
  have hf U x : HeadFrame t U (f U x).1 (f U x).2 := by
    let a := CallLog.ingestLog U x ds origin
    let b := Family.release a.1
    exact (HeadFrame.ingest U x ds origin).append (HeadFrame.pre (L := a.1) (M := b)
      (by rw [(FGProjection.Calls.release_node a.1).1]) (FGProjection.Calls.release_node a.1).2.2
      (HeadFrame.retry b.pending.length b) (he := by rw [(FGProjection.Calls.release_node a.1).1])
      (htl := .of_eq (by rw [(FGProjection.Calls.release_node a.1).1]))
      (hrt := by rw [(FGProjection.Calls.release_node a.1).1])
            (hfg := fun _ => by rw [(FGProjection.Calls.release_node a.1).1])
            (hob := by rw [(FGProjection.Calls.release_node a.1).1])
            (hbl := fun _ => by rw [(FGProjection.Calls.release_node a.1).1]))
  have h := HeadFrame.fold id M f o.parts.reverse fun U x _ => hf U x
  exact HeadFrame.pre (L := L) (M := M) rfl rfl h

private theorem HeadFrame.recordOwn {t : Time} (L : Local ep p) (o : Object p.n) (ds) (d) :
    HeadFrame t L (CallLog.recordOwnLog L o ds d).1 (CallLog.recordOwnLog L o ds d).2 := by
  classical
  let M := Family.noteProposals L [o] ds
  let a := CallLog.ingestLog M o ds (.own d o true)
  let b := Family.release a.1
  let c := CallLog.retryLog (if L.atTick then 0 else b.pending.length) b
  have h : HeadFrame t L c.1 (a.2 ++ c.2) :=
    HeadFrame.pre (L := L) (M := M) rfl rfl ((HeadFrame.ingest M o ds (.own d o true)).append
      (HeadFrame.pre (L := a.1) (M := b) (by rw [(FGProjection.Calls.release_node a.1).1])
        (FGProjection.Calls.release_node a.1).2.2 (HeadFrame.retry _ b)
        (he := by rw [(FGProjection.Calls.release_node a.1).1])
        (htl := .of_eq (by rw [(FGProjection.Calls.release_node a.1).1]))
        (hrt := by rw [(FGProjection.Calls.release_node a.1).1])
            (hfg := fun _ => by rw [(FGProjection.Calls.release_node a.1).1])
            (hob := by rw [(FGProjection.Calls.release_node a.1).1])
            (hbl := fun _ => by rw [(FGProjection.Calls.release_node a.1).1])))
  unfold CallLog.recordOwnLog
  dsimp only
  split <;> try exact h
  rename_i e _
  by_cases he : e.signer = L.key ∧ authentic o (.envelope e) ∧
      (∃ B u, (B,u) ∈ c.1.node.ac.blocks ∧ e.Binds B id)
  · repeat erw [ite_eq_left_of_eq_true _ _ (eq_true he)]
    let result := Goldilocks.Node.onMessage c.1.key c.1.node c.1.time
      (.observation ⟨e.slot,e.root,e.payload⟩)
    let U := Family.publish c.1 none result
    have hs : HeadFrame t c.1 U (CallLog.entries c.1 (.own d o false) result) :=
      (HeadFrame.acCall c.1 _ c.1.node rfl c.1.time (fun h0 ht => ⟨h0, ht⟩) _
        (by intro h; cases h) (by intro a h; cases h) [] (by simp)).congr rfl rfl
    exact (h.append hs).append (HeadFrame.retry _ U)
  · repeat erw [ite_eq_right_of_eq_false _ _ (eq_false he)]
    exact h


private theorem proposal_heads {sp : Goldilocks.AC.ACParams} (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) : (AC.proposal sp (eraseState A) Φ t).1.heads = A.heads := by
  unfold AC.proposal
  dsimp only
  split <;> rfl

private theorem proposal_envelopes {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) :
    (AC.proposal sp (eraseState A) Φ t).1.envelopes = A.envelopes := by
  unfold AC.proposal
  dsimp only
  split <;> rfl

private theorem proposal_noneExt {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) : AC.NoneExt A (AC.proposal sp (eraseState A) Φ t).1 := by
  unfold AC.proposal
  dsimp only
  split
  · exact AC.NoneExt.of_eq rfl
  · exact ⟨[_], rfl, by simp⟩

private theorem proposal_ext {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) : AC.Ext A (AC.proposal sp (eraseState A) Φ t).1 := by
  refine ⟨proposal_noneExt A Φ t, ?_, ?_, ?_⟩ <;> unfold AC.proposal <;> dsimp only <;> split
  · exact AC.NoReg.of_eq rfl
  · exact AC.walk_noReg _ _ _ _ _
  · exact ⟨[], rfl, by simp⟩
  · exact AC.walk_noKind _ _ _ _ _
  · exact ⟨[], rfl, by simp⟩
  · exact ⟨[_], rfl, by simp⟩

private theorem proposal_obs {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) :
    (AC.proposal sp (eraseState A) Φ t).1.observations = A.observations := by
  unfold AC.proposal
  dsimp only
  split <;> rfl

private theorem proposal_blocks {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (hE : ∀ x ∈ A.blocks, eraseBlock x.1 = x.1) :
    (AC.proposal sp (eraseState A) Φ t).1.blocks = A.blocks := by
  unfold AC.proposal
  dsimp only
  split <;> exact AC.eraseState_blocks hE

private theorem proposal_restart {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) :
    (AC.proposal sp (eraseState A) Φ t).1.restartTime = A.restartTime := by
  unfold AC.proposal
  dsimp only
  split <;> rfl

private theorem HeadFrame.act {t : Time} (L : Local ep p) (d : Duty)
    (hd : ∀ u, d = .receive u ∨ d = .tick u → 0 ≤ u ∧ u ≤ t) :
    HeadFrame t L (CallLog.actLog L d).1.1 (CallLog.actLog L d).2 := by
  classical
  cases d with
  | retry =>
    have h := HeadFrame.retry (t := t) L.pending.length L
    exact ⟨h.grow, h.bound, h.slot, h.nodup, h.hit, h.egrow, h.ehit, h.rst, h.nores, h.tal,
      h.admit, h.reg, h.opt, h.store, h.eadm, h.sgrow, h.asrc, h.fmono, h.voter, h.reach, h.accept⟩
  | receive u =>
    obtain ⟨hu0, hut⟩ := hd u (Or.inl rfl)
    let M := {L with time := u, inbox := []}
    let f := fun (U : Local ep p) (x : Object p.n × List (Item p.n × Nat)) =>
      CallLog.processLog U x.1 x.2 (.duty (.receive u))
    have h := HeadFrame.fold (t := t) id M f L.inbox fun U x _ => HeadFrame.process U x.1 x.2 _
    have h0 : HeadFrame t L M [] :=
      ⟨fun x hx => hx, fun hb => ⟨hu0, hut, hb.2.2⟩, fun _ => id, id,
        fun _ _ _ _ _ he => (nomatch he), fun x hx => hx, fun _ _ he => (nomatch he), rfl,
        fun _ he => (nomatch he), .of_noneExt (.of_eq rfl), fun _ _ hx hn => absurd hx hn,
        .of_noReg (.of_eq rfl), .of_noKind ⟨[], rfl, by simp⟩,
        .of_eq (fun _ => rfl) rfl (fun _ => rfl) fun _ he => (nomatch he),
        fun _ hP hn => absurd hP hn, fun _ hz => hz, fun _ ⟨_, he, _⟩ => (nomatch he),
        Relation.ReflTransGen.refl, .of_noKind ⟨[], rfl, by simp⟩, fun _ h => h,
        .of_eq fun _ => rfl⟩
    have h1 := h0.append h
    exact ⟨h1.grow, h1.bound, h1.slot, h1.nodup, h1.hit, h1.egrow, h1.ehit, h1.rst, h1.nores,
      h1.tal, h1.admit, h1.reg, h1.opt, h1.store, h1.eadm, h1.sgrow,
      h1.asrc, h1.fmono, h1.voter, h1.reach, h1.accept⟩
  | tick u =>
    obtain ⟨hu0, hut⟩ := hd u (Or.inr rfl)
    have h := HeadFrame.acCall (t := t) L (.duty (.tick u)) L.node rfl u (fun _ _ => ⟨hu0, hut⟩)
      .tick (by intro h; cases h) (by intro a h; cases h) [] (by simp)
    exact ⟨h.grow, h.bound, h.slot, h.nodup, h.hit, h.egrow, h.ehit, h.rst, h.nores, h.tal,
      h.admit, h.reg, h.opt, h.store, h.eadm, h.sgrow, h.asrc, h.fmono, h.voter, h.reach, h.accept⟩
  | propose s =>
    unfold CallLog.actLog
    dsimp only
    have hq : ∀ e ∈ CallLog.entries L (.duty (.propose s))
        ((Goldilocks.Node.acProposal L.node L.time).1,
          [(Goldilocks.Node.acProposal L.node L.time).2.1]), Mute e := by
      simp only [CallLog.entries, List.map_cons, List.map_nil, List.mem_singleton]
      rintro e rfl
      exact mute_ac (ℓ := ⟨.proposal, _, []⟩) rfl (fun _ h => by cases h) (by intro h; cases h) rfl
    split
    · exact HeadFrame.quiet (proposal_heads _ _ _) rfl hq (proposal_envelopes _ _ _)
        (proposal_ext _ _ _) (proposal_restart _ _ _) (hob := proposal_obs _ _ _)
        (hbl := fun hE => proposal_blocks _ _ _ hE)
    · exact HeadFrame.quiet (proposal_heads _ _ _) rfl hq (proposal_envelopes _ _ _)
        (proposal_ext _ _ _) (proposal_restart _ _ _) (hob := proposal_obs _ _ _)
        (hbl := fun hE => proposal_blocks _ _ _ hE)
  | offer s =>
    simp only [CallLog.actLog, Family.act]
    split <;> exact HeadFrame.empty rfl rfl rfl
  | release =>
    refine HeadFrame.quiet ?_ ?_ (fun _ he => by cases he)
      (hsg := by rw [CallLog.actLog_state]; exact FGProjection.Calls.seen_act L _)
      (hF := by
        change (Family.release L).node.fg.F = L.node.fg.F
        rw [(FGProjection.Calls.release_node L).1])
      (hreach := fun g hg => by
        change (Family.release L).node.fg.Reachable g
        rw [(FGProjection.Calls.release_node L).1]; exact hg)
      (he := by
        change (Family.release L).node.ac.envelopes = L.node.ac.envelopes
        rw [(FGProjection.Calls.release_node L).1])
      (htl := .of_eq (by
        change (Family.release L).node.ac.tallies = L.node.ac.tallies
        rw [(FGProjection.Calls.release_node L).1]))
      (hrt := by
        change (Family.release L).node.ac.restartTime = L.node.ac.restartTime
        rw [(FGProjection.Calls.release_node L).1])
      (hfg := fun _ => by
        change (Family.release L).node.fg.blocks _ = L.node.fg.blocks _
        rw [(FGProjection.Calls.release_node L).1])
      (hob := by
        change (Family.release L).node.ac.observations = L.node.ac.observations
        rw [(FGProjection.Calls.release_node L).1])
      (hbl := fun _ => by
        change (Family.release L).node.ac.blocks = L.node.ac.blocks
        rw [(FGProjection.Calls.release_node L).1])
    · change (Family.release L).node.ac.heads = L.node.ac.heads
      rw [(FGProjection.Calls.release_node L).1]
    · exact (FGProjection.Calls.release_node L).2.2
  | attest =>
    unfold CallLog.actLog
    by_cases hp : ¬ (params L).toParams.IsPublic L.time
    · repeat erw [ite_eq_left_of_eq_true _ _ (eq_true hp)]
      exact HeadFrame.empty rfl rfl rfl
    · repeat erw [ite_eq_right_of_eq_false _ _ (eq_false hp)]
      dsimp only
      have hq : ∀ e ∈ CallLog.entries L (.duty .attest)
          ((Goldilocks.Node.acToFG L.node L.time).1,
            [(Goldilocks.Node.acToFG L.node L.time).2.1]), Mute e := by
        simp only [CallLog.entries, List.map_cons, List.map_nil, List.mem_singleton]
        rintro e rfl
        exact mute_ac (ℓ := ⟨.toFG, _, []⟩) rfl (fun _ h => by cases h) (by intro h; cases h) rfl
      split
      · exact HeadFrame.quiet rfl rfl hq (hbl := fun hE => AC.eraseState_blocks hE)
      · split
        · refine HeadFrame.quiet rfl rfl (fun e he => ?_)
            (hbl := fun hE => AC.eraseState_blocks hE)
          rcases List.mem_append.mp he with he | he
          · exact hq e he
          · obtain rfl := List.mem_singleton.mp he
            exact mute_fg rfl
        · refine HeadFrame.quiet rfl rfl (fun e he => ?_)
            (hbl := fun hE => AC.eraseState_blocks hE)
          rcases List.mem_append.mp he with he | he
          · exact hq e he
          · obtain rfl := List.mem_singleton.mp he
            exact mute_fg rfl


section Engine

variable {W : Type} [Fintype W] {E : Env W} (ρ : Model.Run (epbsFamily ep) E)

private theorem HeadFrame.releaseAll {t : Time} (y : W) (d) (nd : CallLog.EngineNode ep E) (cs) :
    HeadFrame t nd.st (CallLog.releaseAllLog ρ y d nd cs).1.1.st
      (CallLog.releaseAllLog ρ y d nd cs).2 := by
  induction cs generalizing nd with
  | nil => exact HeadFrame.empty rfl rfl rfl
  | cons c cs ih =>
    unfold CallLog.releaseAllLog
    dsimp only
    split
    · let a := CallLog.recordOwnLog nd.st c (digests (P := protoOf (epbsFamily ep) E) ρ.hash c) d
      exact (HeadFrame.recordOwn nd.st c _ d).append (ih ⟨a.1, nd.seen ++ [c]⟩)
    · exact ih nd

private theorem HeadFrame.dutyStep {t : Time} (y : W) (nd : CallLog.EngineNode ep E) (d : Duty)
    (hd : ∀ u, d = .receive u ∨ d = .tick u → 0 ≤ u ∧ u ≤ t) :
    HeadFrame t nd.st (CallLog.dutyStepLog ρ y nd d).1.1.st (CallLog.dutyStepLog ρ y nd d).2 := by
  unfold CallLog.dutyStepLog
  dsimp only
  split
  · let a := CallLog.actLog nd.st d
    exact (HeadFrame.act nd.st d hd).append
      (HeadFrame.releaseAll ρ y (some d) ⟨a.1.1, nd.seen⟩ (ρ.signedCandidate y d a.1.2))
  · exact HeadFrame.empty rfl rfl rfl

private theorem HeadFrame.runDuties {t : Time} (y : W) (nd : CallLog.EngineNode ep E)
    (ds : List Duty) (hds : ∀ d ∈ ds, ∀ u, d = .receive u ∨ d = .tick u → 0 ≤ u ∧ u ≤ t) :
    HeadFrame t nd.st (CallLog.runDutiesLog ρ y nd ds).1.1.st
      (CallLog.runDutiesLog ρ y nd ds).2 := by
  unfold CallLog.runDutiesLog
  let f (u : CallLog.EngineNode ep E × List (protoOf (epbsFamily ep) E).Object) d :=
    let a := CallLog.dutyStepLog ρ y u.1 d
    ((a.1.1, u.2 ++ a.1.2), a.2)
  exact HeadFrame.fold (fun u => u.1.st) (nd, []) f ds
    (fun u d hd => HeadFrame.dutyStep ρ y u.1 d (hds d hd))

/-- **A tick duty keeps the HEAD pool.** -/
theorem dutyStep_tick_heads {t : Time} (ht : 0 ≤ t) (y : W) (nd : CallLog.EngineNode ep E) :
    ∀ x ∈ nd.st.node.ac.heads, x ∈ (ρ.dutyStep y nd (.tick t)).1.st.node.ac.heads := by
  have h := (HeadFrame.dutyStep (t := t) ρ y nd (.tick t) fun u hu => by
    rcases hu with h | h <;> cases h; exact ⟨ht, le_rfl⟩).grow
  rw [CallLog.dutyStepLog_state] at h
  exact h

/-- **A tick duty keeps erased AC block entries and envelope receipts.** -/
theorem dutyStep_tick_receipts {t : Time} (ht : 0 ≤ t) (y : W) (nd : CallLog.EngineNode ep E)
    (hE : ∀ x ∈ nd.st.node.ac.blocks, eraseBlock x.1 = x.1) :
    (∀ x ∈ nd.st.node.ac.blocks, x ∈ (ρ.dutyStep y nd (.tick t)).1.st.node.ac.blocks) ∧
      ∀ x ∈ nd.st.node.ac.envelopes, x ∈ (ρ.dutyStep y nd (.tick t)).1.st.node.ac.envelopes := by
  have h := HeadFrame.dutyStep (t := t) ρ y nd (.tick t) fun u hu => by
    rcases hu with h | h <;> cases h; exact ⟨ht, le_rfl⟩
  have hb := (h.store.2.2.2.2 hE).1
  have he := h.egrow
  rw [CallLog.dutyStepLog_state] at hb he
  exact ⟨hb, he⟩

/-- The tick and delivery duties at `t` carry no other time. -/
private theorem duty_time {t : Time} {d : Duty}
    (hd : d ∈ (protoOf (epbsFamily ep) E).duties t ∨
      d ∈ (protoOf (epbsFamily ep) E).deliverDuties t) {u : Time}
    (hu : d = .receive u ∨ d = .tick u) : u = t := by
  have hd' : d ∈ (List.append ([.tick t] ++
      (if t > 0 ∧ t % (4*E.ΔAC) = 0 then [.propose (t / (4*E.ΔAC)).toNat] else []) ++
      (if t % (4*E.ΔAC) = 2*E.ΔAC then [.offer ((t / (4*E.ΔAC)).toNat+1)] else []))
      [.receive t, .release, .attest, .retry] : List Duty) ∨
      d ∈ ([.receive t, .release] : List Duty) := hd
  rcases hu with rfl | rfl <;> rcases hd' with hd | hd <;> (try split_ifs at hd) <;>
    simp only [List.append_eq, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false, Duty.receive.injEq, Duty.tick.injEq, reduceCtorEq, false_or] at hd <;> exact hd

/-- **After its first duty, an awake tick keeps the HEAD pool**: the remaining duties and the
gossip release only add to the pool of the node after the tick's own AC call (the pool the
proposal reads, `proposalRead`). -/
theorem tick_rest_heads {t : Time} (ht : 0 ≤ t) (y : W) (nd : CallLog.EngineNode ep E)
    (hw : E.awake y t = true) :
    let start : CallLog.EngineNode ep E :=
      ⟨(protoOf (epbsFamily ep) E).clock nd.st t (mempool ρ.inbox y t), nd.seen⟩
    ∀ x ∈ (ρ.dutyStep y start (.tick t)).1.st.node.ac.heads,
      x ∈ (ρ.tick nd y t).1.st.node.ac.heads := by
  intro start x hx
  obtain ⟨rest, hds⟩ : ∃ rest, (protoOf (epbsFamily ep) E).duties t = .tick t :: rest :=
    ⟨_, rfl⟩
  let mid := (ρ.dutyStep y start (.tick t)).1
  have hrun := HeadFrame.runDuties (t := t) ρ y mid rest fun d hd u hu => by
    obtain rfl := duty_time (Or.inl (hds ▸ List.mem_cons_of_mem _ hd)) hu
    exact ⟨ht, le_rfl⟩
  have hrel := HeadFrame.releaseAll (t := t) ρ y none (CallLog.runDutiesLog ρ y mid rest).1.1
    (gossipCandidates _ (CallLog.runDutiesLog ρ y mid rest).1.1.st t)
  have h := hrel.grow x (hrun.grow x hx)
  rw [CallLog.releaseAllLog_state] at h
  erw [CallLog.runDutiesLog_state] at h
  rw (config := {transparency := .default}) [ρ.tick_of_awake _ y t hw, hds, ρ.runDuties_cons]
  exact h

theorem HeadFrame.tick {t : Time} (ht : 0 ≤ t) (y : W) (nd : CallLog.EngineNode ep E) :
    HeadFrame t nd.st (CallLog.tickLog ρ nd y t).1.1.st (CallLog.tickLog ρ nd y t).2 := by
  unfold CallLog.tickLog
  dsimp only
  split
  · let P := protoOf (epbsFamily ep) E
    let start : CallLog.EngineNode ep E := ⟨P.clock nd.st t (mempool ρ.inbox y t), nd.seen⟩
    let a := CallLog.runDutiesLog ρ y start (P.duties t)
    have h0 : HeadFrame t nd.st start.st [] :=
      ⟨fun x hx => hx, fun hb => ⟨ht, le_rfl, hb.2.2⟩, fun _ => id, id,
        fun _ _ _ _ _ he => (nomatch he), fun x hx => hx, fun _ _ he => (nomatch he), rfl,
        fun _ he => (nomatch he), .of_noneExt (.of_eq rfl), fun _ _ hx hn => absurd hx hn,
        .of_noReg (.of_eq rfl), .of_noKind ⟨[], rfl, by simp⟩,
        .of_eq (fun _ => rfl) rfl (fun _ => rfl) fun _ he => (nomatch he),
        fun _ hP hn => absurd hP hn, fun _ hz => hz, fun _ ⟨_, he, _⟩ => (nomatch he),
        Relation.ReflTransGen.refl, .of_noKind ⟨[], rfl, by simp⟩, fun _ h => h,
        .of_eq fun _ => rfl⟩
    have hrun := HeadFrame.runDuties ρ y start (P.duties t) fun d hd u hu => by
      obtain rfl := duty_time (Or.inl hd) hu; exact ⟨ht, le_rfl⟩
    exact (h0.append hrun).append
      (HeadFrame.releaseAll ρ y none a.1.1 (gossipCandidates P a.1.1.st t))
  · exact ⟨fun x hx => hx, fun hb => ⟨ht, le_rfl, hb.2.2⟩, fun _ => id, id,
      fun _ _ _ _ _ he => (nomatch he), fun x hx => hx, fun _ _ he => (nomatch he), rfl,
        fun _ he => (nomatch he), .of_noneExt (.of_eq rfl), fun _ _ hx hn => absurd hx hn,
        .of_noReg (.of_eq rfl), .of_noKind ⟨[], rfl, by simp⟩,
        .of_eq (fun _ => rfl) rfl (fun _ => rfl) fun _ he => (nomatch he),
        fun _ hP hn => absurd hP hn, fun _ hz => hz, fun _ ⟨_, he, _⟩ => (nomatch he),
        Relation.ReflTransGen.refl, .of_noKind ⟨[], rfl, by simp⟩, fun _ h => h,
        .of_eq fun _ => rfl⟩

theorem HeadFrame.deliver {t : Time} (ht : 0 ≤ t) (y : W) (nd : CallLog.EngineNode ep E)
    (o : (protoOf (epbsFamily ep) E).Object) :
    HeadFrame t nd.st (CallLog.deliverLog ρ nd y o t).1.1.st (CallLog.deliverLog ρ nd y o t).2 := by
  let P := protoOf (epbsFamily ep) E
  let start : CallLog.EngineNode ep E := ⟨P.process nd.st o (digests ρ.hash o), nd.seen ++ [o]⟩
  let a := CallLog.runDutiesLog ρ y start (P.deliverDuties t)
  have hrun := HeadFrame.runDuties ρ y start (P.deliverDuties t) fun d hd u hu => by
    obtain rfl := duty_time (Or.inr hd) hu; exact ⟨ht, le_rfl⟩
  exact HeadFrame.pre (L := nd.st) (M := start.st) rfl rfl (hrun.append
    (HeadFrame.releaseAll ρ y none a.1.1 (gossipCandidates P a.1.1.st t)))

end Engine

end Family

end Consensus.EpbsGoldilocks

end
