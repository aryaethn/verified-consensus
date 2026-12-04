module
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

set_option linter.style.longFile 4200

public section

/-! # Relay of a HEAD ballot before the next slot's freeze

A HEAD ballot sent or admitted by an honest node before `ts(s) + 2Δ` reaches every honest node
whose relay deadline falls before the freeze `ts(s+1) − Δ = ts(s) + 3Δ` of the next slot; when the
receiver did not restart after `ts(s)`, its pool still holds the ballot, stamped before the
freeze, or two other slot-`s` ballots of the same signer (the equivocation cap of the pool)
(`head_held_before_freeze`). This is stock Goldilocks' `CarryAt.holds` under its `joined` premise
(`Milestones/Spec/AC/Premises.lean`), at the event cut of the receiver.

The AC pool only grows, with fixed stamps, except at a restart (`HeadStep`); an AC receipt of
the ballot, or the node's own emission of it, leaves it pooled or capped (`HeadIn`).

At a cast the premises of the head relay hold: a HEAD in a tally is the caster's send in its
slot's voting window (`head_cast_sends`), and the caster did not restart after the previous
slot's start (`head_cast_restarts`, the cast's `joined`). So the previous slot's honest casts are
held at every later cast (`heads_relayed_at_cast`).

Every pooled HEAD was admitted, or emitted, by its node at its stamp (`pool_head_admitted`), and
a regular tally reads the whole pre-call pool of its slot at `ts(s+1) + 2Δ`, supporting only
entries stamped before `ts(s) + 2Δ` (`AC.RegTally`). So two regular reads of one slot hold each
other's resolved support, or an equivocation of its signer (`regular_supporters_relayed`).

An envelope is relayed through the same message row (`envelope_held_before`). Envelopes survive
restarts, so that relay needs no restart premise. `envelope_sampled_before_freeze` combines it
with the availability service's sample (`sample_before_max`). Stock Goldilocks has no payload
and so no envelope analogue; the step exists because ePBS separates the block from its
payload. -/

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
held after the call; no call emits an envelope. -/
theorem envelopes_step (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) (hc : call ≠ .restart) :
    (∀ x ∈ A.envelopes, x ∈ ((epbsAC sp).step i A Φ t call).1.envelopes) ∧
      (∀ P, call = .message (.envelope P) →
        ∃ u, (P, u) ∈ ((epbsAC sp).step i A Φ t call).1.envelopes) ∧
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
      · exact ⟨t, List.mem_cons_self⟩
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

theorem FullReady.mono {q : Tally sp.n} {h : HeadVote sp.n} {U W : State sp.n}
    (hr : FullReady q h U) (hUW : ∀ x ∈ U.envelopes, x ∈ W.envelopes) : FullReady q h W :=
  fun hF hf => let ⟨B, hB, hBr, p, ⟨u, hu⟩, hb⟩ := hr hF hf; ⟨B, hB, hBr, p, ⟨u, hUW _ hu⟩, hb⟩

/-- New tallies of a step on top of `A`'s, each with an emitted HEAD emitted by the step, at a
time where `A` is joined, ready when FULL. -/
private def CastLog (A U : State sp.n) (es : List (Em sp)) : Prop :=
  ∃ qs, U.tallies = qs ++ A.tallies ∧ ∀ q ∈ qs, ∀ h, q.emittedHead = some h →
    (∃ em ∈ es, em.msg = .head h) ∧ joined sp A q.time ∧ FullReady q h U

private theorem CastLog.of_noneExt {A U : State sp.n} {es : List (Em sp)} (h : NoneExt A U) :
    CastLog A U es :=
  let ⟨qs, hq, hn⟩ := h
  ⟨qs, hq, fun q hm h' hh => by rw [hn q hm] at hh; cases hh⟩

private theorem joined_congr {A A' : State sp.n} {t : Time} (h : A'.restartTime = A.restartTime)
    (hj : joined sp A' t) : joined sp A t := by
  unfold joined at hj ⊢; rwa [h] at hj

private theorem tryHead_castLog (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    CastLog A (tryHead sp A Φ t k).1 (tryHead sp A Φ t k).2 := by
  obtain ⟨qs, hqs, hcast⟩ := tryHead_cast sp A Φ t k
  refine ⟨qs, hqs, fun q hq h hh => ?_⟩
  obtain ⟨-, hfr, ht, -, -, hj, -, e, he, hm⟩ := hcast q hq h hh
  refine ⟨⟨e, he, hm⟩, ht ▸ hj, fun hF hfull => ?_⟩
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
    CastLog A (tick sp A Φ t k).1 (tick sp A Φ t k).2 ∧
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

/-- The regular tally of the tick at `ts(s+1) + 2Δ` on `A`: it reads all of `A`'s slot-`s`
pool, and supports only entries stamped before the early cut `ts s + 2Δ`; `A` is joined then. -/
def RegTally (A : State sp.n) (q : Tally sp.n) : Prop :=
  q.time = sp.ts (q.slot + 1 : Nat) + 2 * sp.Δ ∧ joined sp A q.time ∧
    (∀ a u, (a, u) ∈ A.heads → a.slot = q.slot → a ∈ q.heads.held) ∧
    ∀ a ∈ q.heads.support, ∃ u < sp.ts q.slot + 2 * sp.Δ, (a, u) ∈ A.heads ∧ a.slot = q.slot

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
      {A.headView Φ (sp.slot t - 1) ⊤ with support :=
        (A.headView Φ (sp.slot t - 1)
          (Goldilocks.AC.ETime.of (sp.ts (sp.slot t - 1 : Nat) + 2 * sp.Δ))).support},
      none, none, none⟩ := by
  classical
  have hs : sp.slot t - 1 + 1 = sp.slot t := by omega
  refine ⟨by dsimp only; rw [hs]; exact ht, hj, fun a u hu ha => ?_, fun a ha => ?_⟩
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

/-- **The regular tallies of an AC call** are its tick's at `ts(s+1) + 2Δ`, read from the
pre-call pool (`RegTally`). -/
theorem regular_step (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) (hc : call ≠ .restart) :
    ∃ qs, ((epbsAC sp).step i A Φ t call).1.tallies = qs ++ A.tallies ∧
      ∀ q ∈ qs, q.kind = .regular → call = .tick ∧ q.time = t ∧ RegTally (sp := sp) A q := by
  classical
  have ofNo {U : State sp.n} (h : NoReg A U) : ∃ qs, U.tallies = qs ++ A.tallies ∧
      ∀ q ∈ qs, q.kind = .regular → call = .tick ∧ q.time = t ∧ RegTally (sp := sp) A q :=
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
        obtain ⟨qr, hR, hRT, hRt⟩ : ∃ qr,
            (regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)).tallies =
              qr :: A.tallies ∧ RegTally (sp := sp) A qr ∧ qr.time = t :=
          ⟨_, regular_tallies_eq (eraseState A) (eraseFrame Φ) t (sp.slot t - 1),
            regTally_of (eraseState A) (eraseFrame Φ) t (not_not.mp hj) ht h0, rfl⟩
        split
        · obtain ⟨xs, hx, hxs⟩ := walk_noReg
            (regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)) (eraseFrame Φ) t false true
          refine ⟨xs ++ [qr], ?_, fun q hm hk => ?_⟩
          · change (walk sp _ _ t false true).1.tallies = _
            rw [hx, hR, List.append_assoc]; rfl
          · rcases List.mem_append.mp hm with hm | hm
            · exact absurd hk (hxs q hm)
            · obtain rfl := List.mem_singleton.mp hm
              exact ⟨rfl, hRt, hRT⟩
        · refine ⟨[qr], hR, fun q hm _ => ?_⟩
          obtain rfl := List.mem_singleton.mp hm
          exact ⟨rfl, hRt, hRT⟩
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

/-- An optimistic tally read in its slot before `ts s + 2Δ`, whose supporters are pooled in
`P`. -/
def OptTally (P : State sp.n) (q : Tally sp.n) : Prop :=
  q.slot = sp.slot q.time ∧ q.time < sp.ts q.slot + 2 * sp.Δ ∧
    ∀ a ∈ q.heads.support, ∃ u, (a, u) ∈ P.heads ∧ a.slot = q.slot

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
    (headStep_receive _ t _).1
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
    have h1 := (headStep_tryHead (optimistic sp (receive sp (eraseState A) t m) (eraseFrame Φ) t)
      (eraseFrame Φ) t i).1.1
    exact ((OptLog.of_eq (receive_state (eraseState A) t m).1).trans (optimistic_optLog _ _ _)
      (fun x hx => by rw [optimistic_heads]; exact hx)).trans (tryHead_optLog _ _ _ _) h1
  | block B =>
    have h1 := (headStep_tryHead (optimistic sp (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧
      C.root = (eraseBlock B).root then eraseState A else
      {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks}) (eraseFrame Φ) t)
      (eraseFrame Φ) t i).1.1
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

private theorem eraseState_blocks {A : State sp.n} (hE : ∀ x ∈ A.blocks, eraseBlock x.1 = x.1) :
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

/-- New tallies on top of `A`'s, none with an emitted HEAD and none regular. -/
private def Ext (A U : State sp.n) : Prop := NoneExt A U ∧ NoReg A U ∧ NoKind .optimistic A U

private theorem Ext.of_eq {A U : State sp.n} (h : U.tallies = A.tallies) : Ext A U :=
  ⟨.of_eq h, .of_eq h, ⟨[], h, by simp⟩⟩

/-- **New tallies of an AC call carry its emissions.** A non-restart call keeps the restart
time, and every new tally with an emitted HEAD has it among the call's emissions, at a time
where the pre-call state is joined. -/
theorem tallies_step (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) (hc : call ≠ .restart) :
    ((epbsAC sp).step i A Φ t call).1.restartTime = A.restartTime ∧
      ∃ qs, ((epbsAC sp).step i A Φ t call).1.tallies = qs ++ A.tallies ∧
        ∀ q ∈ qs, ∀ h, q.emittedHead = some h →
          (∃ em ∈ ((epbsAC sp).step i A Φ t call).2, em.msg = .head h) ∧
            joined sp A q.time ∧ FullReady q h ((epbsAC sp).step i A Φ t call).1 := by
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
      · obtain ⟨he, hj, hfr⟩ := hys q hq h hh
        exact ⟨he, joined_congr (hO.2.trans hR.2) hj, hfr⟩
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
      · obtain ⟨he, hj, hfr⟩ := hys q hq h hh
        exact ⟨he, joined_congr (hO.2.trans hU.2) hj, hfr⟩
      · rw [hxs q hq] at hh; cases hh
  | restart => exact absurd rfl hc

end AC

namespace Family

open AC Model Wire

variable {ep : EpbsParams} {p : Public}

/-- The node's clock is in `[0, t]`, and every stamp of its pool is at most `t`. -/
private def Bound (t : Time) (L : Local ep p) : Prop :=
  0 ≤ L.time ∧ L.time ≤ t ∧ ∀ x ∈ L.node.ac.heads, x.2 ≤ t

/-- Every pooled ballot has a stamp from time `0` on, and a slot at most its stamp's. -/
private def SlotOk (L : Local ep p) : Prop :=
  ∀ x ∈ L.node.ac.heads, 0 ≤ x.2 ∧ x.1.slot ≤ (params L).slot x.2

/-- A logged AC call that receives or emits the ballot `a`. -/
private def HeadEntry {sp : Goldilocks.AC.ACParams} (a : HeadVote sp.n) (e : LogEntry sp) : Prop :=
  ∃ ℓ, e.cut = .ac ℓ ∧ (ℓ.call = .message (.head a) ∨ ∃ em ∈ ℓ.emits, em.msg = .head a)

/-- A logged AC call that receives or emits the envelope `P`. -/
private def EnvEntry {sp : Goldilocks.AC.ACParams} (P : Envelope sp.n) (e : LogEntry sp) : Prop :=
  ∃ ℓ, e.cut = .ac ℓ ∧ (ℓ.call = .message (.envelope P) ∨ ∃ em ∈ ℓ.emits, em.msg = .envelope P)

/-- A logged entry that is no AC message call and emits nothing. -/
private def Silent {sp : Goldilocks.AC.ACParams} (e : LogEntry sp) : Prop :=
  ∀ ℓ, e.cut = .ac ℓ → (∀ m, ℓ.call ≠ .message m) ∧ ℓ.emits = []

private theorem Silent.head {sp : Goldilocks.AC.ACParams} {e : LogEntry sp} (h : Silent e) (a) :
    ¬ HeadEntry a e := by
  rintro ⟨ℓ, hℓ, hcall | ⟨em, hem, -⟩⟩
  · exact (h ℓ hℓ).1 _ hcall
  · rw [(h ℓ hℓ).2] at hem; cases hem

private theorem Silent.env {sp : Goldilocks.AC.ACParams} {e : LogEntry sp} (h : Silent e) (P) :
    ¬ EnvEntry P e := by
  rintro ⟨ℓ, hℓ, hcall | ⟨em, hem, -⟩⟩
  · exact (h ℓ hℓ).1 _ hcall
  · rw [(h ℓ hℓ).2] at hem; cases hem

private theorem silent_fg {sp : Goldilocks.AC.ACParams} {e : LogEntry sp}
    {f : Goldilocks.FGLabel sp.toParams (epbsAC sp).Payload} (he : e.cut = .fg f) : Silent e :=
  fun ℓ hℓ => by rw [he] at hℓ; cases hℓ

private theorem silent_ac {sp : Goldilocks.AC.ACParams} {e : LogEntry sp}
    {ℓ : Goldilocks.ACLabel (epbsAC sp)} (he : e.cut = .ac ℓ)
    (hc : ∀ m, ℓ.call ≠ .message m) (hm : ℓ.emits = []) : Silent e :=
  fun ℓ' hℓ' => by rw [he] at hℓ'; cases hℓ'; exact ⟨hc, hm⟩

/-- A logged AC call that emits the HEAD `a`, or admits it: a non-restart call after which the
pool holds `a`, which it did not before (`SendOrAdmitAt`'s entry). -/
private def AdmitEntry {sp : Goldilocks.AC.ACParams} (a : HeadVote sp.n) (e : LogEntry sp) :
    Prop :=
  ∃ ℓ, e.cut = .ac ℓ ∧ ((∃ em ∈ ℓ.emits, em.msg = .head a) ∨ (ℓ.call ≠ .restart ∧
    ¬ (∃ u, (a, u) ∈ e.acPre.heads) ∧ ∃ u, (a, u) ∈ e.acPost.heads))

/-- A logged AC call, other than a restart, that admits the envelope `P`: not held before it,
held after it (`SendOrAdmitAt`'s entry). -/
private def EnvAdmit {sp : Goldilocks.AC.ACParams} (P : Envelope sp.n) (e : LogEntry sp) :
    Prop :=
  ∃ ℓ, e.cut = .ac ℓ ∧ ℓ.call ≠ .restart ∧ ¬ e.acPre.holds P ∧ e.acPost.holds P

/-- A silent entry that is no restart call either. -/
private def Mute {sp : Goldilocks.AC.ACParams} (e : LogEntry sp) : Prop :=
  Silent e ∧ (∀ ℓ, e.cut = .ac ℓ → ℓ.call ≠ .restart) ∧ ∀ D, e.cut ≠ .fg (.block D true)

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

/-- New tallies from `L` to `U`, each with an emitted HEAD emitted by a logged AC call, at a
time where `L` is joined. -/
private def TallyLog (L U : Local ep p) (log : List (LogEntry (params L))) : Prop :=
  ∃ qs, U.node.ac.tallies = qs ++ L.node.ac.tallies ∧ ∀ q ∈ qs, ∀ h, q.emittedHead = some h →
    (∃ e ∈ log, ∃ ℓ, e.cut = .ac ℓ ∧ ∃ em ∈ ℓ.emits, em.msg = .head h) ∧
      AC.joined (params L) L.node.ac q.time ∧ AC.FullReady q h U.node.ac

private theorem TallyLog.of_noneExt {L U : Local ep p} {log : List (LogEntry (params L))}
    (h : AC.NoneExt L.node.ac U.node.ac) : TallyLog L U log :=
  let ⟨qs, hq, hn⟩ := h
  ⟨qs, hq, fun q hm h' hh => by rw [hn q hm] at hh; cases hh⟩

/-- New regular tallies from `L` to `U`, each from a logged tick on a state `A` whose pool lies
between `L`'s and `U`'s, with `L`'s restart time, at a time at most `t`. -/
private def RegLog (t : Time) (L U : Local ep p) (log : List (LogEntry (params L))) : Prop :=
  ∃ qs, U.node.ac.tallies = qs ++ L.node.ac.tallies ∧ ∀ q ∈ qs, q.kind = .regular →
    ∃ e ∈ log, ∃ ℓ, e.cut = .ac ℓ ∧ ℓ.call = .tick ∧ AC.RegTally (sp := params L) e.acPre q ∧
      (∀ x ∈ L.node.ac.heads, x ∈ e.acPre.heads) ∧ (∀ x ∈ e.acPre.heads, x ∈ U.node.ac.heads) ∧
      e.acPre.restartTime = L.node.ac.restartTime ∧ (Bound t L → q.time ≤ t)

/-- New optimistic tallies from `L` to `U` read in their slot before `ts s + 2Δ`, with their
supporters pooled in `U`. -/
private def OptFrame (L U : Local ep p) : Prop :=
  ∃ qs, U.node.ac.tallies = qs ++ L.node.ac.tallies ∧ ∀ q ∈ qs, q.kind = .optimistic →
    AC.OptTally (sp := params L) U.node.ac q

private theorem OptFrame.of_noKind {L U : Local ep p}
    (h : AC.NoKind .optimistic L.node.ac U.node.ac) : OptFrame L U :=
  let ⟨qs, hq, hn⟩ := h
  ⟨qs, hq, fun q hm hk => absurd hk (hn q hm)⟩

private theorem RegLog.of_noReg {t : Time} {L U : Local ep p} {log : List (LogEntry (params L))}
    (h : AC.NoReg L.node.ac U.node.ac) : RegLog t L U log :=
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
private def StoreLog (t : Time) (L U : Local ep p) (log : List (LogEntry (params L))) : Prop :=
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
    (Bound t L → (∀ x ∈ L.node.ac.blocks, x.2 ≤ t) → ∀ x ∈ U.node.ac.blocks, x.2 ≤ t))

private theorem StoreLog.of_eq {t : Time} {L U : Local ep p} {log : List (LogEntry (params L))}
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
private def AcceptSource (e : EpbsParams) (D : Beacon p.n) (x : Object p.n) : Prop :=
  ∃ i k s digest, x.msg = .item i ∧ x.auth = .signed k (.proposer s) ∧
    i.beacon e.genesisRoot digest k = D

/-- A logged fragment from `L` to `U`: the pool grows with stamps and slots in bound and stays
distinct, and every logged receipt or emission of a ballot leaves it pooled or capped. -/
private structure HeadFrame (t : Time) (L U : Local ep p) (log : List (LogEntry (params L))) :
    Prop where
  grow : ∀ x ∈ L.node.ac.heads, x ∈ U.node.ac.heads
  bound : Bound t L → Bound t U
  slot : Bound t L → SlotOk L → SlotOk U
  nodup : HeadsNodup L.node.ac → HeadsNodup U.node.ac
  hit : Bound t L → HeadsNodup L.node.ac → ∀ a : HeadVote p.n, (params L).slot t ≤ a.slot + 1 →
    ∀ e ∈ log, HeadEntry a e → HeadIn a t U.node.ac
  egrow : ∀ x ∈ L.node.ac.envelopes, x ∈ U.node.ac.envelopes
  ehit : ∀ P : Envelope p.n, ∀ e ∈ log, EnvEntry P e → ∃ u, (P, u) ∈ U.node.ac.envelopes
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
      intro z hz; first | exact hz | exact List.mem_cons_of_mem _ hz | (rw [seen_rel]; exact hz)) :
    HeadFrame t L U [] :=
  ⟨fun x hx => h ▸ hx, fun hb => ⟨ht ▸ hb.1, ht ▸ hb.2.1, fun x hx => hb.2.2 x (h ▸ hx)⟩,
    fun _ hs x hx => hs x (h ▸ hx), fun hn => by unfold HeadsNodup at hn ⊢; rw [h]; exact hn,
    fun _ _ _ _ _ he => (nomatch he), fun x hx => hev ▸ hx, fun _ _ he => (nomatch he), hrt,
    fun _ he => (nomatch he), .of_noneExt htl.1, fun _ _ hx hn => absurd (h ▸ hx) hn,
    .of_noReg htl.2.1, .of_noKind htl.2.2, .of_eq hfg hob hbl fun _ he => (nomatch he),
    fun _ hP hn => absurd (by unfold State.holds at hP ⊢; rw [hev] at hP; exact hP) hn, hsg,
    fun _ ⟨_, he, _⟩ => (nomatch he)⟩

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
      (fun he => let ⟨u, hu⟩ := h.ehit P e he hE; ⟨u, k.egrow _ hu⟩)
      (fun he => k.ehit P e he hE),
    k.rst.trans h.rst,
    fun e he => (List.mem_append.mp he).elim (h.nores e) (k.nores e),
    let ⟨xs, hx, hxs⟩ := h.tal
    let ⟨ys, hy, hys⟩ := k.tal
    ⟨ys ++ xs, by rw [hy, hx, List.append_assoc], fun q hq a ha =>
      (List.mem_append.mp hq).elim
        (fun hq => let ⟨⟨e, he, hE⟩, hj, hr⟩ := hys q hq a ha
          ⟨⟨e, List.mem_append_right _ he, hE⟩, AC.joined_congr h.rst hj, hr⟩)
        (fun hq => let ⟨⟨e, he, hE⟩, hj, hr⟩ := hxs q hq a ha
          ⟨⟨e, List.mem_append_left _ he, hE⟩, hj, hr.mono k.egrow⟩)⟩,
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
        (fun hq => let ⟨e, he, ℓ, hℓ, hc, hR, h1, h2, h3, h4⟩ := hys q hq hk
          ⟨e, List.mem_append_right _ he, ℓ, hℓ, hc, hR, fun x hx => h1 x (h.grow x hx), h2,
            h3.trans h.rst, fun hb => h4 (h.bound hb)⟩)
        (fun hq => let ⟨e, he, ℓ, hℓ, hc, hR, h1, h2, h3, h4⟩ := hxs q hq hk
          ⟨e, List.mem_append_left _ he, ℓ, hℓ, hc, hR, h1, fun x hx => k.grow x (h2 x hx), h3,
            h4⟩)⟩,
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
      (fun he => k.asrc D ⟨e, he, hc⟩)⟩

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
      intro z hz; first | exact hz | exact List.mem_cons_of_mem _ hz | (rw [seen_rel]; exact hz)) :
    HeadFrame t L U log :=
  have h0 := HeadFrame.empty (t := t) h ht he htl hrt hfg hob hbl hsg
  ⟨h0.grow, h0.bound, h0.slot, h0.nodup, fun _ _ a _ e he hE => ((hlog e he).1.head a hE).elim,
    h0.egrow, fun P e he hE => ((hlog e he).1.env P hE).elim, hrt,
    fun e he => (hlog e he).2.1, .of_noneExt htl.1, fun _ _ hx hn => absurd (h ▸ hx) hn,
    .of_noReg htl.2.1, .of_noKind htl.2.2, .of_eq hfg hob hbl fun e he => (hlog e he).2.2,
    fun P hP hn => absurd (by unfold State.holds at hP ⊢; rw [he] at hP; exact hP) hn, hsg,
    fun D ⟨e, he, hc⟩ => absurd hc ((hlog e he).2.2 D)⟩

/-- A fragment ends at any state with its end's node and clock, such as `publish` of the same
call result. -/
private theorem HeadFrame.congr {t : Time} {L U U' : Local ep p} {log : List (LogEntry (params L))}
    (h : HeadFrame t L U log) (hn : U'.node = U.node) (ht : U'.time = U.time)
    (hsg : ∀ z ∈ U.seen, z ∈ U'.seen := by
      intro z hz; first | exact hz | exact List.mem_cons_of_mem _ hz | (rw [seen_rel]; exact hz)) :
    HeadFrame t L U' log := by
  have hb : ∀ x, Bound x U' ↔ Bound x U := fun x => by unfold Bound; rw [hn, ht]
  have hs : SlotOk U' ↔ SlotOk U := by unfold SlotOk; rw [hn]
  have hd : HeadsNodup U'.node.ac ↔ HeadsNodup U.node.ac := by rw [hn]
  obtain ⟨xs, hx, hxs⟩ := h.tal
  exact ⟨fun x hx => hn ▸ h.grow x hx, fun hb' => (hb t).2 (h.bound hb'),
    fun hb' hs' => hs.2 (h.slot hb' hs'), fun hn' => hd.2 (h.nodup hn'),
    fun hb' hn' a ha e he hE => hn ▸ h.hit hb' hn' a ha e he hE,
    fun x hx => hn ▸ h.egrow x hx, fun P e he hE => hn ▸ h.ehit P e he hE, hn ▸ h.rst, h.nores,
    ⟨xs, hn ▸ hx, fun q hq a ha => hn ▸ hxs q hq a ha⟩,
    fun hd' x hx' hxL => h.admit hd' x (hn ▸ hx') hxL,
    let ⟨ys, hy, hys⟩ := h.reg
    ⟨ys, hn ▸ hy, fun q hq hk => let ⟨e, he, ℓ, hℓ, hc, hR, h1, h2, h3, h4⟩ := hys q hq hk
      ⟨e, he, ℓ, hℓ, hc, hR, h1, fun x hx => hn ▸ h2 x hx, h3, h4⟩⟩,
    let ⟨ys, hy, hys⟩ := h.opt
    ⟨ys, hn ▸ hy, fun q hq hk => hn ▸ hys q hq hk⟩,
    by unfold StoreLog; rw [hn]; exact h.store, fun P hP => h.eadm P (hn ▸ hP),
    fun z hz => hsg z (h.sgrow z hz),
    fun D hD => let ⟨x, hx, hs⟩ := h.asrc D hD; ⟨x, hsg x hx, hs⟩⟩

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
      exact fun _ h => by simp at h) :
    HeadFrame t L (transition L ((Goldilocks.Node.acCall L.key nd τ c).1,
      cs ++ [(Goldilocks.Node.acCall L.key nd τ c).2]))
      (CallLog.entries L origin ((Goldilocks.Node.acCall L.key nd τ c).1,
        cs ++ [(Goldilocks.Node.acCall L.key nd τ c).2])) := by
  obtain ⟨hS, hE⟩ := headStep_step (sp := params L) nd.ac (Goldilocks.Node.frame nd) τ
    L.key c hc
  rw [hnd] at hS hE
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
      · simp only [Goldilocks.Node.acCall] at hce; cases hce)⟩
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
    obtain ⟨⟨em, hem, hm'⟩, hj, hr⟩ := hqs q hm a ha
    refine ⟨⟨_, hmem, _, rfl, em, ?_, hm'⟩, hj, hac ▸ hr⟩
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
  · have hR := AC.regular_step (sp := params L) nd.ac (Goldilocks.Node.frame nd) τ L.key c hc
    rw [hnd] at hR
    obtain ⟨qs, hq, hqs⟩ := hR
    refine ⟨qs, by rw [hac]; exact hq, fun q hm hk => ?_⟩
    obtain ⟨hct, hqt, hRT⟩ := hqs q hm hk
    refine ⟨_, hmem, _, rfl, hct, hRT, fun x hx => hx, fun x hx => hac ▸ hS.1 x hx, rfl,
      fun hb => hqt ▸ (hτ hb.1 hb.2.1).2⟩
  · have hO := AC.optimistic_step (sp := params L) nd.ac (Goldilocks.Node.frame nd) τ L.key c hc
    rw [hnd] at hO
    obtain ⟨qs, hq, hqs⟩ := hO
    exact ⟨qs, by rw [hac]; exact hq, fun q hm hk => hac ▸ hqs q hm hk⟩

private theorem fg_ne_ac {sp : Goldilocks.AC.ACParams} (f : Goldilocks.FGLabel sp.toParams
    (epbsAC sp).Payload) : ∀ ℓ, (Goldilocks.Cut.fg f : Goldilocks.Cut (epbsAC sp)) ≠ .ac ℓ :=
  fun _ h => by cases h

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
      intro z hz; first | exact hz | exact List.mem_cons_of_mem _ hz | (rw [seen_rel]; exact hz)) :
    HeadFrame t L U log := by
  have h := (HeadFrame.empty (t := t) (L := L) (U := M) hh ht he htl hrt hfg hob hbl hsg).append k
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
          h.admit, h.reg, h.opt, h.store, h.eadm, h.sgrow, h.asrc⟩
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
  refine ⟨proposal_noneExt A Φ t, ?_, ?_⟩ <;> unfold AC.proposal <;> dsimp only <;> split
  · exact AC.NoReg.of_eq rfl
  · exact AC.walk_noReg _ _ _ _ _
  · exact ⟨[], rfl, by simp⟩
  · exact AC.walk_noKind _ _ _ _ _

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
      h.admit, h.reg, h.opt, h.store, h.eadm, h.sgrow, h.asrc⟩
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
        fun _ hP hn => absurd hP hn, fun _ hz => hz, fun _ ⟨_, he, _⟩ => (nomatch he)⟩
    have h1 := h0.append h
    exact ⟨h1.grow, h1.bound, h1.slot, h1.nodup, h1.hit, h1.egrow, h1.ehit, h1.rst, h1.nores,
      h1.tal, h1.admit, h1.reg, h1.opt, h1.store, h1.eadm, h1.sgrow,
      h1.asrc⟩
  | tick u =>
    obtain ⟨hu0, hut⟩ := hd u (Or.inr rfl)
    have h := HeadFrame.acCall (t := t) L (.duty (.tick u)) L.node rfl u (fun _ _ => ⟨hu0, hut⟩)
      .tick (by intro h; cases h) (by intro a h; cases h) [] (by simp)
    exact ⟨h.grow, h.bound, h.slot, h.nodup, h.hit, h.egrow, h.ehit, h.rst, h.nores, h.tal,
      h.admit, h.reg, h.opt, h.store, h.eadm, h.sgrow, h.asrc⟩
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

private theorem HeadFrame.tick {t : Time} (ht : 0 ≤ t) (y : W) (nd : CallLog.EngineNode ep E) :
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
        fun _ hP hn => absurd hP hn, fun _ hz => hz, fun _ ⟨_, he, _⟩ => (nomatch he)⟩
    have hrun := HeadFrame.runDuties ρ y start (P.duties t) fun d hd u hu => by
      obtain rfl := duty_time (Or.inl hd) hu; exact ⟨ht, le_rfl⟩
    exact (h0.append hrun).append
      (HeadFrame.releaseAll ρ y none a.1.1 (gossipCandidates P a.1.1.st t))
  · exact ⟨fun x hx => hx, fun hb => ⟨ht, le_rfl, hb.2.2⟩, fun _ => id, id,
      fun _ _ _ _ _ he => (nomatch he), fun x hx => hx, fun _ _ he => (nomatch he), rfl,
        fun _ he => (nomatch he), .of_noneExt (.of_eq rfl), fun _ _ hx hn => absurd hx hn,
        .of_noReg (.of_eq rfl), .of_noKind ⟨[], rfl, by simp⟩,
        .of_eq (fun _ => rfl) rfl (fun _ => rfl) fun _ he => (nomatch he),
        fun _ hP hn => absurd hP hn, fun _ hz => hz, fun _ ⟨_, he, _⟩ => (nomatch he)⟩

private theorem HeadFrame.deliver {t : Time} (ht : 0 ≤ t) (y : W) (nd : CallLog.EngineNode ep E)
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


section Run

variable {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

private theorem evtTime_of {e : Nat} {ev : Event V (protoOf (epbsFamily ep) r.1).Object}
    (he : r.2.events[e]? = some ev) : evtTime r e = ev.time := by
  simp [evtTime, Model.Run.cutTime, he]

/-- Event times are ordered by index. -/
private theorem evtTime_mono (hv : (epbsSystem ep V).Valid r) {e e' : Nat} (h : e ≤ e')
    (he' : e' < r.2.events.length) : evtTime r e ≤ evtTime r e' := by
  rcases Nat.lt_or_eq_of_le h with h | rfl
  · have hk := List.pairwise_iff_getElem.mp hv.sorted e e' (by omega) he' h
    rw [evtTime_of (List.getElem?_eq_getElem (by omega)), evtTime_of (List.getElem?_eq_getElem he')]
    rcases hk with hk | hk
    · exact hk.le
    · exact hk.1.le
  · exact le_rfl

/-- Node `y`'s event `e` is one of its ticks or deliveries. -/
private def Sends (r : (epbsSystem ep V).Run) (y : V) (e : Nat) : Prop :=
  ∃ t, r.2.events[e]? = some (.tick y t) ∨ ∃ o, r.2.events[e]? = some (.deliver y o t)

/-- The pool invariant of node `y` at cut `i`: distinct ballots, stamps from `0` within their
slot windows, each stamp at most the time of a tick or delivery of `y` before the cut. -/
private def PoolInv (r : (epbsSystem ep V).Run) (y : V) (i : Nat) : Prop :=
  HeadsNodup (Reads.atCut r y i).node.ac ∧ SlotOk (Reads.atCut r y i) ∧
    ∀ x ∈ (Reads.atCut r y i).node.ac.heads, ∃ e < i, Sends r y e ∧ x.2 ≤ evtTime r e

/-- A tick or delivery of `y` is a logged fragment at its time. -/
private theorem HeadFrame.event (y : V) {i : Nat} {t : Time} (ht : 0 ≤ t)
    (he : r.2.events[i]? = some (.tick y t) ∨ ∃ o, r.2.events[i]? = some (.deliver y o t)) :
    HeadFrame t (Reads.atCut r y i) (Reads.atCut r y (i + 1)) (eventLog r y i) := by
  unfold Reads.atCut eventLog
  rcases he with he | ⟨o, he⟩
  · rw [r.2.stateBefore_succ he]
    simp only [he, Model.Run.step, Function.update_self, ite_true]
    rw [← CallLog.tickLog_state]
    exact HeadFrame.tick r.2 ht y _
  · rw [r.2.stateBefore_succ he]
    simp only [he, Model.Run.step, Function.update_self, ite_true]
    rw [← CallLog.deliverLog_state]
    exact HeadFrame.deliver r.2 ht y _ o

/-- Another node's event, or none, leaves `y`'s state and logs nothing for `y`. -/
private theorem atCut_succ_other (y : V) {i : Nat}
    (h : ∀ ev, r.2.events[i]? = some ev → ev.node ≠ y) :
    Reads.atCut r y (i + 1) = Reads.atCut r y i ∧ eventLog r y i = [] := by
  constructor
  · unfold Reads.atCut
    cases he : r.2.events[i]? with
    | none =>
      simp only [Model.Run.stateBefore, List.take_add_one, he, Option.toList_none,
        List.append_nil]
      rfl
    | some ev =>
      have hn := h ev he
      rw [r.2.stateBefore_succ he]
      cases ev <;> simp only [Event.node] at hn <;>
        simp only [Model.Run.step, Function.update_of_ne (Ne.symm hn)] <;> rfl
  · unfold eventLog
    cases he : r.2.events[i]? with
    | none => rfl
    | some ev =>
      have hn := h ev he
      cases ev <;> simp only [Event.node] at hn <;> simp [Ne.symm hn]

/-- A restart of `y` empties its pool and logs only the silent restart call. -/
private theorem atCut_succ_restart (y : V) {i : Nat} {w : Time}
    (he : r.2.events[i]? = some (.restart y w)) :
    (Reads.atCut r y (i + 1)).node.ac.heads = [] ∧ RestartAt r y i ∧
      ∀ e ∈ eventLog r y i, Silent e := by
  have hi : i < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hlog : eventLog r y i = (CallLog.restartLog r.2 (r.2.stateBefore i y) y w).2 := by
    simp [eventLog, he]
  refine ⟨?_, ?_, ?_⟩
  · unfold Reads.atCut
    rw [r.2.stateBefore_succ he]
    simp only [Model.Run.step]
    rw [Function.update_self]
    rfl
  · refine ⟨⟨.restart, Goldilocks.Node.frame (r.2.stateBefore i y).st.node, []⟩, ⟨hi, ?_⟩, rfl⟩
    rw [hlog]
    exact ⟨_, List.mem_singleton_self _, rfl⟩
  · rw [hlog]
    simp only [CallLog.restartLog, CallLog.entries, Goldilocks.Node.restart, List.map_cons,
      List.map_nil, List.mem_singleton]
    rintro e rfl
    exact silent_ac rfl (fun _ h => by cases h) rfl

/-- The node's clock and pool before event `i` are bounded by any time not before the cut. -/
private theorem bound_atCut (hv : (epbsSystem ep V).Valid r) (y : V) {i : Nat}
    (hi : i < r.2.events.length) (hP : PoolInv r y i) :
    Bound (evtTime r i) (Reads.atCut r y i) := by
  obtain ⟨-, h0, hle, -, -⟩ := key_time_queuedHeads r hv y hi.le
  refine ⟨h0, hle.trans ?_, fun x hx => ?_⟩
  · cases i with
    | zero =>
      have h0' := (hv.in_horizon _ (List.getElem_mem hi)).1
      rw [← evtTime_of (List.getElem?_eq_getElem hi)] at h0'
      exact h0'
    | succ i => exact evtTime_mono hv (Nat.le_succ i) hi
  · obtain ⟨e, he, -, hx⟩ := hP.2.2 x hx
    exact hx.trans (evtTime_mono hv he.le hi)

/-- **The pool invariant at every cut.** -/
private theorem poolInv (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat) : PoolInv r y i := by
  induction i with
  | zero =>
    refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
    · change ([] : List (HeadVote (Fintype.card V) × Time)).map Prod.fst |>.Nodup
      exact List.nodup_nil
    · cases hx
    · cases hx
  | succ i ih =>
    by_cases hs : Sends r y i
    · obtain ⟨t, he⟩ := hs
      have hi : i < r.2.events.length := by
        rcases he with he | ⟨o, he⟩ <;> exact (List.getElem?_eq_some_iff.mp he).1
      have ht : evtTime r i = t := by
        rcases he with he | ⟨o, he⟩ <;> exact evtTime_of he
      have ht0 : 0 ≤ t := ht ▸ (evtTime_of (List.getElem?_eq_getElem hi)).symm ▸
        (hv.in_horizon _ (List.getElem_mem hi)).1
      have hF := HeadFrame.event y ht0 he
      have hb := bound_atCut hv y hi ih
      rw [ht] at hb
      have hb' := hF.bound hb
      refine ⟨hF.nodup ih.1, hF.slot hb ih.2.1, fun x hx => ⟨i, Nat.lt_succ_self i,
        ⟨t, he⟩, ht ▸ hb'.2.2 x hx⟩⟩
    · cases hev : r.2.events[i]? with
      | none =>
        obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := i) (fun ev h => by simp [hev] at h)
        unfold PoolInv
        rw [h1]
        exact ⟨ih.1, ih.2.1, fun x hx => (ih.2.2 x hx).imp fun e h => ⟨by omega, h.2⟩⟩
      | some ev =>
        by_cases hn : ev.node = y
        · cases ev with
          | tick w t =>
            have hn' : w = y := hn
            rw [hn'] at hev
            exact absurd ⟨t, Or.inl hev⟩ hs
          | deliver w o t =>
            have hn' : w = y := hn
            rw [hn'] at hev
            exact absurd ⟨t, Or.inr ⟨o, hev⟩⟩ hs
          | restart w t =>
            have hn' : w = y := hn
            rw [hn'] at hev
            have h0 := (atCut_succ_restart (r := r) y hev).1
            unfold PoolInv
            refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
            · unfold HeadsNodup; rw [h0]; exact List.nodup_nil
            · rw [h0] at hx; cases hx
            · rw [h0] at hx; cases hx
        · obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := i)
            (fun ev' h => by rw [hev] at h; cases h; exact hn)
          unfold PoolInv
          rw [h1]
          exact ⟨ih.1, ih.2.1, fun x hx => (ih.2.2 x hx).imp fun e h => ⟨by omega, h.2⟩⟩


/-- With no restart of `y` in `[j₀, k)`, `y`'s pool only grows from cut `j₀` to cut `k`. -/
private theorem heads_persist (hv : (epbsSystem ep V).Valid r) (y : V) {j₀ k : Nat}
    (hjk : j₀ ≤ k) (hno : ∀ j, j₀ ≤ j → j < k → ∀ w, r.2.events[j]? ≠ some (.restart y w)) :
    ∀ x ∈ (Reads.atCut r y j₀).node.ac.heads, x ∈ (Reads.atCut r y k).node.ac.heads := by
  induction k, hjk using Nat.le_induction with
  | base => exact fun x hx => hx
  | succ j hj ih =>
    intro x hx
    have hx' := ih (fun j' h1 h2 => hno j' h1 (by omega)) x hx
    cases hev : r.2.events[j]? with
    | none =>
      obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := j) (fun ev h => by simp [hev] at h)
      rw [h1]; exact hx'
    | some ev =>
      have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
      have ht0 : 0 ≤ ev.time := (hv.in_horizon ev (List.mem_of_getElem? hev)).1
      by_cases hn : ev.node = y
      · cases ev with
        | tick w t =>
          have hn' : w = y := hn
          rw [hn'] at hev
          exact (HeadFrame.event (t := t) y ht0 (Or.inl hev)).grow x hx'
        | deliver w o t =>
          have hn' : w = y := hn
          rw [hn'] at hev
          exact (HeadFrame.event (t := t) y ht0 (Or.inr ⟨o, hev⟩)).grow x hx'
        | restart w t =>
          have hn' : w = y := hn
          rw [hn'] at hev
          exact absurd hev (hno j hj (Nat.lt_succ_self j) t)
      · obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := j)
          (fun ev' h => by rw [hev] at h; cases h; exact hn)
        rw [h1]; exact hx'

/-- The last restart of `y` up to `k` is one of its restarts up to `k`. -/
private theorem lastRestart_some {y : V} {k : Nat} {w : Time} (h : lastRestart r y k = some w) :
    ∃ j ≤ k, RestartAt r y j ∧ evtTime r j = w := by
  classical
  unfold lastRestart at h
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hjr, hjR⟩ := List.mem_filter.mp (List.mem_of_getLast? hj)
  exact ⟨j, Nat.lt_succ_iff.mp (List.mem_range.mp hjr), of_decide_eq_true hjR, rfl⟩

/-- A deadline from `τ` is at most `max τ S + δ` when every restart up to the cut is at or
before `S`. -/
private theorem deadline_le {y : V} {k : Nat} {τ δ S : Time}
    (h : ∀ j ≤ k, RestartAt r y j → evtTime r j ≤ S) : deadline r y k τ δ ≤ max τ S + δ := by
  unfold deadline
  cases hl : lastRestart r y k with
  | none =>
    have : τ ≤ max τ S := le_max_left τ S
    simp only [Option.elim_none]
    linarith
  | some w =>
    obtain ⟨j, hj, hR, rfl⟩ := lastRestart_some hl
    have : max τ (evtTime r j) ≤ max τ S := max_le_max le_rfl (h j hj hR)
    simp only [Option.elim_some]
    linarith

/-- A later cut's deadline is not earlier: its last restart is not earlier. -/
private theorem deadline_mono (hv : (epbsSystem ep V).Valid r) {y : V} {k' k : Nat}
    (hk : k' ≤ k) (τ δ : Time) : deadline r y k' τ δ ≤ deadline r y k τ δ := by
  classical
  unfold deadline
  cases hl' : lastRestart r y k' with
  | none =>
    simp only [Option.elim_none]
    cases lastRestart r y k with
    | none => exact le_rfl
    | some w => simp only [Option.elim_some]; linarith [le_max_left τ w]
  | some w' =>
    obtain ⟨j', hj'k', hR', rfl⟩ := lastRestart_some hl'
    let l := (List.range (k+1)).filter (fun j => decide (RestartAt r y j))
    have hj'l : j' ∈ l :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true hR'⟩
    obtain ⟨m, hm⟩ : ∃ m, l.getLast? = some m := by
      cases h : l.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp h ▸ hj'l) List.not_mem_nil
      | some m => exact ⟨m, rfl⟩
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hm
    have hpw : l.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
    have hj'm : j' ≤ m := by
      rw [hys] at hj'l hpw
      rcases List.mem_append.mp hj'l with h | h
      · exact (List.pairwise_append.mp hpw).2.2 j' h m (List.mem_singleton_self m) |>.le
      · exact (List.mem_singleton.mp h).le
    have hmR : RestartAt r y m := by
      have := List.mem_of_getLast? hm
      exact of_decide_eq_true (List.mem_filter.mp this).2
    have hl : lastRestart r y k = some (evtTime r m) := by
      unfold lastRestart; rw [hm]; rfl
    rw [hl]
    simp only [Option.elim_some]
    obtain ⟨_, ⟨hml, -⟩, -⟩ := hmR
    have := evtTime_mono hv hj'm hml
    linarith [max_le_max (le_refl τ) this]

/-- A logged AC entry of `y` at event `e` that is not silent comes from a tick or delivery
of `y`. -/
private theorem sends_of_entry {y : V} {e : Nat} {c : LogEntry _} (hc : c ∈ eventLog r y e)
    (hs : ¬ Silent c) : Sends r y e := by
  cases hev : r.2.events[e]? with
  | none =>
    obtain ⟨-, h2⟩ := atCut_succ_other (r := r) y (i := e) (fun ev h => by simp [hev] at h)
    rw [h2] at hc; cases hc
  | some ev =>
    by_cases hn : ev.node = y
    · cases ev with
      | tick w t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        exact ⟨t, Or.inl hev⟩
      | deliver w o t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        exact ⟨t, Or.inr ⟨o, hev⟩⟩
      | restart w t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        exact absurd ((atCut_succ_restart (r := r) y hev).2.2 c hc) hs
    · obtain ⟨-, h2⟩ := atCut_succ_other (r := r) y (i := e)
        (fun ev' h => by rw [hev] at h; cases h; exact hn)
      rw [h2] at hc; cases hc

/-- A restart leaves the tallies. -/
private theorem atCut_succ_restart_tallies (y : V) {i : Nat} {w : Time}
    (he : r.2.events[i]? = some (.restart y w)) :
    (Reads.atCut r y (i + 1)).node.ac.tallies = (Reads.atCut r y i).node.ac.tallies := by
  unfold Reads.atCut
  rw [r.2.stateBefore_succ he]
  simp only [Model.Run.step]
  rw [Function.update_self]
  rfl

/-- **The tallies an event adds**, each with an emitted HEAD logged by the event's AC calls, at
a time where the pre-event state is joined. -/
private theorem tallies_event (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat) :
    ∃ qs, (Reads.atCut r y (i + 1)).node.ac.tallies = qs ++ (Reads.atCut r y i).node.ac.tallies ∧
      ∀ q ∈ qs, ∀ h, q.emittedHead = some h →
        (∃ e ∈ eventLog r y i, ∃ ℓ, e.cut = .ac ℓ ∧ ∃ em ∈ ℓ.emits, em.msg = .head h) ∧
          AC.joined (params (Reads.atCut r y i)) (Reads.atCut r y i).node.ac q.time ∧
            AC.FullReady q h (Reads.atCut r y (i + 1)).node.ac := by
  cases hev : r.2.events[i]? with
  | none =>
    obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := i) (fun ev h => by simp [hev] at h)
    exact ⟨[], by rw [h1]; rfl, by simp⟩
  | some ev =>
    have ht0 : 0 ≤ ev.time := (hv.in_horizon ev (List.mem_of_getElem? hev)).1
    by_cases hn : ev.node = y
    · cases ev with
      | tick w t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        exact (HeadFrame.event (t := t) y ht0 (Or.inl hev)).tal
      | deliver w o t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        exact (HeadFrame.event (t := t) y ht0 (Or.inr ⟨o, hev⟩)).tal
      | restart w t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        exact ⟨[], atCut_succ_restart_tallies y hev, by simp⟩
    · obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := i)
        (fun ev' h => by rw [hev] at h; cases h; exact hn)
      exact ⟨[], by rw [h1]; rfl, by simp⟩

private theorem mem_talliesAt (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y i) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    (∃ e ∈ eventLog r y i, ∃ ℓ, e.cut = .ac ℓ ∧ ∃ em ∈ ℓ.emits, em.msg = .head h) ∧
      AC.joined (params (Reads.atCut r y i)) (Reads.atCut r y i).node.ac q.time ∧
        AC.FullReady q h (Reads.atCut r y (i + 1)).node.ac := by
  obtain ⟨qs, hqs, hall⟩ := tallies_event hv y i
  simp only [Reads.talliesAt, hqs, List.length_append, Nat.add_sub_cancel, List.take_append,
    List.take_length, Nat.sub_self, List.take_zero, List.append_nil] at hq
  exact hall q (List.mem_reverse.mp hq) h hh

/-- A restart call of `y` is a restart event of `y`. -/
private theorem restart_event (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    (h : RestartAt r y j) : ∃ w, r.2.events[j]? = some (.restart y w) := by
  obtain ⟨ℓ, ⟨-, e, he, hecut⟩, hℓ⟩ := h
  cases hev : r.2.events[j]? with
  | none =>
    obtain ⟨-, h2⟩ := atCut_succ_other (r := r) y (i := j) (fun ev h => by simp [hev] at h)
    rw [h2] at he; cases he
  | some ev =>
    have ht0 : 0 ≤ ev.time := (hv.in_horizon ev (List.mem_of_getElem? hev)).1
    by_cases hn : ev.node = y
    · cases ev with
      | tick w t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        exact absurd hℓ ((HeadFrame.event (t := t) y ht0 (Or.inl hev)).nores e he ℓ hecut)
      | deliver w o t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        exact absurd hℓ ((HeadFrame.event (t := t) y ht0 (Or.inr ⟨o, hev⟩)).nores e he ℓ hecut)
      | restart w t =>
        have hn' : w = y := hn
        subst hn'
        exact ⟨t, rfl⟩
    · obtain ⟨-, h2⟩ := atCut_succ_other (r := r) y (i := j)
        (fun ev' h => by rw [hev] at h; cases h; exact hn)
      rw [h2] at he; cases he

/-- **An event's new pool entries are admitted by it, stamped at its time.** -/
private theorem admitted_event (hv : (epbsSystem ep V).Valid r) (y : V) (j : Nat)
    {x : HeadVote (Fintype.card V) × Time} (hx : x ∈ (Reads.atCut r y (j + 1)).node.ac.heads)
    (hxn : x ∉ (Reads.atCut r y j).node.ac.heads) :
    SendOrAdmitAt r y j (.head x.1) ∧ x.2 = evtTime r j := by
  cases hev : r.2.events[j]? with
  | none =>
    obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := j) (fun ev h => by simp [hev] at h)
    rw [h1] at hx; exact absurd hx hxn
  | some ev =>
    have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
    have ht0 : 0 ≤ ev.time := (hv.in_horizon ev (List.mem_of_getElem? hev)).1
    have hT : evtTime r j = ev.time := evtTime_of hev
    -- the stamp: C-AC's `Stamp` through the event
    have hstamp (hnr : ∀ t, r.2.events[j]? ≠ some (.restart y t)) : x.2 = evtTime r j := by
      have hc0 := Family.nodeChain_atCut r y j
      have h := Family.nodeStepOn_succ_exact r hv
        (Compat.moved_step r (Reads.atCut r y j) (hT ▸ ht0) _) y j
        (fun e he _ => by rw [hev] at he; cases he; exact hT.symm) hnr
        ⟨Compat.moved_refl hc0, Compat.grows_refl _,
          Compat.stamp_iff.mpr fun e he => Or.inl he⟩
      exact ((Compat.stamp_iff.mp h.2.2) x hx).resolve_left hxn
    by_cases hn : ev.node = y
    · cases ev with
      | restart w t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        rw [(atCut_succ_restart (r := r) y hev).1] at hx; cases hx
      | tick w t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        obtain ⟨e, he, ℓ, hℓ, hE⟩ := (HeadFrame.event (t := t) y ht0 (Or.inl hev)).admit
          (poolInv hv y j).1 x hx hxn
        refine ⟨⟨trivial, hjl, e, he, ℓ, hℓ, hE⟩, hstamp fun t' h => ?_⟩
        rw [hev] at h; cases h
      | deliver w o t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        obtain ⟨e, he, ℓ, hℓ, hE⟩ := (HeadFrame.event (t := t) y ht0 (Or.inr ⟨o, hev⟩)).admit
          (poolInv hv y j).1 x hx hxn
        refine ⟨⟨trivial, hjl, e, he, ℓ, hℓ, hE⟩, hstamp fun t' h => ?_⟩
        rw [hev] at h; cases h
    · obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := j)
        (fun ev' h => by rw [hev] at h; cases h; exact hn)
      rw [h1] at hx; exact absurd hx hxn

/-- **An envelope new at an event was sent or admitted by the node there.** Restarts keep the
envelopes. -/
private theorem envelope_admitted_event (hv : (epbsSystem ep V).Valid r) (y : V) (j : Nat)
    {P : Envelope (Fintype.card V)} (h1 : (Reads.atCut r y (j + 1)).node.ac.holds P)
    (h0 : ¬ (Reads.atCut r y j).node.ac.holds P) : SendOrAdmitAt r y j (.envelope P) := by
  cases hev : r.2.events[j]? with
  | none =>
    obtain ⟨h, -⟩ := atCut_succ_other (r := r) y (i := j) (fun ev h => by simp [hev] at h)
    rw [h] at h1; exact absurd h1 h0
  | some ev =>
    have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
    have ht0 : 0 ≤ ev.time := (hv.in_horizon ev (List.mem_of_getElem? hev)).1
    by_cases hn : ev.node = y
    · cases ev with
      | restart w t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        have he : (Reads.atCut r y (j + 1)).node.ac.envelopes =
            (Reads.atCut r y j).node.ac.envelopes := by
          unfold Reads.atCut
          rw [r.2.stateBefore_succ hev]
          simp only [Model.Run.step]
          rw [Function.update_self]
          rfl
        unfold State.holds at h0 h1; rw [he] at h1; exact absurd h1 h0
      | tick w t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        obtain ⟨e, he, ℓ, hℓ, hr, hE⟩ := (HeadFrame.event (t := t) y ht0 (Or.inl hev)).eadm
          P h1 h0
        exact ⟨trivial, hjl, e, he, ℓ, hℓ, Or.inr ⟨hr, hE⟩⟩
      | deliver w o t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        obtain ⟨e, he, ℓ, hℓ, hr, hE⟩ := (HeadFrame.event (t := t) y ht0 (Or.inr ⟨o, hev⟩)).eadm
          P h1 h0
        exact ⟨trivial, hjl, e, he, ℓ, hℓ, Or.inr ⟨hr, hE⟩⟩
    · obtain ⟨h, -⟩ := atCut_succ_other (r := r) y (i := j)
        (fun ev' h => by rw [hev] at h; cases h; exact hn)
      rw [h] at h1; exact absurd h1 h0

/-- **A held envelope was sent or admitted by the node** at an earlier event. -/
theorem envelope_admitted (hv : (epbsSystem ep V).Valid r) (y : V) {m : Nat}
    {P : Envelope (Fintype.card V)} (h : (Reads.atCut r y m).node.ac.holds P) :
    ∃ i < m, SendOrAdmitAt r y i (.envelope P) := by
  induction m with
  | zero =>
    obtain ⟨u, hu⟩ := h
    change (P, u) ∈ ([] : List (Envelope (Fintype.card V) × Time)) at hu
    cases hu
  | succ m ih =>
    by_cases hm : (Reads.atCut r y m).node.ac.holds P
    · obtain ⟨i, hi, hs⟩ := ih hm
      exact ⟨i, by omega, hs⟩
    · exact ⟨m, by omega, envelope_admitted_event hv y m h hm⟩

/-- **An accepted block's source object.** When `y` accepts `Q` at event `k`, its `seen` after
the event holds a signed proposal object `x` whose beacon is `Q`, and `x` is a part of an object
delivered to `y`, or an object `y` released, at an event up to `k` (`RunCuts.Src`). Parts are
transitive (`Model.Obj.Contains`), so wrapped and retried proposals are covered; `y`'s own
proposals are the release case. -/
theorem accept_source (hv : (epbsSystem ep V).Valid r) {y : V} {k : Nat}
    {Q : Beacon (Fintype.card V)} (hA : AcceptAt r y k Q) :
    ∃ x ∈ (Reads.atCut r y (k + 1)).seen, ∃ i key s digest, x.msg = .item i ∧
      x.auth = .signed key (.proposer s) ∧ i.beacon ep.genesisRoot digest key = Q ∧
      ((∃ j ≤ k, ∃ O τ, r.2.events[j]? = some (.deliver y O τ) ∧ x ∈ O.parts) ∨
        ∃ j ≤ k, ∃ τ, r.2.SendsAt y j τ ∧ x ∈ r.2.releasesAt j) := by
  obtain ⟨-, e, he, hc⟩ := hA
  obtain ⟨x, hx, i, key, s, digest, hm, ha, hb⟩ :
      ∃ x ∈ (Reads.atCut r y (k + 1)).seen, AcceptSource ep Q x := by
    cases hev : r.2.events[k]? with
    | none =>
      obtain ⟨-, h2⟩ := atCut_succ_other (r := r) y (i := k) (fun ev h => by simp [hev] at h)
      rw [h2] at he; cases he
    | some ev =>
      have ht0 : 0 ≤ ev.time := (hv.in_horizon ev (List.mem_of_getElem? hev)).1
      by_cases hn : ev.node = y
      · cases ev with
        | tick w t =>
          have hn' : w = y := hn
          rw [hn'] at hev
          exact (HeadFrame.event (t := t) y ht0 (Or.inl hev)).asrc Q ⟨e, he, hc⟩
        | deliver w o t =>
          have hn' : w = y := hn
          rw [hn'] at hev
          exact (HeadFrame.event (t := t) y ht0 (Or.inr ⟨o, hev⟩)).asrc Q ⟨e, he, hc⟩
        | restart w t =>
          have hn' : w = y := hn
          rw [hn'] at hev
          have hlog : eventLog r y k = (CallLog.restartLog r.2 (r.2.stateBefore k y) y t).2 := by
            simp [eventLog, hev]
          rw [hlog] at he
          simp only [CallLog.restartLog, CallLog.entries, Goldilocks.Node.restart, List.map_cons,
            List.map_nil, List.mem_singleton] at he
          subst he
          cases hc
      · obtain ⟨-, h2⟩ := atCut_succ_other (r := r) y (i := k)
          (fun ev' h => by rw [hev] at h; cases h; exact hn)
        rw [h2] at he; cases he
  refine ⟨x, hx, i, key, s, digest, hm, ha, hb, ?_⟩
  have hsrc := (FGProjection.Calls.held_iff.mp
    (FGProjection.RunCuts.held_stateBefore r.2 (k + 1) y)).1 x hx
  rcases (FGProjection.RunCuts.src_iff r.2).mp hsrc.self with
    ⟨j, hj, O, τ, hO, hxO⟩ | ⟨j, hj, τ, hS, hxS⟩
  · exact Or.inl ⟨j, by omega, O, τ, hO, hxO⟩
  · exact Or.inr ⟨j, by omega, τ, hS, hxS⟩

private theorem talliesAt_nil {y : V} {i : Nat}
    (h : (Reads.atCut r y (i + 1)).node.ac.tallies = (Reads.atCut r y i).node.ac.tallies)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y i) : False := by
  simp only [Reads.talliesAt, h, Nat.sub_self, List.take_zero, List.reverse_nil] at hq
  cases hq

/-- **A regular tally of an event** comes from a tick of the event on a state `A` whose pool lies
between the cuts around it, with the cut's restart time, at a time at most the event's. -/
private theorem regular_event (hv : (epbsSystem ep V).Valid r) (y : V) {i : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y i) (hk : q.kind = .regular) :
    i < r.2.events.length ∧ eventLog r y i ≠ [] ∧ (∀ w, r.2.events[i]? ≠ some (.restart y w)) ∧
      q.time ≤ evtTime r i ∧ ∃ A : State (Fintype.card V),
        AC.RegTally (sp := params (Reads.atCut r y i)) A q ∧
        (∀ x ∈ (Reads.atCut r y i).node.ac.heads, x ∈ A.heads) ∧
        (∀ x ∈ A.heads, x ∈ (Reads.atCut r y (i + 1)).node.ac.heads) ∧
        A.restartTime = (Reads.atCut r y i).node.ac.restartTime := by
  cases hev : r.2.events[i]? with
  | none =>
    obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := i) (fun ev h => by simp [hev] at h)
    exact (talliesAt_nil (by rw [h1]) hq).elim
  | some ev =>
    have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
    have ht0 : 0 ≤ ev.time := (hv.in_horizon ev (List.mem_of_getElem? hev)).1
    have hT : evtTime r i = ev.time := evtTime_of hev
    have hb := bound_atCut hv y hil (poolInv hv y i)
    by_cases hn : ev.node = y
    · have main (hF : HeadFrame ev.time (Reads.atCut r y i) (Reads.atCut r y (i + 1))
          (eventLog r y i)) (hnr : ∀ w, r.2.events[i]? ≠ some (.restart y w)) :
          i < r.2.events.length ∧ eventLog r y i ≠ [] ∧
          (∀ w, r.2.events[i]? ≠ some (.restart y w)) ∧ q.time ≤ evtTime r i ∧
          ∃ A : State (Fintype.card V), AC.RegTally (sp := params (Reads.atCut r y i)) A q ∧
            (∀ x ∈ (Reads.atCut r y i).node.ac.heads, x ∈ A.heads) ∧
            (∀ x ∈ A.heads, x ∈ (Reads.atCut r y (i + 1)).node.ac.heads) ∧
            A.restartTime = (Reads.atCut r y i).node.ac.restartTime := by
        obtain ⟨qs, hqs, hall⟩ := hF.reg
        simp only [Reads.talliesAt, hqs, List.length_append, Nat.add_sub_cancel, List.take_append,
          List.take_length, Nat.sub_self, List.take_zero, List.append_nil] at hq
        obtain ⟨e, he, ℓ, -, -, hR, h1, h2, h3, h4⟩ := hall q (List.mem_reverse.mp hq) hk
        exact ⟨hil, List.ne_nil_of_mem he, hnr, hT ▸ h4 (hT ▸ hb), e.acPre, hR, h1, h2, h3⟩
      cases ev with
      | tick w t =>
        obtain rfl : w = y := hn
        have := main (HeadFrame.event (t := t) w ht0 (Or.inl hev)) fun w' h => by
          rw [hev] at h; cases h
        simpa only [hev] using this
      | deliver w o t =>
        obtain rfl : w = y := hn
        have := main (HeadFrame.event (t := t) w ht0 (Or.inr ⟨o, hev⟩)) fun w' h => by
          rw [hev] at h; cases h
        simpa only [hev] using this
      | restart w t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        exact (talliesAt_nil (atCut_succ_restart_tallies y hev) hq).elim
    · obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := i)
        (fun ev' h => by rw [hev] at h; cases h; exact hn)
      exact (talliesAt_nil (by rw [h1]) hq).elim

/-- **The store log of every event**: `StoreLog` from the cut before it to the cut after it, at
its time. -/
private theorem storeLog_event (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat) :
    StoreLog (evtTime r i) (Reads.atCut r y i) (Reads.atCut r y (i + 1)) (eventLog r y i) := by
  cases hev : r.2.events[i]? with
  | none =>
    obtain ⟨h1, h2⟩ := atCut_succ_other (r := r) y (i := i) (fun ev h => by simp [hev] at h)
    rw [h1, h2]
    exact .of_eq (fun _ => rfl) rfl (fun _ => rfl) fun _ he => (nomatch he)
  | some ev =>
    have ht0 : 0 ≤ ev.time := (hv.in_horizon ev (List.mem_of_getElem? hev)).1
    have hT : evtTime r i = ev.time := evtTime_of hev
    by_cases hn : ev.node = y
    · cases ev with
      | tick w t =>
        obtain rfl : w = y := hn
        rw [hT]; exact (HeadFrame.event (t := t) w ht0 (Or.inl hev)).store
      | deliver w o t =>
        obtain rfl : w = y := hn
        rw [hT]; exact (HeadFrame.event (t := t) w ht0 (Or.inr ⟨o, hev⟩)).store
      | restart w t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        have hlog : eventLog r y i = (CallLog.restartLog r.2 (r.2.stateBefore i y) y t).2 := by
          simp [eventLog, hev]
        have hst : Reads.atCut r y (i + 1) =
            (CallLog.restartLog r.2 (r.2.stateBefore i y) y t).1.st := by
          unfold Reads.atCut
          rw [r.2.stateBefore_succ hev]
          simp only [Model.Run.step]
          rw [Function.update_self]
          rfl
        rw [hlog, hst]
        refine .of_eq (fun _ => rfl) rfl (fun hE => AC.eraseState_blocks hE) ?_
        simp only [CallLog.restartLog, CallLog.entries, Goldilocks.Node.restart, List.map_cons,
          List.map_nil, List.mem_singleton]
        rintro e rfl D h
        cases h
    · obtain ⟨h1, h2⟩ := atCut_succ_other (r := r) y (i := i)
        (fun ev' h => by rw [hev] at h; cases h; exact hn)
      rw [h1, h2]
      exact .of_eq (fun _ => rfl) rfl (fun _ => rfl) fun _ he => (nomatch he)

private theorem fg_blocks_mono (hv : (epbsSystem ep V).Valid r) (y : V) {i m : Nat} (h : i ≤ m)
    {ρ : Nat} {X : Beacon (Fintype.card V)}
    (hX : (Reads.atCut r y i).node.fg.blocks ρ = some X) :
    (Reads.atCut r y m).node.fg.blocks ρ = some X := by
  induction m, h using Nat.le_induction with
  | base => exact hX
  | succ m _ ih => exact (storeLog_event hv y m).1 ρ X ih

private theorem tree_first (y : V) {m : Nat} {D : Beacon (Fintype.card V)}
    (hD : D ∈ (Reads.atCut r y m).node.fg.tree) :
    D ∈ (Reads.atCut r y 0).node.fg.tree ∨ ∃ i < m, D ∉ (Reads.atCut r y i).node.fg.tree ∧
      D ∈ (Reads.atCut r y (i + 1)).node.fg.tree := by
  induction m with
  | zero => exact Or.inl hD
  | succ m ih =>
    by_cases h : D ∈ (Reads.atCut r y m).node.fg.tree
    · rcases ih h with h0 | ⟨i, hi, h1, h2⟩
      · exact Or.inl h0
      · exact Or.inr ⟨i, by omega, h1, h2⟩
    · exact Or.inr ⟨m, by omega, h, hD⟩

/-- A block new in a node's store at an event was accepted by it then, with its parent stored and
its payload ready when it binds the parent FULL. -/
private theorem new_block (hv : (epbsSystem ep V).Valid r) (y : V) {i : Nat}
    {D : Beacon (Fintype.card V)} (h1 : D ∉ (Reads.atCut r y i).node.fg.tree)
    (h2 : D ∈ (Reads.atCut r y (i + 1)).node.fg.tree) :
    AcceptAt r y i D ∧ ∃ ρ C, D.parent = some ρ ∧
      (Reads.atCut r y (i + 1)).node.fg.blocks ρ = some C ∧
      (D.acPayload.parentPayload = some C.acPayload.bid.digest →
        ReadyPayload C (Reads.atCut r y (i + 1)).node.ac.holds
          (Reads.atCut r y (i + 1)).node.ac.sampled id) := by
  obtain ⟨⟨e, he, hc⟩, rest⟩ := (storeLog_event hv y i).2.1 D h2 h1
  have hil : i < r.2.events.length := by
    by_contra hn
    have hnone : r.2.events[i]? = none := List.getElem?_eq_none_iff.mpr (by omega)
    have : eventLog r y i = [] := by simp [eventLog, hnone]
    rw [this] at he; cases he
  exact ⟨⟨hil, e, he, hc⟩, rest⟩

private theorem accept_tree (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {D : Beacon (Fintype.card V)} (h : AcceptAt r y i D) :
    D ∈ (Reads.atCut r y (i + 1)).node.fg.tree :=
  (storeLog_event hv y i).2.2.1 D h.2

private theorem tree_zero_parent {y : V} {D : Beacon (Fintype.card V)}
    (h : D ∈ (Reads.atCut r y 0).node.fg.tree) : D.parent = none := by
  have h0 : (Reads.atCut r y 0).node.fg =
      Goldilocks.Store.init (epbsAC (params (Reads.atCut r y 0))).genesisPayload := rfl
  change (Reads.atCut r y 0).node.fg.blocks D.root = some D at h
  rw [h0] at h
  unfold Goldilocks.Store.init at h
  dsimp only at h
  split_ifs at h
  obtain rfl := (Option.some.inj h).symm
  simp [Goldilocks.Params.genesisBlock]

/-- **An event's ancestors of a stored block are stored**: a later store's ancestors of a block in
an earlier, reachable store are in the earlier store. -/
private theorem anc_stored (hv : (epbsSystem ep V).Valid r) (y : V) {m j : Nat} (hmj : m ≤ j)
    {P X : Beacon (Fintype.card V)} (hP : P ∈ (Reads.atCut r y m).node.fg.tree)
    (hX : (Reads.atCut r y j).node.fg.Anc X P) : X ∈ (Reads.atCut r y m).node.fg.tree := by
  have hreach := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y m)).1
  have hacc := Goldilocks.Store.accepted_tree _ _ _ _ hreach
  induction hX using Relation.ReflTransGen.head_induction_on with
  | refl => exact hP
  | @head X' Y hpar _ ih =>
    obtain ⟨hXj, hYj, hYp⟩ := hpar
    -- `Y` is stored at `m`, so its parent is
    have hYm := ih
    rcases (hacc.2.2.2 Y hYm).cases_tail with hg | ⟨Z, -, hZ⟩
    · subst hg; simp [Goldilocks.Params.genesisBlock] at hYp
    · obtain ⟨hZm, -, hYZ⟩ := hZ
      have hr : Z.root = X'.root := Option.some.inj (hYZ.symm.trans hYp)
      have hZj := fg_blocks_mono hv y hmj (hZm : (Reads.atCut r y m).node.fg.blocks Z.root = some Z)
      have hXj' : (Reads.atCut r y j).node.fg.blocks X'.root = some X' := hXj
      rw [hr, hXj'] at hZj
      obtain rfl := Option.some.inj hZj
      exact hZm

/-- **The AC block log at every cut**: erased entries, each stamped at most the time of every
event from the one before the cut on. -/
private theorem blocks_inv (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat) :
    ∀ x ∈ (Reads.atCut r y i).node.ac.blocks, eraseBlock x.1 = x.1 ∧
      ∀ k, i ≤ k + 1 → k < r.2.events.length → x.2 ≤ evtTime r k := by
  induction i with
  | zero =>
    intro x hx
    change x ∈ [((params (Reads.atCut r y 0)).toParams.genesisBlock
      (epbsAC (params (Reads.atCut r y 0))).genesisPayload, (0 : Time))] at hx
    obtain rfl := List.mem_singleton.mp hx
    refine ⟨rfl, fun k _ hk => ?_⟩
    have h0 := (hv.in_horizon _ (List.getElem_mem hk)).1
    rw [← evtTime_of (List.getElem?_eq_getElem hk)] at h0
    exact h0
  | succ i ih =>
    by_cases hil : i < r.2.events.length
    · have hb := bound_atCut hv y hil (poolInv hv y i)
      obtain ⟨hg, he, hs⟩ := (storeLog_event hv y i).2.2.2.2 fun x hx => (ih x hx).1
      intro x hx
      refine ⟨he x hx, fun k hk hkl => ?_⟩
      exact (hs hb (fun x hx => (ih x hx).2 i (by omega) hil) x hx).trans
        (evtTime_mono hv (by omega) hkl)
    · have hnone : r.2.events[i]? = none := List.getElem?_eq_none_iff.mpr (by omega)
      obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := i) (fun ev h => by simp [hnone] at h)
      rw [h1]
      exact fun x hx => ⟨(ih x hx).1, fun k hk hkl => (ih x hx).2 k (by omega) hkl⟩

/-- AC block entries persist. -/
private theorem blocks_persist (hv : (epbsSystem ep V).Valid r) (y : V) {m m' : Nat}
    (h : m ≤ m') {x : Beacon (Fintype.card V) × Time}
    (hx : x ∈ (Reads.atCut r y m).node.ac.blocks) : x ∈ (Reads.atCut r y m').node.ac.blocks := by
  induction m', h using Nat.le_induction with
  | base => exact hx
  | succ m' _ ih =>
    exact ((storeLog_event hv y m').2.2.2.2 fun x hx => (blocks_inv hv y m' x hx).1).1 x ih

/-- A block stored at cut `m + 1` has an AC block entry by then, stamped at most event `m`'s
time, and kept at every later cut. -/
private theorem stored_block_entry (hv : (epbsSystem ep V).Valid r) (y : V) {m m' : Nat}
    (hm : m < r.2.events.length) (hmm : m + 1 ≤ m') {B : Beacon (Fintype.card V)}
    (hB : B ∈ (Reads.atCut r y (m + 1)).node.fg.tree) :
    ∃ u, (eraseBlock B, u) ∈ (Reads.atCut r y m').node.ac.blocks ∧ u ≤ evtTime r m := by
  obtain ⟨u, hu⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y (m + 1))).1 B hB
  exact ⟨u, blocks_persist hv y hmm hu, (blocks_inv hv y (m + 1) _ hu).2 m le_rfl hm⟩

/-- **An optimistic tally of an event** read in its slot before `ts s + 2Δ`, with its supporters
in the pool after the event. -/
private theorem optimistic_event (hv : (epbsSystem ep V).Valid r) (y : V) {i : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y i) (hk : q.kind = .optimistic) :
    AC.OptTally (sp := params (Reads.atCut r y i)) (Reads.atCut r y (i + 1)).node.ac q := by
  cases hev : r.2.events[i]? with
  | none =>
    obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := i) (fun ev h => by simp [hev] at h)
    exact (talliesAt_nil (by rw [h1]) hq).elim
  | some ev =>
    have ht0 : 0 ≤ ev.time := (hv.in_horizon ev (List.mem_of_getElem? hev)).1
    by_cases hn : ev.node = y
    · have main (t' : Time) (hF : HeadFrame t' (Reads.atCut r y i) (Reads.atCut r y (i + 1))
          (eventLog r y i)) :
          AC.OptTally (sp := params (Reads.atCut r y i)) (Reads.atCut r y (i + 1)).node.ac q := by
        obtain ⟨qs, hqs, hall⟩ := hF.opt
        simp only [Reads.talliesAt, hqs, List.length_append, Nat.add_sub_cancel, List.take_append,
          List.take_length, Nat.sub_self, List.take_zero, List.append_nil] at hq
        exact hall q (List.mem_reverse.mp hq) hk
      cases ev with
      | tick w t =>
        obtain rfl : w = y := hn
        exact main t (HeadFrame.event (t := t) w ht0 (Or.inl hev))
      | deliver w o t =>
        obtain rfl : w = y := hn
        exact main t (HeadFrame.event (t := t) w ht0 (Or.inr ⟨o, hev⟩))
      | restart w t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        exact (talliesAt_nil (atCut_succ_restart_tallies y hev) hq).elim
    · obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := i)
        (fun ev' h => by rw [hev] at h; cases h; exact hn)
      exact (talliesAt_nil (by rw [h1]) hq).elim

private theorem foldLog_cons_ne_nil {α β γ : Type} (f : β → α → β × List γ) (start : β)
    (x : α) (xs : List α) (h : (f start x).2 ≠ []) :
    (CallLog.foldLog f start (x :: xs)).2 ≠ [] := by
  unfold CallLog.foldLog
  rw [List.foldl_cons]
  generalize hr : (let u := f (start, ([] : List γ)).1 x; (u.1, ([] : List γ) ++ u.2)) = r0
  have h0 : r0.2 ≠ [] := by rw [← hr]; simpa using h
  clear hr
  induction xs generalizing r0 with
  | nil => exact h0
  | cons y ys ih =>
    exact ih _ (by simp only [ne_eq, List.append_eq_nil_iff, not_and]; exact fun h' => absurd h' h0)

/-- A tick event logs its tick duty's AC call. -/
private theorem tick_isCall (hv : (epbsSystem ep V).Valid r) {y : V} {k : Nat} {t : Time}
    (hk : r.2.events[k]? = some (Event.tick y t)) : IsCall r y k := by
  refine ⟨(List.getElem?_eq_some_iff.mp hk).1, ?_⟩
  have haw : r.1.awake y t = true := hv.tick_awake y t (List.mem_of_getElem? hk)
  have hsel : r.2.ownKey y ∈ r.2.sel Role.localDuty := by
    have h := hv.selValid Role.localDuty
    change r.2.sel Role.localDuty = Finset.univ at h
    rw [h]; exact Finset.mem_univ _
  simp only [eventLog, hk, ite_true]
  unfold CallLog.tickLog
  simp only [haw, ite_true]
  intro hnil
  have h1 := (List.append_eq_nil_iff.mp hnil).1
  revert h1
  unfold CallLog.runDutiesLog
  have hd : (Model.protoOf (epbsFamily ep) r.1).duties t = Duty.tick t :: _ := rfl
  rw [hd]
  refine foldLog_cons_ne_nil _ _ _ _ ?_
  have hrole : (Model.protoOf (epbsFamily ep) r.1).role (Duty.tick t) = Role.localDuty := rfl
  simp only [CallLog.dutyStepLog, hrole, hsel, ite_true, CallLog.actLog, CallLog.entries,
    List.map_cons, List.map_nil, ne_eq, List.cons_append, reduceCtorEq, not_false_eq_true]

/-- **A node ticks at a time before one of its calls** when it did not restart in between: it
was awake then, since a wake in between is a restart (`ExecutionValid.wake_restart`), which comes
before the call's tick or delivery at the same time. -/
private theorem tick_before (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat} {T : Time}
    (hc : IsCall r y i) (hnr : ∀ w, r.2.events[i]? ≠ some (.restart y w)) (hT0 : 0 ≤ T)
    (hTi : T ≤ evtTime r i) (hh : r.2.point.HonestAt y (evtTime r i))
    (hrs : ∀ j ≤ i, RestartAt r y j → evtTime r j < T) :
    ∃ k : Nat, r.2.events[k]? = some (Event.tick y T) := by
  obtain ⟨hil, hne⟩ := hc
  -- the call is a tick or delivery of `y`, so `y` is awake then
  have hR : r.1.awake y (evtTime r i) = true := by
    cases hev : r.2.events[i]? with
    | none => exact absurd (by simp [eventLog, hev]) hne
    | some ev =>
      rw [evtTime_of hev]
      have hmem := List.mem_of_getElem? hev
      cases ev with
      | tick w t =>
        by_cases hw : y = w
        · subst hw; exact hv.tick_awake _ _ hmem
        · exact absurd (by simp [eventLog, hev, hw]) hne
      | deliver w o t =>
        by_cases hw : y = w
        · subst hw; exact hv.deliver_awake _ _ _ hmem
        · exact absurd (by simp [eventLog, hev, hw]) hne
      | restart w t =>
        by_cases hw : y = w
        · subst hw; exact absurd hev (hnr t)
        · exact absurd (by simp [eventLog, hev, hw]) hne
  have hH : evtTime r i ≤ r.2.horizon := by
    have := (hv.in_horizon _ (List.getElem_mem hil)).2
    rwa [← evtTime_of (List.getElem?_eq_getElem hil)] at this
  have hhT : r.2.point.HonestAt y T := fun hf => hh (r.2.point.faultyAt_mono hTi hf)
  suffices haw : r.1.awake y T = true by
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp
      (hv.tick_total y T hT0 (hTi.trans hH) hhT haw)
    exact ⟨k, hk⟩
  by_contra hn
  have hn' : r.1.awake y T = false := by simpa using hn
  -- the first awake time after `T`, a wake
  classical
  have hex : ∃ d : Nat, r.1.awake y (T + d) = true ∧ T + d ≤ evtTime r i :=
    ⟨(evtTime r i - T).toNat, by rw [Int.toNat_of_nonneg (by linarith)]; simp [hR]⟩
  let d := Nat.find hex
  obtain ⟨hdA, hdR⟩ := Nat.find_spec hex
  have hd0 : d ≠ 0 := by
    intro h0
    have : r.1.awake y (T + d) = true := hdA
    rw [h0] at this; simp only [Nat.cast_zero, add_zero] at this; rw [hn'] at this; cases this
  have hprev : r.1.awake y (T + d - 1) = false := by
    have hlt : d - 1 < d := by omega
    have := Nat.find_min hex hlt
    have hc : ((d - 1 : Nat) : Time) = (d : Time) - 1 := by
      push_cast [Nat.one_le_iff_ne_zero.mpr hd0]; ring
    rw [hc] at this
    by_cases hA : r.1.awake y (T + d - 1) = true
    · exact absurd ⟨by rw [show T + ((d : Time) - 1) = T + d - 1 by ring]; exact hA,
        by linarith⟩ this
    · simpa using hA
  have hwake : Wakes r.1 y (T + d) := ⟨hdA, hprev⟩
  have hpos : 0 < T + d := by
    have : (0 : Time) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
    linarith
  have hhw : r.2.point.HonestAt y (T + d) := fun hf => hh (r.2.point.faultyAt_mono hdR hf)
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp
    (hv.wake_restart y (T + d) hpos (hdR.trans hH) hhw hwake)
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hj).1
  -- the restart is not after the call: restarts come first at a time
  have hji : j ≤ i := by
    by_contra hlt
    have hk := List.pairwise_iff_getElem.mp hv.sorted i j hil hjl (by omega)
    rw [List.getElem?_eq_some_iff.mp hj |>.2] at hk
    have hT' := evtTime_of (List.getElem?_eq_getElem hil)
    rcases hk with hk | ⟨hk, hp⟩
    · change r.2.events[i].time < T + d at hk; rw [← hT'] at hk; linarith
    · revert hp
      cases hev : r.2.events[i] with
      | restart w t =>
        have hy : w = y := by
          have := hne; simp [eventLog, List.getElem?_eq_getElem hil, hev] at this
          exact this.1.symm
        subst hy
        exact absurd (by rw [List.getElem?_eq_getElem hil, hev]) (hnr t)
      | tick w t => simp [Event.phase]
      | deliver w o t => simp [Event.phase]
  have hRj : RestartAt r y j := (atCut_succ_restart (r := r) y hj).2.1
  have := hrs j hji hRj
  rw [evtTime_of hj] at this
  change T + d < T at this
  have : (0 : Time) ≤ d := by positivity
  linarith

end Run

end Family

open Family in
/-- **A pooled HEAD was admitted, or emitted, by the node at its stamp.** Every entry `(a, u)` of
`y`'s HEAD pool at cut `i` was sent or admitted by `y` at an event `j < i` at time `u`. -/
theorem pool_head_admitted {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {a : HeadVote (Fintype.card V)} {u : Time} (h : (a, u) ∈ (Reads.atCut r y i).node.ac.heads) :
    ∃ j < i, SendOrAdmitAt r y j (.head a) ∧ evtTime r j = u := by
  induction i with
  | zero => cases h
  | succ i ih =>
    by_cases hi : (a, u) ∈ (Reads.atCut r y i).node.ac.heads
    · obtain ⟨j, hj, hs⟩ := ih hi
      exact ⟨j, by omega, hs⟩
    · obtain ⟨hs, hu⟩ := admitted_event hv y i h hi
      exact ⟨i, by omega, hs, hu.symm⟩

open Family Model in
/-- `head_held_before_freeze` for a sender or admitter at any time, with the relay row's start
`max τ g` in place of `τ`: an admission before the GST relays from the GST. -/
theorem head_held_before_freeze_of_max {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {x : V} {i : Nat} {a : HeadVote (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hs : SendOrAdmitAt r x i (.head a))
    (hτ : max (evtTime r i) g < 4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC)
    {y : V} {k : Nat} (hy : r.2.point.HonestAt y (evtTime r k)) (hc : IsCall r y k)
    (hz : evtTime r k ≤ z)
    (hd : deadline r y k (max (evtTime r i) g) r.1.ΔAC ≤ 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC)
    (hf : 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC ≤ evtTime r k)
    (hrs : ∀ j ≤ k, RestartAt r y j → evtTime r j ≤ 4 * r.1.ΔAC * a.slot) :
    let H := (Reads.atCut r y k).node.ac.heads
    (∃ u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC, (a, u) ∈ H) ∨
      ∃ a₁ a₂ : HeadVote (Fintype.card V), a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧
        a₁.signer = a.signer ∧ a₂.signer = a.signer ∧ a₁.slot = a.slot ∧ a₂.slot = a.slot ∧
        (∃ u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC, (a₁, u) ∈ H) ∧
        ∃ u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC, (a₂, u) ∈ H := by
  intro H
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hkl : k < r.2.events.length := hc.1
  obtain ⟨k', hk'k, hcase, hlt⟩ := hnet.message x i (.head a) hx hs y k hy hc hz
    (hd.trans hf)
  have hdl := deadline_le (r := r) (y := y) (k := k') (τ := max (evtTime r i) g) (δ := r.1.ΔAC)
    (fun j hj hR => hrs j (hj.trans hk'k) hR)
  have hk'S : evtTime r k' < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC := by
    have h1 : max (max (evtTime r i) g) (4 * r.1.ΔAC * a.slot) <
        4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC :=
      max_lt hτ (by linarith)
    linarith
  have hk'lt : k' < k := by
    rcases Nat.lt_or_eq_of_le hk'k with h | rfl
    · exact h
    · exact absurd (lt_of_lt_of_le hk'S hf) (lt_irrefl _)
  have hk'l : k' < r.2.events.length := by omega
  -- the ballot is pooled or capped at a cut `j₀ ∈ [k', k]`, stamped by event `k'`
  obtain ⟨j₀, hj₀k, hIn⟩ : ∃ j₀ ≤ k, AC.HeadIn a (evtTime r k') (Reads.atCut r y j₀).node.ac := by
    rcases hcase with ⟨ℓ, ⟨-, e, he, hecut⟩, hℓ⟩ | hhold
    · have hE : HeadEntry a e := ⟨ℓ, hecut, hℓ⟩
      obtain ⟨t, hev⟩ : Sends r y k' := by
        cases hev : r.2.events[k']? with
        | none =>
          obtain ⟨-, h2⟩ := atCut_succ_other (r := r) y (i := k') (fun ev h => by simp [hev] at h)
          rw [h2] at he; cases he
        | some ev =>
          by_cases hn : ev.node = y
          · cases ev with
            | tick w t =>
              have hn' : w = y := hn
              rw [hn'] at hev
              exact ⟨t, Or.inl hev⟩
            | deliver w o t =>
              have hn' : w = y := hn
              rw [hn'] at hev
              exact ⟨t, Or.inr ⟨o, hev⟩⟩
            | restart w t =>
              have hn' : w = y := hn
              rw [hn'] at hev
              exact absurd hE (((atCut_succ_restart (r := r) y hev).2.2 e he).head a)
          · obtain ⟨-, h2⟩ := atCut_succ_other (r := r) y (i := k')
              (fun ev' h => by rw [hev] at h; cases h; exact hn)
            rw [h2] at he; cases he
      have ht : evtTime r k' = t := by
        rcases hev with hev | ⟨o, hev⟩ <;> exact evtTime_of hev
      have ht0 : 0 ≤ t := ht ▸ (evtTime_of (List.getElem?_eq_getElem hk'l)).symm ▸
        (hv.in_horizon _ (List.getElem_mem hk'l)).1
      have hP := poolInv hv y k'
      have hb := bound_atCut hv y hk'l hP
      rw [ht] at hb
      have hwin : (params (Reads.atCut r y k')).slot t ≤ a.slot + 1 := by
        by_contra hc
        have h1 := (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r y k')) ht0
          ((a.slot : Int) + 1)).2 (by omega)
        have h2 : (4 * r.1.ΔAC * ((a.slot : Int) + 1) : Int) ≤ t := h1
        have h3 : (4 * r.1.ΔAC * ((a.slot : Int) + 1) : Int) =
            4 * r.1.ΔAC * a.slot + 4 * r.1.ΔAC := by ring
        rw [ht] at hk'S
        linarith
      exact ⟨k' + 1, hk'lt, ht ▸ (HeadFrame.event y ht0 hev).hit hb hP.1 a hwin e he hE⟩
    · obtain ⟨u, hu⟩ : ∃ u, (a, u) ∈ (Reads.atCut r y k').node.ac.heads := hhold
      obtain ⟨e, he, -, hue⟩ := (poolInv hv y k').2.2 _ hu
      exact ⟨k', hk'k, Or.inl ⟨u, hue.trans (evtTime_mono hv he.le hk'l), hu⟩⟩
  -- a ballot of slot `s` pooled at `j₀`, stamped by a tick or delivery of `y` before `j₀`
  obtain ⟨x₀, hx₀, hx₀s⟩ : ∃ x₀ ∈ (Reads.atCut r y j₀).node.ac.heads, x₀.1.slot = a.slot := by
    rcases hIn with ⟨u, -, hm⟩ | ⟨a₁, -, -, -, -, -, -, h₁, -, ⟨u₁, -, hm₁⟩, -⟩
    · exact ⟨_, hm, rfl⟩
    · exact ⟨_, hm₁, h₁⟩
  have hP₀ := poolInv hv y j₀
  obtain ⟨hx₀n, hx₀l⟩ := hP₀.2.1 x₀ hx₀
  obtain ⟨e, hej, ⟨te, hse⟩, hxe⟩ := hP₀.2.2 x₀ hx₀
  have hSx : (4 * r.1.ΔAC * a.slot : Int) ≤ x₀.2 :=
    (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r y j₀)) hx₀n a.slot).2
      (by rw [← hx₀s]; exact_mod_cast hx₀l)
  -- so `y` did not restart in `[j₀, k)`
  have hno : ∀ j, j₀ ≤ j → j < k → ∀ w, r.2.events[j]? ≠ some (.restart y w) := by
    intro j h1 h2 w hj
    have hjt := hrs j h2.le (atCut_succ_restart (r := r) y hj).2.1
    have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hj).1
    have hel : e < j := lt_of_lt_of_le hej h1
    have hk := List.pairwise_iff_getElem.mp hv.sorted e j (by omega) hjl hel
    have hej' := (List.getElem?_eq_some_iff.mp hj).2
    have hee : ∃ ev, r.2.events[e]? = some ev ∧ ev.phase ≠ 0 := by
      rcases hse with h | ⟨o, h⟩
      · exact ⟨_, h, by simp [Event.phase]⟩
      · exact ⟨_, h, by simp [Event.phase]⟩
    obtain ⟨ev, hev, hph⟩ := hee
    rw [(List.getElem?_eq_some_iff.mp hev).2, hej'] at hk
    have hte : evtTime r e = ev.time := evtTime_of hev
    have htj : evtTime r j = w := evtTime_of hj
    rw [hte] at hxe
    rw [htj] at hjt
    rcases hk with hk | ⟨hk, hk'⟩
    · change ev.time < w at hk
      linarith
    · simp [Event.phase] at hk'
      exact hph hk'
  have hgrow := heads_persist hv y hj₀k hno
  rcases hIn with ⟨u, hu, hm⟩ | ⟨a₁, a₂, h1, h2, h3, h4, h5, h6, h7, ⟨u₁, hu₁, hm₁⟩, u₂, hu₂, hm₂⟩
  · exact Or.inl ⟨u, lt_of_le_of_lt hu hk'S, hgrow _ hm⟩
  · exact Or.inr ⟨a₁, a₂, h1, h2, h3, h4, h5, h6, h7, ⟨u₁, lt_of_le_of_lt hu₁ hk'S, hgrow _ hm₁⟩,
      u₂, lt_of_le_of_lt hu₂ hk'S, hgrow _ hm₂⟩

open Family Model in
/-- **A HEAD ballot is held before the next slot's freeze.** Let an honest `x` send or admit,
after the GST `g` and before `ts(s) + 2Δ`, a HEAD ballot `a` of slot `s`. At an honest call of `y`
whose relay deadline for it, and the freeze `ts(s) + 3Δ` of slot `s + 1`, are not after the call,
and with `y` not restarted after `ts(s)` (stock Goldilocks' `joined`), `y`'s pool before the call
holds `a`, or two other slot-`s` ballots of its signer (the pool's equivocation cap), stamped
before the freeze. -/
theorem head_held_before_freeze {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {x : V} {i : Nat} {a : HeadVote (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hs : SendOrAdmitAt r x i (.head a))
    (hg : g ≤ evtTime r i) (hτ : evtTime r i < 4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC)
    {y : V} {k : Nat} (hy : r.2.point.HonestAt y (evtTime r k)) (hc : IsCall r y k)
    (hz : evtTime r k ≤ z)
    (hd : deadline r y k (evtTime r i) r.1.ΔAC ≤ 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC)
    (hf : 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC ≤ evtTime r k)
    (hrs : ∀ j ≤ k, RestartAt r y j → evtTime r j ≤ 4 * r.1.ΔAC * a.slot) :
    let H := (Reads.atCut r y k).node.ac.heads
    (∃ u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC, (a, u) ∈ H) ∨
      ∃ a₁ a₂ : HeadVote (Fintype.card V), a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧
        a₁.signer = a.signer ∧ a₂.signer = a.signer ∧ a₁.slot = a.slot ∧ a₂.slot = a.slot ∧
        (∃ u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC, (a₁, u) ∈ H) ∧
        ∃ u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC, (a₂, u) ∈ H := by
  have hmax : max (evtTime r i) g = evtTime r i := max_eq_left hg
  exact head_held_before_freeze_of_max hv hnet hx hs (by rw [hmax]; exact hτ) hy hc hz
    (by rw [hmax]; exact hd) hf hrs

open Family in
/-- **A block is accepted before the next slot's freeze.** Let an honest `x` accept, or propose,
after the GST `g` and before `ts(s) + 2Δ`, a block `B` above `y`'s finalized tip in the honest
blocks. At an honest call of `y` whose relay deadline for it, and the freeze `ts(s) + 3Δ` of slot
`s + 1`, are not after the call, and with `y` not restarted after `ts(s)`, `y` accepted `B` at an
earlier event before the freeze. -/
theorem block_accepted_before_freeze {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} {g z : Time} (hnet : NetService r g z) {s : Nat} {x : V}
    {i : Nat} {B : Beacon (Fintype.card V)} (hx : r.2.point.HonestAt x (evtTime r i))
    (hb : AcceptAt r x i B ∨ OwnBlockAt r x i B) (hg : g ≤ evtTime r i)
    (hτ : evtTime r i < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC)
    {y : V} {k : Nat} (hy : r.2.point.HonestAt y (evtTime r k)) (hc : IsCall r y k)
    (hz : evtTime r k ≤ z)
    (hd : deadline r y k (evtTime r i) r.1.ΔAC ≤ 4 * r.1.ΔAC * s + 3 * r.1.ΔAC)
    (hf : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ evtTime r k)
    (hrs : ∀ j ≤ k, RestartAt r y j → evtTime r j ≤ 4 * r.1.ΔAC * s)
    (ha : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y k).node.fg.F B) :
    ∃ k' < k, AcceptAt r y k' B ∧ evtTime r k' < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hmax : max (evtTime r i) g = evtTime r i := max_eq_left hg
  obtain ⟨k', hk'k, hacc, hlt⟩ := hnet.block x i B hx hb y k hy hc hz
    (by rw [hmax]; exact hd.trans hf) ha
  rw [hmax] at hlt
  have hdl := deadline_le (r := r) (y := y) (k := k') (τ := evtTime r i) (δ := r.1.ΔAC)
    (fun j hj hR => hrs j (hj.trans hk'k) hR)
  have hk'S : evtTime r k' < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
    have h1 : max (evtTime r i) (4 * r.1.ΔAC * s) < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC :=
      max_lt hτ (by linarith)
    linarith
  refine ⟨k', ?_, hacc, hk'S⟩
  rcases Nat.lt_or_eq_of_le hk'k with h | rfl
  · exact h
  · exact absurd (lt_of_lt_of_le hk'S hf) (lt_irrefl _)

open Family in
/-- **An envelope is held by a time `T`.** Let an honest `x` send or admit the envelope `P` after
the GST `g`. At an honest call of `y` whose relay deadline for it is at most `T`, itself not after
the call, `y` holds `P` before the call, stamped before `T`. Envelopes survive restarts, so unlike
`head_held_before_freeze` no restart premise is needed; `T = ts(s) + 3Δ` is the freeze of slot
`s + 1`. -/
theorem envelope_held_before_of_max {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {x : V} {i : Nat} {P : Envelope (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hs : SendOrAdmitAt r x i (.envelope P))
    {y : V} {k : Nat} (hy : r.2.point.HonestAt y (evtTime r k))
    (hc : IsCall r y k) (hz : evtTime r k ≤ z) {T : Time}
    (hd : deadline r y k (max (evtTime r i) g) r.1.ΔAC ≤ T) (hf : T ≤ evtTime r k) :
    ∃ u < T, (P, u) ∈ (Reads.atCut r y k).node.ac.envelopes := by
  have hkl : k < r.2.events.length := hc.1
  obtain ⟨k', hk'k, hcase, hlt⟩ := hnet.message x i (.envelope P) hx hs y k hy hc hz
    (hd.trans hf)
  have hk'T : evtTime r k' < T :=
    lt_of_lt_of_le hlt ((deadline_mono hv hk'k _ _).trans hd)
  have hk'lt : k' < k := by
    rcases Nat.lt_or_eq_of_le hk'k with h | rfl
    · exact h
    · exact absurd (lt_of_lt_of_le hk'T hf) (lt_irrefl _)
  have hk'l : k' < r.2.events.length := by omega
  -- `P` is held at a cut `j₀ ≤ k' + 1`
  obtain ⟨j₀, hj₀, u, hu⟩ : ∃ j₀ ≤ k' + 1, ∃ u,
      (P, u) ∈ (Reads.atCut r y j₀).node.ac.envelopes := by
    rcases hcase with ⟨ℓ, ⟨-, e, he, hecut⟩, hℓ⟩ | hhold
    · have hE : EnvEntry P e := ⟨ℓ, hecut, hℓ⟩
      obtain ⟨t, hev⟩ := sends_of_entry he (fun h => h.env P hE)
      have ht0 : 0 ≤ t := by
        rcases hev with hev | ⟨o, hev⟩ <;>
          exact (hv.in_horizon _ (List.mem_of_getElem? hev)).1
      exact ⟨k' + 1, le_rfl, (HeadFrame.event y ht0 hev).ehit P e he hE⟩
    · obtain ⟨u, hu⟩ : ∃ u, (P, u) ∈ (Reads.atCut r y k').node.ac.envelopes := hhold
      exact ⟨k', Nat.le_succ k', u, hu⟩
  have hm := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  obtain ⟨i₀, hi₀, hcut, -⟩ := envelope_receipt_cut r.2 hv y (by omega) hu
  have hu' : u ≤ evtTime r k' := by
    have hcut' : r.2.cutTime i₀ = u := hcut
    rw [← hcut']
    have hk1 : k' + 1 ≤ r.2.events.length := by omega
    exact hm.cutTime_mono i₀ (k' + 1) (hi₀.trans hj₀) hk1
  exact ⟨u, lt_of_le_of_lt hu' hk'T,
    envelope_mono r.2 hv y (hj₀.trans (by omega)) hkl.le hu⟩

/-- `envelope_held_before_of_max` for a send or admission after the GST. -/
theorem envelope_held_before {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {x : V} {i : Nat} {P : Envelope (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hs : SendOrAdmitAt r x i (.envelope P))
    (hg : g ≤ evtTime r i) {y : V} {k : Nat} (hy : r.2.point.HonestAt y (evtTime r k))
    (hc : IsCall r y k) (hz : evtTime r k ≤ z) {T : Time}
    (hd : deadline r y k (evtTime r i) r.1.ΔAC ≤ T) (hf : T ≤ evtTime r k) :
    ∃ u < T, (P, u) ∈ (Reads.atCut r y k).node.ac.envelopes :=
  envelope_held_before_of_max hv hnet hx hs hy hc hz (by rw [max_eq_left hg]; exact hd) hf

open Family in
/-- **An envelope and its payload's sample are held before the freeze.** Under
`envelope_held_before`'s premises with relay bound `D`, let the envelope bind `B`, whose payload
is available at `t`, and let `y` be honest and awake on `[w, ts(s) + 3Δ]` with
`max (max t w) D + Δ ≤ ts(s) + 3Δ ≤ horizon`. Then at a cut of `y` before `ts(s) + 3Δ`, `y`
holds `P`, first received at `e₀ < D`, and a sample of `B`'s payload. This combines the relay
with `sample_before_max` (ServiceR's third clause); stock Goldilocks has no payload, so no
analogue. -/
theorem envelope_sampled_before_freeze {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {avail : PayloadId → Time → Prop} (hS : ServiceR r avail)
    {x : V} {i : Nat} {P : Envelope (Fintype.card V)} {B : Beacon (Fintype.card V)}
    (hP : P.Binds B id) (hx : r.2.point.HonestAt x (evtTime r i))
    (hs : SendOrAdmitAt r x i (.envelope P)) (hg : g ≤ evtTime r i) {y : V} {k : Nat}
    (hy : r.2.point.HonestAt y (evtTime r k)) (hc : IsCall r y k) (hz : evtTime r k ≤ z)
    {D : Time} (hd : deadline r y k (evtTime r i) r.1.ΔAC ≤ D) (hf : D ≤ evtTime r k)
    {t w : Time} (ht : avail (payloadId B) t) (hw : 0 ≤ w)
    (hD : max (max t w) D + r.1.ΔAC ≤ 4 * r.1.ΔAC * P.slot + 3 * r.1.ΔAC)
    (hH : 4 * r.1.ΔAC * P.slot + 3 * r.1.ΔAC ≤ r.2.horizon)
    (hHon : r.2.point.HonestAt y (4 * r.1.ΔAC * P.slot + 3 * r.1.ΔAC))
    (hAwake : r.2.point.AwakeOnClosed y w (4 * r.1.ΔAC * P.slot + 3 * r.1.ΔAC)) :
    ∃ j ≤ r.2.events.length, r.2.cutTime j < 4 * r.1.ΔAC * P.slot + 3 * r.1.ΔAC ∧
      (∃ e₀ < D, (P, e₀) ∈ (Reads.atCut r y j).node.ac.envelopes) ∧
      ∃ receipt ≤ r.2.cutTime j,
        (payloadId B, receipt) ∈ Reads.samples (Reads.atCut r y j).node.ac := by
  obtain ⟨u, huD, hu⟩ := envelope_held_before hv hnet hx hs hg hy hc hz hd hf
  -- the first stamp `e₀` of `P` at `y`'s final cut
  have hkl : k < r.2.events.length := hc.1
  let Lf := (Reads.atCut r y r.2.events.length).node.ac.envelopes
  have huf : (P, u) ∈ Lf := envelope_mono r.2 hv y hkl.le le_rfl hu
  let Fs := Lf.toFinset.filter (fun q : Envelope (Fintype.card V) × Time => q.1 = P)
  obtain ⟨q, hq, hmin⟩ := Fs.exists_min_image Prod.snd
    ⟨(P, u), Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr huf, rfl⟩⟩
  obtain ⟨hqL, hqP⟩ := Finset.mem_filter.mp hq
  obtain ⟨P', e₀⟩ := q
  simp only at hqP
  subst hqP
  have hheld : (P', e₀) ∈ Lf := List.mem_toFinset.mp hqL
  have hfirst : ∀ τ, (P', τ) ∈ Lf → e₀ ≤ τ := fun τ hτ =>
    hmin (P', τ) (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hτ, rfl⟩)
  have he₀ : e₀ < D := lt_of_le_of_lt (hfirst u huf) huD
  have hle : max (max t w) e₀ + r.1.ΔAC ≤ 4 * r.1.ΔAC * P'.slot + 3 * r.1.ΔAC := by
    have := max_le_max (le_refl (max t w)) he₀.le
    linarith
  obtain ⟨j, hj, -, hjlt, hjP, hsam⟩ := sample_before_max hS hP ht hw hheld hfirst
    (hle.trans hH) (fun hf' => hHon (r.2.point.faultyAt_mono hle hf'))
    (fun τ h₁ h₂ => hAwake τ h₁ (h₂.trans hle))
  exact ⟨j, hj, lt_of_lt_of_le hjlt hle, ⟨e₀, he₀, hjP⟩, hsam⟩
open Family in
/-- **A cast is a send at a time in its slot's voting window.** An emitted HEAD `a` in a tally
of `v` at event `j` is sent by `v` at `j`, at the tally's time, which lies in
`[ts(a.slot), ts(a.slot) + Δ]`. -/
theorem head_cast_sends {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) :
    SendOrAdmitAt r v j (.head a) ∧ evtTime r j = q.time ∧
      4 * r.1.ΔAC * a.slot ≤ evtTime r j ∧ evtTime r j ≤ 4 * r.1.ΔAC * a.slot + r.1.ΔAC := by
  obtain ⟨e, he, het⟩ := cast_event r hv hq ha
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have ht : evtTime r j = q.time := (evtTime_of he).trans het
  obtain ⟨⟨c, hc, ℓ, hℓ, em, hem, hm⟩, -⟩ := mem_talliesAt hv hq ha
  obtain ⟨A, -, hs, hd, -⟩ := walkInput_of_head_cast r hv hq ha
  have h0 : 0 ≤ q.time := het ▸ (hv.in_horizon e (List.mem_of_getElem? he)).1
  have hts := (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r v j)) h0
    ((params (Reads.atCut r v j)).slot q.time)).2 le_rfl
  rw [← hs] at hts hd
  refine ⟨⟨trivial, hjl, c, hc, ℓ, hℓ, Or.inl ⟨em, hem, hm⟩⟩, ht, ?_, ?_⟩
  · rw [ht]; exact hts
  · rw [ht]; exact hd

open Family in
/-- **A caster did not restart after the previous slot started.** With an emitted HEAD `a` in
a tally of `v` at event `j`, every restart of `v` up to `j` is at or before `ts(a.slot − 1)`
(the cast's `joined`). -/
theorem head_cast_restarts {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) :
    ∀ j' ≤ j, RestartAt r v j' → evtTime r j' ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) := by
  intro j' hj' hR
  obtain ⟨w, hw⟩ := restart_event hv hR
  have hne : j' ≠ j := by
    rintro rfl
    obtain ⟨qs, hqs, -⟩ := tallies_event hv v j'
    have := atCut_succ_restart_tallies v hw
    have hqs' : qs = [] := by
      rw [this] at hqs
      have := congrArg List.length hqs
      simp only [List.length_append] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    simp only [Reads.talliesAt, hqs, hqs', List.nil_append, Nat.sub_self, List.take_zero,
      List.reverse_nil] at hq
    cases hq
  have hle := restart_le_atCut r hv v (lt_of_le_of_ne hj' hne) hw
  have hj := (mem_talliesAt hv hq ha).2.1
  obtain ⟨A, -, hs, -⟩ := walkInput_of_head_cast r hv hq ha
  unfold AC.joined at hj
  rw [← hs] at hj
  have hw' := WithBot.coe_le_coe.mp (hle.trans hj)
  rw [evtTime_of hw]
  refine hw'.trans ?_
  change 4 * r.1.ΔAC * ((a.slot : Int) - 1) ≤ 4 * r.1.ΔAC * ((a.slot - 1 : Nat) : Int)
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have : ((a.slot : Int) - 1) ≤ ((a.slot - 1 : Nat) : Int) := by omega
  nlinarith

open Family in
/-- **The previous slot's honest ballots are held at a cast.** Let `v` cast a HEAD `a` of slot
`s + 1 ≥ 1` at event `j`, honestly, with the GST `g` at or before `ts(s)` and `j` before `z`.
Then at the cut before `j`, `v` holds every honest slot-`s` cast, stamped before the freeze
`ts(s) + 3Δ`, or two other slot-`s` ballots of its signer so stamped. This discharges the head
relay from `NetService` (`head_held_before_freeze` with `head_cast_sends` and
`head_cast_restarts`). -/
theorem heads_relayed_at_cast {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hav : r.2.point.HonestAt v q.time) (h1 : 1 ≤ a.slot)
    (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat)) (hz : evtTime r j ≤ z) :
    ∀ (x : V) (c : HeadVote (Fintype.card V)) (jc : Nat) (qc : Tally (Fintype.card V)),
      qc ∈ Reads.talliesAt r x jc → qc.emittedHead = some c → r.2.point.HonestAt x qc.time →
      c.slot = a.slot - 1 →
      let H := (Reads.atCut r v j).node.ac.heads
      let F := 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC
      (∃ u, u < F ∧ (c, u) ∈ H) ∨
      ∃ c₁ c₂ : HeadVote (Fintype.card V), c₁ ≠ c₂ ∧ c₁ ≠ c ∧ c₂ ≠ c ∧
        c₁.signer = c.signer ∧ c₂.signer = c.signer ∧ c₁.slot = a.slot - 1 ∧
        c₂.slot = a.slot - 1 ∧ (∃ u, u < F ∧ (c₁, u) ∈ H) ∧ ∃ u, u < F ∧ (c₂, u) ∈ H := by
  intro x c jc qc hqc hc hxc hcs
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨hsa, hta, hla, -⟩ := head_cast_sends hv hq ha
  obtain ⟨hsc, htc, hlc, hrc⟩ := head_cast_sends hv hqc hc
  have hrs := head_cast_restarts hv hq ha
  rw [hcs] at hlc hrc
  have hS : (4 * r.1.ΔAC * a.slot : Time) = 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 4 * r.1.ΔAC := by
    have : (a.slot : Time) = ((a.slot - 1 : Nat) : Time) + 1 := by
      have : a.slot = (a.slot - 1) + 1 := by omega
      conv_lhs => rw [this]
      push_cast; ring
    rw [this]; ring
  have hcall : IsCall r v j := by
    obtain ⟨-, hjl, e, he, -⟩ := hsa
    exact ⟨hjl, List.ne_nil_of_mem he⟩
  have hd := deadline_le (r := r) (y := v) (k := j) (τ := evtTime r jc) (δ := r.1.ΔAC) hrs
  have hm : max (evtTime r jc) (4 * r.1.ΔAC * (a.slot - 1 : Nat)) ≤
      4 * r.1.ΔAC * (a.slot - 1 : Nat) + r.1.ΔAC := max_le hrc (by linarith)
  have key := head_held_before_freeze (a := c) hv hnet (htc ▸ hxc) hsc (hg.trans (hcs ▸ hlc))
    (by rw [hcs]; linarith) (hta ▸ hav) hcall hz
    (by rw [hcs]; linarith) (by rw [hcs]; linarith)
    (fun j' hj' hR => hcs ▸ hrs j' hj' hR)
  simp only [hcs] at key
  exact key
open Family in
/-- The reader half of the regular-read relay: a slot-`s` HEAD `a` sent or admitted by an honest
`x` at an event before `ts(s) + 2Δ` is held, or equivocated, by an honest regular read of slot
`s` within the service horizon. -/
private theorem regular_read_holds {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {x : V} {j : Nat} {a : HeadVote (Fintype.card V)} {s : Nat}
    (hx : r.2.point.HonestAt x (evtTime r j)) (hsj : SendOrAdmitAt r x j (.head a))
    (hu : evtTime r j < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC) (has : a.slot = s) {v₂ : V} {i₂ : Nat}
    {q₂ : Tally (Fintype.card V)} (hq₂ : q₂ ∈ Reads.talliesAt r v₂ i₂) (hk₂ : q₂.kind = .regular)
    (hs₂ : q₂.slot = s) (hh₂ : r.2.point.HonestAt v₂ (r.2.cutTime (i₂ + 1)))
    (hg : g ≤ 4 * r.1.ΔAC * s)
    (hz : r.2.cutTime (i₂ + 1) ≤ z ∨ 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z) :
    a ∈ q₂.heads.held ∨ ∃ a₁ ∈ q₂.heads.held, ∃ a₂ ∈ q₂.heads.held,
      a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧ a₁.signer = a.signer ∧ a₂.signer = a.signer ∧
      a₁.slot = a.slot ∧ a₂.slot = a.slot := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  -- the reader: its tick at `ts(s) + 6Δ`, joined
  obtain ⟨hl₂, hne₂, hnr₂, hqt₂, A₂, hR₂, hA₂L, -, hA₂r⟩ := regular_event hv v₂ hq₂ hk₂
  obtain ⟨htime, hjoin, hheld, -⟩ := hR₂
  rw [hs₂] at htime
  have hc : IsCall r v₂ i₂ := ⟨hl₂, hne₂⟩
  have hS6 : (4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC : Time) =
      4 * r.1.ΔAC * s + 6 * r.1.ΔAC := by push_cast; ring
  have hf : 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC ≤ evtTime r i₂ := by
    rw [has]
    have : q₂.time ≤ evtTime r i₂ := hqt₂
    have h' : q₂.time = 4 * r.1.ΔAC * s + 6 * r.1.ΔAC := htime.trans hS6
    linarith
  -- no restart of `v₂` after `ts(s)`
  have hrs : ∀ j' ≤ i₂, RestartAt r v₂ j' → evtTime r j' ≤ 4 * r.1.ΔAC * a.slot := by
    intro j' hj' hR
    obtain ⟨w, hw⟩ := restart_event hv hR
    have hne : j' ≠ i₂ := by rintro rfl; exact hnr₂ w hw
    have hle := restart_le_atCut r hv v₂ (lt_of_le_of_ne hj' hne) hw
    rw [← hA₂r] at hle
    unfold AC.joined at hjoin
    have hsl : (params (Reads.atCut r v₂ i₂)).slot q₂.time = s + 1 := by
      refine ProtocolBlocks.slot_of_mem _ (s + 1) ?_ ?_
      · change 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) ≤ q₂.time
        rw [htime]; change _ ≤ 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) + 2 * r.1.ΔAC; linarith
      · change q₂.time < 4 * r.1.ΔAC * ((s + 1 + 1 : Nat) : Int)
        rw [htime]; change 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) + 2 * r.1.ΔAC < _
        push_cast; linarith
    rw [hsl] at hjoin
    have hw' := WithBot.coe_le_coe.mp (hle.trans hjoin)
    rw [evtTime_of hw, has]
    refine hw'.trans (le_of_eq ?_)
    change 4 * r.1.ΔAC * (((s + 1 : Nat) : Int) - 1) = 4 * r.1.ΔAC * (s : Int)
    push_cast; ring
  have hτ : max (evtTime r j) g < 4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC := by
    rw [has]; exact max_lt hu (by linarith)
  have hd : deadline r v₂ i₂ (max (evtTime r j) g) r.1.ΔAC ≤
      4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC := by
    have h1 := deadline_le (r := r) (y := v₂) (k := i₂) (τ := max (evtTime r j) g)
      (δ := r.1.ΔAC) hrs
    have h2 : max (max (evtTime r j) g) (4 * r.1.ΔAC * a.slot) <
        4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC := max_lt hτ (by linarith)
    linarith
  have hy : r.2.point.HonestAt v₂ (evtTime r i₂) := hh₂
  have key : (∃ u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC,
        (a, u) ∈ (Reads.atCut r v₂ i₂).node.ac.heads) ∨
      ∃ a₁ a₂ : HeadVote (Fintype.card V), a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧
        a₁.signer = a.signer ∧ a₂.signer = a.signer ∧ a₁.slot = a.slot ∧ a₂.slot = a.slot ∧
        (∃ u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC,
          (a₁, u) ∈ (Reads.atCut r v₂ i₂).node.ac.heads) ∧
        ∃ u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC,
          (a₂, u) ∈ (Reads.atCut r v₂ i₂).node.ac.heads := by
    rcases hz with hz | hdz
    · exact head_held_before_freeze_of_max hv hnet hx hsj hτ hy hc hz hd hf hrs
    -- the reader's tick at the freeze, within the service horizon; its pool persists to the read
    have hT0 : 0 ≤ 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC := by positivity
    obtain ⟨k, hk⟩ := tick_before hv hc (fun w => hnr₂ w) hT0 hf hy
      (fun j' hj' hR => lt_of_le_of_lt (hrs j' hj' hR) (by linarith))
    have hkt : evtTime r k = 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC := evtTime_of hk
    have hkl : k < r.2.events.length := (List.getElem?_eq_some_iff.mp hk).1
    have hki : k < i₂ := by
      by_contra hn
      have h1 := evtTime_mono hv (not_lt.mp hn) hkl
      have h2 : q₂.time ≤ evtTime r i₂ := hqt₂
      have h3 : q₂.time = 4 * r.1.ΔAC * s + 6 * r.1.ΔAC := htime.trans hS6
      rw [hkt, has] at h1
      linarith
    have hyk : r.2.point.HonestAt v₂ (evtTime r k) :=
      fun hf' => hy (r.2.point.faultyAt_mono (evtTime_mono hv hki.le hl₂) hf')
    have hdk : deadline r v₂ k (max (evtTime r j) g) r.1.ΔAC ≤
        4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC := by
      have h1 := deadline_le (r := r) (y := v₂) (k := k) (τ := max (evtTime r j) g)
        (δ := r.1.ΔAC) (fun j' hj' hR => hrs j' (hj'.trans hki.le) hR)
      have h2 : max (max (evtTime r j) g) (4 * r.1.ΔAC * a.slot) <
          4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC := max_lt hτ (by linarith)
      linarith
    have hpers := heads_persist hv v₂ hki.le fun j' h1 h2 w hw => by
      have hR := hrs j' (by omega) (atCut_succ_restart (r := r) v₂ hw).2.1
      have hm := evtTime_mono hv h1 (by omega : j' < r.2.events.length)
      linarith
    rcases head_held_before_freeze_of_max hv hnet hx hsj hτ hyk (tick_isCall hv hk)
        (by rw [hkt, has]; exact hdz) hdk hkt.ge
        (fun j' hj' hR => hrs j' (hj'.trans hki.le) hR) with
      ⟨u, hu, hm⟩ | ⟨a₁, a₂, h12, h1, h2, hs1, hs2, hl1, hl2, ⟨u₁, hu₁, hm₁⟩, u₂, hu₂, hm₂⟩
    · exact Or.inl ⟨u, hu, hpers _ hm⟩
    · exact Or.inr ⟨a₁, a₂, h12, h1, h2, hs1, hs2, hl1, hl2, ⟨u₁, hu₁, hpers _ hm₁⟩, u₂, hu₂,
        hpers _ hm₂⟩
  have inHeld : ∀ c : HeadVote (Fintype.card V), c.slot = a.slot →
      (∃ u, u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC ∧
        (c, u) ∈ (Reads.atCut r v₂ i₂).node.ac.heads) → c ∈ q₂.heads.held := by
    rintro c hcs ⟨u', -, hu'⟩
    exact hheld c u' (hA₂L _ hu') (hcs.trans (has.trans hs₂.symm))
  rcases key with ⟨u', hu', hm⟩ | ⟨a₁, a₂, h12, h1, h2, hs1, hs2, hl1, hl2, hm1, hm2⟩
  · exact Or.inl (inHeld a rfl ⟨u', hu', hm⟩)
  · exact Or.inr ⟨a₁, inHeld a₁ hl1 hm1, a₂, inHeld a₂ hl2 hm2, h12, h1, h2, hs1, hs2, hl1, hl2⟩

open Family in
/-- **Regular reads of one slot hold each other's resolved support** (the refined lane's
`RegularRelayed r g z`, unfolded). Let honest `v₁` and `v₂` record regular tallies `q₁` and `q₂`
of slot `s` at events `i₁` and `i₂`, with the GST `g` at or before `ts(s)` and `i₂` within the
service horizon `z`. Then `q₂` holds every resolved supporter of `q₁`, or two other ballots of its
signer and slot. The supporter is in `v₁`'s pool stamped before the early cut `ts(s) + 2Δ`, so
`v₁` admitted or sent it then (`pool_head_admitted`); `v₂` reads at its tick at
`ts(s+1) + 2Δ = ts(s) + 6Δ`, joined, so not restarted after `ts(s)`; the relay is
`head_held_before_freeze_of_max`, into `v₂`'s pool before the read, which the read holds. -/
theorem regular_supporters_relayed {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {v₁ v₂ : V} {i₁ i₂ : Nat} {q₁ q₂ : Tally (Fintype.card V)}
    {s : Nat} (hq₁ : q₁ ∈ Reads.talliesAt r v₁ i₁) (hk₁ : q₁.kind = .regular)
    (hs₁ : q₁.slot = s) (hh₁ : r.2.point.HonestAt v₁ (r.2.cutTime (i₁ + 1)))
    (hq₂ : q₂ ∈ Reads.talliesAt r v₂ i₂) (hk₂ : q₂.kind = .regular) (hs₂ : q₂.slot = s)
    (hh₂ : r.2.point.HonestAt v₂ (r.2.cutTime (i₂ + 1))) (hg : g ≤ 4 * r.1.ΔAC * s)
    (hz : r.2.cutTime (i₂ + 1) ≤ z) :
    ∀ a ∈ q₁.heads.support, a ∈ q₂.heads.held ∨ ∃ a₁ ∈ q₂.heads.held, ∃ a₂ ∈ q₂.heads.held,
      a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧ a₁.signer = a.signer ∧ a₂.signer = a.signer ∧
      a₁.slot = a.slot ∧ a₂.slot = a.slot := by
  intro a ha
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  -- the supporter: admitted by `v₁` before `ts(s) + 2Δ`
  obtain ⟨hl₁, -, -, -, A₁, hR₁, -, hA₁, -⟩ := regular_event hv v₁ hq₁ hk₁
  obtain ⟨u, hu, hau, has⟩ := hR₁.2.2.2 a ha
  rw [hs₁] at hu has
  obtain ⟨j, hj, hsj, hju⟩ := pool_head_admitted hv (hA₁ _ hau)
  have hjt : evtTime r j ≤ evtTime r i₁ := evtTime_mono hv (by omega) hl₁
  have hx : r.2.point.HonestAt v₁ (evtTime r j) :=
    fun hf => hh₁ (r.2.point.faultyAt_mono hjt hf)
  exact regular_read_holds hv hnet hx hsj (by rw [hju]; exact hu) has hq₂ hk₂ hs₂ hh₂ hg
    (Or.inl hz)


open Family in
/-- `regular_supporters_relayed` with the reader's event unbounded: the service horizon `z`
need only cover the freeze `ts(s) + 3Δ`, at which the reader ticks before its read (it did not
restart after `ts(s)`, so it was awake, `tick_before`). -/
theorem regular_supporters_relayed' {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {v₁ v₂ : V} {i₁ i₂ : Nat} {q₁ q₂ : Tally (Fintype.card V)}
    {s : Nat} (hq₁ : q₁ ∈ Reads.talliesAt r v₁ i₁) (hk₁ : q₁.kind = .regular)
    (hs₁ : q₁.slot = s) (hh₁ : r.2.point.HonestAt v₁ (r.2.cutTime (i₁ + 1)))
    (hq₂ : q₂ ∈ Reads.talliesAt r v₂ i₂) (hk₂ : q₂.kind = .regular) (hs₂ : q₂.slot = s)
    (hh₂ : r.2.point.HonestAt v₂ (r.2.cutTime (i₂ + 1))) (hg : g ≤ 4 * r.1.ΔAC * s)
    (hdz : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z) :
    ∀ a ∈ q₁.heads.support, a ∈ q₂.heads.held ∨ ∃ a₁ ∈ q₂.heads.held, ∃ a₂ ∈ q₂.heads.held,
      a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧ a₁.signer = a.signer ∧ a₂.signer = a.signer ∧
      a₁.slot = a.slot ∧ a₂.slot = a.slot := by
  intro a ha
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  -- the supporter: admitted by `v₁` before `ts(s) + 2Δ`
  obtain ⟨hl₁, -, -, -, A₁, hR₁, -, hA₁, -⟩ := regular_event hv v₁ hq₁ hk₁
  obtain ⟨u, hu, hau, has⟩ := hR₁.2.2.2 a ha
  rw [hs₁] at hu has
  obtain ⟨j, hj, hsj, hju⟩ := pool_head_admitted hv (hA₁ _ hau)
  have hjt : evtTime r j ≤ evtTime r i₁ := evtTime_mono hv (by omega) hl₁
  have hx : r.2.point.HonestAt v₁ (evtTime r j) :=
    fun hf => hh₁ (r.2.point.faultyAt_mono hjt hf)
  exact regular_read_holds hv hnet hx hsj (by rw [hju]; exact hu) has hq₂ hk₂ hs₂ hh₂ hg
    (Or.inr hdz)

open Family in
/-- **A regular read holds an optimistic read's resolved support** of its slot (the refined lane's
`OptimisticRelayed r g z`, unfolded). An optimistic tally of slot `s` is recorded at an event
before `ts(s) + 2Δ` (`AC.OptTally`, `tally_frame_retained`), so each supporter in the reader's pool
was admitted by then (`pool_head_admitted`); the regular reader holds it as in
`regular_supporters_relayed`. -/
theorem optimistic_supporters_relayed {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {v₁ v₂ : V} {i₁ i₂ : Nat} {q₁ q₂ : Tally (Fintype.card V)}
    {s : Nat} (hl₁ : i₁ < r.2.events.length) (hh₁ : r.2.point.HonestAt v₁ (r.2.cutTime (i₁ + 1)))
    (hq₁ : q₁ ∈ Reads.talliesAt r v₁ i₁) (hk₁ : q₁.kind = .optimistic) (hs₁ : q₁.slot = s)
    (hq₂ : q₂ ∈ Reads.talliesAt r v₂ i₂) (hk₂ : q₂.kind = .regular) (hs₂ : q₂.slot = s)
    (hh₂ : r.2.point.HonestAt v₂ (r.2.cutTime (i₂ + 1))) (hg : g ≤ 4 * r.1.ΔAC * s)
    (hz : r.2.cutTime (i₂ + 1) ≤ z) :
    ∀ a ∈ q₁.heads.support, a ∈ q₂.heads.held ∨ ∃ a₁ ∈ q₂.heads.held, ∃ a₂ ∈ q₂.heads.held,
      a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧ a₁.signer = a.signer ∧ a₂.signer = a.signer ∧
      a₁.slot = a.slot ∧ a₂.slot = a.slot := by
  intro a ha
  obtain ⟨hsl, hlt, hsup⟩ := optimistic_event hv v₁ hq₁ hk₁
  obtain ⟨u, hau, has⟩ := hsup a ha
  rw [hs₁] at has hlt
  have hqt : q₁.time = evtTime r i₁ := (tally_frame_retained r.2 hv v₁ i₁ hl₁ q₁ hq₁).1
  -- the stamp is at most the read's event time
  obtain ⟨e, he, -, hue⟩ := (poolInv hv v₁ (i₁ + 1)).2.2 _ hau
  have hue' : u ≤ evtTime r i₁ := hue.trans (evtTime_mono hv (by omega) hl₁)
  obtain ⟨j, hj, hsj, hju⟩ := pool_head_admitted hv hau
  have hjt : evtTime r j ≤ evtTime r i₁ := evtTime_mono hv (by omega) hl₁
  have hx : r.2.point.HonestAt v₁ (evtTime r j) :=
    fun hf => hh₁ (r.2.point.faultyAt_mono hjt hf)
  have hu : evtTime r j < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC := by
    have h1 : q₁.time < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC := hlt
    rw [hju]; linarith
  exact regular_read_holds hv hnet hx hsj hu has hq₂ hk₂ hs₂ hh₂ hg (Or.inl hz)


open Family in
/-- `optimistic_supporters_relayed` with the reader's event unbounded: the service horizon `z`
need only cover the freeze `ts(s) + 3Δ`, at which the reader ticks before its read (it did not
restart after `ts(s)`, so it was awake, `tick_before`). -/
theorem optimistic_supporters_relayed' {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {v₁ v₂ : V} {i₁ i₂ : Nat} {q₁ q₂ : Tally (Fintype.card V)}
    {s : Nat} (hl₁ : i₁ < r.2.events.length) (hh₁ : r.2.point.HonestAt v₁ (r.2.cutTime (i₁ + 1)))
    (hq₁ : q₁ ∈ Reads.talliesAt r v₁ i₁) (hk₁ : q₁.kind = .optimistic) (hs₁ : q₁.slot = s)
    (hq₂ : q₂ ∈ Reads.talliesAt r v₂ i₂) (hk₂ : q₂.kind = .regular) (hs₂ : q₂.slot = s)
    (hh₂ : r.2.point.HonestAt v₂ (r.2.cutTime (i₂ + 1))) (hg : g ≤ 4 * r.1.ΔAC * s)
    (hdz : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z) :
    ∀ a ∈ q₁.heads.support, a ∈ q₂.heads.held ∨ ∃ a₁ ∈ q₂.heads.held, ∃ a₂ ∈ q₂.heads.held,
      a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧ a₁.signer = a.signer ∧ a₂.signer = a.signer ∧
      a₁.slot = a.slot ∧ a₂.slot = a.slot := by
  intro a ha
  obtain ⟨hsl, hlt, hsup⟩ := optimistic_event hv v₁ hq₁ hk₁
  obtain ⟨u, hau, has⟩ := hsup a ha
  rw [hs₁] at has hlt
  have hqt : q₁.time = evtTime r i₁ := (tally_frame_retained r.2 hv v₁ i₁ hl₁ q₁ hq₁).1
  -- the stamp is at most the read's event time
  obtain ⟨e, he, -, hue⟩ := (poolInv hv v₁ (i₁ + 1)).2.2 _ hau
  have hue' : u ≤ evtTime r i₁ := hue.trans (evtTime_mono hv (by omega) hl₁)
  obtain ⟨j, hj, hsj, hju⟩ := pool_head_admitted hv hau
  have hjt : evtTime r j ≤ evtTime r i₁ := evtTime_mono hv (by omega) hl₁
  have hx : r.2.point.HonestAt v₁ (evtTime r j) :=
    fun hf => hh₁ (r.2.point.faultyAt_mono hjt hf)
  have hu : evtTime r j < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC := by
    have h1 : q₁.time < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC := hlt
    rw [hju]; linarith
  exact regular_read_holds hv hnet hx hsj hu has hq₂ hk₂ hs₂ hh₂ hg (Or.inr hdz)

open Family Model in
/-- **The FULL edges below a relayed block are sampled before the voter's deadline** (the joint
lane's `LineSampled r P a.slot y j`, unfolded, at an honest cast of `a` by `y` at event `j`). An
honest node holds `P` by `ts l + Δ` for a slot `l < a.slot`, and `P` lies above `y`'s finalized
block. `P`'s acceptance is relayed to `y` by `ts(a.slot) − 2Δ`; every block of `P`'s line that `y`
stores by then binding its parent FULL was admitted only with that parent's payload ready
(`missingDependency`), so `y` holds a binding envelope and a sample of it, stamped before the
voter's deadline `ts(a.slot) + Δ`. Stock Goldilocks has no payload and no analogue. -/
theorem line_sampled_of_relay {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {P : Beacon (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (ha : q.emittedHead = some a) (hav : r.2.point.HonestAt (r.2.key a.signer) q.time)
    (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat)) (hz : r.2.cutTime (j + 1) ≤ z) {l : Nat}
    (hl : l < a.slot)
    (hx : ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
      P ∈ (Reads.atCut r x i).node.fg.tree ∧ r.2.cutTime i ≤ 4 * r.1.ΔAC * l + r.1.ΔAC)
    (hanc : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key a.signer) j).node.fg.F P) :
    let y := r.2.key a.signer
    let st := (Reads.atCut r y j).node.fg
    ∀ C ∈ st.tree, ∀ D ∈ st.tree, D.parent = some C.root →
      D.acPayload.parentPayload = some C.acPayload.bid.digest → st.Anc D P →
      ∃ e : Envelope (Fintype.card V), (∃ u, (e, u) ∈ (Reads.atCut r y j).node.ac.envelopes) ∧
        e.Binds C id ∧ ∃ u', u' < 4 * r.1.ΔAC * a.slot + r.1.ΔAC ∧
          (⟨e.slot, e.root, e.payload⟩, u') ∈ (Reads.atCut r y j).node.ac.observations := by
  intro y st C hC D hD hDC hf hDP
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hm := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  obtain ⟨hsa, hta, hla, -⟩ := head_cast_sends hv hq ha
  have hrs := head_cast_restarts hv hq ha
  have hc : IsCall r y j := by
    obtain ⟨-, hjl, e, he, -⟩ := hsa
    exact ⟨hjl, List.ne_nil_of_mem he⟩
  have hjl : j < r.2.events.length := hc.1
  have hy : r.2.point.HonestAt y (evtTime r j) := hta ▸ hav
  have ha1 : 1 ≤ a.slot := by omega
  have hS : (4 * r.1.ΔAC * a.slot : Time) =
      4 * r.1.ΔAC * (a.slot - 1 : Nat) + 4 * r.1.ΔAC := by
    have : (a.slot : Time) = ((a.slot - 1 : Nat) : Time) + 1 := by
      have : a.slot = (a.slot - 1) + 1 := by omega
      conv_lhs => rw [this]
      push_cast; ring
    rw [this]; ring
  have hlS : (4 * r.1.ΔAC * l : Time) ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) := by
    have : (l : Time) ≤ ((a.slot - 1 : Nat) : Time) := by exact_mod_cast (by omega : l ≤ a.slot - 1)
    nlinarith
  -- `y` stores `P` at a cut `m₀ ≤ j` all of whose events are before the deadline
  obtain ⟨m₀, hm₀j, hPm, hm₀t⟩ : ∃ m₀ ≤ j, P ∈ (Reads.atCut r y m₀).node.fg.tree ∧
      ∀ i < m₀, evtTime r i < 4 * r.1.ΔAC * a.slot + r.1.ΔAC := by
    obtain ⟨x, i, hil, hxh, hPx, hit⟩ := hx
    rcases tree_first x hPx with h0 | ⟨i', hi', hn, hP1⟩
    · exact ⟨0, Nat.zero_le _, h0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    obtain ⟨hacc, -⟩ := new_block hv x hn hP1
    have hi't : evtTime r i' ≤ r.2.cutTime i := hm.cutTime_mono (i' + 1) i (by omega) hil
    have hxi : r.2.point.HonestAt x (evtTime r i') :=
      fun hf' => hxh (r.2.point.faultyAt_mono hi't hf')
    have hτ : max (evtTime r i') g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) + r.1.ΔAC :=
      max_le (by linarith) (by linarith)
    have hdl : ∀ k ≤ j, deadline r y k (max (evtTime r i') g) r.1.ΔAC ≤
        4 * r.1.ΔAC * (a.slot - 1 : Nat) + 2 * r.1.ΔAC := by
      intro k hk
      have h1 := deadline_le (r := r) (y := y) (k := k) (τ := max (evtTime r i') g)
        (δ := r.1.ΔAC) (fun j' hj' hR => hrs j' (hj'.trans hk) hR)
      have h2 : max (max (evtTime r i') g) (4 * r.1.ΔAC * (a.slot - 1 : Nat)) ≤
          4 * r.1.ΔAC * (a.slot - 1 : Nat) + r.1.ΔAC := max_le hτ (by linarith)
      linarith
    obtain ⟨k', hk'j, hAy, hlt⟩ := hnet.block x i' P hxi (Or.inl hacc) y j hy hc hz
      (by have := hdl j le_rfl; linarith) hanc
    have hk't : evtTime r k' < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 2 * r.1.ΔAC :=
      lt_of_lt_of_le hlt (hdl k' hk'j)
    have hk'lt : k' < j := by
      rcases Nat.lt_or_eq_of_le hk'j with h | rfl
      · exact h
      · exfalso; linarith
    refine ⟨k' + 1, hk'lt, accept_tree hv hAy, fun i hi => ?_⟩
    have := evtTime_mono hv (Nat.lt_succ_iff.mp hi) hAy.1
    linarith
  -- `D` is stored by `m₀`, and was admitted with its parent's payload ready
  have hDm := anc_stored hv y hm₀j hPm hDP
  rcases tree_first y hDm with h0 | ⟨iD, hiD, hn, hD1⟩
  · rw [tree_zero_parent h0] at hDC; cases hDC
  obtain ⟨-, ρ, C', hp, hC', hr⟩ := new_block hv y hn hD1
  have hρ : ρ = C.root := Option.some.inj (hp.symm.trans hDC)
  subst hρ
  have hC'j := fg_blocks_mono hv y (show iD + 1 ≤ j by omega) hC'
  have hCj : (Reads.atCut r y j).node.fg.blocks C.root = some C := hC
  rw [hCj] at hC'j
  obtain rfl := Option.some.inj hC'j
  obtain ⟨e, ⟨u, hu⟩, hb, ⟨u', hu'⟩⟩ := hr hf
  have hle : iD + 1 ≤ j := by omega
  refine ⟨e, ⟨u, envelope_mono r.2 hv y hle hjl.le hu⟩, hb, u', ?_,
    samples_mono r.2 y hle hu'⟩
  have h1 := sample_time_le_cut r.2 hv y (by omega) hu'
  have h2 := hm₀t iD hiD
  change u' ≤ evtTime r iD at h1
  linarith

open Family in
/-- **The previous slot's honest targets are resolved at a cast.** Let `v` cast a HEAD `a` of
slot `s + 1 ≥ 1` at event `j`, honestly, with the GST `g` at or before `ts(s)` and `j` before
`z`, and let an honest `x` cast a slot-`s` HEAD `c` at event `jc`, holding a block `Bc` of
`c`'s target root at the next cut, with `Bc` above `v`'s finalized block. Then at the cut before
`j`, `v` holds an AC block entry of `c`'s target root stamped before the freeze `ts(s) + 3Δ`,
and for a FULL target an envelope binding it, also so stamped. As stock relays the target
(S5Carry.lean:41-52, `honest_head_accepted_after_at`), from `NetService`'s block row; the
envelope is the one `x`'s cast readiness held (`AC.FullReady`), relayed by the message row. -/
theorem resolved_relayed {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {a : HeadVote (Fintype.card V)} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (ha : q.emittedHead = some a) (hav : r.2.point.HonestAt (r.2.key a.signer) q.time)
    (h1 : 1 ≤ a.slot) (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat)) (hz : r.2.cutTime (j + 1) ≤ z)
    {c : HeadVote (Fintype.card V)} {jc : Nat} {qc : Tally (Fintype.card V)}
    (hqc : qc ∈ Reads.talliesAt r (r.2.key c.signer) jc) (hc : qc.emittedHead = some c)
    (hcv : r.2.point.HonestAt (r.2.key c.signer) qc.time) (hcs : c.slot = a.slot - 1)
    {Bc : Beacon (Fintype.card V)}
    (hBc : Bc ∈ (Reads.atCut r (r.2.key c.signer) (jc + 1)).node.fg.tree)
    (hBr : Bc.root = c.target.root)
    (hanc : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key a.signer) j).node.fg.F Bc) :
    let y := r.2.key a.signer
    let F := 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC
    (∃ B u, (B, u) ∈ (Reads.atCut r y j).node.ac.blocks ∧ B.root = c.target.root ∧ u < F) ∧
    (c.target.status = .full → ∃ B e u, (B, u) ∈ (Reads.atCut r y j).node.ac.blocks ∧
      B.root = c.target.root ∧ e.Binds B id ∧
      ∃ u', u' < F ∧ (e, u') ∈ (Reads.atCut r y j).node.ac.envelopes) := by
  intro y F
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨hsa, hta, hla, -⟩ := head_cast_sends hv hq ha
  obtain ⟨-, htc, -, hrc⟩ := head_cast_sends hv hqc hc
  have hrs := head_cast_restarts hv hq ha
  rw [hcs] at hrc
  have hcall : IsCall r y j := by
    obtain ⟨-, hjl, e, he, -⟩ := hsa
    exact ⟨hjl, List.ne_nil_of_mem he⟩
  have hy : r.2.point.HonestAt y (evtTime r j) := hta ▸ hav
  have hjcl : jc < r.2.events.length := by
    obtain ⟨e, he, -⟩ := cast_event r hv hqc hc
    exact (List.getElem?_eq_some_iff.mp he).1
  have hS : (4 * r.1.ΔAC * a.slot : Time) =
      4 * r.1.ΔAC * (a.slot - 1 : Nat) + 4 * r.1.ΔAC := by
    have : (a.slot : Time) = ((a.slot - 1 : Nat) : Time) + 1 := by
      have : a.slot = (a.slot - 1) + 1 := by omega
      conv_lhs => rw [this]
      push_cast; ring
    rw [this]; ring
  have hfj : F ≤ evtTime r j := by simp only [F]; linarith
  -- an event of `x` up to `jc` is honest and its relay deadline at `y` is before the freeze
  have hxi {i : Nat} (hi : i ≤ jc) : r.2.point.HonestAt (r.2.key c.signer) (evtTime r i) :=
    fun hf' => hcv (r.2.point.faultyAt_mono (htc ▸ evtTime_mono hv hi hjcl) hf')
  have hdl {i : Nat} (hi : i ≤ jc) : ∀ k ≤ j, deadline r y k (max (evtTime r i) g) r.1.ΔAC ≤
      4 * r.1.ΔAC * (a.slot - 1 : Nat) + 2 * r.1.ΔAC := by
    intro k hk
    have h1 := deadline_le (r := r) (y := y) (k := k) (τ := max (evtTime r i) g)
      (δ := r.1.ΔAC) (fun j' hj' hR => hrs j' (hj'.trans hk) hR)
    have hi' := evtTime_mono hv hi hjcl
    have h2 : max (max (evtTime r i) g) (4 * r.1.ΔAC * (a.slot - 1 : Nat)) ≤
        4 * r.1.ΔAC * (a.slot - 1 : Nat) + r.1.ΔAC :=
      max_le (max_le (by linarith) (by linarith)) (by linarith)
    linarith
  -- the block entry
  have hent : ∃ u, (eraseBlock Bc, u) ∈ (Reads.atCut r y j).node.ac.blocks ∧ u < F := by
    rcases tree_first (r.2.key c.signer) hBc with h0 | ⟨i, hi, hn, hP1⟩
    · have h0' : Bc ∈ (Reads.atCut r y 0).node.fg.tree := h0
      obtain ⟨u, hu⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y 0)).1 Bc h0'
      have hu0 : u = 0 := by
        change (eraseBlock Bc, u) ∈ [((params (Reads.atCut r y 0)).toParams.genesisBlock
          (epbsAC (params (Reads.atCut r y 0))).genesisPayload, (0 : Time))] at hu
        exact (Prod.mk.inj (List.mem_singleton.mp hu)).2
      subst hu0
      exact ⟨0, blocks_persist hv y (Nat.zero_le j) hu, by simp only [F]; positivity⟩
    obtain ⟨hacc, -⟩ := new_block hv (r.2.key c.signer) hn hP1
    have hij : i ≤ jc := by omega
    obtain ⟨k', hk'j, hAy, hlt⟩ := hnet.block _ i Bc (hxi hij) (Or.inl hacc) y j hy hcall hz
      (by have := hdl hij j le_rfl; linarith) hanc
    have hk't : evtTime r k' < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 2 * r.1.ΔAC :=
      lt_of_lt_of_le hlt (hdl hij k' hk'j)
    have hk'lt : k' < j := by
      rcases Nat.lt_or_eq_of_le hk'j with h | rfl
      · exact h
      · exfalso; linarith
    obtain ⟨u, hu, hut⟩ := stored_block_entry hv y hAy.1 hk'lt (accept_tree hv hAy)
    exact ⟨u, hu, by simp only [F]; linarith⟩
  obtain ⟨u, hu, huF⟩ := hent
  refine ⟨⟨eraseBlock Bc, u, hu, hBr, huF⟩, fun hfull => ?_⟩
  -- the caster's frame block of the target is `Bc`, bound by an envelope it held
  obtain ⟨-, -, hfr⟩ := mem_talliesAt hv hqc hc
  obtain ⟨B', hB', hB'r, p, hp, hpb⟩ := hfr (cast_frame_F_mem r hv hqc hc) hfull
  obtain ⟨D, hD, rfl⟩ := (tally_frame_retained r.2 hv (r.2.key c.signer) jc hjcl qc hqc).2 hB'
  have hDB : D = Bc := by
    have hD' : (Reads.atCut r (r.2.key c.signer) (jc + 1)).node.fg.blocks D.root = some D := hD
    have hBc' : (Reads.atCut r (r.2.key c.signer) (jc + 1)).node.fg.blocks Bc.root = some Bc :=
      hBc
    have hr : D.root = Bc.root := hB'r.trans hBr.symm
    rw [hr, hBc'] at hD'
    exact (Option.some.inj hD').symm
  subst hDB
  obtain ⟨i, hi, hs⟩ := envelope_admitted hv (r.2.key c.signer) hp
  have hij : i ≤ jc := by omega
  obtain ⟨u', hu'F, hu'⟩ := envelope_held_before_of_max hv hnet (hxi hij) hs hy hcall hz
    (T := F) (by have := hdl hij j le_rfl; simp only [F]; linarith) hfj
  exact ⟨eraseBlock D, p, u, hu, hBr, hpb, u', hu'F, hu'⟩

open Family in
/-- **A stored block's FULL-bound parent has its payload ready.** A block `D` in `y`'s store at
a cut `m ≤ length` whose header binds its stored parent `C` FULL: `y` holds an envelope binding
`C` and a sample of its payload at that cut. `D` was admitted only with that payload ready
(`missingDependency`), and envelopes and samples persist. Stock Goldilocks has no payload and
no analogue. -/
theorem full_parent_ready {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {y : V} {m : Nat}
    (hm : m ≤ r.2.events.length) {D C : Beacon (Fintype.card V)} {ρ : Nat}
    (hD : D ∈ (Reads.atCut r y m).node.fg.tree) (hp : D.parent = some ρ)
    (hC : (Reads.atCut r y m).node.fg.blocks ρ = some C)
    (hf : D.acPayload.parentPayload = some C.acPayload.bid.digest) :
    ReadyPayload C (Reads.atCut r y m).node.ac.holds (Reads.atCut r y m).node.ac.sampled id := by
  rcases tree_first y hD with h0 | ⟨i, hi, hn, hD1⟩
  · rw [tree_zero_parent h0] at hp; cases hp
  obtain ⟨-, ρ', C', hp', hC', hr⟩ := new_block hv y hn hD1
  obtain rfl : ρ' = ρ := Option.some.inj (hp'.symm.trans hp)
  have hC'm := fg_blocks_mono hv y (show i + 1 ≤ m by omega) hC'
  rw [hC] at hC'm
  obtain rfl := Option.some.inj hC'm
  obtain ⟨e, ⟨u, hu⟩, hb, ⟨u', hu'⟩⟩ := hr hf
  exact ⟨e, ⟨u, envelope_mono r.2 hv y (by omega) hm hu⟩, hb,
    ⟨u', samples_mono r.2 y (show i + 1 ≤ m by omega) hu'⟩⟩

open Family in
/-- `full_parent_ready` at the cut after `y` accepts `D`. -/
theorem full_parent_ready_of_accept {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {D C : Beacon (Fintype.card V)} {ρ : Nat} (hA : AcceptAt r y i D) (hp : D.parent = some ρ)
    (hC : (Reads.atCut r y (i + 1)).node.fg.blocks ρ = some C)
    (hf : D.acPayload.parentPayload = some C.acPayload.bid.digest) :
    ReadyPayload C (Reads.atCut r y (i + 1)).node.ac.holds
      (Reads.atCut r y (i + 1)).node.ac.sampled id :=
  full_parent_ready hv hA.1 (accept_tree hv hA) hp hC hf

end Consensus.EpbsGoldilocks

end
