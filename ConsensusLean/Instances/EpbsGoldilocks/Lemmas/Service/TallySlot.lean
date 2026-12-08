module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family

/-! # Tallies and PTC emissions of an AC call are of the current or the previous slot

Every tally an AC call adds is of the slot of the call's time or the one before (a walk records
the previous slot, a regular confirmation the previous slot, an optimistic one the current slot),
and every PTC ballot it emits is of the current slot. So a call that reads a HEAD ballot of slot
`v` through a tally runs at a slot at most `v + 1` (`step_tally_slot`). -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks.AC (ACParams)

namespace AC

variable {sp : ACParams}

/-- New tallies on top of `A`'s, each of the slot before `t`'s or later. -/
def TallyExt (t : Time) (A U : State sp.n) : Prop :=
  ∃ qs, U.tallies = qs ++ A.tallies ∧ ∀ q ∈ qs, sp.slot t ≤ q.slot + 1

theorem tallyExt_iff {t : Time} {A U : State sp.n} : TallyExt t A U ↔
    ∃ qs, U.tallies = qs ++ A.tallies ∧ ∀ q ∈ qs, sp.slot t ≤ q.slot + 1 := Iff.rfl

private theorem TallyExt.of_eq {t : Time} {A U : State sp.n} (h : U.tallies = A.tallies) :
    TallyExt t A U := ⟨[], h, by simp⟩

private theorem TallyExt.congr_left {t : Time} {A A' U : State sp.n}
    (hA : A'.tallies = A.tallies) (h : TallyExt t A' U) : TallyExt t A U := by
  obtain ⟨qs, hq, hs⟩ := h
  exact ⟨qs, hq.trans (by rw [hA]), hs⟩

private theorem TallyExt.trans {t : Time} {A U W : State sp.n} (h : TallyExt t A U)
    (k : TallyExt t U W) : TallyExt t A W := by
  obtain ⟨qs, hq, hs⟩ := h
  obtain ⟨rs, hr, hr'⟩ := k
  refine ⟨rs ++ qs, by rw [hr, hq, List.append_assoc], fun q hq' => ?_⟩
  rcases List.mem_append.mp hq' with h | h
  · exact hr' q h
  · exact hs q h

private theorem TallyExt.modifyHead {t : Time} {A U W : State sp.n} {x : Tally sp.n}
    (hx : U.tallies = x :: A.tallies) (hxs : sp.slot t ≤ x.slot + 1) (f : Tally sp.n → Tally sp.n)
    (hW : W.tallies = U.tallies.modifyHead f) (hf : ∀ q, (f q).slot = q.slot) :
    TallyExt t A W :=
  ⟨[f x], by rw [hW, hx]; rfl, fun q hq => by
    obtain rfl := List.mem_singleton.mp hq; rw [hf]; exact hxs⟩

private theorem receive_tallies (A : State sp.n) (t : Time) (m : Message sp.n) :
    (receive sp A t m).tallies = A.tallies := by
  cases m <;> dsimp only [receive] <;> (try split_ifs) <;> rfl

private theorem optimistic_tallyExt (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    TallyExt t A (optimistic sp A Φ t) := by
  classical
  have hA : TallyExt t A (if joined sp A t ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ then
      {A with tallies := ⟨.optimistic, Φ, t, sp.slot t, A.headView Φ (sp.slot t) ⊤, none, none,
        none⟩ :: A.tallies} else A) := by
    split
    · exact ⟨[_], rfl, fun q hq => by obtain rfl := List.mem_singleton.mp hq; dsimp only; omega⟩
    · exact .of_eq rfl
  unfold optimistic
  dsimp only
  generalize (if joined sp A t ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ then
      {A with tallies := ⟨.optimistic, Φ, t, sp.slot t, A.headView Φ (sp.slot t) ⊤, none, none,
        none⟩ :: A.tallies} else A) = U at hA ⊢
  split
  · exact hA
  · unfold record
    split
    · exact hA
    · exact hA

private theorem regular_tallyExt (A : State sp.n) (Φ : Frame sp.n) (t : Time) (s : Nat)
    (hs : sp.slot t ≤ s + 1) : TallyExt t A (regular sp A Φ t s) := by
  classical
  have h1 : ∀ q ∈ [(⟨.regular, Φ, t, s, {A.headView Φ s ⊤ with
      support := (A.headView Φ s (Goldilocks.AC.ETime.of (sp.ts s + 2 * sp.Δ))).support},
      none, none, none⟩ : Tally sp.n)], sp.slot t ≤ q.slot + 1 := by
    intro q hq; obtain rfl := List.mem_singleton.mp hq; exact hs
  unfold regular
  dsimp only
  split
  · exact ⟨_, rfl, h1⟩
  · split
    · exact ⟨_, rfl, h1⟩
    · unfold record
      split
      · exact ⟨_, rfl, h1⟩
      · exact ⟨_, rfl, h1⟩

/-- A walk adds one tally, of the previous slot. -/
theorem walk_tally_slot (A : State sp.n) (Φ : Frame sp.n) (t : Time) (p q : Bool) :
    ∃ x : Tally sp.n, (walk sp A Φ t p q).1.tallies = x :: A.tallies ∧
      sp.slot t ≤ x.slot + 1 := by
  classical
  unfold walk unlock
  exact ⟨_, rfl, by dsimp only; omega⟩

private theorem tryHead_tallyExt (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    TallyExt t A (tryHead sp A Φ t k).1 := by
  classical
  unfold tryHead
  dsimp only
  split
  · exact .of_eq rfl
  obtain ⟨x, hx, hxs⟩ := walk_tally_slot A Φ t false false
  rcases hW : walk sp A Φ t false with ⟨U, H, d⟩
  rw [hW] at hx
  dsimp only at hx ⊢
  split
  · exact .of_eq rfl
  split
  · exact ⟨[x], hx, fun q hq => by obtain rfl := List.mem_singleton.mp hq; exact hxs⟩
  refine TallyExt.trans ?_ (optimistic_tallyExt _ Φ t)
  apply TallyExt.modifyHead hx hxs
  · rw [receive_tallies]
  · intro _; rfl

private theorem tick_tallyExt (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    TallyExt t A (tick sp A Φ t k).1 := by
  classical
  unfold tick
  dsimp only
  split
  · exact .of_eq rfl
  split
  · exact tryHead_tallyExt _ _ _ _
  split
  · have hU : TallyExt t A (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)) := by
      split
      · exact .of_eq rfl
      · exact regular_tallyExt _ _ _ _ (by omega)
    generalize (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)) = U at hU ⊢
    split
    · obtain ⟨x, hx, hxs⟩ := walk_tally_slot U Φ t false true
      refine hU.trans ⟨[x], ?_, fun q hq => by obtain rfl := List.mem_singleton.mp hq; exact hxs⟩
      rw [receive_tallies]
      exact hx
    · exact hU
  · exact .of_eq rfl

/-- **Every tally an AC call adds is of the previous slot or later.** -/
theorem step_tally_slot (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) :
    TallyExt t A ((epbsAC sp).step i A Φ t call).1 := by
  classical
  cases call with
  | tick =>
    change TallyExt t A (tick sp (eraseState A) (eraseFrame Φ) t i).1
    exact (tick_tallyExt (eraseState A) (eraseFrame Φ) t i).congr_left rfl
  | proposal =>
    change TallyExt t A (proposal sp (eraseState A) (eraseFrame Φ) t).1
    unfold proposal
    dsimp only
    split
    · exact .of_eq rfl
    · obtain ⟨x, hx, hxs⟩ := walk_tally_slot (eraseState A) (eraseFrame Φ) t true false
      exact ⟨[x], hx, fun q hq => by obtain rfl := List.mem_singleton.mp hq; exact hxs⟩
  | toFG => exact .of_eq rfl
  | message m =>
    change TallyExt t A (tryHead sp (optimistic sp (receive sp (eraseState A) t m)
      (eraseFrame Φ) t) (eraseFrame Φ) t i).1
    exact ((((TallyExt.of_eq (receive_tallies _ _ _)).trans
      (optimistic_tallyExt _ _ _)).trans (tryHead_tallyExt _ _ _ _)).congr_left rfl :
      TallyExt t (eraseState A) _).congr_left rfl
  | block B =>
    let U := if ∃ C u, (C,u) ∈ (eraseState A).blocks ∧ C.root = (eraseBlock B).root then
      eraseState A else {eraseState A with blocks := (eraseBlock B,t) :: (eraseState A).blocks}
    change TallyExt t A (tryHead sp (optimistic sp U (eraseFrame Φ) t) (eraseFrame Φ) t i).1
    have hU : U.tallies = A.tallies := by dsimp only [U]; split <;> rfl
    exact ((TallyExt.of_eq hU).trans (optimistic_tallyExt _ _ _)).trans
      (tryHead_tallyExt _ _ _ _)
  | restart => exact .of_eq rfl

/-- **Every PTC ballot an AC call emits is of the call's slot.** -/
theorem step_ptc_emit_slot (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) :
    ∀ em ∈ ((epbsAC sp).step i A Φ t call).2, ∀ w, em.msg = .ptc w → w.slot = sp.slot t := by
  classical
  have th : ∀ (B : State sp.n) (Ψ : Frame sp.n), ∀ em ∈ (tryHead sp B Ψ t i).2, ∀ w,
      em.msg = .ptc w → w.slot = sp.slot t := by
    intro B Ψ em hem w hw
    unfold tryHead at hem
    dsimp only at hem
    split at hem
    · cases hem
    rcases walk sp B Ψ t false with ⟨U, H, d⟩
    split at hem
    · cases hem
    split at hem
    · cases hem
    obtain rfl := List.mem_singleton.mp hem
    cases hw
  intro em hem w hw
  cases call with
  | tick =>
    change em ∈ (tick sp (eraseState A) (eraseFrame Φ) t i).2 at hem
    unfold tick at hem
    dsimp only at hem
    split at hem
    · cases hem
    split at hem
    · exact th _ _ em hem w hw
    split at hem
    · generalize (if sp.slot t = 0 then eraseState A else
        regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)) = U at hem
      split at hem
      · obtain rfl := List.mem_singleton.mp hem
        cases hw
        rfl
      · cases hem
    · cases hem
  | proposal => cases hem
  | toFG => cases hem
  | message m => exact th _ _ em hem w hw
  | block B => exact th _ _ em hem w hw
  | restart => cases hem

end AC

end Consensus.EpbsGoldilocks

end
