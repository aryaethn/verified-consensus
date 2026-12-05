module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats

/-! # Every honest seat casts its HEAD ballot

ePBS's `vote_of_awake_joined_at` (stock Goldilocks/Lemmas/Compose/Growing): a seat of the
slot-`m` committee whose key is honest through the horizon, awake from the GST `g ≤ ts(m-1)` on,
emits a HEAD ballot of slot `m` by the slot's deadline `ts m + Δ` (`honest_seat_casts`).

The node ticks at the deadline (`tick_total`), joined (its restarts are wakes, so at or before
`max g 0`) and with its HEAD permission (its seat, kept since `Family.init`). That tick's AC call
`tryHead` either finds the guard `voted` already at `m` or casts and sets it to `m`; either way
the guard is `m` after the event (`EmitOnce` bounds it by the slot). A guard at `m` with the
permission records a slot-`m` emission of the node's key in its tallies (`VotedEmits`), which is
an emission at an earlier event. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks.AC (ACParams)

namespace Compat

variable {sp : ACParams}

/-! ### State level -/

/-- Every AC call but a restart keeps the HEAD permissions. -/
theorem step_mayHead (A : State sp.n) (Ψ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (c : (epbsAC sp).Call) (hc : c ≠ .restart) :
    ((epbsAC sp).step self A Ψ t c).1.mayHead = A.mayHead := by
  classical
  cases c with
  | tick => exact tick_mayHead _ _ _ _
  | proposal =>
    change (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1.mayHead = A.mayHead
    unfold AC.proposal
    dsimp only
    split <;> rfl
  | toFG => rfl
  | restart => exact absurd rfl hc
  | message m =>
    exact (tryHead_mayHead _ _ _ _).trans
      ((optimistic_mayHead _ _ _).trans (receive_mayHead _ _ _))
  | block B =>
    refine (tryHead_mayHead _ _ _ _).trans ((optimistic_mayHead _ _ _).trans ?_)
    split <;> rfl

private theorem receive_rt (A : State sp.n) (t : Time) (m : Message sp.n) :
    (AC.receive sp A t m).restartTime = A.restartTime := by
  cases m <;> simp only [AC.receive] <;> (try split) <;> rfl

private theorem optimistic_rt (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (AC.optimistic sp A Φ t).restartTime = A.restartTime := by
  classical
  unfold AC.optimistic AC.record
  dsimp only
  split <;> split_ifs <;> rfl

private theorem tryHead_rt (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tryHead sp A Φ t k).1.restartTime = A.restartTime := by
  unfold AC.tryHead
  dsimp only
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.restartTime = A.restartTime := by
    rw [← show (AC.walk sp A Φ t false).1.restartTime = A.restartTime from rfl, hw]
  split
  · rfl
  split
  · rfl
  split
  · exact hU
  rw [optimistic_rt, receive_rt]
  exact hU

/-- Every AC call but a restart keeps the restart time. -/
theorem step_restartTime (A : State sp.n) (Ψ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (c : (epbsAC sp).Call) (hc : c ≠ .restart) :
    ((epbsAC sp).step self A Ψ t c).1.restartTime = A.restartTime := by
  classical
  cases c with
  | tick =>
    change (AC.tick sp (eraseState A) (eraseFrame Ψ) t self).1.restartTime = A.restartTime
    have hreg : (if sp.slot t = 0 then eraseState A else
        AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)).restartTime =
        A.restartTime := by
      split
      · rfl
      · unfold AC.regular
        dsimp only
        split
        · rfl
        · simp only [AC.record]
          split_ifs <;> rfl
    unfold AC.tick
    dsimp only
    split
    · rfl
    split
    · exact tryHead_rt _ _ _ _
    split
    · generalize (if sp.slot t = 0 then eraseState A else
        AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)) = U at hreg
      split
      · exact (receive_rt _ _ _).trans hreg
      · exact hreg
    · rfl
  | proposal =>
    change (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1.restartTime = A.restartTime
    unfold AC.proposal
    dsimp only
    split <;> rfl
  | toFG => rfl
  | restart => exact absurd rfl hc
  | message m =>
    exact (tryHead_rt _ _ _ _).trans ((optimistic_rt _ _ _).trans (receive_rt _ _ _))
  | block B =>
    refine (tryHead_rt _ _ _ _).trans ((optimistic_rt _ _ _).trans ?_)
    split <;> rfl

/-- A guard at a permitted slot `s` is accounted for by a recorded emission of `self` of slot
`s`. -/
def VotedEmits (self : Fin sp.n) (A : State sp.n) : Prop :=
  ∀ s : Nat, A.voted = s → A.mayHead s = true →
    ∃ q ∈ A.tallies, ∃ a, q.emittedHead = some a ∧ a.slot = s ∧ a.signer = self

theorem votedEmits_iff {self : Fin sp.n} {A : State sp.n} : VotedEmits self A ↔
    ∀ s : Nat, A.voted = s → A.mayHead s = true →
      ∃ q ∈ A.tallies, ∃ a, q.emittedHead = some a ∧ a.slot = s ∧ a.signer = self := Iff.rfl

/-- A step that keeps the guard and the permissions and only adds tallies. -/
theorem VotedEmits.quiet {self : Fin sp.n} {A U : State sp.n} (h : VotedEmits self A)
    (hv : U.voted = A.voted) (hm : U.mayHead = A.mayHead)
    (ht : ∃ qs, U.tallies = qs ++ A.tallies) : VotedEmits self U := by
  intro s hs hms
  obtain ⟨qs, hqs⟩ := ht
  obtain ⟨q, hq, a, ha⟩ := h s (hv ▸ hs) (hm ▸ hms)
  exact ⟨q, by rw [hqs]; exact List.mem_append_right _ hq, a, ha⟩

private theorem receive_q (A : State sp.n) (t : Time) (m : Message sp.n) :
    (AC.receive sp A t m).voted = A.voted ∧ (AC.receive sp A t m).tallies = A.tallies := by
  cases m <;> dsimp only [AC.receive] <;> (try split_ifs) <;> exact ⟨rfl, rfl⟩

private theorem optimistic_q (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (AC.optimistic sp A Φ t).voted = A.voted ∧ ∃ qs, (AC.optimistic sp A Φ t).tallies =
      qs ++ A.tallies := by
  classical
  refine ⟨?_, ?_⟩
  · unfold AC.optimistic AC.record
    dsimp only
    split <;> split_ifs <;> rfl
  · unfold AC.optimistic AC.record
    dsimp only
    split <;> split_ifs <;> first
      | exact ⟨[], rfl⟩
      | exact ⟨[_], rfl⟩

private theorem regular_q (A : State sp.n) (Φ : Frame sp.n) (t : Time) (s : Nat) :
    (AC.regular sp A Φ t s).voted = A.voted ∧ (AC.regular sp A Φ t s).mayHead = A.mayHead ∧
      ∃ qs, (AC.regular sp A Φ t s).tallies = qs ++ A.tallies := by
  unfold AC.regular
  dsimp only
  split
  · exact ⟨rfl, rfl, [_], rfl⟩
  · simp only [AC.record]
    split_ifs <;> exact ⟨rfl, rfl, [_], rfl⟩

/-- **A HEAD attempt keeps `VotedEmits`**: a cast sets the guard to the slot and records the
emitted ballot in the walk's tally; a refused cast (no permission) sets the guard only. -/
theorem VotedEmits.tryHead {self : Fin sp.n} {A : State sp.n} (Φ : Frame sp.n) (t : Time)
    (h : VotedEmits self A) : VotedEmits self (AC.tryHead sp A Φ t self).1 := by
  classical
  unfold AC.tryHead
  dsimp only
  split
  · exact h
  have hwv : (AC.walk sp A Φ t false).1.voted = A.voted := rfl
  have hwm : (AC.walk sp A Φ t false).1.mayHead = A.mayHead := rfl
  obtain ⟨q₀, hwt⟩ : ∃ q₀, (AC.walk sp A Φ t false).1.tallies = q₀ :: A.tallies := ⟨_, rfl⟩
  generalize hw : AC.walk sp A Φ t false = w at hwv hwm hwt
  obtain ⟨U, H, d⟩ := w
  dsimp only at hwv hwm hwt ⊢
  split
  · exact h
  split
  · rename_i hmay
    intro s hs hms
    change ((sp.slot t : Nat) : Int) = s at hs
    obtain rfl : sp.slot t = s := by exact_mod_cast hs
    exact absurd (hwm ▸ hms) hmay
  · intro s hs hms
    obtain ⟨hov, ⟨qs, hot⟩⟩ := optimistic_q (AC.receive sp _ t _) Φ t
    obtain ⟨hrv, hrt⟩ := receive_q (sp := sp) _ t _
    rw [hov, hrv] at hs
    change ((sp.slot t : Nat) : Int) = s at hs
    obtain rfl : sp.slot t = s := by exact_mod_cast hs
    rw [hot, hrt]
    change ∃ q ∈ qs ++ List.modifyHead _ U.tallies, _
    rw [hwt, List.modifyHead_cons]
    exact ⟨_, List.mem_append_right _ List.mem_cons_self, _, rfl, rfl, rfl⟩

/-- **A tick keeps `VotedEmits`**. -/
theorem VotedEmits.tick {self : Fin sp.n} {A : State sp.n} (Φ : Frame sp.n) (t : Time)
    (h : VotedEmits self A) : VotedEmits self (AC.tick sp A Φ t self).1 := by
  classical
  unfold AC.tick
  dsimp only
  split
  · exact h
  split
  · exact h.tryHead Φ t
  split
  · have hU : VotedEmits self
        (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) := by
      split
      · exact h
      · obtain ⟨hv, hm, ht⟩ := regular_q A Φ t (sp.slot t - 1)
        exact h.quiet hv hm ht
    generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hU ⊢
    split
    · obtain ⟨q, hwt⟩ : ∃ q, (AC.walk sp U Φ t false true).1.tallies = q :: U.tallies :=
        ⟨_, rfl⟩
      refine hU.quiet ?_ ?_ ⟨[q], ?_⟩
      · change (AC.receive sp _ t _).voted = U.voted
        rw [(receive_q _ _ _).1]
      · change (AC.receive sp _ t _).mayHead = U.mayHead
        rw [receive_mayHead]
      · change (AC.receive sp _ t _).tallies = _
        rw [(receive_q _ _ _).2]
        exact hwt
    · exact hU
  · exact h

/-- **Every AC call keeps `VotedEmits`**; a restart keeps the guard, permissions and tallies. -/
theorem VotedEmits.step {self : Fin sp.n} {A : State sp.n} (Ψ : Frame sp.n) (t : Time)
    (c : (epbsAC sp).Call) (h : VotedEmits self A) :
    VotedEmits self ((epbsAC sp).step self A Ψ t c).1 := by
  classical
  have hE : VotedEmits self (eraseState A) := h
  have msg : ∀ U : State sp.n, VotedEmits self U → VotedEmits self
      (AC.tryHead sp (AC.optimistic sp U (eraseFrame Ψ) t) (eraseFrame Ψ) t self).1 := by
    intro U hU
    obtain ⟨hov, hot⟩ := optimistic_q U (eraseFrame Ψ) t
    exact (hU.quiet hov (optimistic_mayHead _ _ _) hot).tryHead _ t
  cases c with
  | tick => exact hE.tick _ t
  | proposal =>
    change VotedEmits self (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1
    unfold AC.proposal
    dsimp only
    split
    · exact hE
    · exact hE.quiet rfl rfl ⟨[_], rfl⟩
  | toFG => exact hE
  | restart => exact h
  | message m =>
    obtain ⟨hrv, hrt⟩ := receive_q (eraseState A) t m
    exact msg _ (hE.quiet hrv (receive_mayHead _ _ _) ⟨[], hrt⟩)
  | block B =>
    refine msg _ ?_
    split
    · exact hE
    · exact hE.quiet rfl rfl ⟨[], rfl⟩

/-- **The guard of every AC call but a restart stays or moves to the clock's slot.** -/
theorem step_voted (A : State sp.n) (Ψ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (c : (epbsAC sp).Call) (hc : c ≠ .restart) :
    ((epbsAC sp).step self A Ψ t c).1.voted = A.voted ∨
      ((epbsAC sp).step self A Ψ t c).1.voted = sp.slot t := by
  classical
  have tH : ∀ U : State sp.n, (AC.tryHead sp U (eraseFrame Ψ) t self).1.voted = U.voted ∨
      (AC.tryHead sp U (eraseFrame Ψ) t self).1.voted = sp.slot t := by
    intro U
    unfold AC.tryHead
    dsimp only
    split
    · exact Or.inl rfl
    generalize hw : AC.walk sp U (eraseFrame Ψ) t false = w
    have hwv : (AC.walk sp U (eraseFrame Ψ) t false).1.voted = U.voted := rfl
    rw [hw] at hwv
    obtain ⟨W, H, d⟩ := w
    dsimp only at hwv ⊢
    split
    · exact Or.inl rfl
    split
    · exact Or.inr rfl
    · refine Or.inr ?_
      rw [(optimistic_q _ _ _).1, (receive_q _ _ _).1]
  have opt : ∀ U : State sp.n, (AC.optimistic sp U (eraseFrame Ψ) t).voted = U.voted :=
    fun U => (optimistic_q U _ t).1
  cases c with
  | tick =>
    change (AC.tick sp (eraseState A) (eraseFrame Ψ) t self).1.voted = A.voted ∨
      (AC.tick sp (eraseState A) (eraseFrame Ψ) t self).1.voted = sp.slot t
    unfold AC.tick
    dsimp only
    split
    · exact Or.inl rfl
    split
    · exact tH (eraseState A)
    split
    · have hU : (if sp.slot t = 0 then eraseState A else
          AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)).voted = A.voted := by
        split
        · rfl
        · exact (regular_q _ _ _ _).1
      generalize (if sp.slot t = 0 then eraseState A else
        AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)) = U at hU ⊢
      split
      · refine Or.inl ?_
        change (AC.receive sp _ t _).voted = A.voted
        rw [(receive_q _ _ _).1]
        exact hU
      · exact Or.inl hU
    · exact Or.inl rfl
  | proposal =>
    refine Or.inl ?_
    change (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1.voted = A.voted
    unfold AC.proposal
    dsimp only
    split <;> rfl
  | toFG => exact Or.inl rfl
  | restart => exact absurd rfl hc
  | message m =>
    rcases tH (AC.optimistic sp (AC.receive sp (eraseState A) t m) (eraseFrame Ψ) t) with h | h
    · exact Or.inl (h.trans ((opt _).trans (receive_q _ _ _).1))
    · exact Or.inr h
  | block B =>
    rcases tH (AC.optimistic sp _ (eraseFrame Ψ) t) with h | h
    · refine Or.inl (h.trans ?_)
      rw [opt]
      split <;> rfl
    · exact Or.inr h

/-- **A joined tick at the HEAD deadline leaves the guard at the slot**: `tryHead` either finds
it there or casts (or is refused the cast) and sets it. -/
theorem tick_deadline_voted (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (hj : AC.joined sp A t) (ht : t = sp.ts (sp.slot t) + sp.Δ) :
    (AC.tick sp A Φ t self).1.voted = sp.slot t := by
  classical
  unfold AC.tick
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false (not_not.mpr hj)),
    ite_eq_left_of_eq_true _ _ (eq_true ht)]
  unfold AC.tryHead
  dsimp only
  by_cases hv : A.voted = sp.slot t
  · split
    · exact hv
    · rename_i hg
      exact absurd (Or.inr (Or.inl hv)) hg
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by
    rintro (h | h | h)
    · exact h hj
    · exact hv h
    · exact lt_irrefl _ (lt_of_lt_of_eq h ht)))]
  generalize AC.walk sp A Φ t false = w
  obtain ⟨W, H, d⟩ := w
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by
    rintro ⟨h, -⟩
    exact lt_irrefl _ (lt_of_eq_of_lt ht.symm h)))]
  split
  · rfl
  · rw [(optimistic_q _ _ _).1, (receive_q _ _ _).1]

/-! ### Through node events -/

/-- The node's key is `K`, its HEAD permissions are `M`, its guard is accounted for, and its
restart time is at most `B`. -/
def CastReady {ep : EpbsParams} {p : Model.Public} (K : Fin p.n) (M : Nat → Bool)
    (B : WithBot Time) (L : Family.Local ep p) : Prop :=
  L.key = K ∧ L.node.ac.mayHead = M ∧ VotedEmits L.key L.node.ac ∧ L.node.ac.restartTime ≤ B

theorem castReady_iff {ep : EpbsParams} {p : Model.Public} {K : Fin p.n} {M : Nat → Bool}
    {B : WithBot Time} {L : Family.Local ep p} : CastReady K M B L ↔
      L.key = K ∧ L.node.ac.mayHead = M ∧ VotedEmits L.key L.node.ac ∧
        L.node.ac.restartTime ≤ B := Iff.rfl

open Family in
/-- **`CastReady` lifts through node events** but restarts. -/
theorem castReady_step {ep : EpbsParams} {p : Model.Public} (K : Fin p.n) (M : Nat → Bool)
    (B : WithBot Time) (ok : Wire.Object p.n → Prop) (G : Time → Prop) :
    NodeStepOn ok G (CastReady (ep := ep) K M B) := by
  have acStep : ∀ (L : Local ep p) (nd : Goldilocks.NodeState (epbsAC (params L))) (t : Time)
      (c : (epbsAC (params L)).Call), c ≠ .restart → nd.ac = L.node.ac → CastReady K M B L →
      CastReady K M B {L with node := (Goldilocks.Node.acCall L.key nd t c).1} := by
    intro L nd t c hc hac ⟨hk, hm, he, hr⟩
    refine ⟨hk, ?_, ?_, ?_⟩
    · exact (step_mayHead (sp := params L) nd.ac (Goldilocks.Node.frame nd) t L.key c hc).trans
        (hac ▸ hm)
    · exact VotedEmits.step (sp := params L) (A := nd.ac) (Goldilocks.Node.frame nd) t c
        (hac ▸ he)
    · exact (step_restartTime (sp := params L) nd.ac (Goldilocks.Node.frame nd) t L.key c
        hc).trans_le (hac ▸ hr)
  refine ⟨fun L U _ _ hq hk hn => ?_, fun L U _ _ hq hk _ hac => ?_,
    fun L m _ _ hq _ _ => acStep L L.node L.time (.message m) nofun rfl hq,
    fun L B' _ _ hq _ _ => ?_, fun L a _ _ hq _ => hq,
    fun L t _ _ hq _ => acStep L L.node t .tick nofun rfl hq⟩
  · rw [castReady_iff, hk, hn]; exact hq
  · obtain ⟨tal, dec, rcp, inp, blk, ha⟩ := hac
    obtain ⟨hk', hm, he, hr⟩ := hq
    refine ⟨hk.trans hk', ?_, ?_, ?_⟩
    · rw [ha]; exact hm
    · rw [hk, ha]; exact he.quiet rfl rfl ⟨_, rfl⟩
    · rw [ha]; exact hr
  · have hcase := onBlock_ac L.key L.node L.time B'
    rcases hcase with h | ⟨fg', h⟩
    · obtain ⟨hk, hm, he, hr⟩ := hq
      exact ⟨hk, h ▸ hm, h ▸ he, h ▸ hr⟩
    · obtain ⟨hk, hm, he, hr⟩ := acStep L { L.node with fg := fg' } L.time (.block B') nofun rfl hq
      exact ⟨hk, h ▸ hm, h ▸ he, h ▸ hr⟩

end Compat

end Consensus.EpbsGoldilocks

end
