module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Laws

/-! # Every honest seat casts its HEAD ballot

ePBS's `vote_of_awake_joined_at` (stock Goldilocks/Lemmas/Compose/Growing): a seat of the
slot-`m` committee whose key is honest through the horizon, awake from the GST `g ≤ ts(m-1)` on,
emits a HEAD ballot of slot `m` by the slot's deadline `ts m + Δ` (`honest_seat_casts`), from the
regime-free `seat_casts_by_deadline`.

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
  dsimp -zeta only
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.restartTime = A.restartTime := by
    rw [← show (AC.walk sp A Φ t false).1.restartTime = A.restartTime from rfl, hw]
  extract_lets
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

/-- The guard is at least the slot of `T`, with `EmitOnce` there. -/
def VotedUp {ep : EpbsParams} {p : Model.Public} (T : Time) (L : Family.Local ep p) : Prop :=
  EmitOnce ((Family.params L).slot T) L.node.ac ∧ ((Family.params L).slot T : Int) ≤ L.node.ac.voted

open Family in
/-- **`VotedUp` lifts through node events at time `T`**: the guard only moves to the clock's
slot, which is the slot of `T`. -/
theorem votedUp_step {ep : EpbsParams} {p : Model.Public} (T : Time)
    (ok : Wire.Object p.n → Prop) :
    NodeStepOn ok (fun τ => τ = T) (VotedUp (ep := ep) (p := p) T) := by
  have acStep : ∀ (L : Local ep p) (nd : Goldilocks.NodeState (epbsAC (params L)))
      (c : (epbsAC (params L)).Call), c ≠ .restart → nd.ac = L.node.ac → VotedUp T L →
      VotedUp T {L with node := (Goldilocks.Node.acCall L.key nd T c).1} := by
    intro L nd c hc hac ⟨he, hv⟩
    refine ⟨EmitOnce.step (sp := params L) (A := nd.ac) (Goldilocks.Node.frame nd) T L.key c hc
      (hac ▸ he), ?_⟩
    rcases step_voted (sp := params L) nd.ac (Goldilocks.Node.frame nd) T L.key c hc with h | h
    · change _ ≤ ((epbsAC (params L)).step L.key nd.ac (Goldilocks.Node.frame nd) T c).1.voted
      rw [h, hac]; exact hv
    · change _ ≤ ((epbsAC (params L)).step L.key nd.ac (Goldilocks.Node.frame nd) T c).1.voted
      rw [h]
  refine ⟨fun L U _ _ hq hk hn => ?_, fun L U _ _ hq hk _ hac => ?_,
    fun L m _ _ hq hG _ => ?_, fun L B' _ _ hq hG _ => ?_, fun L a _ _ hq _ => hq,
    fun L t _ _ hq hG => ?_⟩
  · unfold VotedUp; rw [hn]; exact hq
  · obtain ⟨tal, dec, rcp, inp, blk, ha⟩ := hac
    unfold VotedUp
    rw [ha]
    refine ⟨hq.1.quiet rfl ⟨_, rfl, fun q hq' => ?_⟩, hq.2⟩
    obtain ⟨q', -, rfl⟩ := List.mem_map.mp hq'
    rfl
  · subst hG
    exact acStep L L.node (.message m) nofun rfl hq
  · subst hG
    rcases onBlock_ac L.key L.node L.time B' with h | ⟨fg', h⟩
    · unfold VotedUp; rw [h]; exact hq
    · have := acStep L { L.node with fg := fg' } (.block B') nofun rfl hq
      unfold VotedUp at this ⊢
      rw [h]; exact this
  · subst hG
    exact acStep L L.node .tick nofun rfl hq

end Compat

/-! ### At run cuts -/

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **`CastReady` at every cut**: the node's key and permissions are its own, its guard is
accounted for, and its restart time is at most a bound `B` of all its restarts. -/
theorem castReady_atCut (hv : (epbsSystem ep V).Valid r) (v : V) (B : WithBot Time)
    (hB : ∀ (k : Nat) (t : Time), r.2.events[k]? = some (Model.Event.restart v t) →
      (t : WithBot Time) ≤ B) :
    ∀ i, Compat.CastReady (r.2.ownKey v) (fun s => decide (r.2.ownKey v ∈ r.2.sel (.c1 s))) B
      (Reads.atCut r v i) := by
  intro i
  induction i with
  | zero =>
    refine ⟨rfl, rfl, fun s hs _ => ?_, bot_le⟩
    change (-1 : Int) = s at hs
    omega
  | succ j ih =>
    by_cases hr : ∃ t, r.2.events[j]? = some (.restart v t)
    · obtain ⟨t, he⟩ := hr
      obtain ⟨hk, hn⟩ := Compat.atCut_succ_restart he
      obtain ⟨h1, h2, h3, -⟩ := ih
      refine ⟨hk.trans h1, ?_, ?_, ?_⟩
      · rw [hn]; exact h2
      · rw [hk, hn]; exact h3
      · rw [hn]; exact hB j t he
    · exact Family.nodeStepOn_succ_exact r hv (Compat.castReady_step _ _ _ _ (fun _ => True)) v j
        (fun _ _ _ => trivial) (fun t h => hr ⟨t, h⟩) ih

/-- A tally recorded at a cut was appended at an earlier event. -/
theorem exists_talliesAt_of_mem (v : V) :
    ∀ i, ∀ q ∈ (Reads.atCut r v i).node.ac.tallies, ∃ j < i, q ∈ Reads.talliesAt r v j := by
  intro i
  induction i with
  | zero => intro q hq; change q ∈ ([] : List _) at hq; cases hq
  | succ j ih =>
    intro q hq
    obtain ⟨qs, hqs, -⟩ := Compat.wMoved_iff.mp (wMoved_atCut_succ (r := r) v (j := j))
    rw [hqs] at hq
    rcases List.mem_append.mp hq with hq | hq
    · refine ⟨j, Nat.lt_succ_self j, ?_⟩
      simp only [Reads.talliesAt, hqs, List.length_append, Nat.add_sub_cancel, List.take_append,
        List.take_length, Nat.sub_self, List.take_zero, List.append_nil]
      exact List.mem_reverse.mpr hq
    · obtain ⟨j', hj', h⟩ := ih q hq
      exact ⟨j', by omega, h⟩

private theorem cutTime_nonneg' (hv : (epbsSystem ep V).Valid r) {i : Nat}
    (hi : i ≤ r.2.events.length) : 0 ≤ r.2.cutTime i := by
  cases i with
  | zero => exact le_rfl
  | succ j =>
    have hj : j < r.2.events.length := hi
    have hv' : r.2.ExecutionValid := hv
    simp only [Model.Run.cutTime, List.getElem?_eq_getElem hj]
    exact (hv'.in_horizon _ (List.getElem_mem hj)).1

/-- **The guard reaches the slot at its deadline.** A node `v` ticking at the HEAD deadline
`ts m + Δ` at event `k`, joined there (restart time at most `ts(m-1)`), has its voting guard at
`m` right after that tick: the tick's `tryHead` sets it unless it was already there. -/
theorem voted_at_deadline (hv : (epbsSystem ep V).Valid r) {v : V} {m k : Nat}
    (he : r.2.events[k]? = some (.tick v (4 * r.1.ΔAC * m + r.1.ΔAC)))
    (hj : (Reads.atCut r v k).node.ac.restartTime ≤
      ((4 * r.1.ΔAC * ((m : Int) - 1) : Time) : WithBot Time)) :
    (Reads.atCut r v (k + 1)).node.ac.voted = (m : Int) := by
  set T : Time := 4 * r.1.ΔAC * m + r.1.ΔAC with hTdef
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hkl : k < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hw : r.1.awake v T = true := hv.tick_awake v T (List.mem_of_getElem? he)
  have hslot : ∀ L : Family.Local ep (Model.pubOf r.1), (Family.params L).slot T = m := by
    intro L
    refine ProtocolBlocks.slot_of_mem _ m ?_ ?_
    · change 4 * r.1.ΔAC * (m : Int) ≤ T; rw [hTdef]; linarith
    · change T < 4 * r.1.ΔAC * ((m + 1 : Nat) : Int); rw [hTdef]; push_cast; linarith
  have hcut1 : r.2.cutTime (k + 1) = T := by simp only [Model.Run.cutTime, he]; rfl
  have mono : ∀ a b, a ≤ b → b ≤ r.2.events.length → r.2.cutTime a ≤ r.2.cutTime b :=
    fun a b hab hb => ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      a b hab hb
  -- the tick's own call leaves the guard at `m`
  have hQ : let L := (Family.tickPre r v k T []).1.st
      Compat.VotedUp T {L with node := (Goldilocks.Node.acCall L.key L.node T .tick).1} := by
    intro L
    obtain ⟨-, inp, hL⟩ := Family.tickPre_nil r v k T
    have h0 : Compat.EmitOnce ((Family.params L).slot T) L.node.ac := by
      have h := emitOnce_atCut hv v k hkl.le
      have hs := ProtocolBlocks.slot_mono (Family.params L) (cutTime_nonneg' hv hkl.le)
        ((mono k (k + 1) (Nat.le_succ k) hkl).trans hcut1.le)
      have h' := h.mono hs
      change Compat.EmitOnce _ L.node.ac
      rw [show L.node = _ from hL]
      exact h'.quiet rfl ⟨[], rfl, by simp⟩
    have hJ : AC.joined (Family.params L) (eraseState L.node.ac) T := by
      unfold AC.joined
      rw [hslot L]
      change L.node.ac.restartTime ≤ _
      rw [show L.node = _ from hL]
      exact hj
    have hT : T = (Family.params L).ts ((Family.params L).slot T) + (Family.params L).Δ := by
      rw [hslot L]; rfl
    refine ⟨Compat.EmitOnce.step (sp := Family.params L) (A := L.node.ac)
      (Goldilocks.Node.frame L.node) T L.key .tick nofun h0, ?_⟩
    change _ ≤ (AC.tick (Family.params L) (eraseState L.node.ac)
      (eraseFrame (Goldilocks.Node.frame L.node)) T L.key).1.voted
    rw [Compat.tick_deadline_voted (eraseState L.node.ac)
      (eraseFrame (Goldilocks.Node.frame L.node)) T L.key hJ hT]
  have hpost := Family.nodeStepOn_tickCall r hv (Compat.votedUp_step T _) v he hw rfl hQ
  have hle := (Compat.emitOnce_iff.mp (emitOnce_atCut hv v (k + 1) hkl)).1
  rw [hcut1] at hle
  have := hpost.2
  rw [hslot] at this hle
  omega

/-- **A seat casts by its deadline** (no regime premise). A node `v` whose key is a seat of the
slot-`m` committee, ticking at the HEAD deadline `ts m + Δ` at event `k`, joined there (restart
time at most `ts(m-1)`) and honest then, has emitted a HEAD of slot `m` signed by its key at an
event `j ≤ k`: that tick's `tryHead` casts, unless the guard was already at `m`, which records
an earlier cast. -/
theorem seat_casts_by_deadline (hv : (epbsSystem ep V).Valid r) {v : V} {m k : Nat}
    (he : r.2.events[k]? = some (.tick v (4 * r.1.ΔAC * m + r.1.ΔAC)))
    (hk : r.2.ownKey v ∈ r.2.sel (.c1 m))
    (hj : (Reads.atCut r v k).node.ac.restartTime ≤
      ((4 * r.1.ΔAC * ((m : Int) - 1) : Time) : WithBot Time))
    (hon : r.2.point.HonestAt v (4 * r.1.ΔAC * m + r.1.ΔAC)) :
    ∃ a j, j ≤ k ∧ EmittedAt r a j ∧ a.signer = r.2.ownKey v ∧ a.slot = m := by
  set T : Time := 4 * r.1.ΔAC * m + r.1.ΔAC with hTdef
  have hkl : k < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hcut1 : r.2.cutTime (k + 1) = T := by simp only [Model.Run.cutTime, he]; rfl
  have mono : ∀ a b, a ≤ b → b ≤ r.2.events.length → r.2.cutTime a ≤ r.2.cutTime b :=
    fun a b hab hb => ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      a b hab hb
  have hvoted : (Reads.atCut r v (k + 1)).node.ac.voted = (m : Int) := voted_at_deadline hv he hj
  have hv' : r.2.ExecutionValid := hv
  obtain ⟨hkey, hmay, hve, -⟩ := castReady_atCut hv v ((r.2.horizon : Time) : WithBot Time)
    (fun _ _ h => WithBot.coe_le_coe.mpr (hv'.in_horizon _ (List.mem_of_getElem? h)).2) (k + 1)
  obtain ⟨q, hq, a, hqa, has, hsg⟩ := hve m hvoted (by rw [hmay]; exact decide_eq_true hk)
  obtain ⟨j, hjk, hqj⟩ := exists_talliesAt_of_mem v (k + 1) q hq
  rw [hkey] at hsg
  have hkv : r.2.key a.signer = v := by rw [hsg]; exact r.2.key.apply_symm_apply v
  obtain ⟨e, hev, het⟩ := cast_event r hv hqj hqa
  have hqT : q.time ≤ T := by
    rw [← het, ← hcut1]
    have : r.2.cutTime (j + 1) = e.time := by simp only [Model.Run.cutTime, hev]
    rw [← this]
    exact mono (j + 1) (k + 1) (by omega) hkl
  refine ⟨a, j, by omega, emittedAt_iff.mpr ⟨q, hkv ▸ hqj, hqa, ?_⟩, hsg, has⟩
  rw [hkv]
  exact fun hf => hon (r.2.point.faultyAt_mono hqT hf)

/-- **Every honest seat casts its HEAD** (ePBS's `vote_of_awake_joined_at`, stock
Goldilocks/Lemmas/Growing/Healing/Clean/HalfCommittee.lean, `half_committee_at`). Under the
Healthy awake clause from the GST `g`, a seat of the slot-`s` committee whose key is honest at
the horizon emits a HEAD of slot `s`, for `1 ≤ s` with `g ≤ ts(s-1)` and `ts s + 3Δ ≤ z ≤`
horizon: it ticks at the deadline `ts s + Δ` (`tick_total`), and its restarts are wakes, so at
or before `max g 0 ≤ ts(s-1)`; `seat_casts_by_deadline` does the rest. The form of the `hcast`
input of `honestReadMajority_of_casts`. -/
theorem honest_seat_casts (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hzH : z ≤ r.2.horizon)
    (hawake : ∀ v t, max g 0 ≤ t → t ≤ r.2.horizon → r.2.point.HonestAt v t →
      r.1.awake v t = true) :
    ∀ s, 1 ≤ s → g ≤ 4 * r.1.ΔAC * (s - 1 : Nat) →
      4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z → ∀ k ∈ r.2.sel (.c1 s),
        r.2.point.HonestAt (r.2.key k) r.2.horizon →
        ∃ a j, EmittedAt r a j ∧ a.signer = k ∧ a.slot = s := by
  intro s hs1 hg hz k hk hon
  have hv' : r.2.ExecutionValid := hv
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  set v := r.2.key k with hvdef
  have hkv : r.2.ownKey v = k := r.2.key.symm_apply_apply k
  have hs' : ((s - 1 : Nat) : Int) = (s : Int) - 1 := by omega
  have hmono : ∀ t, t ≤ r.2.horizon → r.2.point.HonestAt v t :=
    fun t ht hf => hon (r.2.point.faultyAt_mono ht hf)
  have h0 : (0 : Time) ≤ 4 * r.1.ΔAC * ((s : Int) - 1) := by
    have : (0 : Int) ≤ (s : Int) - 1 := by omega
    positivity
  set T : Time := 4 * r.1.ΔAC * s + r.1.ΔAC with hTdef
  have hTH : T ≤ r.2.horizon := by rw [hTdef]; linarith
  have hgT : max g 0 ≤ T := by
    rw [hs'] at hg
    refine max_le ?_ ?_ <;> rw [hTdef] <;> nlinarith
  have hwT := hawake v T hgT hTH (hmono T hTH)
  have hmem := hv'.tick_total v T (by rw [hTdef]; positivity) hTH (hmono T hTH) hwT
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
  -- every restart of `v` is a wake, at or before `max g 0`
  have hB : ∀ (j : Nat) (t : Time), r.2.events[j]? = some (Model.Event.restart v t) →
      (t : WithBot Time) ≤ ((max g 0 : Time) : WithBot Time) := by
    intro j t he
    have hm := List.mem_of_getElem? he
    obtain ⟨-, haw, hasl⟩ := hv'.restart_at_wake v t hm
    have htH : t ≤ r.2.horizon := (hv'.in_horizon _ hm).2
    refine WithBot.coe_le_coe.mpr ?_
    by_contra hlt
    push Not at hlt
    have h1 : max g 0 ≤ t - 1 := Int.le_sub_one_iff.mpr hlt
    have h2 : t - 1 ≤ r.2.horizon := by linarith
    have := hawake v (t - 1) h1 h2 (hmono _ h2)
    rw [hasl] at this
    cases this
  obtain ⟨-, -, -, hrt⟩ := castReady_atCut hv v _ hB i
  obtain ⟨a, j, -, ha, hsg, has⟩ := seat_casts_by_deadline hv hi (hkv ▸ hk)
    (hrt.trans (WithBot.coe_le_coe.mpr (max_le (by rw [hs'] at hg; exact hg) h0)))
    (hmono T hTH)
  exact ⟨a, j, ha, hsg.trans hkv, has⟩

end Consensus.EpbsGoldilocks

end
