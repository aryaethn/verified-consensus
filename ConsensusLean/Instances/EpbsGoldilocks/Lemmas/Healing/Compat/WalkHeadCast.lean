module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress

/-! # Honest HEAD targets are presented walk heads

`tryHead` (Spec/AC.lean) emits `present x`, where `x` is the walk head `H` when every FULL edge
below `H` is sampled before the slot's deadline, and otherwise the deepest such ancestor (or the
floor). `HonestHeadPresented` states that the fallback never fires: for every honest emitted HEAD
there is a state `A` on which `tryHead` emits the ballot, whose walk head `H` is ready in that
sense, and the ballot targets `present H`. `HonestHeadWalkHead` adds, for casts in a
fixed-viability window, that `H`'s beacon is a viable head of the cast frame or has a viable
current-slot child. Both assume a run healthy from `g`, with `g` before the cast's previous slot
(the deadline cast is then the tick's, `deadline_cast_is_tick`). Both are named inputs here. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **Honest HEAD targets are presented walk heads.** For every tally of an honest node that
emitted a HEAD ballot `a`, some state `A` on which `tryHead` emits `a` in the cast frame has every
FULL edge below its walk head `H` sampled before the deadline (so `tryHead` does not fall back),
and `a.target = present H`. -/
def HonestHeadPresented (r : (epbsSystem ep V).Run) (g : Time) : Prop :=
  (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r →
  ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (a : HeadVote (Fintype.card V)),
    q ∈ Reads.talliesAt r y j → q.emittedHead = some a → r.2.point.HonestAt y q.time →
    g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) → 0 < a.slot →
    let sp := Family.params (Reads.atCut r y j)
    ∃ A, (∃ self em, em ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ em.msg = .head a) ∧
      let H := (AC.walk sp A q.frame q.time false).2.1
      (∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ H →
        ReadyPayload C A.holds (fun E => ∃ u < sp.ts (sp.slot q.time) + sp.Δ,
          (⟨E.slot, E.root, E.payload⟩, u) ∈ A.observations) id) ∧
      ∃ k, a.target = AC.present H ((AC.beacon sp q.frame H).slot == sp.slot q.time || k)

theorem honestHeadPresented_iff {r : (epbsSystem ep V).Run} {g : Time} :
    HonestHeadPresented r g ↔
    (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r →
    ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (a : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r y j → q.emittedHead = some a → r.2.point.HonestAt y q.time →
      g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) → 0 < a.slot →
      let sp := Family.params (Reads.atCut r y j)
      ∃ A, (∃ self em, em ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ em.msg = .head a) ∧
        let H := (AC.walk sp A q.frame q.time false).2.1
        (∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ H →
          ReadyPayload C A.holds (fun E => ∃ u < sp.ts (sp.slot q.time) + sp.Δ,
            (⟨E.slot, E.root, E.payload⟩, u) ∈ A.observations) id) ∧
        ∃ k, a.target = AC.present H ((AC.beacon sp q.frame H).slot == sp.slot q.time || k) :=
  Iff.rfl

/-- **Honest HEAD targets are presented walk heads at a viable head, for casts selected by `P`**
(`P y j`: the cast of `y` in event `j` lies in a window where FG viability is fixed, adv6 §49).
As `HonestHeadPresented`, and in addition `H`'s beacon is a viable head of the cast frame, or it
has a current-slot child that is (the fresh-FULL gate case: a FULL child whose envelope came
after the freeze stops the walk at its PENDING parent, adv6 §50). -/
def HonestHeadWalkHead (r : (epbsSystem ep V).Run) (g : Time) (P : V → Nat → Prop) : Prop :=
  (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r →
  ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (a : HeadVote (Fintype.card V)),
    P y j → q ∈ Reads.talliesAt r y j → q.emittedHead = some a →
    r.2.point.HonestAt y q.time →
    g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) → 0 < a.slot →
    let sp := Family.params (Reads.atCut r y j)
    ∃ A, (∃ self em, em ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ em.msg = .head a) ∧
      let H := (AC.walk sp A q.frame q.time false).2.1
      (∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ H →
        ReadyPayload C A.holds (fun E => ∃ u < sp.ts (sp.slot q.time) + sp.Δ,
          (⟨E.slot, E.root, E.payload⟩, u) ∈ A.observations) id) ∧
      ∃ k, a.target = AC.present H ((AC.beacon sp q.frame H).slot == sp.slot q.time || k) ∧
      (AC.beacon sp q.frame H ∈ q.frame.viableHeads ∨
        ∃ C ∈ q.frame.viableHeads, C.parent = some (AC.beacon sp q.frame H).root ∧
          C.slot = sp.slot q.time)

theorem honestHeadWalkHead_iff {r : (epbsSystem ep V).Run} {g : Time} {P : V → Nat → Prop} :
    HonestHeadWalkHead r g P ↔
    (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r →
    ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (a : HeadVote (Fintype.card V)),
      P y j → q ∈ Reads.talliesAt r y j → q.emittedHead = some a →
      r.2.point.HonestAt y q.time →
      g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) → 0 < a.slot →
      let sp := Family.params (Reads.atCut r y j)
      ∃ A, (∃ self em, em ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ em.msg = .head a) ∧
        let H := (AC.walk sp A q.frame q.time false).2.1
        (∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ H →
          ReadyPayload C A.holds (fun E => ∃ u < sp.ts (sp.slot q.time) + sp.Δ,
            (⟨E.slot, E.root, E.payload⟩, u) ∈ A.observations) id) ∧
        ∃ k, a.target = AC.present H ((AC.beacon sp q.frame H).slot == sp.slot q.time || k) ∧
        (AC.beacon sp q.frame H ∈ q.frame.viableHeads ∨
          ∃ C ∈ q.frame.viableHeads, C.parent = some (AC.beacon sp q.frame H).root ∧
            C.slot = sp.slot q.time) := Iff.rfl


namespace AC

open Classical in
/-- **A `tryHead` ballot targets the presented walk head when the head is ready.** If `tryHead`
emits `v`, and the cast is before the deadline or every FULL edge below the walk head `H` is
sampled before the deadline, then `H` is so sampled and `v.target = present H`. -/
theorem tryHead_target_walkHead {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {self : Fin sp.n} {e : Em sp} {v : HeadVote sp.n}
    (hF : Φ.F ∈ Φ.tree) (he : e ∈ (tryHead sp A Φ t self).2) (hv : e.msg = .head v)
    (readyOrEarly : t < sp.ts (sp.slot t) + sp.Δ ∨
      ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ (walk sp A Φ t false).2.1 →
        ReadyPayload B A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
          (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id) :
    (∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ (walk sp A Φ t false).2.1 →
        ReadyPayload B A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
          (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id) ∧
      ∃ k, v.target = present (walk sp A Φ t false).2.1
        ((beacon sp Φ (walk sp A Φ t false).2.1).slot == sp.slot t || k) := by
  have hE : (walk sp A Φ t false).2.1.status = .empty → _ := walk_head_emptyOk hF
  unfold tryHead at he
  dsimp only at he
  split at he
  · simp at he
  generalize hw : walk sp A Φ t false = w at he readyOrEarly hE ⊢
  obtain ⟨U, H, d⟩ := w
  dsimp only at he readyOrEarly hE ⊢
  split at he
  · simp at he
  rename_i hgate
  split at he
  · simp at he
  let ready := fun x => ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ x →
    ReadyPayload B A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
      (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id
  have hH : ready H := by
    rcases readyOrEarly with hearly | h
    · by_contra hn
      exact hgate ⟨hearly, Or.inr (Or.inr hn)⟩
    · exact h
  refine ⟨hH, ?_⟩
  obtain rfl := List.mem_singleton.mp he
  have h := congrArg Ballot.target (Message.head.inj hv).symm
  rw [h, ite_eq_left hH]
  split
  · rename_i hc
    obtain ⟨hr, st⟩ := H
    cases st with
    | pending => exact ⟨true, by simp [present]⟩
    | empty => exact (hc.2 (hE rfl)).elim
    | full => simp [present] at hc
  · exact ⟨false, by simp⟩


open Classical in
/-- **An emitted EMPTY HEAD is in its walk's recorded domain or is the walk's anchor**: the
presentation guard relabels every other EMPTY cast to its PENDING node. -/
theorem tryHead_empty_emptyOk {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {self : Fin sp.n} {e : Em sp} {v : HeadVote sp.n}
    (he : e ∈ (tryHead sp A Φ t self).2) (hv : e.msg = .head v)
    (hs : v.target.status = .empty) :
    ∃ a d, (walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) ∧
      (d v.target ∨ a = v.target) := by
  unfold tryHead at he
  dsimp only at he
  split at he
  · simp at he
  generalize walk sp A Φ t false = w at he ⊢
  obtain ⟨U, H, d⟩ := w
  dsimp only at he ⊢
  split at he
  · simp at he
  split at he
  · simp at he
  obtain rfl := List.mem_singleton.mp he
  rw [← congrArg Ballot.target (Message.head.inj hv)] at hs ⊢
  dsimp only at hs ⊢
  have hnP := relabel_not_of_ne (ne_of_eq_of_ne hs (by decide))
  have hR := relabel_eq_of_ne (ne_of_eq_of_ne hs (by decide))
  rw [hR] at hs ⊢
  obtain ⟨a', d', hq, hd⟩ := Classical.not_not.mp fun h => hnP ⟨hs, h⟩
  refine ⟨a', d', hq, ?_⟩
  rw [present_eq_of_empty hs]
  exact hd

open Classical in
/-- **`tryHead` emits once its guard passes**: joined, not yet voted in the slot, at the
deadline, with HEAD permission. -/
theorem tryHead_emits_at_deadline {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {self : Fin sp.n} (hj : joined sp A t)
    (hvoted : A.voted ≠ (sp.slot t : Int)) (ht : t = sp.ts (sp.slot t) + sp.Δ)
    (hmay : A.mayHead (sp.slot t) = true) :
    ∃ em ∈ (tryHead sp A Φ t self).2, ∃ v, em.msg = .head v := by
  unfold tryHead
  dsimp only
  have c1 : ¬(¬joined sp A t ∨ A.voted = (sp.slot t : Int) ∨ sp.ts (sp.slot t) + sp.Δ < t) := by
    rw [← ht]; simp [hj, hvoted]
  simp only [c1, ↓reduceIte]
  generalize walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  dsimp only
  have c2' : ¬(t < sp.ts (sp.slot t) + sp.Δ) := by rw [← ht]; simp
  simp only [c2', false_and, ↓reduceIte, hmay, not_true_eq_false]
  exact ⟨_, List.mem_singleton_self _, _, rfl⟩

open Classical in
/-- **The read point and result tallies of a `tryHead` emission**: the emitted read point
records one new tally over `A`'s and keeps `A`'s envelopes and observations, and the result's
tallies extend the read point's. -/
theorem tryHead_readPoint {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {self : Fin sp.n} {em : Em sp}
    (he : em ∈ (tryHead sp A Φ t self).2) :
    (∃ q, em.readPoint.tallies = q :: A.tallies) ∧ em.readPoint.envelopes = A.envelopes ∧
      em.readPoint.observations = A.observations ∧
      ∃ xs, (tryHead sp A Φ t self).1.tallies = xs ++ em.readPoint.tallies := by
  have hopt (R : State sp.n) : ∃ xs, (optimistic sp R Φ t).tallies = xs ++ R.tallies := by
    unfold optimistic record
    dsimp only
    split <;> split <;> (try split) <;> first | exact ⟨[], rfl⟩ | exact ⟨[_], rfl⟩
  have hwT : ∃ q, (walk sp A Φ t false).1.tallies = q :: A.tallies := ⟨_, rfl⟩
  have hwE : (walk sp A Φ t false).1.envelopes = A.envelopes := rfl
  have hwO : (walk sp A Φ t false).1.observations = A.observations := rfl
  unfold tryHead at he ⊢
  dsimp only at he ⊢
  split at he
  · cases he
  rename_i h1
  simp only [h1, ↓reduceIte]
  generalize walk sp A Φ t false = w at he hwT hwE hwO ⊢
  obtain ⟨U, H, d⟩ := w
  dsimp only at he hwT hwE hwO ⊢
  split at he
  · cases he
  rename_i h2
  simp only [h2, ↓reduceIte]
  split at he
  · cases he
  rename_i h3
  simp only [h3, ↓reduceIte]
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨q, hq⟩ := hwT
  refine ⟨⟨_, by simp only [hq, List.modifyHead_cons]; rfl⟩, hwE, hwO, ?_⟩
  obtain ⟨xs, hxs⟩ := hopt (receive sp _ t _)
  exact ⟨xs, hxs⟩

end AC


variable {r : (epbsSystem ep V).Run}

/-- **An honest EMPTY HEAD ballot is in its cast tally's recorded domain or is the tally's walk
anchor** (the presentation guard, run level). -/
theorem emitted_empty_emptyOk (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a)
    (hs : a.target.status = .empty) :
    ∃ aq dq, q.walkDomain = some (aq, dq) ∧ (dq a.target ∨ aq = a.target) := by
  obtain ⟨A, -, -, -, -, -, -, hW, -, -, -, -, ⟨self, em, hem, hm⟩, -⟩ :=
    walkInput_of_head_cast_lower r hv hq hqa
  obtain ⟨aq, dq, hb, hd⟩ := AC.tryHead_empty_emptyOk hem hm hs
  rw [hW] at hb
  exact ⟨aq, dq, by simpa using hb, hd⟩

/-- **A cast before its slot's deadline targets the presented walk head**: `tryHead`'s guard
requires the walk head to be ready. -/
theorem honestHead_presented_early (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a) :
    let sp := Family.params (Reads.atCut r y j)
    q.time < sp.ts (sp.slot q.time) + sp.Δ →
    ∃ A, (∃ self em, em ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ em.msg = .head a) ∧
      let H := (AC.walk sp A q.frame q.time false).2.1
      (∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ H →
        ReadyPayload C A.holds (fun E => ∃ u < sp.ts (sp.slot q.time) + sp.Δ,
          (⟨E.slot, E.root, E.payload⟩, u) ∈ A.observations) id) ∧
      ∃ k, a.target = AC.present H ((AC.beacon sp q.frame H).slot == sp.slot q.time || k) := by
  intro sp hlt
  obtain ⟨A, -, -, -, -, -, -, -, -, -, -, -, ⟨self, em, hem, hm⟩, -⟩ :=
    walkInput_of_head_cast_lower r hv hq hqa
  exact ⟨A, ⟨self, em, hem, hm⟩,
    AC.tryHead_target_walkHead (cast_frame_F_mem r hv hq hqa) hem hm (Or.inl hlt)⟩


/-- **The state at a tick is the state at a strictly earlier cut** when the node has no restart
at the tick's time: every earlier event at that time is another node's (a tick of the same node
at the same time is the event itself, a delivery comes after the tick). -/
theorem tick_state_preCut (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat} {T : Time}
    (he : r.2.events[j]? = some (.tick y T))
    (hnr : ∀ k : Nat, r.2.events[k]? ≠ some (.restart y T)) (hT : 0 < T) :
    ∃ k ≤ j, r.2.cutTime k < T ∧ Reads.atCut r y k = Reads.atCut r y j := by
  classical
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have keyLe {i l : Nat} {A B} (hi : r.2.events[i]? = some A) (hl : r.2.events[l]? = some B)
      (hil : i < l) : Model.Event.keyLe A B := by
    have h1 := (List.getElem?_eq_some_iff.mp hi).1
    have h2 := (List.getElem?_eq_some_iff.mp hl).1
    rw [← (List.getElem?_eq_some_iff.mp hi).2, ← (List.getElem?_eq_some_iff.mp hl).2]
    exact List.pairwise_iff_getElem.mp hv.sorted i l h1 h2 hil
  -- the first index from which every event before `j` is at time `T`
  have hex : ∃ k, k ≤ j ∧ ∀ i, k ≤ i → i < j → ∀ ev, r.2.events[i]? = some ev → ev.time = T :=
    ⟨j, le_rfl, fun i h1 h2 => absurd h2 (by omega)⟩
  let k := Nat.find hex
  have hk : k ≤ j ∧ ∀ i, k ≤ i → i < j → ∀ ev, r.2.events[i]? = some ev → ev.time = T :=
    Nat.find_spec hex
  refine ⟨k, hk.1, ?_, ?_⟩
  · -- the event before `k` is strictly earlier
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0]; exact hT
    obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hmin := Nat.find_min hex (show m < k by omega)
    have hml : m < r.2.events.length := by omega
    obtain ⟨ev, hev⟩ : ∃ ev, r.2.events[m]? = some ev := ⟨_, List.getElem?_eq_getElem hml⟩
    rw [hm]
    simp only [Model.Run.cutTime, hev]
    have hle : ev.time ≤ T := by
      rcases keyLe hev he (by omega) with h | ⟨h, -⟩
      · exact h.le
      · exact h.le
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso
      apply hmin
      refine ⟨by omega, fun i hi1 hi2 ev' hev' => ?_⟩
      rcases Nat.eq_or_lt_of_le hi1 with rfl | hlt
      · rw [hev] at hev'; cases hev'; exact h
      · exact hk.2 i (by omega) hi2 ev' hev'
  · -- no event of `y` lies in `[k, j)`
    have hother : ∀ i, k ≤ i → i < j → ∀ ev, r.2.events[i]? = some ev → ev.node ≠ y := by
      intro i hi1 hi2 ev hev hnode
      have htime := hk.2 i hi1 hi2 ev hev
      rcases keyLe hev he hi2 with h | ⟨-, hph⟩
      · rw [htime] at h; exact lt_irrefl _ h
      cases ev with
      | restart w t =>
        change w = y at hnode; change t = T at htime
        subst hnode htime
        exact hnr i hev
      | tick w t =>
        change w = y at hnode; change t = T at htime
        subst hnode htime
        have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
        have heq : r.2.events[i] = r.2.events[j] := Option.some.inj
          ((List.getElem?_eq_getElem hil).symm.trans
            (hev.trans ((List.getElem?_eq_getElem hjl).symm.trans he).symm))
        have := (List.Nodup.getElem_inj_iff hv.nodup).mp heq
        omega
      | deliver w o t =>
        simp [Model.Event.phase] at hph
    suffices ∀ n, k + n ≤ j → Reads.atCut r y (k + n) = Reads.atCut r y k by
      have h := this (j - k) (by omega)
      rw [show k + (j - k) = j by omega] at h
      exact h.symm
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have e := (Family.atCut_succ_other (r := r) y (i := k + n)
        (hother (k + n) (by omega) (by omega))).1
      rw [show k + (n + 1) = k + n + 1 by omega, e]
      exact ih (by omega)


end Consensus.EpbsGoldilocks

end
