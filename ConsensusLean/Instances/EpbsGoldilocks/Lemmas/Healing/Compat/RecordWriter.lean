module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance

/-! # Writers of the confirmed record

Every change of an AC state's `latestConfirmed` is made by `record`, inside an optimistic step on
an exact input (`OptimisticInput`: after an inbound message or block, or after an own HEAD) or
inside a regular confirmation of the tick that is not vetoed; the selection does not extend the
record it replaces. `RecordWrite` states this at a logged AC entry, with the exact view, frame
and input. -/

public section

namespace Consensus.EpbsGoldilocks.Compat

open Goldilocks.AC (ACParams)

section AC

variable {sp : ACParams}

open Classical in
/-- How one AC call `c` at time `t` from `A` (frame `Ψ`, emissions `es`) to `A'` wrote `x` into
the record: an optimistic selection of `x` on an exact input `U`, or a regular confirmation of
`x` in a tally the call appended, not vetoed; either way `x` does not extend the record it
replaces. -/
def ACWrite (A : State sp.n) (Ψ : Frame sp.n) (t : Time) (c : (epbsAC sp).Call)
    (es : List (AC.Em sp)) (A' : State sp.n) (x : Node) : Prop :=
  (∃ U, ((∃ h ∈ es, ∃ v, h.msg = .head v ∧ U = AC.receive sp h.readPoint t h.msg) ∨
      (∃ m, c = .message m ∧ U = AC.receive sp (eraseState A) t m) ∨
      (∃ B, c = .block B ∧
        U = (if ∃ D u, (D, u) ∈ (eraseState A).blocks ∧ D.root = (eraseBlock B).root then
          eraseState A else
          {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks}))) ∧
    Confirmation.optimisticSelect sp (eraseFrame Ψ) t (AC.joined sp U t)
      (AC.veto sp U (eraseFrame Ψ) t) (U.headView (eraseFrame Ψ) (sp.slot t) ⊤) = some x ∧
    ¬ Extends (eraseFrame Ψ) x U.latestConfirmed) ∨
  (∃ q ∈ A'.tallies.take (A'.tallies.length - A.tallies.length), q.kind = .regular ∧
    q.frame = eraseFrame Ψ ∧ Confirmation.getConfirmation q.frame q.slot q.heads = some x ∧
    ¬ AC.veto sp (eraseState A) (eraseFrame Ψ) t x ∧
    ¬ Extends (eraseFrame Ψ) x A.latestConfirmed)

private theorem record_lc (U : State sp.n) (Φ : Frame sp.n) (x : Node) :
    (AC.record sp U Φ x).latestConfirmed = U.latestConfirmed ∨
      ((AC.record sp U Φ x).latestConfirmed = x ∧ ¬ Extends Φ x U.latestConfirmed) := by
  classical
  unfold AC.record
  split
  · exact Or.inl rfl
  · rename_i h
    exact Or.inr ⟨rfl, h⟩

private theorem optimistic_lc (U : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (AC.optimistic sp U Φ t).latestConfirmed = U.latestConfirmed ∨
      (Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
        (U.headView Φ (sp.slot t) ⊤) = some (AC.optimistic sp U Φ t).latestConfirmed ∧
        ¬ Extends Φ (AC.optimistic sp U Φ t).latestConfirmed U.latestConfirmed) := by
  classical
  unfold AC.optimistic
  dsimp only
  split_ifs
  all_goals
    split
    · exact Or.inl rfl
    · rename_i x hx
      rcases record_lc _ Φ x with h | ⟨h1, h2⟩
      · exact Or.inl h
      · refine Or.inr ⟨?_, ?_⟩
        · rw [h1]
          exact hx
        · rw [h1]
          exact h2

/-- The record after a HEAD attempt: unchanged, or written by the optimistic step on the pool
with the emitted HEAD received. -/
private def HeadWrite (B : State sp.n) (Φ : Frame sp.n) (t : Time)
    (out : State sp.n × List (AC.Em sp)) : Prop :=
  out.1.latestConfirmed = B.latestConfirmed ∨
    ∃ h ∈ out.2, ∃ v, h.msg = .head v ∧
      Confirmation.optimisticSelect sp Φ t (AC.joined sp (AC.receive sp h.readPoint t h.msg) t)
        (AC.veto sp (AC.receive sp h.readPoint t h.msg) Φ t)
        ((AC.receive sp h.readPoint t h.msg).headView Φ (sp.slot t) ⊤) =
          some out.1.latestConfirmed ∧
      ¬ Extends Φ out.1.latestConfirmed (AC.receive sp h.readPoint t h.msg).latestConfirmed

private theorem headWrite_vote {B R : State sp.n} (Φ : Frame sp.n) (t : Time) (b : HeadVote sp.n)
    (d : Option (Goldilocks.DutyHead sp.n (List (Goldilocks.FG.Att sp.n)) (Header sp.n)))
    (hR : R.latestConfirmed = B.latestConfirmed) :
    HeadWrite B Φ t (AC.optimistic sp (AC.receive sp R t (.head b)) Φ t,
      [⟨.head b, R, d⟩]) := by
  rcases optimistic_lc (AC.receive sp R t (.head b)) Φ t with h | h
  · left
    rw [h, (AC.receive_locks (.head b)).2, hR]
  · exact Or.inr ⟨_, List.mem_singleton_self _, b, rfl, h⟩

private theorem headWrite_tryHead (B : State sp.n) (Φ : Frame sp.n) (t : Time)
    (self : Fin sp.n) : HeadWrite B Φ t (AC.tryHead sp B Φ t self) := by
  unfold AC.tryHead
  dsimp only
  split
  · exact Or.inl rfl
  have hl : (AC.walk sp B Φ t false).1.latestConfirmed = B.latestConfirmed := rfl
  generalize AC.walk sp B Φ t false = w at hl
  obtain ⟨U, H, d⟩ := w
  dsimp only at hl ⊢
  split
  · exact Or.inl rfl
  split
  · exact Or.inl hl
  · exact headWrite_vote Φ t _ _ hl

private theorem record_tallies (U : State sp.n) (Φ : Frame sp.n) (x : Node) :
    (AC.record sp U Φ x).tallies = U.tallies := by
  classical
  unfold AC.record
  split <;> rfl

private theorem regular_lc (A : State sp.n) (Φ : Frame sp.n) (t : Time) (s : Nat) :
    (AC.regular sp A Φ t s).latestConfirmed = A.latestConfirmed ∨
      ∃ q, (AC.regular sp A Φ t s).tallies = q :: A.tallies ∧ q.kind = .regular ∧ q.frame = Φ ∧
        Confirmation.getConfirmation q.frame q.slot q.heads =
          some (AC.regular sp A Φ t s).latestConfirmed ∧
        ¬ AC.veto sp A Φ t (AC.regular sp A Φ t s).latestConfirmed ∧
        ¬ Extends Φ (AC.regular sp A Φ t s).latestConfirmed A.latestConfirmed := by
  classical
  let V : Declaration sp.n Node := {A.headView Φ s ⊤ with
    support := (A.headView Φ s (Goldilocks.AC.ETime.of (sp.ts s + 2 * sp.Δ))).support}
  let q : Tally sp.n := ⟨.regular, Φ, t, s, V, none, none, none⟩
  have hreg : ∀ x, Confirmation.getConfirmation Φ s V = some x →
      ¬ AC.veto sp A Φ t x → ∀ L : List Lock,
      let U : State sp.n := {A with
        saved := Function.update A.saved (s : Int) (Confirmation.getConfirmation Φ s V),
        tallies := q :: A.tallies}
      ({AC.record sp U Φ x with locks := L} : State sp.n).latestConfirmed = A.latestConfirmed ∨
        ∃ q', ({AC.record sp U Φ x with locks := L} : State sp.n).tallies = q' :: A.tallies ∧
          q'.kind = .regular ∧ q'.frame = Φ ∧
          Confirmation.getConfirmation q'.frame q'.slot q'.heads =
            some ({AC.record sp U Φ x with locks := L} : State sp.n).latestConfirmed ∧
          ¬ AC.veto sp A Φ t ({AC.record sp U Φ x with locks := L} : State sp.n).latestConfirmed ∧
          ¬ Extends Φ ({AC.record sp U Φ x with locks := L} : State sp.n).latestConfirmed
            A.latestConfirmed := by
    intro x hx hveto L U
    rcases record_lc U Φ x with h | ⟨h1, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨q, record_tallies U Φ x, rfl, rfl, ?_, ?_, ?_⟩
      · change _ = some (AC.record sp U Φ x).latestConfirmed
        rw [h1]; exact hx
      · change ¬ AC.veto sp A Φ t (AC.record sp U Φ x).latestConfirmed
        rw [h1]; exact hveto
      · change ¬ Extends Φ (AC.record sp U Φ x).latestConfirmed U.latestConfirmed
        rw [h1]; exact h2
  unfold AC.regular
  dsimp only
  split
  · exact Or.inl rfl
  · rename_i x hx
    split
    · exact Or.inl rfl
    · rename_i hveto
      exact hreg x hx hveto _

private theorem regular_tallies (A : State sp.n) (Φ : Frame sp.n) (t : Time) (s : Nat) :
    ∃ q, (AC.regular sp A Φ t s).tallies = q :: A.tallies := by
  classical
  unfold AC.regular
  dsimp only
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨_, record_tallies _ _ _⟩

private theorem take_diff {A A' : State sp.n} {qs : List (Tally sp.n)}
    (h : A'.tallies = qs ++ A.tallies) :
    A'.tallies.take (A'.tallies.length - A.tallies.length) = qs := by
  rw [h, List.length_append, Nat.add_sub_cancel, List.take_left]

open Classical in
/-- The inputs of an outer optimistic step: after an inbound message or block. -/
private def OuterInput (A : State sp.n) (t : Time) (c : (epbsAC sp).Call) (U : State sp.n) :
    Prop :=
  (∃ m, c = .message m ∧ U = AC.receive sp (eraseState A) t m) ∨
  (∃ B, c = .block B ∧
    U = (if ∃ D u, (D, u) ∈ (eraseState A).blocks ∧ D.root = (eraseBlock B).root then
      eraseState A else
      {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks}))

private theorem write_of_head {A B : State sp.n} {Ψ : Frame sp.n} {t : Time}
    {c : (epbsAC sp).Call} (self : Fin sp.n)
    (hB : B.latestConfirmed = A.latestConfirmed ∨ ∃ U, OuterInput A t c U ∧
      Confirmation.optimisticSelect sp (eraseFrame Ψ) t (AC.joined sp U t)
        (AC.veto sp U (eraseFrame Ψ) t) (U.headView (eraseFrame Ψ) (sp.slot t) ⊤) =
          some B.latestConfirmed ∧
      ¬ Extends (eraseFrame Ψ) B.latestConfirmed U.latestConfirmed) :
    (AC.tryHead sp B (eraseFrame Ψ) t self).1.latestConfirmed = A.latestConfirmed ∨
      ACWrite A Ψ t c (AC.tryHead sp B (eraseFrame Ψ) t self).2
        (AC.tryHead sp B (eraseFrame Ψ) t self).1
        (AC.tryHead sp B (eraseFrame Ψ) t self).1.latestConfirmed := by
  rcases headWrite_tryHead B (eraseFrame Ψ) t self with h | ⟨h, hh, v, hv, hsel, hext⟩
  · rw [h]
    rcases hB with hB | ⟨U, hU, hsel, hext⟩
    · exact Or.inl hB
    · exact Or.inr (Or.inl ⟨U, Or.inr hU, hsel, hext⟩)
  · exact Or.inr (Or.inl ⟨_, Or.inl ⟨h, hh, v, hv, rfl⟩, hsel, hext⟩)

private theorem outer_lc (A U : State sp.n) (Ψ : Frame sp.n) (t : Time) (c : (epbsAC sp).Call)
    (hU : OuterInput A t c U) (hl : U.latestConfirmed = A.latestConfirmed) :
    (AC.optimistic sp U (eraseFrame Ψ) t).latestConfirmed = A.latestConfirmed ∨
      ∃ U', OuterInput A t c U' ∧
        Confirmation.optimisticSelect sp (eraseFrame Ψ) t (AC.joined sp U' t)
          (AC.veto sp U' (eraseFrame Ψ) t) (U'.headView (eraseFrame Ψ) (sp.slot t) ⊤) =
            some (AC.optimistic sp U (eraseFrame Ψ) t).latestConfirmed ∧
        ¬ Extends (eraseFrame Ψ) (AC.optimistic sp U (eraseFrame Ψ) t).latestConfirmed
          U'.latestConfirmed := by
  rcases optimistic_lc U (eraseFrame Ψ) t with h | ⟨hsel, hext⟩
  · exact Or.inl (h.trans hl)
  · exact Or.inr ⟨U, hU, hsel, hext⟩

/-- **Every AC call but a restart leaves the record or writes it as `ACWrite` says.** -/
theorem lc_step (A : State sp.n) (Ψ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (c : (epbsAC sp).Call) (hc : c ≠ .restart) :
    ((epbsAC sp).step self A Ψ t c).1.latestConfirmed = A.latestConfirmed ∨
      ACWrite A Ψ t c ((epbsAC sp).step self A Ψ t c).2 ((epbsAC sp).step self A Ψ t c).1
        ((epbsAC sp).step self A Ψ t c).1.latestConfirmed := by
  classical
  cases c with
  | restart => exact absurd rfl hc
  | toFG => exact Or.inl rfl
  | proposal =>
    left
    change (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1.latestConfirmed = _
    unfold AC.proposal
    dsimp only
    split <;> rfl
  | message m =>
    exact write_of_head self (outer_lc A _ Ψ t (.message m) (Or.inl ⟨m, rfl, rfl⟩)
      (AC.receive_locks m).2)
  | block B =>
    refine write_of_head self (outer_lc A _ Ψ t (.block B) (Or.inr ⟨B, rfl, rfl⟩) ?_)
    split <;> rfl
  | tick =>
    change (AC.tick sp (eraseState A) (eraseFrame Ψ) t self).1.latestConfirmed = _ ∨
      ACWrite A Ψ t .tick (AC.tick sp (eraseState A) (eraseFrame Ψ) t self).2
        (AC.tick sp (eraseState A) (eraseFrame Ψ) t self).1
        (AC.tick sp (eraseState A) (eraseFrame Ψ) t self).1.latestConfirmed
    unfold AC.tick
    dsimp only
    split
    · exact Or.inl rfl
    split
    · exact write_of_head (B := eraseState A) self (Or.inl rfl)
    split
    · have hU : ∃ qs, (if sp.slot t = 0 then eraseState A else
          AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)).tallies =
            qs ++ A.tallies ∧
          ((if sp.slot t = 0 then eraseState A else
            AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)).latestConfirmed =
              A.latestConfirmed ∨
          ∃ q ∈ qs, q.kind = .regular ∧ q.frame = eraseFrame Ψ ∧
            Confirmation.getConfirmation q.frame q.slot q.heads =
              some (if sp.slot t = 0 then eraseState A else
                AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)).latestConfirmed ∧
            ¬ AC.veto sp (eraseState A) (eraseFrame Ψ) t (if sp.slot t = 0 then eraseState A else
                AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)).latestConfirmed ∧
            ¬ Extends (eraseFrame Ψ) (if sp.slot t = 0 then eraseState A else
                AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)).latestConfirmed
              A.latestConfirmed) := by
        split
        · exact ⟨[], rfl, Or.inl rfl⟩
        · obtain ⟨q₀, hq₀⟩ := regular_tallies (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)
          rcases regular_lc (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1) with h |
            ⟨q, hq, hk, hf, hg, hv, he⟩
          · exact ⟨[q₀], hq₀, Or.inl h⟩
          · exact ⟨[q], hq, Or.inr ⟨q, List.mem_singleton_self _, hk, hf, hg, hv, he⟩⟩
      generalize (if sp.slot t = 0 then eraseState A else
        AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)) = U at hU
      obtain ⟨qs, hqs, hU⟩ := hU
      split
      · obtain ⟨q', hq'⟩ : ∃ q', (AC.walk sp U (eraseFrame Ψ) t false true).1.tallies =
            q' :: U.tallies := ⟨_, rfl⟩
        rcases hU with h | ⟨q, hq, hk, hf, hg, hv, he⟩
        · exact Or.inl h
        · refine Or.inr (Or.inr ⟨q, ?_, hk, hf, hg, hv, he⟩)
          rw [take_diff (qs := q' :: qs) (by
            change (AC.walk sp U (eraseFrame Ψ) t false true).1.tallies = _
            rw [hq', hqs]; rfl)]
          exact List.mem_cons_of_mem _ hq
      · rcases hU with h | ⟨q, hq, hk, hf, hg, hv, he⟩
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨q, by rw [take_diff hqs]; exact hq, hk, hf, hg, hv, he⟩)
    · exact Or.inl rfl

end AC

section Log

variable {sp : ACParams}

/-- **A logged AC entry wrote `x` into the record** at time `t`: `x` is the entry's post-record,
written by an optimistic selection on an exact `OptimisticInput` `U`, or by a regular
confirmation, not vetoed, in a tally appended by the entry (in the entry's erased frame, at the
tally's slot); `x` does not extend the record it replaced. With several writes inside one entry
(an outer optimistic step, then one after an own HEAD) this is the last. -/
def RecordWrite (e : LogEntry sp) (ℓ : Goldilocks.ACLabel (epbsAC sp)) (t : Time) (x : Node) :
    Prop :=
  e.acPost.latestConfirmed = x ∧
  ((∃ U, OptimisticInput e ℓ t U ∧
      Confirmation.optimisticSelect sp (eraseFrame ℓ.frame) t (AC.joined sp U t)
        (AC.veto sp U (eraseFrame ℓ.frame) t) (U.headView (eraseFrame ℓ.frame) (sp.slot t) ⊤) =
        some x ∧
      ¬ Extends (eraseFrame ℓ.frame) x U.latestConfirmed) ∨
    (∃ q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length),
      q.kind = .regular ∧ q.frame = eraseFrame ℓ.frame ∧
      Confirmation.getConfirmation q.frame q.slot q.heads = some x ∧
      ¬ AC.veto sp (eraseState e.acPre) (eraseFrame ℓ.frame) t x ∧
      ¬ Extends (eraseFrame ℓ.frame) x e.acPre.latestConfirmed))

theorem recordWrite_iff {e : LogEntry sp} {ℓ : Goldilocks.ACLabel (epbsAC sp)} {t : Time}
    {x : Node} : RecordWrite e ℓ t x ↔
    e.acPost.latestConfirmed = x ∧
    ((∃ U, OptimisticInput e ℓ t U ∧
        Confirmation.optimisticSelect sp (eraseFrame ℓ.frame) t (AC.joined sp U t)
          (AC.veto sp U (eraseFrame ℓ.frame) t)
          (U.headView (eraseFrame ℓ.frame) (sp.slot t) ⊤) = some x ∧
        ¬ Extends (eraseFrame ℓ.frame) x U.latestConfirmed) ∨
      (∃ q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length),
        q.kind = .regular ∧ q.frame = eraseFrame ℓ.frame ∧
        Confirmation.getConfirmation q.frame q.slot q.heads = some x ∧
        ¬ AC.veto sp (eraseState e.acPre) (eraseFrame ℓ.frame) t x ∧
        ¬ Extends (eraseFrame ℓ.frame) x e.acPre.latestConfirmed)) := Iff.rfl

/-- A logged entry at time `t` leaves the record or writes it (`RecordWrite`). -/
def EntryOk (t : Time) (e : LogEntry sp) : Prop :=
  ∀ ℓ, e.cut = .ac ℓ → e.acPost.latestConfirmed = e.acPre.latestConfirmed ∨
    RecordWrite e ℓ t e.acPost.latestConfirmed

/-- An entry of an AC call (not a restart) at time `t` on the entry's pre-state. -/
private theorem entryOk_call (o : Origin sp.n) (nd : Goldilocks.NodeState (epbsAC sp))
    (self : Fin sp.n) (t : Time) (c : (epbsAC sp).Call) (hc : c ≠ .restart) :
    EntryOk t (⟨o, (Goldilocks.Node.acCall self nd t c).2, nd.ac,
      (Goldilocks.Node.acCall self nd t c).1.ac⟩ : LogEntry sp) := by
  intro ℓ hℓ
  injection hℓ with hℓ
  subst hℓ
  rcases lc_step nd.ac (Goldilocks.Node.frame nd) t self c hc with h | h
  · exact Or.inl h
  · exact Or.inr ⟨rfl, h⟩

end Log

section LocalLog

open Family CallLog

variable {ep : EpbsParams} {p : Model.Public}

/-- The entries of an AC call (not a restart) at time `t`, preceded by FG cuts. -/
private theorem entries_ok (L : Local ep p) (o : Origin p.n)
    (nd : Goldilocks.NodeState (epbsAC (params L))) (hnd : nd.ac = L.node.ac) (t : Time)
    (c : (epbsAC (params L)).Call) (hc : c ≠ .restart)
    (pre : List (Goldilocks.Cut (epbsAC (params L)))) (hpre : ∀ x ∈ pre, ∃ f, x = .fg f) :
    ∀ e ∈ entries L o ((Goldilocks.Node.acCall L.key nd t c).1,
      pre ++ [(Goldilocks.Node.acCall L.key nd t c).2]), EntryOk t e := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨f, rfl⟩ := hpre x hx
    intro ℓ hℓ
    cases hℓ
  · obtain rfl := List.mem_singleton.mp hx
    have h := entryOk_call o nd L.key t c hc
    rw [hnd] at h
    exact h

/-- Entries with only FG cuts. -/
private theorem entries_fg_ok (L : Local ep p) (o : Origin p.n) (t : Time)
    (R : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L))))
    (hR : ∀ x ∈ R.2, ∃ f, x = .fg f) : ∀ e ∈ entries L o R, EntryOk t e := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  obtain ⟨f, rfl⟩ := hR x hx
  intro ℓ hℓ
  cases hℓ

private theorem release_time (L : Local ep p) : (release L).time = L.time := by
  unfold Family.release
  dsimp only
  split <;> rfl

private theorem retry_time (k : Nat) (L : Local ep p) : (retry k L).time = L.time := by
  classical
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    rw [Family.retry]
    split
    · rfl
    · rw [ih, release_time]
      exact congrArg Prod.snd (ingest_key_time _ _ _)

private theorem ingestLog_ok (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) (origin : Origin p.n) {t : Time} (ht : L.time = t) :
    ∀ e ∈ (ingestLog L o ds origin).2, EntryOk t e := by
  classical
  unfold ingestLog
  dsimp only
  split
  · intro e he; cases he
  split
  · intro e he; cases he
  split
  · intro e he; cases he
  split
  · split
    · rename_i m _ _
      exact ht ▸ entries_ok _ origin _ rfl _ (.message m) nofun [] (fun _ h => by cases h)
    · intro e he; cases he
  · split
    · rename_i a _ _
      intro e he
      exact entries_fg_ok _ origin t (Goldilocks.Node.onAttestation L.node a)
        (fun x hx => ⟨_, List.mem_singleton.mp hx⟩) e he
    · intro e he; cases he
  · intro e he; cases he
  · rename_i i hi
    split
    · rename_i k s dg ha hd
      split
      · have key : ∀ (L' : Local ep p) (B : Beacon p.n), L'.time = t →
            ∀ e : LogEntry (params L),
              e ∈ entries L' origin (Goldilocks.Node.onBlock L'.key L'.node L'.time B) →
              EntryOk t e := by
          intro L' B hL'
          unfold Goldilocks.Node.onBlock
          split
          · intro e he; cases he
          split
          · intro e he
            exact entries_fg_ok L' origin t _ (fun x hx => ⟨_, List.mem_singleton.mp hx⟩) e he
          · rename_i fg' _
            intro e he
            subst hL'
            exact entries_ok L' origin {L'.node with fg := fg'} rfl _ (.block B) nofun
              [_] (fun x hx => ⟨_, List.mem_singleton.mp hx⟩) e he
        intro e he
        simp only [apply_ite Prod.snd, ite_self] at he
        refine key _ _ ?_ e he
        exact ht
      · intro e he; cases he
    · intro e he; cases he

private theorem retryLog_ok (k : Nat) (L : Local ep p) {t : Time} (ht : L.time = t) :
    ∀ e ∈ (retryLog k L).2, EntryOk t e := by
  classical
  induction k generalizing L with
  | zero => intro e he; cases he
  | succ k ih =>
    rw [retryLog]
    split
    · intro e he; cases he
    · rename_i x hx
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact ingestLog_ok {L with pending := L.pending.erase x} x.1 x.2 _ ht e he
      · refine ih (release (ingestLog {L with pending := L.pending.erase x} x.1 x.2
          (.retry x.1)).1) ?_ e he
        rw [release_time, ingestLog_state]
        exact (congrArg Prod.snd (ingest_key_time _ _ _)).trans ht

/-- A log fold whose steps keep `P` and log only `Q` entries from `P` states. -/
private theorem foldLog_mem {α β γ : Type} (f : β → α → β × List γ) (P : β → Prop)
    (Q : γ → Prop) (hf : ∀ b a, P b → P (f b a).1 ∧ ∀ g ∈ (f b a).2, Q g) (start : β)
    (h0 : P start) (xs : List α) :
    P (foldLog f start xs).1 ∧ ∀ g ∈ (foldLog f start xs).2, Q g := by
  unfold foldLog
  suffices ∀ (r : β × List γ), P r.1 → (∀ g ∈ r.2, Q g) →
      P (xs.foldl (fun (r : β × List γ) x => let u := f r.1 x; (u.1, r.2 ++ u.2)) r).1 ∧
      ∀ g ∈ (xs.foldl (fun (r : β × List γ) x => let u := f r.1 x; (u.1, r.2 ++ u.2)) r).2, Q g
    from this (start, []) h0 (fun _ h => by cases h)
  induction xs with
  | nil => exact fun r h1 h2 => ⟨h1, h2⟩
  | cons a xs ih =>
    intro r h1 h2
    rw [List.foldl_cons]
    obtain ⟨h3, h4⟩ := hf r.1 a h1
    exact ih _ h3 fun g hg => (List.mem_append.mp hg).elim (h2 g) (h4 g)

/-- `foldLog_mem` with the steps restricted to the folded elements. -/
private theorem foldLog_mem_of {α β γ : Type} (f : β → α → β × List γ) (P : β → Prop)
    (Q : γ → Prop) (start : β) (h0 : P start) (xs : List α)
    (hf : ∀ b a, a ∈ xs → P b → P (f b a).1 ∧ ∀ g ∈ (f b a).2, Q g) :
    P (foldLog f start xs).1 ∧ ∀ g ∈ (foldLog f start xs).2, Q g := by
  unfold foldLog
  suffices ∀ (r : β × List γ), P r.1 → (∀ g ∈ r.2, Q g) →
      P (xs.foldl (fun (r : β × List γ) x => let u := f r.1 x; (u.1, r.2 ++ u.2)) r).1 ∧
      ∀ g ∈ (xs.foldl (fun (r : β × List γ) x => let u := f r.1 x; (u.1, r.2 ++ u.2)) r).2, Q g
    from this (start, []) h0 (fun _ h => by cases h)
  induction xs with
  | nil => exact fun r h1 h2 => ⟨h1, h2⟩
  | cons a xs ih =>
    intro r h1 h2
    rw [List.foldl_cons]
    obtain ⟨h3, h4⟩ := hf r.1 a List.mem_cons_self h1
    exact ih (fun b a ha => hf b a (List.mem_cons_of_mem _ ha)) _ h3
      fun g hg => (List.mem_append.mp hg).elim (h2 g) (h4 g)

private theorem processLog_ok (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) (origin : Origin p.n) {t : Time} (ht : L.time = t) :
    (processLog L o ds origin).1.time = t ∧ ∀ e ∈ (processLog L o ds origin).2, EntryOk t e := by
  unfold processLog
  refine foldLog_mem _ (fun u : Local ep p => u.time = t) (EntryOk t) ?_
    (noteProposals L o.parts ds) ht _
  intro u x hu
  refine ⟨?_, fun e he => ?_⟩
  · dsimp only
    rw [retryLog_state, retry_time, release_time, ingestLog_state]
    exact (congrArg Prod.snd (ingest_key_time _ _ _)).trans hu
  · rcases List.mem_append.mp he with he | he
    · exact ingestLog_ok u x ds origin hu e he
    · refine retryLog_ok _ (release (ingestLog u x ds origin).1) ?_ e he
      rw [release_time, ingestLog_state]
      exact (congrArg Prod.snd (ingest_key_time _ _ _)).trans hu

private theorem recordOwnLog_ok (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) (d : Option Duty) {t : Time} (ht : L.time = t) :
    ∀ e ∈ (recordOwnLog L o ds d).2, EntryOk t e := by
  classical
  have h1 : ∀ e ∈ (ingestLog (noteProposals L [o] ds) o ds (.own d o true)).2, EntryOk t e :=
    ingestLog_ok _ o ds _ ht
  have hti : (release (ingestLog (noteProposals L [o] ds) o ds (.own d o true)).1).time = t := by
    rw [release_time, ingestLog_state]
    exact (congrArg Prod.snd (ingest_key_time _ _ _)).trans ht
  have h2 : ∀ k, ∀ e ∈ (retryLog k
      (release (ingestLog (noteProposals L [o] ds) o ds (.own d o true)).1)).2, EntryOk t e :=
    fun k => retryLog_ok k _ hti
  have htU : ∀ k, (retryLog k
      (release (ingestLog (noteProposals L [o] ds) o ds (.own d o true)).1)).1.time = t := by
    intro k
    rw [retryLog_state, retry_time]
    exact hti
  let R := release (ingestLog (noteProposals L [o] ds) o ds (.own d o true)).1
  have hobs : ∀ (k : Nat) (m : Message p.n) (e : LogEntry (params L)),
      e ∈ entries (retryLog k R).1 (.own d o false)
        (Goldilocks.Node.onMessage (retryLog k R).1.key (retryLog k R).1.node
          (retryLog k R).1.time m) → EntryOk t e := by
    intro k m e he
    have h := entries_ok (retryLog k R).1 (.own d o false) (retryLog k R).1.node rfl
      (retryLog k R).1.time (.message m) nofun [] (fun _ h => by cases h) e he
    rw [htU k] at h
    exact h
  have hlast : ∀ (k k' : Nat) (m : Message p.n) (e : LogEntry (params L)),
      e ∈ (retryLog k' (transition (retryLog k R).1
        (Goldilocks.Node.onMessage (retryLog k R).1.key (retryLog k R).1.node
          (retryLog k R).1.time m))).2 → EntryOk t e :=
    fun k k' m e he => retryLog_ok k' (transition (retryLog k R).1
        (Goldilocks.Node.onMessage (retryLog k R).1.key (retryLog k R).1.node
          (retryLog k R).1.time m)) (htU k) e he
  have hbase : ∀ k (e : LogEntry (params L)), e ∈ (ingestLog (noteProposals L [o] ds) o ds
      (.own d o true)).2 ++ (retryLog k R).2 → EntryOk t e :=
    fun k e he => (List.mem_append.mp he).elim (h1 e) (h2 k e)
  intro e he
  unfold recordOwnLog at he
  dsimp only at he
  generalize Model.Obj.msg o = msg at he
  rcases msg with i | b
  · exact hbase _ e he
  rcases b with m | a | _
  · rcases m with v | v | en | ob | bid
    · exact hbase _ e he
    · exact hbase _ e he
    · dsimp only at he
      have mem_ite : ∀ {c : Prop} [Decidable c] {X Y : List (LogEntry (params L))},
          e ∈ (if c then X else Y) → e ∈ X ∨ e ∈ Y := by
        intro c _ X Y h
        by_cases hc : c
        · simp only [hc, ↓reduceIte] at h; exact Or.inl h
        · simp only [hc, ↓reduceIte] at h; exact Or.inr h
      rw [apply_ite Prod.snd] at he
      rcases mem_ite he with he | he
      · rcases List.mem_append.mp he with he | he
        · rcases List.mem_append.mp he with he | he
          · exact hbase _ e he
          · exact hobs _ _ e he
        · exact hlast _ _ _ e he
      · exact hbase _ e he
    · exact hbase _ e he
    · exact hbase _ e he
  · exact hbase _ e he
  · exact hbase _ e he

private theorem actLog_ok (L : Local ep p) (d : Duty) {t : Time}
    (hd : ∀ u, d = .tick u ∨ d = .receive u → u = t)
    (ht' : (∀ u, d ≠ .receive u) → L.time = t) :
    ∀ e ∈ (actLog L d).2, EntryOk t e := by
  classical
  intro e he
  have ht : (∀ u, d ≠ .receive u) → L.time = t := ht'
  cases d with
  | retry => exact retryLog_ok _ L (ht nofun) e he
  | receive u =>
    obtain rfl := hd u (Or.inr rfl)
    exact (foldLog_mem _ (fun w : Local ep p => w.time = u) (EntryOk u)
      (fun w x hw => processLog_ok w x.1 x.2 _ hw) {L with time := u, inbox := []} rfl _).2 e he
  | tick u =>
    obtain rfl := hd u (Or.inl rfl)
    exact entries_ok L (.duty (.tick u)) L.node rfl u .tick nofun [] (fun _ h => by cases h) e he
  | propose s =>
    have hlog : ∀ e ∈ entries L (.duty (.propose s))
        ((Goldilocks.Node.acProposal L.node L.time).1,
          [(Goldilocks.Node.acProposal L.node L.time).2.1]), EntryOk t e :=
      ht nofun ▸ entries_ok L (.duty (.propose s)) L.node rfl L.time .proposal nofun []
        (fun _ h => by cases h)
    simp only [actLog] at he
    split at he <;> exact hlog e he
  | offer s => cases he
  | release => cases he
  | attest =>
    have hlog : ∀ e ∈ entries L (.duty .attest)
        ((Goldilocks.Node.acToFG L.node L.time).1,
          [(Goldilocks.Node.acToFG L.node L.time).2.1]), EntryOk t e :=
      ht nofun ▸ entries_ok L (.duty .attest) L.node rfl L.time .toFG nofun []
        (fun _ h => by cases h)
    simp only [actLog] at he
    split at he
    · cases he
    · split at he
      · exact hlog e he
      · split at he
        · rcases List.mem_append.mp he with he | he
          · exact hlog e he
          · obtain rfl := List.mem_singleton.mp he
            intro ℓ hℓ
            cases hℓ
        · rcases List.mem_append.mp he with he | he
          · exact hlog e he
          · obtain rfl := List.mem_singleton.mp he
            intro ℓ hℓ
            cases hℓ

end LocalLog

section EngineLog

open Family CallLog Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)

set_option linter.unusedSectionVars false

private theorem releaseAllLog_ok (y : V) (d : Option Duty) {t : Time} :
    ∀ (cs : List (Wire.Object (Fintype.card V))) (nd : EngineNode ep r.1), nd.st.time = t →
      ∀ e ∈ (releaseAllLog r.2 y d nd cs).2, EntryOk t e := by
  intro cs
  induction cs with
  | nil => intro nd _ e he; cases he
  | cons c cs ih =>
    intro nd ht e he
    simp only [releaseAllLog] at he
    split at he
    · rcases List.mem_append.mp he with he | he
      · exact recordOwnLog_ok nd.st c _ d ht e he
      · refine ih ⟨(recordOwnLog nd.st c (digests r.2.hash c) d).1,
          nd.seen ++ ([c] : List (protoOf (epbsFamily ep) r.1).Object)⟩ ?_ e he
        exact (congrArg Local.time (recordOwnLog_state nd.st c _ d)).trans
          ((congrArg Prod.snd (recordOwn_key_time _ _ _)).trans ht)
    · exact ih nd ht e he

private theorem dutyStepLog_ok (y : V) (nd : EngineNode ep r.1) (d : Duty) {t : Time}
    (hd : ∀ u, d = .tick u ∨ d = .receive u → u = t)
    (ht : nd.st.time = t ∨ (r.2.ownKey y ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).role d) ∧
      ∃ u, d = .receive u)) :
    (dutyStepLog r.2 y nd d).1.1.st.time = t ∧
      ∀ e ∈ (dutyStepLog r.2 y nd d).2, EntryOk t e := by
  have hact : (∀ u, d ≠ .receive u) → nd.st.time = t := by
    intro hne
    rcases ht with ht | ⟨-, u, rfl⟩
    · exact ht
    · exact absurd rfl (hne u)
  have htime : (Family.act nd.st d).1.time = t := by
    have h := congrArg Prod.snd (act_key_time nd.st d)
    simp only at h
    rw [h]
    cases d with
    | receive u => exact hd u (Or.inr rfl)
    | _ => exact hact nofun
  by_cases hk : r.2.ownKey y ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).role d)
  · simp only [dutyStepLog, hk, ↓reduceIte]
    refine ⟨?_, fun e he => ?_⟩
    · change (releaseAllLog r.2 y (some d) ⟨(actLog nd.st d).1.1, nd.seen⟩ _).1.1.st.time = t
      rw [releaseAllLog_state]
      exact releaseAll_invariant (P := protoOf (epbsFamily ep) r.1) (fun U => U.time = t) _ _ _ _
        (fun s o ds _ hs => (congrArg Prod.snd (recordOwn_key_time s o ds)).trans hs)
        ((congrArg (fun x => x.1.time) (actLog_state nd.st d)).trans htime)
    · rcases List.mem_append.mp he with he | he
      · exact actLog_ok nd.st d hd hact e he
      · exact releaseAllLog_ok r y (some d) _ ⟨(actLog nd.st d).1.1, nd.seen⟩
          ((congrArg (fun x => x.1.time) (actLog_state nd.st d)).trans htime) e he
  · simp only [dutyStepLog, hk, ↓reduceIte]
    refine ⟨?_, fun e he => by cases he⟩
    rcases ht with ht | ⟨hs, -⟩
    · exact ht
    · exact absurd hs hk

private theorem runDutiesLog_ok (y : V) (nd : EngineNode ep r.1) (ds : List Duty) {t : Time}
    (hd : ∀ d ∈ ds, ∀ u, d = .tick u ∨ d = .receive u → u = t) (ht : nd.st.time = t) :
    (runDutiesLog r.2 y nd ds).1.1.st.time = t ∧
      ∀ e ∈ (runDutiesLog r.2 y nd ds).2, EntryOk t e := by
  unfold runDutiesLog
  refine foldLog_mem_of _ (fun b : EngineNode ep r.1 × List _ => b.1.st.time = t)
    (EntryOk t) (nd, []) ht ds ?_
  intro b d hdm hb
  exact dutyStepLog_ok r y b.1 d (hd d hdm) (Or.inl hb)

/-- The tick and delivery duties at `t` carry no other time. -/
private theorem duties_time {t : Time} {d : Duty}
    (hd : d ∈ (protoOf (epbsFamily ep) r.1).duties t ∨
      d ∈ (protoOf (epbsFamily ep) r.1).deliverDuties t) {u : Time}
    (hu : d = .tick u ∨ d = .receive u) : u = t := by
  have hd' : d ∈ (List.append ([.tick t] ++
      (if t > 0 ∧ t % (4*r.1.ΔAC) = 0 then [.propose (t / (4*r.1.ΔAC)).toNat] else []) ++
      (if t % (4*r.1.ΔAC) = 2*r.1.ΔAC then [.offer ((t / (4*r.1.ΔAC)).toNat+1)] else []))
      [.receive t, .release, .attest, .retry] : List Duty) ∨
      d ∈ ([.receive t, .release] : List Duty) := hd
  rcases hu with rfl | rfl <;> rcases hd' with hd | hd <;> (try split_ifs at hd) <;>
    simp only [List.append_eq, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false, Duty.receive.injEq, Duty.tick.injEq, reduceCtorEq, false_or] at hd <;> exact hd

private theorem tickLog_ok (nd : EngineNode ep r.1) (y : V) (t : Time) :
    ∀ e ∈ (tickLog r.2 nd y t).2, EntryOk t e := by
  intro e he
  unfold tickLog at he
  dsimp only at he
  split at he
  · have hr := runDutiesLog_ok r y ⟨(protoOf (epbsFamily ep) r.1).clock nd.st t
      (mempool r.2.inbox y t), nd.seen⟩ ((protoOf (epbsFamily ep) r.1).duties t)
      (fun d hd u hu => duties_time r (Or.inl hd) hu) rfl
    rcases List.mem_append.mp he with he | he
    · exact hr.2 e he
    · exact releaseAllLog_ok r y none _ _ hr.1 e he
  · cases he

private theorem deliverLog_ok (hv : (epbsSystem ep V).Valid r) (nd : EngineNode ep r.1) (y : V)
    (o : (protoOf (epbsFamily ep) r.1).Object) (t : Time) :
    ∀ e ∈ (deliverLog r.2 nd y o t).2, EntryOk t e := by
  have hv' : r.2.ExecutionValid := hv
  intro e he
  let start : EngineNode ep r.1 := ⟨(protoOf (epbsFamily ep) r.1).process nd.st o
    (digests r.2.hash o), nd.seen ++ ([o] : List (protoOf (epbsFamily ep) r.1).Object)⟩
  have hsel : r.2.ownKey y ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).role (.receive t)) := by
    change r.2.ownKey y ∈ r.2.sel .localDuty
    rw [show r.2.sel .localDuty = Finset.univ from hv'.selValid .localDuty]
    exact Finset.mem_univ _
  have h1 := dutyStepLog_ok r y start (.receive t)
    (fun u hu => by rcases hu with hu | hu <;> cases hu; rfl) (Or.inr ⟨hsel, t, rfl⟩)
  have h2 := dutyStepLog_ok r y (dutyStepLog r.2 y start (.receive t)).1.1 .release
    (fun u hu => by rcases hu with hu | hu <;> cases hu) (Or.inl h1.1)
  unfold deliverLog at he
  simp only [runDutiesLog, foldLog] at he
  rcases List.mem_append.mp he with he | he
  · rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · cases he
      · exact h1.2 e he
    · exact h2.2 e he
  · exact releaseAllLog_ok r y none _ _ h2.1 e he

private theorem restartLog_ok (nd : EngineNode ep r.1) (y : V) (t : Time) :
    ∀ e ∈ (restartLog r.2 nd y t).2, EntryOk t e := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  obtain rfl := List.mem_singleton.mp hx
  intro ℓ _
  exact Or.inl rfl

/-- **Every logged AC entry of an event leaves the record or writes it** (`RecordWrite`), at the
event's time. -/
theorem eventLog_recordWrite (hv : (epbsSystem ep V).Valid r) (y : V) (j : Nat) {p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (hℓ : e.cut = .ac ℓ) :
    e.acPost.latestConfirmed = e.acPre.latestConfirmed ∨
      RecordWrite e ℓ (evtTime r j) e.acPost.latestConfirmed := by
  have hmem : e ∈ eventLog r y j := List.mem_of_getElem? he
  suffices h : ∀ e ∈ eventLog r y j, EntryOk (evtTime r j) e from h e hmem ℓ hℓ
  unfold eventLog evtTime
  cases hev : r.2.events[j]? with
  | none => intro e he; cases he
  | some ev =>
    have ht : r.2.cutTime (j + 1) = ev.time := by simp only [Model.Run.cutTime, hev]
    rw [ht]
    cases ev with
    | tick v t =>
      dsimp only
      split
      · exact tickLog_ok r _ y t
      · intro e he; cases he
    | deliver v o t =>
      dsimp only
      split
      · exact deliverLog_ok r hv _ y o t
      · intro e he; cases he
    | restart v t =>
      dsimp only
      split
      · exact restartLog_ok r _ y t
      · intro e he; cases he

end EngineLog

end Consensus.EpbsGoldilocks.Compat

end
