module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries

/-! # Writers of the confirmed record

Every change of an AC state's `latestConfirmed` is made by `record`, inside an optimistic step on
an exact input (`OptimisticInput`: after an inbound message or block, or after an own HEAD) or
inside a regular confirmation of the tick that is not vetoed; the selection does not extend the
record it replaces. `RecordWrite` states this at a logged AC entry, with the exact view, frame
and input. -/

set_option linter.style.longFile 1900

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

open Classical in
/-- The selections of one AC call: an optimistic selection on an exact input (after an own HEAD,
an inbound message or a block), or a regular confirmation in a tally the call appended.
Every record write of the call writes one of them (`good_step`). -/
def ACSelect (A : State sp.n) (Ψ : Frame sp.n) (t : Time) (c : (epbsAC sp).Call)
    (es : List (AC.Em sp)) (A' : State sp.n) (x : Node) : Prop :=
  (∃ U, ((∃ h ∈ es, ∃ v, h.msg = .head v ∧ U = AC.receive sp h.readPoint t h.msg) ∨
      (∃ m, c = .message m ∧ U = AC.receive sp (eraseState A) t m) ∨
      (∃ B, c = .block B ∧
        U = (if ∃ D u, (D, u) ∈ (eraseState A).blocks ∧ D.root = (eraseBlock B).root then
          eraseState A else
          {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks}))) ∧
    Confirmation.optimisticSelect sp (eraseFrame Ψ) t (AC.joined sp U t)
      (AC.veto sp U (eraseFrame Ψ) t) (U.headView (eraseFrame Ψ) (sp.slot t) ⊤) = some x) ∨
  (∃ q ∈ A'.tallies.take (A'.tallies.length - A.tallies.length), q.kind = .regular ∧
    q.frame = eraseFrame Ψ ∧ Confirmation.getConfirmation q.frame q.slot q.heads = some x)

open Classical in
theorem acSelect_iff {A : State sp.n} {Ψ : Frame sp.n} {t : Time} {c : (epbsAC sp).Call}
    {es : List (AC.Em sp)} {A' : State sp.n} {x : Node} : ACSelect A Ψ t c es A' x ↔
    (∃ U, ((∃ h ∈ es, ∃ v, h.msg = .head v ∧ U = AC.receive sp h.readPoint t h.msg) ∨
      (∃ m, c = .message m ∧ U = AC.receive sp (eraseState A) t m) ∨
      (∃ B, c = .block B ∧
        U = (if ∃ D u, (D, u) ∈ (eraseState A).blocks ∧ D.root = (eraseBlock B).root then
          eraseState A else
          {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks}))) ∧
    Confirmation.optimisticSelect sp (eraseFrame Ψ) t (AC.joined sp U t)
      (AC.veto sp U (eraseFrame Ψ) t) (U.headView (eraseFrame Ψ) (sp.slot t) ⊤) = some x) ∨
    (∃ q ∈ A'.tallies.take (A'.tallies.length - A.tallies.length), q.kind = .regular ∧
      q.frame = eraseFrame Ψ ∧ Confirmation.getConfirmation q.frame q.slot q.heads = some x) :=
  Iff.rfl

private theorem record_good (Good : Node → Prop) (U : State sp.n) (Φ : Frame sp.n) (x : Node)
    (hU : Good U.latestConfirmed) (hx : ¬ Extends Φ x U.latestConfirmed → Good x) :
    Good (AC.record sp U Φ x).latestConfirmed := by
  rcases record_lc U Φ x with h | ⟨h1, h2⟩
  · rw [h]; exact hU
  · rw [h1]; exact hx h2

private theorem optimistic_good (Good : Node → Prop) (U : State sp.n) (Φ : Frame sp.n) (t : Time)
    (hU : Good U.latestConfirmed)
    (hx : ∀ x, Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
      (U.headView Φ (sp.slot t) ⊤) = some x → ¬ Extends Φ x U.latestConfirmed → Good x) :
    Good (AC.optimistic sp U Φ t).latestConfirmed := by
  rcases optimistic_lc U Φ t with h | ⟨hs, he⟩
  · rw [h]; exact hU
  · exact hx _ hs he

private theorem tryHead_good (Good : Node → Prop) (B : State sp.n) (Φ : Frame sp.n) (t : Time)
    (self : Fin sp.n) (hB : Good B.latestConfirmed)
    (hx : ∀ h ∈ (AC.tryHead sp B Φ t self).2, ∀ v, h.msg = .head v → ∀ x,
      Confirmation.optimisticSelect sp Φ t (AC.joined sp (AC.receive sp h.readPoint t h.msg) t)
        (AC.veto sp (AC.receive sp h.readPoint t h.msg) Φ t)
        ((AC.receive sp h.readPoint t h.msg).headView Φ (sp.slot t) ⊤) = some x →
      ∀ cur, Good cur → ¬ Extends Φ x cur → Good x) :
    Good (AC.tryHead sp B Φ t self).1.latestConfirmed := by
  rcases headWrite_tryHead B Φ t self with h | ⟨h, hh, v, hv, hsel, hext⟩
  · rw [h]; exact hB
  · -- the readPoint's record is `B`'s: the walk and the vote keep it
    have hR : (AC.receive sp h.readPoint t h.msg).latestConfirmed = B.latestConfirmed := by
      revert hh
      unfold AC.tryHead
      dsimp only
      split
      · intro hh; cases hh
      have hl : (AC.walk sp B Φ t false).1.latestConfirmed = B.latestConfirmed := rfl
      generalize AC.walk sp B Φ t false = w at hl
      obtain ⟨U, H, d⟩ := w
      dsimp only at hl ⊢
      split
      · intro hh; cases hh
      split
      · intro hh; cases hh
      · intro hh
        obtain rfl := List.mem_singleton.mp hh
        rw [(AC.receive_locks _).2]
        exact hl
    exact hx h hh v hv _ hsel _ (hR ▸ hB) (hR ▸ hext)

/-- **Every record write of an AC call writes a selection of the call, against the record just
before it.** If a property of nodes holds of the record before the call, and every selection of
the call that does not extend a record with the property has the property, it holds of the
record after the call. Restarts excluded. -/
theorem good_step (Good : Node → Prop) (A : State sp.n) (Ψ : Frame sp.n) (t : Time)
    (self : Fin sp.n) (c : (epbsAC sp).Call) (hc : c ≠ .restart)
    (hsel : ∀ x, ACSelect A Ψ t c ((epbsAC sp).step self A Ψ t c).2
      ((epbsAC sp).step self A Ψ t c).1 x →
      ∀ cur, Good cur → ¬ Extends (eraseFrame Ψ) x cur → Good x)
    (hA : Good A.latestConfirmed) :
    Good ((epbsAC sp).step self A Ψ t c).1.latestConfirmed := by
  classical
  cases c with
  | restart => exact absurd rfl hc
  | toFG => exact hA
  | proposal =>
    change Good (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1.latestConfirmed
    unfold AC.proposal
    dsimp only
    split <;> exact hA
  | message m =>
    refine tryHead_good Good (AC.optimistic sp (AC.receive sp (eraseState A) t m)
      (eraseFrame Ψ) t) (eraseFrame Ψ) t self ?_ fun h hh v hv x hx =>
        hsel x (Or.inl ⟨_, Or.inl ⟨h, hh, v, hv, rfl⟩, hx⟩)
    have hU : Good (AC.receive sp (eraseState A) t m).latestConfirmed := by
      rw [(AC.receive_locks m).2]; exact hA
    refine optimistic_good Good _ _ t hU fun x hx hn =>
      hsel x (Or.inl ⟨_, Or.inr (Or.inl ⟨m, rfl, rfl⟩), hx⟩) _ hU hn
  | block B =>
    have hU : (if ∃ D u, (D, u) ∈ (eraseState A).blocks ∧ D.root = (eraseBlock B).root then
        eraseState A else
        {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks}).latestConfirmed
          = A.latestConfirmed := by
      split <;> rfl
    refine tryHead_good Good (AC.optimistic sp (if ∃ D u, (D, u) ∈ (eraseState A).blocks ∧
        D.root = (eraseBlock B).root then eraseState A else
        {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks})
      (eraseFrame Ψ) t) (eraseFrame Ψ) t self ?_ fun h hh v hv x hx =>
        hsel x (Or.inl ⟨_, Or.inl ⟨h, hh, v, hv, rfl⟩, hx⟩)
    refine optimistic_good Good _ _ t (hU ▸ hA) fun x hx hn =>
      hsel x (Or.inl ⟨_, Or.inr (Or.inr ⟨B, rfl, rfl⟩), hx⟩) _ (hU ▸ hA) hn
  | tick =>
    change Good (AC.tick sp (eraseState A) (eraseFrame Ψ) t self).1.latestConfirmed
    have hsel' : ∀ x, ACSelect A Ψ t .tick (AC.tick sp (eraseState A) (eraseFrame Ψ) t self).2
        (AC.tick sp (eraseState A) (eraseFrame Ψ) t self).1 x →
        ∀ cur, Good cur → ¬ Extends (eraseFrame Ψ) x cur → Good x := hsel
    revert hsel'
    unfold AC.tick
    dsimp only
    split
    · intro _; exact hA
    split
    · intro hsel'
      exact tryHead_good Good (eraseState A) (eraseFrame Ψ) t self hA fun h hh v hv x hx =>
        hsel' x (Or.inl ⟨_, Or.inl ⟨h, hh, v, hv, rfl⟩, hx⟩)
    split
    · intro hsel'
      -- the regular update, then (maybe) a PTC walk that keeps the record
      have hreg : ∃ qs, (if sp.slot t = 0 then eraseState A else
          AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)).tallies =
            qs ++ A.tallies ∧
          ((if sp.slot t = 0 then eraseState A else
            AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)).latestConfirmed =
              A.latestConfirmed ∨
          ∃ q ∈ qs, q.kind = .regular ∧ q.frame = eraseFrame Ψ ∧
            Confirmation.getConfirmation q.frame q.slot q.heads =
              some (if sp.slot t = 0 then eraseState A else
                AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)).latestConfirmed ∧
            ¬ Extends (eraseFrame Ψ) (if sp.slot t = 0 then eraseState A else
                AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)).latestConfirmed
              A.latestConfirmed) := by
        split
        · exact ⟨[], rfl, Or.inl rfl⟩
        · obtain ⟨q₀, hq₀⟩ := regular_tallies (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)
          rcases regular_lc (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1) with h |
            ⟨q, hq, hk, hf, hg, -, he⟩
          · exact ⟨[q₀], hq₀, Or.inl h⟩
          · exact ⟨[q], hq, Or.inr ⟨q, List.mem_singleton_self _, hk, hf, hg, he⟩⟩
      revert hsel'
      generalize (if sp.slot t = 0 then eraseState A else
        AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)) = U at hreg
      obtain ⟨qs, hqs, hU⟩ := hreg
      split
      · intro hsel'
        obtain ⟨q', hq'⟩ : ∃ q', (AC.walk sp U (eraseFrame Ψ) t false true).1.tallies =
            q' :: U.tallies := ⟨_, rfl⟩
        rcases hU with h | ⟨q, hq, hk, hf, hg, he⟩
        · change Good U.latestConfirmed; rw [h]; exact hA
        · refine hsel' _ (Or.inr ⟨q, ?_, hk, hf, hg⟩) _ hA he
          rw [take_diff (qs := q' :: qs) (by
            change (AC.walk sp U (eraseFrame Ψ) t false true).1.tallies = _
            rw [hq', hqs]; rfl)]
          exact List.mem_cons_of_mem _ hq
      · intro hsel'
        rcases hU with h | ⟨q, hq, hk, hf, hg, he⟩
        · rw [h]; exact hA
        · exact hsel' _ (Or.inr ⟨q, by rw [take_diff hqs]; exact hq, hk, hf, hg⟩) _ hA he
    · intro _; exact hA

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

/-- A relation of the state and the accumulated log kept by every step of a log fold. -/
private theorem foldLog_rel {α β γ : Type} (f : β → α → β × List γ) (R : β → List γ → Prop)
    (start : β) (h0 : R start []) (xs : List α)
    (hf : ∀ b es a, a ∈ xs → R b es → R (f b a).1 (es ++ (f b a).2)) :
    R (foldLog f start xs).1 (foldLog f start xs).2 := by
  unfold foldLog
  suffices ∀ (r : β × List γ), R r.1 r.2 →
      R (xs.foldl (fun (r : β × List γ) x => let u := f r.1 x; (u.1, r.2 ++ u.2)) r).1
        (xs.foldl (fun (r : β × List γ) x => let u := f r.1 x; (u.1, r.2 ++ u.2)) r).2
    from this (start, []) h0
  induction xs with
  | nil => exact fun r h => h
  | cons a xs ih =>
    intro r h
    rw [List.foldl_cons]
    exact ih (fun b es a ha => hf b es a (List.mem_cons_of_mem _ ha)) _
      (hf r.1 r.2 a List.mem_cons_self h)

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
      e ∈ (retryLog k' (publish (retryLog k R).1 none
        (Goldilocks.Node.onMessage (retryLog k R).1.key (retryLog k R).1.node
          (retryLog k R).1.time m))).2 → EntryOk t e :=
    fun k k' m e he => retryLog_ok k' (publish (retryLog k R).1 none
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
  all_goals exact hbase _ e he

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

section LocalWriter

open Family CallLog

variable {ep : EpbsParams} {p : Model.Public}

/-- A store whose block map is keyed by root and whose tree holds every block's parent. -/
def StoreOk {P : Goldilocks.Params} {ACP : Type} (st : Goldilocks.Store P ACP) : Prop :=
  (∀ ρ X, st.blocks ρ = some X → X.root = ρ) ∧
    ∀ X ∈ st.tree, ∀ pr, X.parent = some pr → ∃ Q ∈ st.tree, Q.root = pr

theorem storeOk_iff {P : Goldilocks.Params} {ACP : Type} {st : Goldilocks.Store P ACP} :
    StoreOk st ↔ (∀ ρ X, st.blocks ρ = some X → X.root = ρ) ∧
      ∀ X ∈ st.tree, ∀ pr, X.parent = some pr → ∃ Q ∈ st.tree, Q.root = pr :=
  Iff.rfl

private theorem onBlock_tree_mono {P : Goldilocks.Params} {ACP : Type}
    {st st' : Goldilocks.Store P ACP} {B : Goldilocks.NodeBlock P ACP}
    (h : st.onBlock B = some st') : st.tree ⊆ st'.tree := by
  intro X hX
  obtain ⟨-, -, hn, -, -, -, hb, -, -⟩ := Goldilocks.Store.onBlock_fields h
  change st'.blocks X.root = some X
  change st.blocks X.root = some X at hX
  rw [hb, Function.update_of_ne fun he => by rw [he, hn] at hX; cases hX]
  exact hX

private theorem onBlock_storeOk {P : Goldilocks.Params} {ACP : Type}
    {st st' : Goldilocks.Store P ACP} {B : Goldilocks.NodeBlock P ACP}
    (h : st.onBlock B = some st') (hc : StoreOk st) : StoreOk st' := by
  obtain ⟨q, -, hn, hq, hpB, -, hb, -, -⟩ := Goldilocks.Store.onBlock_fields h
  have hmono := onBlock_tree_mono h
  refine ⟨fun ρ X hX => ?_, fun X hX pr hpr => ?_⟩
  · rw [hb] at hX
    by_cases hr : ρ = B.root
    · subst hr
      rw [Function.update_self] at hX
      obtain rfl := Option.some.inj hX
      rfl
    · rw [Function.update_of_ne hr] at hX
      exact hc.1 ρ X hX
  · change st'.blocks X.root = some X at hX
    rw [hb] at hX
    by_cases hr : X.root = B.root
    · rw [hr, Function.update_self] at hX
      obtain rfl := (Option.some.inj hX).symm
      rw [hpB] at hpr
      obtain rfl := Option.some.inj hpr
      obtain ⟨Q, hQ⟩ := Option.isSome_iff_exists.mp hq
      have hQr := hc.1 _ Q hQ
      exact ⟨Q, hmono (show st.blocks Q.root = some Q by rw [hQr]; exact hQ), hQr⟩
    · rw [Function.update_of_ne hr] at hX
      obtain ⟨Q, hQ, hQr⟩ := hc.2 X hX pr hpr
      exact ⟨Q, hmono hQ, hQr⟩

private theorem release_fg (L : Local ep p) : (release L).node.fg = L.node.fg := by
  unfold Family.release
  dsimp only
  split <;> rfl

/-- **The record kept by a log.** From `L0` to `L` with log `es` at time `t`: every property
of (store tree, record) monotone in the store holds at `L` if it holds at `L0` and every
selection of each AC entry of `es` that does not extend a record with the property, at the
entry's store, has the property there. -/
def RecPres (t : Time) (L0 L : Local ep p) (es : List (LogEntry (params L0))) : Prop :=
  StoreOk L0.node.fg →
  ∀ G : Set (Beacon p.n) → Node → Prop, (∀ S S' c, S ⊆ S' → G S c → G S' c) →
    (∀ e ∈ es, ∀ ℓ, e.cut = .ac ℓ →
      ∀ st : Goldilocks.Store (params L0).toParams (epbsAC (params L0)).Payload,
      ℓ.frame = st.toFrame → st.tree ⊆ L.node.fg.tree → StoreOk st →
      ∀ x, ACSelect e.acPre ℓ.frame t ℓ.call ℓ.emits e.acPost x →
      ∀ cur, G st.tree cur → ¬ Extends (eraseFrame ℓ.frame) x cur → G st.tree x) →
    G L0.node.fg.tree L0.node.ac.latestConfirmed → G L.node.fg.tree L.node.ac.latestConfirmed

theorem recPres_iff {t : Time} {L0 L : Local ep p} {es : List (LogEntry (params L0))} :
    RecPres t L0 L es ↔ (StoreOk L0.node.fg →
      ∀ G : Set (Beacon p.n) → Node → Prop, (∀ S S' c, S ⊆ S' → G S c → G S' c) →
      (∀ e ∈ es, ∀ ℓ, e.cut = .ac ℓ →
        ∀ st : Goldilocks.Store (params L0).toParams (epbsAC (params L0)).Payload,
        ℓ.frame = st.toFrame → st.tree ⊆ L.node.fg.tree → StoreOk st →
        ∀ x, ACSelect e.acPre ℓ.frame t ℓ.call ℓ.emits e.acPost x →
        ∀ cur, G st.tree cur → ¬ Extends (eraseFrame ℓ.frame) x cur → G st.tree x) →
      G L0.node.fg.tree L0.node.ac.latestConfirmed →
        G L.node.fg.tree L.node.ac.latestConfirmed) :=
  Iff.rfl

/-- From `L0` to `L` with log `es` at time `t`: the record is `L0`'s, or the last write of an AC
entry of `es`; the store only grows; and the log keeps the record's properties (`RecPres`, at
entry stores inside `L`'s). -/
def LastWrite (t : Time) (L0 L : Local ep p) (es : List (LogEntry (params L0))) : Prop :=
  (L.node.ac.latestConfirmed = L0.node.ac.latestConfirmed ∨
    ∃ e ∈ es, ∃ ℓ, e.cut = .ac ℓ ∧ RecordWrite e ℓ t L.node.ac.latestConfirmed) ∧
  L0.node.fg.tree ⊆ L.node.fg.tree ∧
    (StoreOk L0.node.fg → StoreOk L.node.fg) ∧ RecPres t L0 L es

private theorem LastWrite.of_eq {t : Time} {L0 L : Local ep p} {es : List (LogEntry (params L0))}
    (h : L.node.ac.latestConfirmed = L0.node.ac.latestConfirmed)
    (hs : L0.node.fg.tree ⊆ L.node.fg.tree := by exact fun _ h => h)
    (hc : StoreOk L0.node.fg → StoreOk L.node.fg := by exact fun h => h) :
    LastWrite t L0 L es :=
  ⟨Or.inl h, hs, hc, fun _ _ hm _ h0 => h ▸ hm _ _ _ hs h0⟩

private theorem LastWrite.trans {t : Time} {L0 M U : Local ep p}
    {es₁ es₂ : List (LogEntry (params L0))} (h₁ : LastWrite t L0 M es₁)
    (h₂ : LastWrite t M U es₂) : LastWrite t L0 U (es₁ ++ es₂) := by
  refine ⟨?_, h₁.2.1.trans h₂.2.1, fun h => h₂.2.2.1 (h₁.2.2.1 h), fun hpc G hm hsel h0 =>
    h₂.2.2.2 (h₁.2.2.1 hpc) G hm (fun e he => hsel e (List.mem_append_right _ he))
    (h₁.2.2.2 hpc G hm (fun e he ℓ hℓ st hf hst => hsel e (List.mem_append_left _ he) ℓ hℓ st hf
      (hst.trans h₂.2.1)) h0)⟩
  rcases h₂.1 with h | ⟨e, he, ℓ, hℓ, hw⟩
  · rcases h₁.1 with h' | ⟨e, he, ℓ, hℓ, hw⟩
    · exact Or.inl (h.trans h')
    · exact Or.inr ⟨e, List.mem_append_left _ he, ℓ, hℓ, h ▸ hw⟩
  · exact Or.inr ⟨e, List.mem_append_right _ he, ℓ, hℓ, hw⟩

/-- The entries of an AC call (not a restart) at time `t` and the call's transition. -/
private theorem lastWrite_call (L : Local ep p) (o : Origin p.n)
    (nd : Goldilocks.NodeState (epbsAC (params L))) (hnd : nd.ac = L.node.ac) (t : Time)
    (c : (epbsAC (params L)).Call) (hc : c ≠ .restart)
    (pre : List (Goldilocks.Cut (epbsAC (params L)))) (U : Local ep p)
    (hU : U.node = (Goldilocks.Node.acCall L.key nd t c).1)
    (hs : L.node.fg.tree ⊆ nd.fg.tree := by exact fun _ h => h)
    (hpcl : StoreOk L.node.fg → StoreOk nd.fg := by exact fun h => h) :
    LastWrite t L U (entries L o ((Goldilocks.Node.acCall L.key nd t c).1,
      pre ++ [(Goldilocks.Node.acCall L.key nd t c).2])) := by
  have hUfg : U.node.fg = nd.fg := by rw [hU]; rfl
  refine ⟨?_, hUfg ▸ hs, fun h => hUfg ▸ hpcl h, fun hpc G hm hsel h0 => ?_⟩
  · rcases lc_step nd.ac (Goldilocks.Node.frame nd) t L.key c hc with h | h
    · left
      rw [hU, ← hnd]
      exact h
    · right
      refine ⟨_, List.mem_map.mpr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩,
        _, rfl, ?_⟩
      rw [hU]
      refine ⟨rfl, ?_⟩
      rw [← hnd] at *
      exact h
  · obtain ⟨fg, ac, rc⟩ := nd
    change ac = L.node.ac at hnd
    subst hnd
    have hmem : (⟨o, (Goldilocks.Node.acCall L.key ⟨fg, L.node.ac, rc⟩ t c).2, L.node.ac,
        (Goldilocks.Node.acCall L.key ⟨fg, L.node.ac, rc⟩ t c).1.ac⟩ : LogEntry (params L)) ∈
        entries L o ((Goldilocks.Node.acCall L.key ⟨fg, L.node.ac, rc⟩ t c).1,
          pre ++ [(Goldilocks.Node.acCall L.key ⟨fg, L.node.ac, rc⟩ t c).2]) :=
      List.mem_map.mpr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
    have hG := hsel _ hmem _ rfl fg rfl (by rw [hUfg]) (hpcl hpc)
    rw [hU]
    exact good_step (G fg.tree) L.node.ac fg.toFrame t L.key c hc hG (hm _ _ _ hs h0)

private theorem LastWrite.congr {t : Time} {L0 L U : Local ep p}
    {es : List (LogEntry (params L0))} (h : LastWrite t L0 L es)
    (hU : U.node.ac.latestConfirmed = L.node.ac.latestConfirmed)
    (hs : L.node.fg.tree ⊆ U.node.fg.tree := by exact fun _ h => h)
    (hc : StoreOk L.node.fg → StoreOk U.node.fg := by exact fun h => h) :
    LastWrite t L0 U es := by
  refine ⟨?_, h.2.1.trans hs, fun h' => hc (h.2.2.1 h'), fun hpc G hm hsel h0 =>
    hU ▸ hm _ _ _ hs (h.2.2.2 hpc G hm
      (fun e he ℓ hℓ st hf hst => hsel e he ℓ hℓ st hf (hst.trans hs)) h0)⟩
  rw [hU]
  exact h.1

/-- A log from `release L` is a log from `L`: release keeps the record and the store. -/
private theorem LastWrite.of_release {t : Time} {L U : Local ep p}
    {es : List (LogEntry (params L))} (h : LastWrite t (release L) U es)
    : LastWrite t L U es := by
  have hs : L.node.fg.tree ⊆ (release L).node.fg.tree := by rw [release_fg]
  have hr : (release L).node.ac.latestConfirmed = L.node.ac.latestConfirmed := by
    unfold Family.release
    dsimp only
    split <;> rfl
  have hfg := release_fg L
  refine ⟨?_, hs.trans h.2.1, fun h' => h.2.2.1 (hfg ▸ h'), fun hpc G hm hsel h0 =>
    h.2.2.2 (hfg ▸ hpc) G hm hsel (hr ▸ hm _ _ _ hs h0)⟩
  rw [← hr]
  exact h.1

private theorem lastWrite_onBlock (L : Local ep p) (o : Origin p.n) (o' : Wire.Object p.n)
    (B : Beacon p.n) {t : Time}
    (ht : L.time = t) :
    LastWrite t L (publish L (some o') (Goldilocks.Node.onBlock L.key L.node L.time B))
      (entries L o (Goldilocks.Node.onBlock L.key L.node L.time B)) := by
  unfold Goldilocks.Node.onBlock
  split
  · exact .of_eq rfl
  split
  · exact .of_eq rfl
  · rename_i fg' hfg
    subst ht
    exact lastWrite_call L o {L.node with fg := fg'} rfl _ (.block B) nofun [_] _ rfl
      (onBlock_tree_mono hfg) (onBlock_storeOk hfg)

private theorem lastWrite_ingest (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) (origin : Origin p.n) {t : Time} (ht : L.time = t) :
    LastWrite t L (ingestLog L o ds origin).1 (ingestLog L o ds origin).2 := by
  classical
  unfold ingestLog
  dsimp only
  split
  · exact .of_eq rfl
  split
  · exact .of_eq rfl
  split
  · exact .of_eq rfl
  split
  · exact .of_eq rfl
  split
  · split
    · rename_i m _ _
      subst ht
      exact lastWrite_call _ origin L.node rfl L.time (.message m) nofun [] _ rfl
    · exact .of_eq rfl
  · split
    · rename_i a _ _
      obtain ⟨atts, he⟩ := Goldilocks.Store.onAttestation_eq L.node.fg a
      refine .of_eq rfl ?_ ?_
      · intro X hX
        change X ∈ (L.node.fg.onAttestation a).tree
        rw [he]
        exact hX
      · intro hok
        change StoreOk (L.node.fg.onAttestation a)
        rw [he]
        exact hok
    · exact .of_eq rfl
  · exact .of_eq rfl
  · rename_i i hi
    split
    · rename_i k s dg ha hd
      split
      · simp only [apply_ite Prod.snd, ite_self]
        let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let B := i.beacon ep.genesisRoot dg k
        let L' : Local ep p := {L with
          seen := o :: L.seen
          node := {L.node with ac := {L.node.ac with
            declarations := Function.update L.node.ac.declarations B.root
              ⟨held, i.header.heads.support ∩ held⟩}}}
        have h := lastWrite_onBlock L' origin o B ht
        have key : ∀ {α β : Type} (f : α → β) (c : Prop) [Decidable c] (A B : α) (x : β),
            f A = x → f B = x → f (if c then A else B) = x := by
          intro α β f c _ A B x hA hB
          by_cases hc : c
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]; exact hA
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact hB
        refine LastWrite.congr (L := publish L' (some o) (Goldilocks.Node.onBlock L'.key L'.node
          L'.time B)) h ?_ ?_ ?_
        · exact key (fun X : Local ep p × List (LogEntry (params L)) =>
            X.1.node.ac.latestConfirmed) _ _ _ _ rfl rfl
        · refine (Eq.symm ?_).subset
          exact key (β := Set (Beacon p.n))
            (fun X : Local ep p × List (LogEntry (params L)) => X.1.node.fg.tree) _ _ _ _ rfl rfl
        · refine fun hok => Eq.mpr ?_ hok
          exact key (β := Prop)
            (fun X : Local ep p × List (LogEntry (params L)) => StoreOk X.1.node.fg) _ _ _ _ rfl rfl
      · exact .of_eq rfl
    · exact .of_eq rfl

private theorem release_lc (L : Local ep p) :
    (release L).node.ac.latestConfirmed = L.node.ac.latestConfirmed := by
  unfold Family.release
  dsimp only
  split <;> rfl

private theorem lastWrite_retry (k : Nat) (L : Local ep p) {t : Time} (ht : L.time = t) :
    LastWrite t L (retryLog k L).1 (retryLog k L).2 := by
  classical
  induction k generalizing L with
  | zero => exact .of_eq rfl
  | succ k ih =>
    rw [retryLog]
    split
    · exact .of_eq rfl
    · rename_i x _
      have h1 := lastWrite_ingest {L with pending := L.pending.erase x} x.1 x.2 (.retry x.1) ht
      have hrt : (release (ingestLog {L with pending := L.pending.erase x} x.1 x.2
          (.retry x.1)).1).time = t := by
        rw [release_time, ingestLog_state]
        exact (congrArg Prod.snd (ingest_key_time _ _ _)).trans ht
      exact h1.trans (ih _ hrt).of_release

private theorem lastWrite_process (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) (origin : Origin p.n) {t : Time} (ht : L.time = t) :
    LastWrite t L (processLog L o ds origin).1 (processLog L o ds origin).2 := by
  unfold processLog
  refine (foldLog_rel _ (fun (b : Local ep p) (es : List (LogEntry (params L))) =>
      b.time = t ∧ LastWrite t L b es) (noteProposals L o.parts ds) ⟨ht, .of_eq rfl⟩
      o.parts.reverse ?_).2
  intro u es x _ ⟨hu, hw⟩
  have hi := lastWrite_ingest u x ds origin hu
  have hrt : (release (ingestLog u x ds origin).1).time = t := by
    rw [release_time, ingestLog_state]
    exact (congrArg Prod.snd (ingest_key_time _ _ _)).trans hu
  have hr := lastWrite_retry (release (ingestLog u x ds origin).1).pending.length _ hrt
  refine ⟨?_, ?_⟩
  · dsimp only
    rw [retryLog_state, retry_time]
    exact hrt
  · rw [← List.append_assoc]
    exact (hw.trans hi).trans hr.of_release

private theorem LastWrite.release {t : Time} {L0 L : Local ep p} {es : List (LogEntry (params L0))}
    (h : LastWrite t L0 L es) : LastWrite t L0 (release L) es :=
  h.congr (release_lc L) (by rw [release_fg]) (by rw [release_fg]; exact id)

private theorem lastWrite_recordOwn (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) (d : Option Duty) {t : Time} (ht : L.time = t) :
    LastWrite t L (recordOwnLog L o ds d).1 (recordOwnLog L o ds d).2 := by
  classical
  let A := ingestLog (noteProposals L [o] ds) o ds (.own d o true)
  have h1 : LastWrite t L A.1 A.2 := lastWrite_ingest (noteProposals L [o] ds) o ds _ ht
  have hti : (release A.1).time = t := by
    rw [release_time, ingestLog_state]
    exact (congrArg Prod.snd (ingest_key_time _ _ _)).trans ht
  have h2 : ∀ k, LastWrite t L (retryLog k (release A.1)).1 (A.2 ++ (retryLog k (release A.1)).2) :=
    fun k => h1.release.trans (lastWrite_retry k _ hti)
  have htU : ∀ k, (retryLog k (release A.1)).1.time = t := by
    intro k
    rw [retryLog_state, retry_time]
    exact hti
  unfold recordOwnLog
  dsimp only
  generalize (if L.atTick = true then 0 else
    (release (ingestLog (noteProposals L [o] ds) o ds (.own d o true)).1).pending.length) = k
  generalize hU : (retryLog k (release A.1)) = R at h2 htU
  split
  · rename_i en _
    split
    · let U := R.1
      have hUt : U.time = t := (congrArg (fun x => x.1.time) hU).symm.trans (htU k)
      have h3 := lastWrite_call U (.own d o false) U.node rfl U.time
        (.message (.observation ⟨en.slot, en.root, en.payload⟩)) nofun []
        (publish U none (Goldilocks.Node.onMessage U.key U.node U.time
          (.observation ⟨en.slot, en.root, en.payload⟩))) rfl
      have h4 := lastWrite_retry
        (if L.atTick = true then 0 else (publish U none (Goldilocks.Node.onMessage U.key U.node
          U.time (.observation ⟨en.slot, en.root, en.payload⟩))).pending.length)
        (publish U none (Goldilocks.Node.onMessage U.key U.node U.time
          (.observation ⟨en.slot, en.root, en.payload⟩))) hUt
      have h2' := h2 k
      rw [hU] at h2'
      rw [hUt] at h3
      exact (h2'.trans (hUt ▸ h3)).trans h4
    · have h2' := h2 k
      rw [hU] at h2'
      exact h2'
  · have h2' := h2 k
    rw [hU] at h2'
    exact h2'

private theorem lastWrite_act (L : Local ep p) (d : Duty) {t : Time}
    (hd : ∀ u, d = .tick u ∨ d = .receive u → u = t)
    (ht : (∀ u, d ≠ .receive u) → L.time = t) :
    LastWrite t L (actLog L d).1.1 (actLog L d).2 := by
  classical
  cases d with
  | retry => exact lastWrite_retry _ L (ht nofun)
  | receive u =>
    obtain rfl := hd u (Or.inr rfl)
    exact (foldLog_rel _ (fun (b : Local ep p) (es : List (LogEntry (params L))) =>
      b.time = u ∧ LastWrite u L b es) {L with time := u, inbox := []} ⟨rfl, .of_eq rfl⟩ _
      (fun b es x _ ⟨hb, hw⟩ => ⟨(processLog_ok b x.1 x.2 _ hb).1,
        hw.trans (lastWrite_process b x.1 x.2 _ hb)⟩)).2
  | tick u =>
    obtain rfl := hd u (Or.inl rfl)
    exact lastWrite_call L (.duty (.tick u)) L.node rfl u .tick nofun [] _ rfl
  | propose s =>
    have hp : (Goldilocks.Node.acProposal L.node L.time).1.ac.latestConfirmed =
        L.node.ac.latestConfirmed := by
      change (AC.proposal (params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) L.time).1.latestConfirmed = _
      unfold AC.proposal
      dsimp only
      split <;> rfl
    simp only [actLog]
    split <;> exact .of_eq hp
  | offer s =>
    refine .of_eq ?_ ?_ ?_
    · simp only [actLog, Family.act]
      by_cases hc : ep.bidValue ↑L.key ≤ ep.collateral ↑L.key
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    · simp only [actLog, Family.act]
      by_cases hc : ep.bidValue ↑L.key ≤ ep.collateral ↑L.key
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    · simp only [actLog, Family.act]
      by_cases hc : ep.bidValue ↑L.key ≤ ep.collateral ↑L.key
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]; exact id
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact id
  | release =>
    refine .of_eq ?_ ?_ ?_
    · simp only [actLog, Family.act]
      exact release_lc L
    · simp only [actLog, Family.act]
      rw [release_fg]
    · simp only [actLog, Family.act]
      rw [release_fg]; exact id
  | attest =>
    simp only [actLog]
    split
    · exact .of_eq rfl
    · split
      · exact .of_eq rfl
      · split <;> exact .of_eq rfl

end LocalWriter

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

private theorem lastWrite_releaseAll (y : V) (d : Option Duty) {t : Time} :
    ∀ (cs : List (Wire.Object (Fintype.card V))) (nd : EngineNode ep r.1), nd.st.time = t →
      LastWrite t nd.st (releaseAllLog r.2 y d nd cs).1.1.st (releaseAllLog r.2 y d nd cs).2 := by
  intro cs
  induction cs with
  | nil => intro nd _; exact .of_eq rfl
  | cons c cs ih =>
    intro nd ht
    simp only [releaseAllLog]
    split
    · have h1 := lastWrite_recordOwn nd.st c (digests r.2.hash c) d ht
      have ht' : (recordOwnLog nd.st c (digests r.2.hash c) d).1.time = t :=
        (congrArg Local.time (recordOwnLog_state nd.st c _ d)).trans
          ((congrArg Prod.snd (recordOwn_key_time _ _ _)).trans ht)
      exact h1.trans (ih ⟨(recordOwnLog nd.st c (digests r.2.hash c) d).1,
        nd.seen ++ ([c] : List (protoOf (epbsFamily ep) r.1).Object)⟩ ht')
    · exact ih nd ht

private theorem lastWrite_dutyStep (y : V) (nd : EngineNode ep r.1) (d : Duty) {t : Time}
    (hd : ∀ u, d = .tick u ∨ d = .receive u → u = t)
    (ht : nd.st.time = t ∨ (r.2.ownKey y ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).role d) ∧
      ∃ u, d = .receive u)) :
    LastWrite t nd.st (dutyStepLog r.2 y nd d).1.1.st (dutyStepLog r.2 y nd d).2 := by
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
    exact (lastWrite_act nd.st d hd hact).trans (lastWrite_releaseAll r y (some d) _
      ⟨(actLog nd.st d).1.1, nd.seen⟩
      ((congrArg (fun x => x.1.time) (actLog_state nd.st d)).trans htime))
  · simp only [dutyStepLog, hk, ↓reduceIte]
    exact .of_eq rfl

private theorem lastWrite_runDuties (y : V) (nd : EngineNode ep r.1) (ds : List Duty) {t : Time}
    (hd : ∀ d ∈ ds, ∀ u, d = .tick u ∨ d = .receive u → u = t) (ht : nd.st.time = t) :
    LastWrite t nd.st (runDutiesLog r.2 y nd ds).1.1.st (runDutiesLog r.2 y nd ds).2 := by
  unfold runDutiesLog
  refine (foldLog_rel _ (fun (b : EngineNode ep r.1 × List _) (es : List (LogEntry
      (Family.params nd.st))) => b.1.st.time = t ∧ LastWrite t nd.st b.1.st es) (nd, [])
      ⟨ht, .of_eq rfl⟩ ds ?_).2
  intro b es d hdm ⟨hb, hw⟩
  exact ⟨(dutyStepLog_ok r y b.1 d (hd d hdm) (Or.inl hb)).1,
    hw.trans (lastWrite_dutyStep r y b.1 d (hd d hdm) (Or.inl hb))⟩

private theorem lastWrite_tick (nd : EngineNode ep r.1) (y : V) (t : Time) :
    LastWrite t nd.st (tickLog r.2 nd y t).1.1.st (tickLog r.2 nd y t).2 := by
  unfold tickLog
  dsimp only
  split
  · let start : EngineNode ep r.1 := ⟨(protoOf (epbsFamily ep) r.1).clock nd.st t
      (mempool r.2.inbox y t), nd.seen⟩
    have hd : ∀ d ∈ (protoOf (epbsFamily ep) r.1).duties t, ∀ u,
        d = .tick u ∨ d = .receive u → u = t :=
      fun d hd u hu => duties_time r (Or.inl hd) hu
    have h1 : LastWrite t nd.st start.st [] := .of_eq rfl
    have h2 := lastWrite_runDuties r y start ((protoOf (epbsFamily ep) r.1).duties t) hd rfl
    have h3 := lastWrite_releaseAll r y none (gossipCandidates (protoOf (epbsFamily ep) r.1)
      (runDutiesLog r.2 y start ((protoOf (epbsFamily ep) r.1).duties t)).1.1.st t) _
      (runDutiesLog_ok r y start ((protoOf (epbsFamily ep) r.1).duties t) hd rfl).1
    exact (h1.trans h2).trans h3
  · exact .of_eq rfl

private theorem lastWrite_deliver (hv : (epbsSystem ep V).Valid r) (nd : EngineNode ep r.1)
    (y : V) (o : (protoOf (epbsFamily ep) r.1).Object) (t : Time) :
    LastWrite t nd.st (deliverLog r.2 nd y o t).1.1.st (deliverLog r.2 nd y o t).2 := by
  have hv' : r.2.ExecutionValid := hv
  let start : EngineNode ep r.1 := ⟨(protoOf (epbsFamily ep) r.1).process nd.st o
    (digests r.2.hash o), nd.seen ++ ([o] : List (protoOf (epbsFamily ep) r.1).Object)⟩
  have hsel : r.2.ownKey y ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).role (.receive t)) := by
    change r.2.ownKey y ∈ r.2.sel .localDuty
    rw [show r.2.sel .localDuty = Finset.univ from hv'.selValid .localDuty]
    exact Finset.mem_univ _
  have hd1 : ∀ u, Duty.receive t = .tick u ∨ Duty.receive t = .receive u → u = t :=
    fun u hu => by rcases hu with hu | hu <;> cases hu; rfl
  have hd2 : ∀ u, Duty.release = .tick u ∨ Duty.release = .receive u → u = t :=
    fun u hu => by rcases hu with hu | hu <;> cases hu
  have h0 : LastWrite t nd.st start.st [] := .of_eq rfl
  have h1 := lastWrite_dutyStep r y start (.receive t) hd1 (Or.inr ⟨hsel, t, rfl⟩)
  have ht1 := (dutyStepLog_ok r y start (.receive t) hd1 (Or.inr ⟨hsel, t, rfl⟩)).1
  have h2 := lastWrite_dutyStep r y (dutyStepLog r.2 y start (.receive t)).1.1 .release hd2
    (Or.inl ht1)
  have ht2 := (dutyStepLog_ok r y (dutyStepLog r.2 y start (.receive t)).1.1 .release hd2
    (Or.inl ht1)).1
  have h3 := lastWrite_releaseAll r y none
    (gossipCandidates (protoOf (epbsFamily ep) r.1)
      (dutyStepLog r.2 y (dutyStepLog r.2 y start (.receive t)).1.1 .release).1.1.st t) _ ht2
  unfold deliverLog
  simp only [runDutiesLog, foldLog]
  exact ((h0.trans h1).trans h2).trans h3

/-- The duty fold's node and log do not depend on its accumulated candidates or prior log. -/
private theorem runDutiesLog_cons (y : V) (nd : EngineNode ep r.1) (d : Duty) (ds : List Duty) :
    (runDutiesLog r.2 y nd (d :: ds)).1.1 =
        (runDutiesLog r.2 y (dutyStepLog r.2 y nd d).1.1 ds).1.1 ∧
      (runDutiesLog r.2 y nd (d :: ds)).2 =
        (dutyStepLog r.2 y nd d).2 ++ (runDutiesLog r.2 y (dutyStepLog r.2 y nd d).1.1 ds).2 := by
  let f := fun (acc : EngineNode ep r.1 × List (protoOf (epbsFamily ep) r.1).Object) (d : Duty) =>
    let u := dutyStepLog r.2 y acc.1 d
    ((u.1.1, acc.2 ++ u.1.2), u.2)
  let F := fun (acc : (EngineNode ep r.1 × List (protoOf (epbsFamily ep) r.1).Object) ×
      List (LogEntry (Family.params nd.st))) (d : Duty) =>
    let u := f acc.1 d
    (u.1, acc.2 ++ u.2)
  have key : ∀ (ds : List Duty) (n : EngineNode ep r.1)
      (o o' : List (protoOf (epbsFamily ep) r.1).Object)
      (l : List (LogEntry (Family.params nd.st))),
      (ds.foldl F ((n, o), l)).1.1 = (ds.foldl F ((n, o'), [])).1.1 ∧
        (ds.foldl F ((n, o), l)).2 = l ++ (ds.foldl F ((n, o'), [])).2 := by
    intro ds
    induction ds with
    | nil => intro n o o' l; exact ⟨rfl, (List.append_nil l).symm⟩
    | cons d ds ih =>
      intro n o o' l
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (dutyStepLog r.2 y n d).1.1 (o ++ (dutyStepLog r.2 y n d).1.2) []
        (l ++ (dutyStepLog r.2 y n d).2)
      obtain ⟨h3, h4⟩ := ih (dutyStepLog r.2 y n d).1.1 (o' ++ (dutyStepLog r.2 y n d).1.2) []
        ([] ++ (dutyStepLog r.2 y n d).2)
      refine ⟨h1.trans h3.symm, ?_⟩
      change (ds.foldl F (((dutyStepLog r.2 y n d).1.1, o ++ (dutyStepLog r.2 y n d).1.2),
          l ++ (dutyStepLog r.2 y n d).2)).2 = l ++ (ds.foldl F
          (((dutyStepLog r.2 y n d).1.1, o' ++ (dutyStepLog r.2 y n d).1.2),
          [] ++ (dutyStepLog r.2 y n d).2)).2
      rw [h2, h4, List.nil_append, List.append_assoc]
  unfold runDutiesLog foldLog
  simp only [List.foldl_cons]
  obtain ⟨h1, h2⟩ := key ds (dutyStepLog r.2 y nd d).1.1 ([] ++ (dutyStepLog r.2 y nd d).1.2) []
    ([] ++ (dutyStepLog r.2 y nd d).2)
  exact ⟨h1, h2.trans (by rw [List.nil_append])⟩

/-- **A tick's log after its first entry.** At an awake, selected tick, the log starts with the
tick call's entry `e`, after which the node's record is `e`'s post-record; the rest of the log
leaves it or writes it (`LastWrite`). -/
private theorem lastWrite_tick_first (nd : EngineNode ep r.1) (y : V) (t : Time)
    (haw : r.1.awake y t = true) (hsel : r.2.ownKey y ∈ r.2.sel .localDuty) :
    ∃ (e : LogEntry (Family.params nd.st)) (rest : List (LogEntry (Family.params nd.st)))
      (U : Local ep (pubOf r.1)),
      (tickLog r.2 nd y t).2 = e :: rest ∧ U.node.ac.latestConfirmed = e.acPost.latestConfirmed ∧
        U.node.fg = nd.st.node.fg ∧
        LastWrite t U (tickLog r.2 nd y t).1.1.st rest := by
  let P := protoOf (epbsFamily ep) r.1
  let start : EngineNode ep r.1 := ⟨P.clock nd.st t (mempool r.2.inbox y t), nd.seen⟩
  obtain ⟨ds, hds⟩ : ∃ ds, P.duties t = .tick t :: ds := ⟨_, rfl⟩
  have hdsT : ∀ d ∈ ds, ∀ u, d = .tick u ∨ d = .receive u → u = t := fun d hd u hu =>
    duties_time r (Or.inl (hds ▸ List.mem_cons_of_mem _ hd)) hu
  have hr : P.role (.tick t) = .localDuty := rfl
  have hst : start.st.time = t := rfl
  let a := actLog start.st (.tick t)
  let b := releaseAllLog r.2 y (some (.tick t)) ⟨a.1.1, start.seen⟩
    (r.2.signedCandidate y (.tick t) a.1.2)
  have hu : dutyStepLog r.2 y start (.tick t) = (b.1, a.2 ++ b.2) := by
    have hk : r.2.ownKey y ∈ r.2.sel (P.role (.tick t)) := hr ▸ hsel
    simp only [dutyStepLog]
    exact ite_eq_left_of_eq_true _ _ (eq_true hk)
  obtain ⟨e, ha2, hea⟩ : ∃ e, a.2 = [e] ∧
      e.acPost.latestConfirmed = a.1.1.node.ac.latestConfirmed := ⟨_, rfl, rfl⟩
  have hat : a.1.1.time = t := by
    have h := congrArg Prod.snd (act_key_time start.st (.tick t))
    simp only at h
    have ha : a.1.1 = (act start.st (.tick t)).1 := congrArg Prod.fst (actLog_state _ _)
    rw [ha]
    exact h.trans hst
  have hab : LastWrite t a.1.1 b.1.1.st b.2 :=
    lastWrite_releaseAll r y (some (.tick t)) _ ⟨a.1.1, start.seen⟩ hat
  have hbt : b.1.1.st.time = t := by
    have h := (dutyStepLog_ok r y start (.tick t) (fun u hu => by
      rcases hu with hu | hu <;> cases hu; rfl) (Or.inl hst)).1
    rwa [hu] at h
  obtain ⟨hc1, hc2⟩ := runDutiesLog_cons r y start (.tick t) ds
  rw [hu] at hc1 hc2
  have hmid := lastWrite_runDuties r y b.1.1 ds hdsT hbt
  let R := runDutiesLog r.2 y start (P.duties t)
  have hRt : R.1.1.st.time = t := (runDutiesLog_ok r y start (P.duties t)
    (fun d hd u hu => duties_time r (Or.inl hd) hu) hst).1
  have hfin := lastWrite_releaseAll r y none (gossipCandidates P R.1.1.st t) R.1.1 hRt
  have hR1 : R.1.1 = (runDutiesLog r.2 y b.1.1 ds).1.1 := by
    change (runDutiesLog r.2 y start (P.duties t)).1.1 = _
    rw [hds]; exact hc1
  have hR2 : R.2 = (a.2 ++ b.2) ++ (runDutiesLog r.2 y b.1.1 ds).2 := by
    change (runDutiesLog r.2 y start (P.duties t)).2 = _
    rw [hds]; exact hc2
  refine ⟨e, b.2 ++ (runDutiesLog r.2 y b.1.1 ds).2 ++
    (releaseAllLog r.2 y none R.1.1 (gossipCandidates P R.1.1.st t)).2, a.1.1, ?_, ?_,
    rfl, ?_⟩
  · simp only [tickLog, haw, ↓reduceIte]
    change R.2 ++ (releaseAllLog r.2 y none R.1.1 (gossipCandidates P R.1.1.st t)).2 = _
    rw [hR2, ha2]
    simp only [List.cons_append, List.nil_append, List.append_assoc]
  · exact hea.symm
  · simp only [tickLog, haw, ↓reduceIte]
    change LastWrite t a.1.1
      (releaseAllLog r.2 y none R.1.1 (gossipCandidates P R.1.1.st t)).1.1.st _
    have h2 := hab.trans (hR1 ▸ hmid)
    exact (h2.trans (hR1 ▸ hfin))

private theorem lastWrite_event (hv : (epbsSystem ep V).Valid r) (y : V) (j : Nat) :
    LastWrite (evtTime r j) (Reads.atCut r y j) (Reads.atCut r y (j + 1)) (eventLog r y j) := by
  unfold Reads.atCut eventLog evtTime
  cases hev : r.2.events[j]? with
  | none =>
    have hlen : r.2.events.length ≤ j := List.getElem?_eq_none_iff.mp hev
    have hst : r.2.stateBefore (j + 1) = r.2.stateBefore j := by
      unfold Model.Run.stateBefore
      rw [List.take_of_length_le hlen, List.take_of_length_le (hlen.trans (Nat.le_succ j))]
    rw [hst]
    exact .of_eq rfl
  | some ev =>
    have ht : r.2.cutTime (j + 1) = ev.time := by simp only [Model.Run.cutTime, hev]
    rw [ht, r.2.stateBefore_succ hev]
    cases ev with
    | tick v t =>
      by_cases hw : y = v
      · subst hw
        simp only [Model.Run.step, Function.update_self, ↓reduceIte]
        rw [← tickLog_state]
        exact lastWrite_tick r _ y t
      · simp only [Model.Run.step, Function.update_of_ne hw, hw, ↓reduceIte]
        exact .of_eq rfl
    | deliver v o t =>
      by_cases hw : y = v
      · subst hw
        simp only [Model.Run.step, Function.update_self, ↓reduceIte]
        rw [← deliverLog_state]
        exact lastWrite_deliver r hv _ y o t
      · simp only [Model.Run.step, Function.update_of_ne hw, hw, ↓reduceIte]
        exact .of_eq rfl
    | restart v t =>
      by_cases hw : y = v
      · subst hw
        simp only [Model.Run.step, Function.update_self, ↓reduceIte]
        exact .of_eq rfl
      · simp only [Model.Run.step, Function.update_of_ne hw, hw, ↓reduceIte]
        exact .of_eq rfl

/-- **Across one event, the record of `y` is unchanged or is the last write of an AC entry of
the event's log.** -/
theorem lastWrite_atCut (hv : (epbsSystem ep V).Valid r) (y : V) (j : Nat) :
    (Reads.atCut r y (j + 1)).node.ac.latestConfirmed =
        (Reads.atCut r y j).node.ac.latestConfirmed ∨
      ∃ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))),
        (eventLog r y j)[p]? = some e ∧ ∃ ℓ, e.cut = .ac ℓ ∧
        RecordWrite e ℓ (evtTime r j) (Reads.atCut r y (j + 1)).node.ac.latestConfirmed := by
  rcases (lastWrite_event r hv y j).1 with h | ⟨e, he, ℓ, hℓ, hw⟩
  · exact Or.inl h
  · obtain ⟨p, hp⟩ := List.getElem?_of_mem he
    exact Or.inr ⟨p, e, hp, ℓ, hℓ, hw⟩

/-- **Across one event, the record keeps every property closed under the event's writes**
(`RecPres`): a property of (store tree, record), monotone in the store, holding at cut `j`, holds
at cut `j + 1` when every selection of each AC entry of the event's log that does not extend a
record with the property, at the entry's store, has the property there. -/
theorem recPres_atCut (hv : (epbsSystem ep V).Valid r) (y : V) (j : Nat) :
    RecPres (evtTime r j) (Reads.atCut r y j) (Reads.atCut r y (j + 1)) (eventLog r y j) :=
  (lastWrite_event r hv y j).2.2.2

/-- **After a tick's first entry.** At an awake, selected tick event `g` of `y`, the log starts
with the tick call's entry `e`; the record after the event is `e`'s post-record, or the value an
AC entry at a later position of the log writes (`RecordWrite`). -/
theorem tick_record_after_first (y : V) {g : Nat} {t : Time}
    (he : r.2.events[g]? = some (.tick y t)) (haw : r.1.awake y t = true)
    (hsel : r.2.ownKey y ∈ r.2.sel .localDuty) :
    ∃ e, (eventLog r y g)[0]? = some e ∧
      ((Reads.atCut r y (g + 1)).node.ac.latestConfirmed = e.acPost.latestConfirmed ∨
        ∃ p, 0 < p ∧ ∃ e', (eventLog r y g)[p]? = some e' ∧ ∃ ℓ, e'.cut = .ac ℓ ∧
          RecordWrite e' ℓ (evtTime r g) (Reads.atCut r y (g + 1)).node.ac.latestConfirmed) := by
  have ht : evtTime r g = t := by simp only [evtTime, Model.Run.cutTime, he, Event.time]
  have hlog : eventLog r y g = (tickLog r.2 (r.2.stateBefore g y) y t).2 := by
    simp only [eventLog, he, ↓reduceIte]
  have hcut : Reads.atCut r y (g + 1) = (tickLog r.2 (r.2.stateBefore g y) y t).1.1.st := by
    unfold Reads.atCut
    rw [r.2.stateBefore_succ he]
    simp only [Model.Run.step, Function.update_self]
    rw [← tickLog_state]
  obtain ⟨e, rest, U, hes, hU, -, hw⟩ :=
    lastWrite_tick_first r (r.2.stateBefore g y) y t haw hsel
  refine ⟨e, by rw [hlog, hes]; rfl, ?_⟩
  rw [hcut, ht, hlog, hes]
  rcases hw.1 with h | ⟨e', he', ℓ, hℓ, hw⟩
  · exact Or.inl (h.trans hU)
  · obtain ⟨p, hp⟩ := List.getElem?_of_mem he'
    exact Or.inr ⟨p + 1, by omega, e', by simpa using hp, ℓ, hℓ, hw⟩

/-- **The record kept after a tick's first entry** (`RecPres` for the rest of the tick). At an
awake, selected tick event `g` of `y` with first entry `e`: a property of (store tree, record),
monotone in the store, holding of `e`'s post-record at the cut's store holds at cut `g + 1` when
every selection of each AC entry at a later position of the log that does not extend a record
with the property, at the entry's store, has the property there. -/
theorem tick_recPres_after_first (y : V) {g : Nat} {t : Time}
    (he : r.2.events[g]? = some (.tick y t)) (haw : r.1.awake y t = true)
    (hsel : r.2.ownKey y ∈ r.2.sel .localDuty) :
    ∃ e, (eventLog r y g)[0]? = some e ∧
      ∀ G : Set (Beacon (Fintype.card V)) → Node → Prop, (∀ S S' c, S ⊆ S' → G S c → G S' c) →
      (∀ p, 0 < p → ∀ e' ∈ (eventLog r y g)[p]?, ∀ ℓ, e'.cut = .ac ℓ →
        ∀ st : Goldilocks.Store (Family.params (Reads.atCut r y g)).toParams
          (epbsAC (Family.params (Reads.atCut r y g))).Payload,
        ℓ.frame = st.toFrame → st.tree ⊆ (Reads.atCut r y (g + 1)).node.fg.tree →
        StoreOk st → ∀ x, ACSelect e'.acPre ℓ.frame (evtTime r g) ℓ.call ℓ.emits e'.acPost x →
          ∀ cur, G st.tree cur → ¬ Extends (eraseFrame ℓ.frame) x cur → G st.tree x) →
      StoreOk (Reads.atCut r y g).node.fg →
      G (Reads.atCut r y g).node.fg.tree e.acPost.latestConfirmed →
      G (Reads.atCut r y (g + 1)).node.fg.tree
        (Reads.atCut r y (g + 1)).node.ac.latestConfirmed := by
  have ht : evtTime r g = t := by simp only [evtTime, Model.Run.cutTime, he, Event.time]
  have hlog : eventLog r y g = (tickLog r.2 (r.2.stateBefore g y) y t).2 := by
    simp only [eventLog, he, ↓reduceIte]
  have hcut : Reads.atCut r y (g + 1) = (tickLog r.2 (r.2.stateBefore g y) y t).1.1.st := by
    unfold Reads.atCut
    rw [r.2.stateBefore_succ he]
    simp only [Model.Run.step, Function.update_self]
    rw [← tickLog_state]
  obtain ⟨e, rest, U, hes, hU, hst, hw⟩ :=
    lastWrite_tick_first r (r.2.stateBefore g y) y t haw hsel
  refine ⟨e, by rw [hlog, hes]; rfl, fun G hm hS hok h0 => ?_⟩
  rw [hcut]
  refine hw.2.2.2 (by rw [hst]; exact hok) G hm
    (fun e' he' ℓ hℓ st hf hstU hsok x hx cur hcur hn => ?_) ?_
  · obtain ⟨p, hp⟩ := List.getElem?_of_mem he'
    exact hS (p + 1) (by omega) e' (by rw [hlog, hes]; simpa using hp) ℓ hℓ st hf
      (hcut ▸ hstU) hsok x (by rw [ht]; exact hx) cur hcur hn
  · rw [hU, hst]
    exact h0

/-- **The writer of the record at a cut.** The record of `y` at cut `i` is the genesis node, or
the value written (`RecordWrite`) by the AC entry at position `p` of `y`'s log of an event
`j < i`. -/
theorem latestConfirmed_writer (hv : (epbsSystem ep V).Valid r) (y : V) :
    ∀ i, (Reads.atCut r y i).node.ac.latestConfirmed = ⟨ep.genesisRoot, .pending⟩ ∨
      ∃ j < i, ∃ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))),
        (eventLog r y j)[p]? = some e ∧ ∃ ℓ, e.cut = .ac ℓ ∧
          RecordWrite e ℓ (evtTime r j) (Reads.atCut r y i).node.ac.latestConfirmed := by
  intro i
  induction i with
  | zero => exact Or.inl rfl
  | succ j ih =>
    rcases lastWrite_atCut r hv y j with h | ⟨p, e, he, ℓ, hℓ, hw⟩
    · rw [h]
      rcases ih with h' | ⟨j', hj', p, e, he, ℓ, hℓ, hw⟩
      · exact Or.inl h'
      · exact Or.inr ⟨j', by omega, p, e, he, ℓ, hℓ, hw⟩
    · exact Or.inr ⟨j, Nat.lt_succ_self j, p, e, he, ℓ, hℓ, hw⟩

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
