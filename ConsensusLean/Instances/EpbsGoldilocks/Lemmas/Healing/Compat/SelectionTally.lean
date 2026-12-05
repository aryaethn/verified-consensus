module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay

/-! # The tally of a successful optimistic selection at a logged AC call

`selection_tally_of_call`: a successful optimistic selection on an exact input of a logged AC
entry (`OptimisticInput`) has its exact optimistic tally in the entry's tally delta. This is
`selection_tally_at_call` (Sleepy/Invariant.lean) on a lower import surface, from the replay of
the call alone (`eventLog_ac_step`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

open Classical in
/-- An optimistic tally records its exact view, even when selection returns none.
Thus a writer proof must retain the actual selection equation, not just tally membership. -/
private theorem optimistic_tallies_eq {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) :
    (AC.optimistic sp A Φ t).tallies =
      (if AC.joined sp A t ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ then
        [⟨.optimistic, Φ, t, sp.slot t, A.headView Φ (sp.slot t) ⊤, none, none, none⟩]
      else []) ++ A.tallies := by
  classical
  unfold AC.optimistic AC.record
  dsimp only
  split_ifs <;> split <;> (try split_ifs) <;> rfl

private theorem optimistic_tally_of_selection {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {x : Node}
    (h : Confirmation.optimisticSelect sp Φ t (AC.joined sp A t) (AC.veto sp A Φ t)
      (A.headView Φ (sp.slot t) ⊤) = some x) :
    (AC.optimistic sp A Φ t).tallies =
      ⟨.optimistic, Φ, t, sp.slot t, A.headView Φ (sp.slot t) ⊤, none, none, none⟩ ::
        A.tallies := by
  classical
  simp only [Confirmation.optimisticSelect] at h
  split at h
  · rename_i hgate
    rw [optimistic_tallies_eq, ite_eq_left hgate]
    rfl
  · contradiction

private theorem tryHead_tally_of_selection {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {self : Fin sp.n} {em : AC.Em sp} {a : HeadVote sp.n} {x : Node}
    (hem : em ∈ (AC.tryHead sp A Φ t self).2) (ha : em.msg = .head a)
    (h : let U := AC.receive sp em.readPoint t em.msg
      Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
        (U.headView Φ (sp.slot t) ⊤) = some x) :
    let U := AC.receive sp em.readPoint t em.msg
    ∃ qs, (AC.tryHead sp A Φ t self).1.tallies =
      ⟨.optimistic, Φ, t, sp.slot t, U.headView Φ (sp.slot t) ⊤, none, none, none⟩ ::
        (qs ++ A.tallies) := by
  classical
  revert hem
  unfold AC.tryHead
  dsimp only
  split
  · simp
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : ∃ q, U.tallies = q :: A.tallies := by
    rw [← congrArg (fun z : State sp.n × Node × _ => z.1.tallies) hw]
    exact ⟨_, rfl⟩
  obtain ⟨q, hq⟩ := hU
  dsimp only
  split
  · simp
  split
  · simp
  · intro hem
    obtain rfl := List.mem_singleton.mp hem
    rw [optimistic_tally_of_selection h]
    rw [hq]
    exact ⟨[_], rfl⟩

private theorem tick_eq_tryHead_of_emit {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {self : Fin sp.n} {em : AC.Em sp} {a : HeadVote sp.n}
    (hem : em ∈ (AC.tick sp A Φ t self).2) (ha : em.msg = .head a) :
    AC.tick sp A Φ t self = AC.tryHead sp A Φ t self := by
  revert hem
  unfold AC.tick
  dsimp only
  split
  · simp
  split
  · simp
  split
  · generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = W
    split
    · intro hem
      obtain rfl := List.mem_singleton.mp hem
      cases ha
    · simp
  · simp

/-- A successful optimistic input has its exact view in the tally delta of the same call,
including when the same selection was already recorded. -/
theorem selection_tally_of_call (hv : (epbsSystem ep V).Valid r) {y : V} {j p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hℓ : e.cut = .ac ℓ)
    {U : State (Fintype.card V)} {x : Node} (hu : OptimisticInput e ℓ (evtTime r j) U)
    (hs : let sp := Family.params (Reads.atCut r y j)
      let t := evtTime r j
      let Φ := eraseFrame ℓ.frame
      Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
        (U.headView Φ (sp.slot t) ⊤) = some x) :
    let sp := Family.params (Reads.atCut r y j)
    let t := evtTime r j
    let Φ := eraseFrame ℓ.frame
    (⟨.optimistic, Φ, t, sp.slot t, U.headView Φ (sp.slot t) ⊤, none, none, none⟩ : Tally sp.n) ∈
      e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length) := by
  classical
  obtain ⟨self, hr⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hℓ
  dsimp only
  let sp := Family.params (Reads.atCut r y j)
  let t := evtTime r j
  let Φ := eraseFrame ℓ.frame
  let A := eraseState e.acPre
  have suffix {q : Tally sp.n} {xs : List (Tally sp.n)}
      (ht : e.acPost.tallies = xs ++ A.tallies) (hq : q ∈ xs) :
      q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length) := by
    change q ∈ e.acPost.tallies.take (e.acPost.tallies.length - A.tallies.length)
    rwa [ht, List.length_append, Nat.add_sub_cancel, List.take_left]
  have inner {P : State sp.n} {xs : List (Tally sp.n)} (hp : P.tallies = xs ++ A.tallies)
      (hr : AC.tryHead sp P Φ t self = (e.acPost, ℓ.emits))
      {em : AC.Em sp} {a : HeadVote sp.n} (hem : em ∈ ℓ.emits) (ha : em.msg = .head a)
      (hu : U = AC.receive sp em.readPoint t em.msg) :
      (⟨.optimistic, Φ, t, sp.slot t, U.headView Φ (sp.slot t) ⊤, none, none, none⟩ : Tally sp.n) ∈
        e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length) := by
    have hem' : em ∈ (AC.tryHead sp P Φ t self).2 := by rw [hr]; exact hem
    obtain ⟨qs, hqs⟩ := tryHead_tally_of_selection hem' ha (hu ▸ hs)
    rw [hr, hp, ← List.append_assoc, ← List.cons_append] at hqs
    rw [hu]
    exact suffix hqs (List.mem_cons_self ..)
  have outer (hU : U.tallies = A.tallies)
      (hr : AC.tryHead sp (AC.optimistic sp U Φ t) Φ t self = (e.acPost, ℓ.emits)) :
      (⟨.optimistic, Φ, t, sp.slot t, U.headView Φ (sp.slot t) ⊤, none, none, none⟩ : Tally sp.n) ∈
        e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length) := by
    obtain ⟨qs, hqs, _⟩ := tryHead_cast sp (AC.optimistic sp U Φ t) Φ t self
    rw [hr, optimistic_tally_of_selection hs, hU, ← List.singleton_append,
      ← List.append_assoc] at hqs
    exact suffix hqs (List.mem_append_right _ (List.mem_singleton_self _))
  rcases hu with ⟨em, hem, a, ha, hu⟩ | ⟨m, hm, rfl⟩ | ⟨B, hB, rfl⟩
  · have inbound (P : State sp.n) (hp : P.tallies = A.tallies)
        (h : AC.tryHead sp (AC.optimistic sp P Φ t) Φ t self = (e.acPost, ℓ.emits)) :=
      inner ((optimistic_tallies_eq P Φ t).trans (by rw [hp])) h hem ha hu
    cases hc : ℓ.call with
    | tick =>
      rw [hc] at hr
      have h : AC.tick sp A Φ t self = (e.acPost, ℓ.emits) := hr
      have hemit : em ∈ (AC.tick sp A Φ t self).2 := by rw [h]; exact hem
      exact inner (xs := []) rfl ((tick_eq_tryHead_of_emit hemit ha).symm.trans h) hem ha hu
    | message m =>
      rw [hc] at hr
      apply inbound (AC.receive sp A t m) _ hr
      cases m <;> simp only [AC.receive] <;> (try split) <;> rfl
    | block B =>
      rw [hc] at hr
      apply inbound _ _ hr
      split <;> rfl
    | restart | proposal | toFG =>
      rw [hc] at hr
      have h : ([] : List (AC.Em sp)) = ℓ.emits := congrArg Prod.snd hr
      rw [← h] at hem
      cases hem
  · rw [hm] at hr
    exact outer (by cases m <;> simp only [AC.receive] <;> (try split) <;> rfl) hr
  · rw [hB] at hr
    exact outer (by split <;> rfl) hr

end Consensus.EpbsGoldilocks

end
