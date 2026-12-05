module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

/-- Like `ConfirmedEvent`, but retaining the slot of the HEAD batch read by the selection. -/
def SlottedConfirmation (r : (epbsSystem ep V).Run) (y : V) (i p s : Nat) (x : Node) : Prop :=
  ∃ e, (eventLog r y i)[p]? = some e ∧ ∃ ℓ, e.cut = .ac ℓ ∧
    ((∃ q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length),
      q.kind = .regular ∧ q.slot = s ∧
        Confirmation.getConfirmation q.frame q.slot q.heads = some x) ∨
    let sp := Family.params (Reads.atCut r y i)
    let t := evtTime r i
    let Φ := eraseFrame ℓ.frame
    s = sp.slot t ∧ ∃ U, OptimisticInput e ℓ t U ∧ Confirmation.optimisticSelect sp Φ t
      (AC.joined sp U t) (AC.veto sp U Φ t) (U.headView Φ (sp.slot t) ⊤) = some x)

theorem slottedConfirmation_iff {y : V} {i p s : Nat} {x : Node} :
    SlottedConfirmation r y i p s x ↔ ∃ e, (eventLog r y i)[p]? = some e ∧ ∃ ℓ, e.cut = .ac ℓ ∧
      ((∃ q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length),
        q.kind = .regular ∧ q.slot = s ∧
          Confirmation.getConfirmation q.frame q.slot q.heads = some x) ∨
      let sp := Family.params (Reads.atCut r y i)
      let t := evtTime r i
      let Φ := eraseFrame ℓ.frame
      s = sp.slot t ∧ ∃ U, OptimisticInput e ℓ t U ∧ Confirmation.optimisticSelect sp Φ t
        (AC.joined sp U t) (AC.veto sp U Φ t) (U.headView Φ (sp.slot t) ⊤) = some x) := Iff.rfl

/-- Introduce a slotted confirmation from an exact logged regular read, even if vetoed. -/
theorem SlottedConfirmation.of_regular {y : V} {i p s : Nat} {x : Node}
    {e : LogEntry (Family.params (Reads.atCut r y i))} (he : (eventLog r y i)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y i)))} (hℓ : e.cut = .ac ℓ)
    {q : Tally (Fintype.card V)}
    (hq : q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length))
    (hk : q.kind = .regular) (hs : q.slot = s)
    (hx : Confirmation.getConfirmation q.frame q.slot q.heads = some x) :
    SlottedConfirmation r y i p s x := ⟨e, he, ℓ, hℓ, Or.inl ⟨q, hq, hk, hs, hx⟩⟩

theorem confirmedEvent_iff_exists_slot {y : V} {i p : Nat} {x : Node} :
    ConfirmedEvent r y i p x ↔ ∃ s, SlottedConfirmation r y i p s x := by
  constructor
  · rintro ⟨e, he, ℓ, hℓ, h | h⟩
    · obtain ⟨q, hq, hk, hs⟩ := h
      exact ⟨q.slot, e, he, ℓ, hℓ, Or.inl ⟨q, hq, hk, rfl, hs⟩⟩
    · exact ⟨_, e, he, ℓ, hℓ, Or.inr ⟨rfl, h⟩⟩
  · rintro ⟨_, e, he, ℓ, hℓ, h | h⟩
    · obtain ⟨q, hq, hk, _, hs⟩ := h
      exact ⟨e, he, ℓ, hℓ, Or.inl ⟨q, hq, hk, hs⟩⟩
    · exact ⟨e, he, ℓ, hℓ, Or.inr h.2⟩

theorem SlottedConfirmation.event_lt_length {y : V} {i p s : Nat} {x : Node}
    (h : SlottedConfirmation r y i p s x) : i < r.2.events.length := by
  obtain ⟨_, he, _, _, _⟩ := h
  by_contra! hi
  simp [eventLog, List.getElem?_eq_none hi] at he

end Consensus.EpbsGoldilocks

end
