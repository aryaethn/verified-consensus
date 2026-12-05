module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.AttInventory

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- Admission of held attestations does not itself enqueue any publication. -/
noncomputable def pollAdmitted (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) : AsChainShape.State sp R binding :=
  if release st.envelope.self st.envelope.now && st.envelope.ticked then
    let node := st.envelope.held.foldl (fun n a => (Node.onAttestation n a).1) st.node
    let next := st.setNode node
    {next with envelope := {next.envelope with held := []}}
  else st

theorem pollAdmitted_eq (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) : pollAdmitted release st =
    if release st.envelope.self st.envelope.now && st.envelope.ticked then
      let node := st.envelope.held.foldl (fun n a => (Node.onAttestation n a).1) st.node
      let next := st.setNode node
      {next with envelope := {next.envelope with held := []}}
    else st := by rfl

theorem pollAdmitted_outbox (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) :
    (pollAdmitted release st).envelope.outbox = st.envelope.outbox := by
  rw [pollAdmitted_eq]
  split <;> rfl

theorem pollAdmitted_due (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) :
    (pollAdmitted release st).envelope.fgDue = st.envelope.fgDue := by
  rw [pollAdmitted_eq]
  split <;> rfl

/-- The exact state from which a native batch poll removes the ordinary publication. -/
noncomputable def pollPrepared (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) : AsChainShape.State sp R binding :=
  let admitted := pollAdmitted release st
  if admitted.envelope.fgDue then
    NodeAsChainShape.fgUpdate (AsChainShape.adapter (fun _ _ => true) release) admitted
  else admitted

theorem pollPrepared_eq (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) : pollPrepared release st =
    let admitted := pollAdmitted release st
    if admitted.envelope.fgDue then
      NodeAsChainShape.fgUpdate (AsChainShape.adapter (fun _ _ => true) release) admitted
    else admitted := by rfl

theorem fgUpdate_due (st : AsChainShape.State sp R binding) sign release :
    (NodeAsChainShape.fgUpdate (AsChainShape.adapter sign release) st).envelope.fgDue = false := by
  unfold NodeAsChainShape.fgUpdate
  dsimp only
  split
  · rfl
  · split
    · rfl
    · dsimp only [AsChainShape.adapter]
      split <;> rfl

theorem fgUpdate_outbox_cases (st : AsChainShape.State sp R binding) sign release :
    (NodeAsChainShape.fgUpdate (AsChainShape.adapter sign release) st).envelope.outbox =
      st.envelope.outbox ∨ ∃ a : FG.Att sp.n,
      (NodeAsChainShape.fgUpdate (AsChainShape.adapter sign release) st).envelope.outbox =
        st.envelope.outbox ++ [.att (encodeAtt a)] := by
  unfold NodeAsChainShape.fgUpdate
  dsimp only
  split
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · dsimp only [AsChainShape.adapter]
      split
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inl rfl

theorem pollPrepared_due (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) :
    (pollPrepared release st).envelope.fgDue = false := by
  rw [pollPrepared_eq]
  dsimp only
  split
  · exact fgUpdate_due _ _ _
  · rename_i h
    simpa using h

theorem pollBatch_outbox (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) t :
    (AsChainShape.pollBatch release st t).1.envelope.outbox =
      (pollPrepared release st).envelope.outbox.drop 1 := by rfl

theorem pollBatch_due (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) t :
    (AsChainShape.pollBatch release st t).1.envelope.fgDue = false :=
  pollPrepared_due release st

/-- Once the FG update has run, the next poll only drains the existing ordinary queue. -/
theorem pollPrepared_outbox_of_not_due (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) (h : st.envelope.fgDue = false) :
    (pollPrepared release st).envelope.outbox = st.envelope.outbox := by
  rw [pollPrepared_eq]
  dsimp only
  rw [pollAdmitted_due, h]
  exact pollAdmitted_outbox release st

/-- The native two-poll prefix drains at most one old body and one fresh FG attestation. -/
theorem two_polls_empty (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) t t'
    (h : st.envelope.outbox.length ≤ 1) :
    (AsChainShape.pollBatch release (AsChainShape.pollBatch release st t).1 t').1.envelope.outbox =
      [] := by
  have hp : (pollPrepared release st).envelope.outbox.length ≤ 2 := by
    rw [pollPrepared_eq]
    dsimp only
    split
    · rcases fgUpdate_outbox_cases (pollAdmitted release st) (fun _ _ => true) release with
        he | ⟨a, he⟩
      · rw [he, pollAdmitted_outbox]; omega
      · rw [he, List.length_append, pollAdmitted_outbox]; simp only [List.length_cons,
          List.length_nil] at *; omega
    · rw [pollAdmitted_outbox]; omega
  rw [pollBatch_outbox, pollPrepared_outbox_of_not_due _ _ (pollBatch_due _ _ _),
    pollBatch_outbox, List.drop_drop]
  exact List.drop_eq_nil_of_le (by omega)

/-- Held attestations enter the pool only in the same batch that publishes them. -/
theorem attInventory_pollAdmitted (release : Fin sp.n → Time → Bool)
    (seen : List (Wire sp.n binding)) (st : AsChainShape.State sp R binding)
    (h : AttInventory (AttAvailable seen st) st.fg)
    (hf : ∀ a ∈ st.envelope.held, attObj a ∈ seen.flatMap Model.Obj.parts) :
    AttInventory (AttAvailable seen (pollAdmitted release st)) (pollAdmitted release st).fg := by
  have fold : ∀ (as : List (FG.Att sp.n)) (node : NodeState (goldilocksNode sp) R),
      AttInventory (AttAvailable seen st) node.fg →
      (∀ a ∈ as, attObj a ∈ seen.flatMap Model.Obj.parts) →
      AttInventory (AttAvailable seen st)
        (as.foldl (fun n a => (Node.onAttestation n a).1) node).fg := by
    intro as
    induction as with
    | nil => exact fun _ h _ => h
    | cons a as ih =>
      intro node h ha
      exact ih _ (attInventory_onAttestation h a
        ((attAvailable_iff _ _ _).mpr (Or.inl (ha a List.mem_cons_self))))
        (fun b hb => ha b (List.mem_cons_of_mem _ hb))
  have hfold := fold st.envelope.held st.node h hf
  rw [pollAdmitted_eq]
  split
  · rw [attInventory_iff] at hfold ⊢
    intro a ha
    rw [attAvailable_iff]
    exact (attAvailable_iff seen st _).mp (hfold a ha)
  · exact h

/-- Removing the queue head preserves inventory when that attestation has been published. -/
theorem attInventory_pollBatch (release : Fin sp.n → Time → Bool)
    (seen : List (Wire sp.n binding)) (st : AsChainShape.State sp R binding) t
    (h : AttInventory (AttAvailable seen st) st.fg)
    (hf : ∀ a ∈ st.envelope.held, attObj a ∈ seen.flatMap Model.Obj.parts)
    (hh : ∀ a, (pollPrepared release st).envelope.outbox.head? = some (.att (encodeAtt a)) →
      attObj a ∈ seen.flatMap Model.Obj.parts) :
    AttInventory (AttAvailable seen (AsChainShape.pollBatch release st t).1)
      (AsChainShape.pollBatch release st t).1.fg := by
  have hi : AttInventory (AttAvailable seen (pollPrepared release st))
      (pollPrepared release st).fg := by
    rw [pollPrepared_eq]
    dsimp only
    split
    · exact attInventory_fgUpdate seen _ _ _ (attInventory_pollAdmitted release seen st h hf)
    · exact attInventory_pollAdmitted release seen st h hf
  rw [attInventory_iff] at hi ⊢
  intro a ha
  have ha' : a ∈ (pollPrepared release st).fg.atts := ha
  rw [attAvailable_iff]
  rcases (attAvailable_iff _ _ _).mp (hi a ha') with hav | ⟨b, heq, hb⟩
  · exact Or.inl hav
  · cases hq : (pollPrepared release st).envelope.outbox with
    | nil => rw [hq] at hb; cases hb
    | cons body rest =>
      rw [hq] at hb
      rcases List.mem_cons.mp hb with he | hb
      · exact Or.inl (heq ▸ hh b (by simp [hq, ← he]))
      · exact Or.inr ⟨b, heq, by rw [pollBatch_outbox, hq]; exact hb⟩

end Consensus.Goldilocks.Dynasty.Simulation

end
