module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Settlement

/-! # The proposer's input at a slot boundary

At the proposer's slot-boundary tick, recording an own HEAD carried in the outbox is
walk-neutral: the ballot is already settled in the pool, no current-slot ballots exist for
optimism, and no current-slot beacon exists for an early cast, so only tallies and local
bookkeeping change. -/

public section

namespace Consensus.EpbsGoldilocks

namespace AC

open Goldilocks.AC (ACParams)

variable (sp : ACParams) (A : State sp.n) (Φ : Frame sp.n) (t : Time)

/-- Without a beacon of the current slot, a HEAD attempt before the deadline is idle. -/
theorem tryHead_idle (self : Fin sp.n) (hF : Φ.F ∈ Φ.tree)
    (ht : t < sp.ts (sp.slot t) + sp.Δ) (hno : ∀ B ∈ Φ.tree, B.slot ≠ sp.slot t) :
    tryHead sp A Φ t self = (A, []) := by
  classical
  have hd : (walk sp A Φ t false).2.2.head ∈ Φ.tree := by
    change beacon sp Φ (walk sp A Φ t false).2.1 ∈ Φ.tree
    unfold beacon
    split
    · rename_i h
      exact h.choose_spec.1
    · exact hF
  unfold tryHead
  dsimp only
  split
  · rfl
  generalize walk sp A Φ t false = w at hd
  obtain ⟨U, H, d⟩ := w
  dsimp only at hd ⊢
  rw [ite_eq_left_iff.mpr fun h => (h ⟨ht, Or.inr (Or.inl (hno _ hd))⟩).elim]

/-- Without a selection, optimism only records its tally. -/
theorem optimistic_of_select_none
    (hsel : Confirmation.optimisticSelect sp Φ t (joined sp A t) (veto sp A Φ t)
      (A.headView Φ (sp.slot t) ⊤) = none) :
    ∃ T, optimistic sp A Φ t = {A with tallies := T} := by
  classical
  unfold optimistic
  dsimp only
  by_cases hc : joined sp A t ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have h : Confirmation.optimisticSelect sp Φ t (joined sp {A with tallies :=
        ⟨.optimistic,Φ,t,sp.slot t,A.headView Φ (sp.slot t) ⊤,none,none,none⟩ :: A.tallies} t)
        (veto sp {A with tallies :=
          ⟨.optimistic,Φ,t,sp.slot t,A.headView Φ (sp.slot t) ⊤,none,none,none⟩ :: A.tallies} Φ t)
        (A.headView Φ (sp.slot t) ⊤) = none := hsel
    rw [h]
    exact ⟨_, rfl⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), hsel]
    exact ⟨A.tallies, rfl⟩

theorem eraseState_idem (A : State sp.n) : eraseState (eraseState A) = eraseState A := by
  unfold eraseState
  simp only [List.map_map]
  have h : (Prod.map eraseBlock id ∘ Prod.map eraseBlock id : Beacon sp.n × Time → _) =
      Prod.map eraseBlock id := by
    funext x
    simp [Prod.map, eraseBlock_idem]
  rw [h]

end AC

namespace Family

open Wire

variable {ep : EpbsParams} {p : Model.Public}

/-- Two local states with the same walk inputs: the same key, clock, queue, outbox, FG store
and record, and erased AC states that differ only in their tallies. -/
def WalkSame (L U : Local ep p) : Prop :=
  U.key = L.key ∧ U.time = L.time ∧ U.pending = L.pending ∧ U.outbox = L.outbox ∧
    U.node.fg = L.node.fg ∧ U.node.record = L.node.record ∧
    ∃ T, eraseState U.node.ac = {eraseState L.node.ac with tallies := T}

theorem WalkSame.refl (L : Local ep p) : WalkSame L L :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, _, rfl⟩

theorem WalkSame.trans {L U W : Local ep p} (h : WalkSame L U) (h' : WalkSame U W) :
    WalkSame L W := by
  obtain ⟨k, t, q, o, f, c, T, hT⟩ := h
  obtain ⟨k', t', q', o', f', c', T', hT'⟩ := h'
  refine ⟨k'.trans k, t'.trans t, q'.trans q, o'.trans o, f'.trans f, c'.trans c, T', ?_⟩
  rw [hT', hT]

/-- The precondition under which recording an own HEAD is walk-neutral. -/
def HeadIdle (L : Local ep p) (v : HeadVote p.n) : Prop :=
  let sp := params L
  let Ψ := eraseFrame (Goldilocks.Node.frame L.node)
  let A := eraseState L.node.ac
  L.node.ac.heads.receive sp L.time (fun _ => True) v = L.node.ac.heads ∧
    Confirmation.optimisticSelect sp Ψ L.time (AC.joined sp A L.time) (AC.veto sp A Ψ L.time)
      (A.headView Ψ (sp.slot L.time) ⊤) = none ∧
    Ψ.F ∈ Ψ.tree ∧ L.time < sp.ts (sp.slot L.time) + sp.Δ ∧
    (∀ B ∈ Ψ.tree, B.slot ≠ sp.slot L.time) ∧
    (∀ B ∈ (eraseState L.node.ac).blocks.map Prod.fst, ¬ (B.acPayload.bid.builder = L.key ∧
      B.slot = sp.slot L.time ∧ B.parent.isSome)) ∧
    ∀ e ∈ L.pending, missingDependency L e.1

theorem WalkSame.envelopes {L U : Local ep p} (h : WalkSame L U) :
    U.node.ac.envelopes = L.node.ac.envelopes := by
  obtain ⟨-, -, -, -, -, -, T, hT⟩ := h
  have h' := congrArg State.envelopes hT
  exact h'

theorem WalkSame.observations {L U : Local ep p} (h : WalkSame L U) :
    U.node.ac.observations = L.node.ac.observations := by
  obtain ⟨-, -, -, -, -, -, T, hT⟩ := h
  have h' := congrArg State.observations hT
  exact h'

theorem WalkSame.blocks {L U : Local ep p} (h : WalkSame L U) :
    (eraseState U.node.ac).blocks = (eraseState L.node.ac).blocks := by
  obtain ⟨-, -, -, -, -, -, T, hT⟩ := h
  have h' := congrArg State.blocks hT
  exact h'

end Family

end Consensus.EpbsGoldilocks

end
