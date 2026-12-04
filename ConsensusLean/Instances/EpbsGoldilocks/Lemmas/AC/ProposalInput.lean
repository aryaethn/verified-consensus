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

/-- A HEAD ballot the pool already settles leaves the state unchanged on receipt. -/
theorem receive_head_settled {v : HeadVote sp.n}
    (h : A.heads.receive sp t (fun _ => True) v = A.heads) :
    receive sp A t (.head v) = A := by
  simp only [receive, h]

theorem eraseState_idem (A : State sp.n) : eraseState (eraseState A) = eraseState A := by
  unfold eraseState
  simp only [List.map_map]
  have h : (Prod.map eraseBlock id ∘ Prod.map eraseBlock id : Beacon sp.n × Time → _) =
      Prod.map eraseBlock id := by
    funext x
    simp [Prod.map, eraseBlock_idem]
  rw [h]

/-- An own settled HEAD received without a current-slot beacon or selection only adds a tally
to the erased state and emits nothing. -/
theorem onMessage_head_idle (self : Fin sp.n) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) {v : HeadVote sp.n}
    (hset : A.heads.receive sp t (fun _ => True) v = A.heads)
    (hsel : Confirmation.optimisticSelect sp (eraseFrame Φ) t (joined sp (eraseState A) t)
      (veto sp (eraseState A) (eraseFrame Φ) t)
      ((eraseState A).headView (eraseFrame Φ) (sp.slot t) ⊤) = none)
    (hF : (eraseFrame Φ).F ∈ (eraseFrame Φ).tree) (ht : t < sp.ts (sp.slot t) + sp.Δ)
    (hno : ∀ B ∈ (eraseFrame Φ).tree, B.slot ≠ sp.slot t) :
    ∃ T, (epbsAC sp).onMessage self A Φ t (.head v) = ({eraseState A with tallies := T}, []) := by
  change ∃ T, tryHead sp (optimistic sp (receive sp (eraseState A) t (.head v)) (eraseFrame Φ) t)
    (eraseFrame Φ) t self = _
  rw [receive_head_settled sp (eraseState A) t hset]
  obtain ⟨T, hT⟩ := optimistic_of_select_none sp (eraseState A) (eraseFrame Φ) t hsel
  rw [hT, tryHead_idle sp _ _ t self hF ht hno]
  exact ⟨T, rfl⟩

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

/-- Ingesting an own HEAD that is already settled is walk-neutral. -/
theorem ingest_head_same {L : Local ep p} {o : Object p.n} {v : HeadVote p.n}
    (ho : o.msg = .data (.ac (.head v))) (h : HeadIdle L v) (ds : List (Item p.n × Nat)) :
    WalkSame L (ingest L o ds) := by
  classical
  obtain ⟨hset, hsel, hF, ht, hno, -, -⟩ := h
  unfold ingest
  split
  · exact .refl L
  split
  · exact .refl L
  split
  · exact .refl L
  split
  · rename_i hm
    obtain ⟨i, hi, -⟩ := hm
    rw [ho] at hi
    cases hi
  dsimp only
  simp only [ho]
  split
  · obtain ⟨T, hT⟩ := AC.onMessage_head_idle (params L) L.key L.node.ac
      (Goldilocks.Node.frame L.node) L.time hset hsel hF ht hno
    have h2 : ((epbsAC (params L)).onMessage L.key L.node.ac (Goldilocks.Node.frame L.node)
        L.time (.head v)).2 = [] := by rw [hT]
    refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, T, ?_⟩
    · change L.outbox ++ _ = L.outbox
      simp only [Goldilocks.Node.onMessage, Goldilocks.Node.acCall,
        Goldilocks.ACInterface.step, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      change L.outbox ++ List.map _ ((epbsAC (params L)).onMessage L.key L.node.ac
        (Goldilocks.Node.frame L.node) L.time (.head v)).2 = L.outbox
      rw [h2, List.map_nil, List.append_nil]
    · change eraseState ((epbsAC (params L)).onMessage L.key L.node.ac
        (Goldilocks.Node.frame L.node) L.time (.head v)).1 = _
      rw [hT]
      exact congrArg (fun A => {A with tallies := T}) (AC.eraseState_idem _ _)
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, _, rfl⟩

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

theorem missingDependency_of_same {L U : Local ep p} (h : WalkSame L U) (o : Object p.n) :
    missingDependency U o ↔ missingDependency L o := by
  unfold missingDependency
  rw [h.2.2.2.2.1]
  have he : U.node.ac.holds = L.node.ac.holds := by
    funext x
    simp only [State.holds, h.envelopes]
  have hs : U.node.ac.sampled = L.node.ac.sampled := by
    funext x
    simp only [State.sampled, h.observations]
  rw [he, hs]
  constructor <;> rintro ⟨i, hi, hm⟩ <;> refine ⟨i, hi, ?_⟩ <;> revert hm <;>
    cases L.node.fg.blocks (parentRoot ep.genesisRoot i.parent) <;> exact id

/-- Without an own build of the current slot, a release only records an empty check list. -/
theorem release_same {L : Local ep p}
    (hb : ∀ B ∈ (eraseState L.node.ac).blocks.map Prod.fst, ¬ (B.acPayload.bid.builder = L.key ∧
      B.slot = (params L).slot L.time ∧ B.parent.isSome)) :
    WalkSame L (release L) := by
  classical
  have hc : (L.node.ac.blocks.map Prod.fst).filter (fun B =>
      B.acPayload.bid.builder == L.key && B.slot == (params L).slot L.time && B.parent.isSome) =
      [] := by
    rw [List.filter_eq_nil_iff]
    intro B hB hc
    have hB' : eraseBlock B ∈ (eraseState L.node.ac).blocks.map Prod.fst := by
      obtain ⟨⟨B', u⟩, hm, rfl⟩ := List.mem_map.mp hB
      exact List.mem_map.mpr ⟨(eraseBlock B', u), List.mem_map.mpr ⟨(B', u), hm, rfl⟩, rfl⟩
    refine hb _ hB' ?_
    simp only [Bool.and_eq_true] at hc
    exact ⟨(beq_iff_eq (α := Fin p.n)).mp hc.1.1, (beq_iff_eq (α := Nat)).mp hc.1.2, hc.2⟩
  unfold release
  dsimp only
  simp only [hc, List.map_nil, List.reverse_nil, List.nil_append]
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, _, rfl⟩
  · rename_i h
    split at h
    · cases h
    · rw [List.find?_nil] at h
      cases h

theorem retry_of_missing {L : Local ep p} (h : ∀ e ∈ L.pending, missingDependency L e.1)
    (k : Nat) : retry k L = L := by
  classical
  cases k with
  | zero => rfl
  | succ k =>
    rw [retry]
    have hn : L.pending.find? (fun (o, _) => decide (¬ missingDependency L o)) = none := by
      rw [List.find?_eq_none]
      intro e he
      simpa using h e he
    rw [hn]

theorem noteProposals_head {L : Local ep p} {o : Object p.n} {v : HeadVote p.n}
    (ho : o.msg = .data (.ac (.head v))) (ds : List (Item p.n × Nat)) :
    noteProposals L [o] ds = L := by
  unfold noteProposals
  simp only [List.foldl_cons, List.foldl_nil]
  split <;> first | rfl | simp_all

/-- **Recording an own settled HEAD is walk-neutral** without a current-slot beacon, ballot
selection, own build or ready queued item. -/
theorem recordOwn_head_same {L : Local ep p} {o : Object p.n} {v : HeadVote p.n}
    (ho : o.msg = .data (.ac (.head v))) (h : HeadIdle L v) (ds : List (Item p.n × Nat)) :
    WalkSame L (recordOwn L o ds) := by
  have hI := ingest_head_same ho h ds
  have hR : WalkSame L (release (ingest L o ds)) := by
    refine hI.trans (release_same ?_)
    rw [hI.blocks, hI.2.1, hI.1]
    exact h.2.2.2.2.2.1
  have hP : ∀ e ∈ (release (ingest L o ds)).pending,
      missingDependency (release (ingest L o ds)) e.1 := by
    intro e he
    rw [hR.2.2.1] at he
    exact (missingDependency_of_same hR _).mpr (h.2.2.2.2.2.2 e he)
  unfold recordOwn
  dsimp only
  rw [noteProposals_head ho, retry_of_missing hP]
  simp only [ho]
  exact hR

end Family

end Consensus.EpbsGoldilocks

end
