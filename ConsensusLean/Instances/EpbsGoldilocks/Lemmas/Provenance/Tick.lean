module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family

public section

/-! # What the family steps keep within a tick

The tick flag and the delivery queue change only at the clock, a delivery (`process` of the
protocol), the `.receive` duty (which empties the queue) and a restart; the output queue holds
only AC messages (`OutAc`). Every other family step keeps all three (`Keeps`). -/

namespace Consensus.EpbsGoldilocks.FGProjection.Calls

open Wire Consensus.EpbsGoldilocks.Family

variable {ep : EpbsParams} {p : Model.Public}

/-- The output queue holds only AC messages. -/
def OutAc (L : Local ep p) : Prop := ∀ c ∈ L.outbox, ∃ m, c.1 = .data (.ac m)

theorem outAc_iff {L : Local ep p} : OutAc L ↔ ∀ c ∈ L.outbox, ∃ m, c.1 = .data (.ac m) :=
  Iff.rfl

/-- `L'` has `L`'s tick flag and delivery queue, and keeps `OutAc`. -/
def Keeps (L L' : Local ep p) : Prop :=
  L'.atTick = L.atTick ∧ L'.inbox = L.inbox ∧ (OutAc L → OutAc L')

theorem keeps_iff {L L' : Local ep p} :
    Keeps L L' ↔ L'.atTick = L.atTick ∧ L'.inbox = L.inbox ∧ (OutAc L → OutAc L') := Iff.rfl

theorem Keeps.refl (L : Local ep p) : Keeps L L := ⟨rfl, rfl, id⟩

theorem Keeps.trans {L L' L'' : Local ep p} (h : Keeps L L') (h' : Keeps L' L'') :
    Keeps L L'' := ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, fun hL => h'.2.2 (h.2.2 hL)⟩

theorem Keeps.of_outbox {L L' : Local ep p} (ha : L'.atTick = L.atTick) (hi : L'.inbox = L.inbox)
    (ho : ∀ c ∈ L'.outbox, c ∈ L.outbox ∨ ∃ m, c.1 = .data (.ac m)) : Keeps L L' :=
  ⟨ha, hi, fun hL c hc => (ho c hc).elim (hL c) id⟩

theorem keeps_transition (L : Local ep p)
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))) :
    Keeps L (transition L r) := by
  refine Keeps.of_outbox rfl rfl fun c hc => ?_
  rcases List.mem_append.mp hc with hc | hc
  · exact Or.inl hc
  · obtain ⟨cut, -, hc⟩ := List.mem_flatMap.mp hc
    cases cut with
    | fg _ => cases hc
    | ac l =>
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hc
      exact Or.inr ⟨_, rfl⟩

theorem keeps_publish (L : Local ep p) (origin : Option (Object p.n))
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))) :
    Keeps L (publish L origin r) :=
  have h := keeps_transition L r
  ⟨h.1, h.2.1, h.2.2⟩

theorem keeps_ingest (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    Keeps L (ingest L o ds) := by
  classical
  let U : Local ep p := {L with seen := o :: L.seen}
  have hU : Keeps L U := Keeps.refl L
  have hrel : ∀ {W : Local ep p}, Keeps L W → Keeps L {W with relay := o :: W.relay} :=
    fun hW => ⟨hW.1, hW.2.1, hW.2.2⟩
  have hif : ∀ {c : Prop} [Decidable c] {X Y : Local ep p}, Keeps L X → Keeps L Y →
      Keeps L (if c then X else Y) := by
    intro c _ X Y hX hY; split; exacts [hX, hY]
  have hite : ∀ {c : Prop} [Decidable c] (x : List (Nat × PaymentEvidence p.n))
      (y : List (Bid p.n × Nat)) {W : Local ep p}, Keeps L W →
      Keeps L (if c then {W with relay := o :: W.relay, certificates := x, reservations := y}
        else W) := by
    intro c _ x y W hW; split; exacts [⟨hW.1, hW.2.1, hW.2.2⟩, hW]
  unfold Family.ingest
  split
  · exact Keeps.refl L
  split
  · exact Keeps.refl L
  split
  · exact Keeps.refl L
  split
  · exact Keeps.refl L
  dsimp only
  split
  · split
    · exact hU.trans (keeps_publish _ _ _)
    · exact hU
  · split
    · exact (hrel hU).trans (keeps_transition _ _)
    · exact hU
  · exact hU
  · split
    · split
      · refine hite _ _ (Keeps.trans ?_ (keeps_publish _ _ _))
        exact hU
      · exact hU
    · exact hU

theorem keeps_release (L : Local ep p) : Keeps L (release L) := by
  unfold Family.release
  dsimp only
  split
  · exact Keeps.refl L
  · refine Keeps.of_outbox rfl rfl fun c hc => ?_
    rcases List.mem_append.mp hc with hc | hc
    · exact Or.inl hc
    · obtain rfl := List.mem_singleton.mp hc
      exact Or.inr ⟨_, rfl⟩

theorem keeps_retry (k : Nat) (L : Local ep p) : Keeps L (retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact Keeps.refl L
  | succ k ih =>
    rw [retry]
    split
    · exact Keeps.refl L
    · rename_i e _
      have h0 : Keeps L {L with pending := L.pending.erase e} := Keeps.refl L
      exact (h0.trans ((keeps_ingest _ e.1 e.2).trans (keeps_release _))).trans (ih _)

theorem keeps_process (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    Keeps L (process L o ds) := by
  unfold Family.process
  refine List.foldlRecOn (motive := fun U => Keeps L U) _ _ (Keeps.refl L) ?_
  intro U hU x _
  exact hU.trans (((keeps_ingest _ _ _).trans (keeps_release _)).trans (keeps_retry _ _))

theorem keeps_recordOwn (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    Keeps L (recordOwn L o ds) := by
  classical
  have hR : Keeps L (noteProposals L [o] ds) := Keeps.refl L
  have hU := (hR.trans ((keeps_ingest _ o ds).trans (keeps_release _))).trans
    (keeps_retry (if L.atTick then 0 else
      (release (ingest (noteProposals L [o] ds) o ds)).pending.length) _)
  unfold Family.recordOwn
  dsimp only
  have hite : ∀ {c : Prop} [Decidable c] {X Y : Local ep p}, Keeps L X → Keeps L Y →
      Keeps L (if c then X else Y) := by
    intro c _ X Y hX hY; split; exacts [hX, hY]
  split
  · exact hite ((hU.trans (keeps_publish _ _ _)).trans (keeps_retry _ _)) hU
  · exact hU

/-- Every duty but `.receive` keeps the tick flag, the delivery queue and `OutAc`; `.receive`
keeps the tick flag and `OutAc` and empties the queue. Every duty outputs, besides the flushed
output queue, only the candidates of its own kind. -/
theorem keeps_act (L : Local ep p) {d : Duty} (hd : ∀ t, d ≠ .receive t) :
    Keeps L (act L d).1 := by
  classical
  cases d with
  | receive t => exact absurd rfl (hd t)
  | retry => exact (keeps_retry L.pending.length L).trans ⟨rfl, rfl, fun _ c hc => by cases hc⟩
  | tick t =>
    have h := keeps_publish L none ((Goldilocks.Node.acCall L.key L.node t .tick).1,
      [(Goldilocks.Node.acCall L.key L.node t .tick).2])
    exact h.trans ⟨rfl, rfl, fun _ c hc => by cases hc⟩
  | release => exact (keeps_release L).trans ⟨rfl, rfl, fun _ c hc => by cases hc⟩
  | propose s => unfold act; dsimp only; split <;> exact Keeps.refl L
  | offer s => unfold act; dsimp only; split <;> exact Keeps.refl L
  | attest =>
    unfold act; dsimp only
    split
    · exact Keeps.refl L
    split
    · exact Keeps.refl L
    split
    · exact Keeps.refl L
    · exact Keeps.refl L

theorem act_receive (L : Local ep p) (t : Time) :
    (act L (.receive t)).1.atTick = L.atTick ∧ (act L (.receive t)).1.inbox = [] ∧
      OutAc (act L (.receive t)).1 := by
  let S : Local ep p := {L with time := t, inbox := []}
  have h : Keeps S (L.inbox.foldl (fun u e => process u e.1 e.2) S) := by
    apply List.foldlRecOn (motive := fun U => Keeps S U) _ _ (Keeps.refl S)
    intro U hU e _
    exact hU.trans (keeps_process U e.1 e.2)
  exact ⟨h.1, h.2.1, fun c hc => by cases hc⟩

/-- A queued forwarding candidate is neither an FG attestation nor an item. -/
theorem forwardCandidate_kind {fs : List (Forward p.n)} {c : Candidate p.n}
    (hc : c ∈ fs.map forwardCandidate) : (∀ a, c.1 ≠ .data (.fg a)) ∧ ∀ i, c.1 ≠ .item i := by
  obtain ⟨⟨t, m, cs⟩, -, rfl⟩ := List.mem_map.mp hc
  cases m <;> exact ⟨fun a h => (by cases h), fun i h => (by cases h)⟩

/-- The candidates of a duty other than `.attest`: the flushed output queue and the queued
forwarding wrappers, an item of the slot of `.propose s`, a bid, or nothing. None is an FG
attestation; an item is of the proposed slot. -/
theorem act_candidates (L : Local ep p) (hL : OutAc L) {d : Duty} (hd : d ≠ .attest) :
    ∀ c ∈ (act L d).2, (∀ a, c.1 ≠ .data (.fg a)) ∧
      ∀ i, c.1 = .item i → ∃ s, d = .propose s ∧ i.slot = s := by
  classical
  have ofAc : ∀ {U : Local ep p}, OutAc U → ∀ c ∈ U.outbox, (∀ a, c.1 ≠ .data (.fg a)) ∧
      ∀ i, c.1 = .item i → ∃ s, d = .propose s ∧ i.slot = s := by
    intro U hU c hc
    obtain ⟨m, hm⟩ := hU c hc
    exact ⟨fun a ha => (by rw [hm] at ha; cases ha), fun i hi => (by rw [hm] at hi; cases hi)⟩
  have ofFw : ∀ {fs : List (Forward p.n)}, ∀ c ∈ fs.map forwardCandidate,
      (∀ a, c.1 ≠ .data (.fg a)) ∧ ∀ i, c.1 = .item i → ∃ s, d = .propose s ∧ i.slot = s :=
    fun c hc => ⟨(forwardCandidate_kind hc).1,
      fun i hi => absurd hi ((forwardCandidate_kind hc).2 i)⟩
  have drain : ∀ {U : Local ep p}, OutAc U → ∀ c ∈ U.outbox ++ U.forwards.map forwardCandidate,
      (∀ a, c.1 ≠ .data (.fg a)) ∧ ∀ i, c.1 = .item i → ∃ s, d = .propose s ∧ i.slot = s :=
    fun hU c hc => (List.mem_append.mp hc).elim (ofAc hU c) (ofFw c)
  cases d with
  | attest => exact absurd rfl hd
  | retry => exact drain ((keeps_retry L.pending.length L).2.2 hL)
  | receive t =>
    let S : Local ep p := {L with time := t, inbox := []}
    have h : Keeps S (L.inbox.foldl (fun u e => process u e.1 e.2) S) := by
      apply List.foldlRecOn (motive := fun U => Keeps S U) _ _ (Keeps.refl S)
      intro U hU e _
      exact hU.trans (keeps_process U e.1 e.2)
    exact drain (h.2.2 hL)
  | tick t =>
    have h := keeps_publish L none ((Goldilocks.Node.acCall L.key L.node t .tick).1,
      [(Goldilocks.Node.acCall L.key L.node t .tick).2])
    exact drain (h.2.2 hL)
  | release => exact drain ((keeps_release L).2.2 hL)
  | propose s =>
    unfold act; dsimp only
    split
    · intro c hc; cases hc
    · intro c hc
      obtain rfl := List.mem_singleton.mp hc
      exact ⟨fun a ha => (by cases ha), fun i hi => (by cases hi; exact ⟨s, rfl, rfl⟩)⟩
  | offer s =>
    unfold act; dsimp only
    split
    · intro c hc
      obtain rfl := List.mem_singleton.mp hc
      exact ⟨fun a ha => (by cases ha), fun i hi => (by cases hi)⟩
    · intro c hc; cases hc

/-- Only `.propose s` outputs an item, of slot `s`. -/
theorem act_items (L : Local ep p) (hL : OutAc L) (d : Duty) :
    ∀ c ∈ (act L d).2, ∀ i, c.1 = .item i → ∃ s, d = .propose s ∧ i.slot = s := by
  classical
  by_cases hd : d = .attest
  · subst hd
    unfold act; dsimp only
    split
    · intro c hc; cases hc
    split
    · intro c hc; cases hc
    split
    · intro c hc; cases hc
    · intro c hc i hi
      obtain rfl := List.mem_singleton.mp hc
      cases hi
  · exact fun c hc => (act_candidates L hL hd c hc).2

/-- The output of `.propose s` is an item of slot `s`. -/
theorem act_propose_mem (L : Local ep p) (s : Nat) :
    ∀ c ∈ (act L (.propose s)).2, ∃ i, c.1 = .item i ∧ i.slot = s := by
  unfold act; dsimp only
  split
  · intro c hc; cases hc
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    exact ⟨_, rfl, rfl⟩

/-- The item of `.propose s` carries attestations of the node's store. -/
theorem act_propose_atts (L : Local ep p) (s : Nat) :
    ∀ c ∈ (act L (.propose s)).2, ∀ i, c.1 = .item i → ∀ a ∈ i.atts, a ∈ L.node.fg.atts := by
  unfold act; dsimp only
  split
  · intro c hc; cases hc
  · intro c hc i hi a ha
    obtain rfl := List.mem_singleton.mp hc
    cases hi
    exact (List.mem_filter.mp ha).1

/-- The output of `.propose s` is at most one candidate. -/
theorem act_propose_length (L : Local ep p) (s : Nat) : (act L (.propose s)).2.length ≤ 1 := by
  unfold act; dsimp only
  split <;> simp

end Consensus.EpbsGoldilocks.FGProjection.Calls

end
