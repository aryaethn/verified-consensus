module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCast

/-! # What the sleepy rows take from other lanes

`SleepyRowInputs` collects frozen fields verbatim: the anchored frames, the two fields of
the Sleepy invariant and the sleepy service. `SleepyReadInputs` states the facts that
inclusion needs beyond the invariant: the reader's head walk takes a held proposal's branch
at the read, HEAD extension above a confirmation, the next-slot carry of a held proposal,
and the deadline replay inputs. -/

public section

namespace Consensus.EpbsGoldilocks

variable (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V]

/-- What the sleepy rows take from other lanes, each field verbatim: the `frames`,
`EventSafety`, `Extension` and `OutputProvenance` fields of `SleepyLayer1` and
`RegimeService.sleepy`. -/
structure SleepyRowInputs : Prop where
  frames : ∀ (r : (epbsSystem ep V).Run), SleepyRun r → AnchoredFrames r
  service : ∀ (r : (epbsSystem ep V).Run), (epbsSystem ep V).Valid r →
    ¬ (epbsSystem ep V).Excuse r → (∃ avail, Admissible ep r avail) →
    (epbsSystem ep V).Sleepy (epbsProgress ep V).toExternal (epbsContract ep) r →
    ACServiceBefore r r.2.horizon
  EventSafety : ∀ (r : (epbsSystem ep V).Run), SleepyRun r → ACServiceBefore r r.2.horizon →
    AnchoredFrames r → ∀ i x y, i ≤ r.2.events.length →
    EventWithin r i x → EventWithin r i y → CompatibleNodes r x y
  Extension : ∀ (r : (epbsSystem ep V).Run), SleepyRun r → ACServiceBefore r r.2.horizon →
    AnchoredFrames r → ∀ y i j, i ≤ j → ReadyCut r y i → ReadyCut r y j →
    RunExtends r (confirmedReadAtCut r y i) (confirmedReadAtCut r y j)
  OutputProvenance : ∀ (r : (epbsSystem ep V).Run), CleanRun r → ∀ y i, HonestCut r y i →
    let c := confirmedReadAtCut r y i
    let L := Reads.atCut r y i
    (∃ B ∈ L.node.fg.tree, B.root = c.root) ∧
      (Anchored r i c ∨ RunExtends r c ⟨L.node.fg.F.root, .pending⟩)

variable {ep V}

theorem SleepyRowInputs.of_layer1 (h : SleepyLayer1 ep V) (s : RegimeService ep V) :
    SleepyRowInputs ep V :=
  ⟨h.frames, s.sleepy, h.EventSafety, h.Extension, h.OutputProvenance⟩

/-- **The reader's head walk takes `b`'s branch at the cut `k`** (`headCover_of_walk`): along the
path from the anchor to `b`, the walk chooses the status `b`'s path leaves each beacon with, and
`b`'s child is eligible and strictly outscores every other eligible child in the walk's view. -/
def WalkSteps (r : (epbsSystem ep V).Run) (y : V) (k : Nat) (b : Node) : Prop :=
  (let L := Reads.atCut r y k
    let sp := Family.params L
    let A := L.node.ac
    let Φ := Goldilocks.Node.frame L.node
    let t := L.time
    ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, ∀ st, ChildBinds B C st →
    Extends Φ ⟨C.root, .pending⟩ b → Extends Φ (AC.anchor sp A Φ t) ⟨B.root, .pending⟩ →
    chooseStatus Φ (AC.anchor sp A Φ t) (sp.slot t) B (AC.views sp A Φ t false)
      (AC.splitCount sp A Φ (sp.slot t) false B) (AC.domain sp A Φ Φ.tree) A.holds id
      (if sp.ts (sp.slot t) + 2 * sp.Δ ≤ t then A.headView Φ (sp.slot t) ⊤
        else AC.views sp A Φ t true) = st) ∧
  (let L := Reads.atCut r y k
    let sp := Family.params L
    let A := L.node.ac
    let Φ := Goldilocks.Node.frame L.node
    let t := L.time
    let W := if sp.ts (sp.slot t) + 2 * sp.Δ ≤ t then A.headView Φ (sp.slot t) ⊤
      else AC.views sp A Φ t true
    ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, ∀ st, ChildBinds B C st →
    Extends Φ ⟨C.root, .pending⟩ b → Extends Φ (AC.anchor sp A Φ t) ⟨B.root, st⟩ →
    AC.domain sp A Φ Φ.tree ⟨C.root, .pending⟩ ∧ (B ∉ Φ.viableHeads ∨ C.slot = sp.slot t ∨
      W.participants.card < 2 * W.score (Extends Φ ⟨C.root, .pending⟩) true) ∧
    ∀ D ∈ Φ.tree, D ≠ C → AC.domain sp A Φ Φ.tree ⟨D.root, .pending⟩ → ChildBinds B D st →
      (B ∉ Φ.viableHeads ∨ D.slot = sp.slot t ∨
        W.participants.card < 2 * W.score (Extends Φ ⟨D.root, .pending⟩) true) →
      W.score (Extends Φ ⟨D.root, .pending⟩) true <
        W.score (Extends Φ ⟨C.root, .pending⟩) true)

theorem walkSteps_iff {r : (epbsSystem ep V).Run} {y : V} {k : Nat} {b : Node} :
    WalkSteps r y k b ↔
    (let L := Reads.atCut r y k
      let sp := Family.params L
      let A := L.node.ac
      let Φ := Goldilocks.Node.frame L.node
      let t := L.time
      ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, ∀ st, ChildBinds B C st →
      Extends Φ ⟨C.root, .pending⟩ b → Extends Φ (AC.anchor sp A Φ t) ⟨B.root, .pending⟩ →
      chooseStatus Φ (AC.anchor sp A Φ t) (sp.slot t) B (AC.views sp A Φ t false)
        (AC.splitCount sp A Φ (sp.slot t) false B) (AC.domain sp A Φ Φ.tree) A.holds id
        (if sp.ts (sp.slot t) + 2 * sp.Δ ≤ t then A.headView Φ (sp.slot t) ⊤
          else AC.views sp A Φ t true) = st) ∧
    (let L := Reads.atCut r y k
      let sp := Family.params L
      let A := L.node.ac
      let Φ := Goldilocks.Node.frame L.node
      let t := L.time
      let W := if sp.ts (sp.slot t) + 2 * sp.Δ ≤ t then A.headView Φ (sp.slot t) ⊤
        else AC.views sp A Φ t true
      ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, ∀ st, ChildBinds B C st →
      Extends Φ ⟨C.root, .pending⟩ b → Extends Φ (AC.anchor sp A Φ t) ⟨B.root, st⟩ →
      AC.domain sp A Φ Φ.tree ⟨C.root, .pending⟩ ∧ (B ∉ Φ.viableHeads ∨ C.slot = sp.slot t ∨
        W.participants.card < 2 * W.score (Extends Φ ⟨C.root, .pending⟩) true) ∧
      ∀ D ∈ Φ.tree, D ≠ C → AC.domain sp A Φ Φ.tree ⟨D.root, .pending⟩ → ChildBinds B D st →
        (B ∉ Φ.viableHeads ∨ D.slot = sp.slot t ∨
          W.participants.card < 2 * W.score (Extends Φ ⟨D.root, .pending⟩) true) →
        W.score (Extends Φ ⟨D.root, .pending⟩) true <
          W.score (Extends Φ ⟨C.root, .pending⟩) true) := Iff.rfl

variable (ep V) in
/-- The read facts of inclusion, for the Sleepy invariant lane. -/
structure SleepyReadInputs : Prop where
  /-- **The reader's head walk takes the proposal's branch at the read**: at a ready read within
  four delays after the regular update tick `g` of slot `m`, a PENDING node above the tick's
  finalized root that every honest HEAD of slots `m` and `m + 1` extends satisfies the walk's
  per-step conditions at the read cut (`WalkSteps`). -/
  walkSteps : ∀ (r : (epbsSystem ep V).Run), SleepyRun r →
    ACServiceBefore r r.2.horizon → AnchoredFrames r →
    ∀ {y : V} {g m : Nat} {u : Time} {b : Node},
    r.2.events[g]? = some (.tick y (4 * r.1.ΔAC * m + 6 * r.1.ΔAC)) →
    AC.joined (Family.params (Reads.atCut r y g)) (eraseState (Reads.atCut r y g).node.ac)
      (4 * r.1.ΔAC * m + 6 * r.1.ΔAC) →
    ReadyRead ep r y u → 4 * r.1.ΔAC * m + 6 * r.1.ΔAC ≤ u →
    u < 4 * r.1.ΔAC * m + 6 * r.1.ΔAC + 4 * r.1.ΔAC →
    b.status = .pending →
    RunExtends r ⟨(Reads.atCut r y g).node.fg.F.root, .pending⟩ b →
    (∀ (a : HeadVote (Fintype.card V)) (j : Nat), EmittedAt r a j → (a.slot = m ∨ a.slot = m + 1) →
      RunExtends r b a.target) →
    WalkSteps r y (((epbsSystem ep V).trace r).endCut u) b
  /-- Every honest HEAD of a slot after a confirmation's batch slot extends the confirmed
  node (stock S2, `SleepyInvariantUpTo.vote_extends`). -/
  headExtends : ∀ (r : (epbsSystem ep V).Run), SleepyRun r →
    ACServiceBefore r r.2.horizon → AnchoredFrames r → ∀ (y : V) (i p s : Nat) (x : Node),
    r.2.point.HonestAt y (evtTime r i) →
    SlottedConfirmation r y i p s x →
    ∀ (w : V) (j q : Nat) (e : LogEntry (Family.params (Reads.atCut r w j)))
      (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r w j))))
      (a : HeadVote (Fintype.card V)), r.2.point.HonestAt w (evtTime r j) →
      (eventLog r w j)[q]? = some e → e.cut = .ac ℓ → (∃ em ∈ ℓ.emits, em.msg = .head a) →
      s < a.slot → RunExtends r x a.target
  /-- **Next-slot carry of a held proposal**: when every honest HEAD of a ready, held
  proposal's slot extends it, and there is one, every honest HEAD of the next slot extends it
  (the Sleepy invariant lane's proposal-shaped carry, as agreed with that lane). -/
  nextSlotCarry : ∀ (r : (epbsSystem ep V).Run), SleepyRun r →
    ACServiceBefore r r.2.horizon → AnchoredFrames r →
    ∀ {i : Nat} {B : Beacon (Fintype.card V)}, Proposed ep r i B →
    ReadyRead ep r (r.2.key B.proposer) (evtTime r i) →
    r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC) →
    (∀ a j, EmittedAt r a j → a.slot = B.slot → RunExtends r ⟨B.root, .pending⟩ a.target) →
    (∃ a j, EmittedAt r a j ∧ a.slot = B.slot) →
    ∀ b k, EmittedAt r b k → b.slot = B.slot + 1 → RunExtends r ⟨B.root, .pending⟩ b.target
  /-- **The deadline replay inputs of a held proposal** (`DeadlineCastInputs`, lane B's
  `deadline_walk_of_proposer_replay_of_ready`): FULL-ancestor readiness on the cast input,
  shared frame geometry and score view, the proposer's parent tip, and the replay comparisons. -/
  deadlineCast : ∀ (r : (epbsSystem ep V).Run), SleepyRun r →
    ACServiceBefore r r.2.horizon → AnchoredFrames r →
    ∀ {i : Nat} {B : Beacon (Fintype.card V)}, Proposed ep r i B →
    ReadyRead ep r (r.2.key B.proposer) (evtTime r i) →
    r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC) →
    DeadlineCastInputs r i B

/-- The HEAD extension input is the Sleepy invariant lane's `headExtends`. -/
theorem SleepyReadInputs.of_record
    (head : ∀ (r : (epbsSystem ep V).Run), SleepyRun r →
      ACServiceBefore r r.2.horizon → AnchoredFrames r →
      ∀ {y : V} {g m : Nat} {u : Time} {b : Node},
      r.2.events[g]? = some (.tick y (4 * r.1.ΔAC * m + 6 * r.1.ΔAC)) →
      AC.joined (Family.params (Reads.atCut r y g)) (eraseState (Reads.atCut r y g).node.ac)
        (4 * r.1.ΔAC * m + 6 * r.1.ΔAC) →
      ReadyRead ep r y u → 4 * r.1.ΔAC * m + 6 * r.1.ΔAC ≤ u →
      u < 4 * r.1.ΔAC * m + 6 * r.1.ΔAC + 4 * r.1.ΔAC →
      b.status = .pending →
      RunExtends r ⟨(Reads.atCut r y g).node.fg.F.root, .pending⟩ b →
      (∀ (a : HeadVote (Fintype.card V)) (j : Nat), EmittedAt r a j →
        (a.slot = m ∨ a.slot = m + 1) → RunExtends r b a.target) →
      WalkSteps r y (((epbsSystem ep V).trace r).endCut u) b)
    (carry : ∀ (r : (epbsSystem ep V).Run), SleepyRun r →
      ACServiceBefore r r.2.horizon → AnchoredFrames r →
      ∀ {i : Nat} {B : Beacon (Fintype.card V)}, Proposed ep r i B →
      ReadyRead ep r (r.2.key B.proposer) (evtTime r i) →
      r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC) →
      (∀ a j, EmittedAt r a j → a.slot = B.slot → RunExtends r ⟨B.root, .pending⟩ a.target) →
      (∃ a j, EmittedAt r a j ∧ a.slot = B.slot) →
      ∀ b k, EmittedAt r b k → b.slot = B.slot + 1 →
        RunExtends r ⟨B.root, .pending⟩ b.target)
    (deadline : ∀ (r : (epbsSystem ep V).Run), SleepyRun r →
      ACServiceBefore r r.2.horizon → AnchoredFrames r →
      ∀ {i : Nat} {B : Beacon (Fintype.card V)}, Proposed ep r i B →
      ReadyRead ep r (r.2.key B.proposer) (evtTime r i) →
      r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC) →
      DeadlineCastInputs r i B) :
    SleepyReadInputs ep V :=
  ⟨head, _root_.Consensus.EpbsGoldilocks.headExtends, carry, deadline⟩

end Consensus.EpbsGoldilocks

end
