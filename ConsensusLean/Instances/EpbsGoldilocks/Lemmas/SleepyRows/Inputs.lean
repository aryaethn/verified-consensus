module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCast

/-! # What the sleepy rows take from other lanes

`SleepyRowInputs` collects frozen fields verbatim: the anchored frames, the two fields of
the Sleepy invariant and the sleepy service. `SleepyReadInputs` states the facts that
inclusion needs beyond the invariant: an honest node's record or finalized root keeps
covering a node it covered, a ready reader's confirmed read is at or above its record
unless the record is at or below its finalized root, HEAD extension above a confirmation,
lock provenance, the next-slot carry of a held proposal, an honest supporter of each
confirmation event, and the deadline replay inputs. -/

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

variable (ep V) in
/-- The read facts of inclusion, for the Sleepy invariant lane. -/
structure SleepyReadInputs : Prop where
  /-- Record-or-F cover persists at later honest cuts of the same node. -/
  recordOrF_mono : ∀ (r : (epbsSystem ep V).Run), SleepyRun r →
    ACServiceBefore r r.2.horizon → AnchoredFrames r → ∀ y i j x, i ≤ j → HonestCut r y j →
    (RunExtends r x (Reads.atCut r y i).node.ac.latestConfirmed ∨
      RunExtends r x ⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩) →
    (RunExtends r x (Reads.atCut r y j).node.ac.latestConfirmed ∨
      RunExtends r x ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩)
  /-- A ready reader's confirmed read is at or above its record, or the record is at or
  below its finalized root. -/
  record_read : ∀ (r : (epbsSystem ep V).Run), SleepyRun r →
    ACServiceBefore r r.2.horizon → AnchoredFrames r → ∀ y u, ReadyRead ep r y u →
    RunExtends r (localAt ep r y u).node.ac.latestConfirmed (confirmedRead r y u) ∨
      RunExtends r (localAt ep r y u).node.ac.latestConfirmed
        ⟨(localAt ep r y u).node.fg.F.root, .pending⟩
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
  /-- Every stored lock target is genesis or below an earlier honest confirmation event
  (stock `SleepyInvariantUpTo.locks`, `Node/Defs.lean:157`). -/
  locksAnchored : ∀ (r : (epbsSystem ep V).Run), SleepyRun r →
    ACServiceBefore r r.2.horizon → AnchoredFrames r → ∀ y i, HonestCut r y i →
    ∀ l ∈ (Reads.atCut r y i).node.ac.locks, Anchored r i l.target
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
  /-- **An honest confirmation event has an honest supporting HEAD of its label**, recorded
  and above the event (the Sleepy invariant lane's `SlottedConfirmation.sleepy_supporter`). -/
  supporter : ∀ (r : (epbsSystem ep V).Run), SleepyRun r →
    ACServiceBefore r r.2.horizon → ∀ {y : V} {j p ℓ : Nat} {x : Node},
    r.2.point.HonestAt y (evtTime r j) → evtTime r j ≤ r.2.horizon →
    SlottedConfirmation r y j p ℓ x →
    ∃ (a : HeadVote (Fintype.card V)) (k : Nat), EmittedAt r a k ∧ a.slot = ℓ ∧
      RunExtends r x a.target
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
    (mono : ∀ (r : (epbsSystem ep V).Run), SleepyRun r →
      ACServiceBefore r r.2.horizon → AnchoredFrames r → ∀ y i j x, i ≤ j → HonestCut r y j →
      (RunExtends r x (Reads.atCut r y i).node.ac.latestConfirmed ∨
        RunExtends r x ⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩) →
      (RunExtends r x (Reads.atCut r y j).node.ac.latestConfirmed ∨
        RunExtends r x ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩))
    (read : ∀ (r : (epbsSystem ep V).Run), SleepyRun r →
      ACServiceBefore r r.2.horizon → AnchoredFrames r → ∀ y u, ReadyRead ep r y u →
      RunExtends r (localAt ep r y u).node.ac.latestConfirmed (confirmedRead r y u) ∨
        RunExtends r (localAt ep r y u).node.ac.latestConfirmed
          ⟨(localAt ep r y u).node.fg.F.root, .pending⟩)
    (locks : ∀ (r : (epbsSystem ep V).Run), SleepyRun r →
      ACServiceBefore r r.2.horizon → AnchoredFrames r → ∀ y i, HonestCut r y i →
      ∀ l ∈ (Reads.atCut r y i).node.ac.locks, Anchored r i l.target)
    (carry : ∀ (r : (epbsSystem ep V).Run), SleepyRun r →
      ACServiceBefore r r.2.horizon → AnchoredFrames r →
      ∀ {i : Nat} {B : Beacon (Fintype.card V)}, Proposed ep r i B →
      ReadyRead ep r (r.2.key B.proposer) (evtTime r i) →
      r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC) →
      (∀ a j, EmittedAt r a j → a.slot = B.slot → RunExtends r ⟨B.root, .pending⟩ a.target) →
      (∃ a j, EmittedAt r a j ∧ a.slot = B.slot) →
      ∀ b k, EmittedAt r b k → b.slot = B.slot + 1 →
        RunExtends r ⟨B.root, .pending⟩ b.target)
    (supporter : ∀ (r : (epbsSystem ep V).Run), SleepyRun r →
      ACServiceBefore r r.2.horizon → ∀ {y : V} {j p ℓ : Nat} {x : Node},
      r.2.point.HonestAt y (evtTime r j) → evtTime r j ≤ r.2.horizon →
      SlottedConfirmation r y j p ℓ x →
      ∃ (a : HeadVote (Fintype.card V)) (k : Nat), EmittedAt r a k ∧ a.slot = ℓ ∧
        RunExtends r x a.target)
    (deadline : ∀ (r : (epbsSystem ep V).Run), SleepyRun r →
      ACServiceBefore r r.2.horizon → AnchoredFrames r →
      ∀ {i : Nat} {B : Beacon (Fintype.card V)}, Proposed ep r i B →
      ReadyRead ep r (r.2.key B.proposer) (evtTime r i) →
      r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC) →
      DeadlineCastInputs r i B) :
    SleepyReadInputs ep V :=
  ⟨mono, read, _root_.Consensus.EpbsGoldilocks.headExtends, locks, carry, supporter, deadline⟩

end Consensus.EpbsGoldilocks

end
