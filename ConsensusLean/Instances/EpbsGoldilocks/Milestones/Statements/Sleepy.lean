module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint

@[expose] public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)

/-- Source as returned by the logged AC call, also when the subsequent FG signing
attempt is refused. The AC pre-state is internal to the engine event. -/
def ReportEntry (y : V) (i p : Nat) (Φ : Frame (Fintype.card V)) (B : Beacon (Fintype.card V)) :=
  ∃ e, (eventLog r y i)[p]? = some e ∧ ∃ ℓ, e.cut = .ac ℓ ∧ ℓ.call = .toFG ∧ ℓ.frame = Φ ∧
    ((epbsAC (Family.params (Reads.atCut r y i))).toFG e.acPre ℓ.frame (evtTime r i)).2 = some B

open Classical in
/-- Inputs to `AC.optimistic` inside a logged call: after an inbound ballot or block,
and after a HEAD is emitted and received locally. An emitted PTC does not call it.
Replaying the input distinguishes repeated successes from a carried lock. -/
def OptimisticInput {sp : Goldilocks.AC.ACParams} (e : LogEntry sp)
    (ℓ : Goldilocks.ACLabel (epbsAC sp)) (t : Time) (U : State sp.n) : Prop :=
  (∃ h ∈ ℓ.emits, ∃ v, h.msg = .head v ∧ U = AC.receive sp h.readPoint t h.msg) ∨
  (∃ m, ℓ.call = .message m ∧ U = AC.receive sp (eraseState e.acPre) t m) ∨
  (∃ B, ℓ.call = .block B ∧
    let A := eraseState e.acPre
    let C := eraseBlock B
    U = (if ∃ D u, (D,u) ∈ A.blocks ∧ D.root = C.root then A else
      {A with blocks := (C,t) :: A.blocks}))

/-- Actual regular result (even if vetoed), or actual successful optimistic selection.
Neither a changed output nor a retained lock is a substitute for the event. -/
def ConfirmedEvent (y : V) (i p : Nat) (x : Node) := ∃ e, (eventLog r y i)[p]? = some e ∧
  ∃ ℓ, e.cut = .ac ℓ ∧
  ((∃ q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length),
    q.kind = .regular ∧ Confirmation.getConfirmation q.frame q.slot q.heads = some x) ∨
    let sp := Family.params (Reads.atCut r y i)
    let t := evtTime r i
    let Φ := eraseFrame ℓ.frame
    ∃ U, OptimisticInput e ℓ t U ∧ Confirmation.optimisticSelect sp Φ t
      (AC.joined sp U t) (AC.veto sp U Φ t) (U.headView Φ (sp.slot t) ⊤) = some x)

/-- The origin remains available across restarts. The reporter is honest at the
event, not necessarily through the later read. -/
def EventWithin (n : Nat) (x : Node) := ∃ y i p, i < n ∧ r.2.point.HonestAt y (evtTime r i) ∧
  ConfirmedEvent r y i p x

def CompatibleNodes (x y : Node) := RunExtends r x y ∨ RunExtends r y x

def CleanRun := (epbsSystem ep V).Valid r ∧ ¬ (epbsSystem ep V).Excuse r

def SleepyRun := CleanRun r ∧ (∃ avail, Relayed r avail) ∧
  (epbsSystem ep V).Sleepy (epbsProgress ep V).toExternal (epbsContract ep) r

def Anchored (i : Nat) (c : Node) := c = ⟨ep.genesisRoot,.pending⟩ ∨
  ∃ x, EventWithin r i x ∧ RunExtends r c x

/-- Anchor both raw FG cache blocks by their pending nodes; viability is conditional
on event agreement and compatibility with the candidate, as in the stock full tree. -/
def AnchoredFrames := ∀ y i, HonestCut r y i →
  let fg := (Reads.atCut r y i).node.fg
  let Φ := fg.toFrame
  Anchored r i ⟨fg.F.root,.pending⟩ ∧ Anchored r i ⟨fg.J.root,.pending⟩ ∧
    ((∀ x z, EventWithin r i x → EventWithin r i z → CompatibleNodes r x z) →
      ∀ B ∈ Φ.tree, (∀ x, EventWithin r i x → CompatibleNodes r ⟨B.root,.pending⟩ x) →
      Φ.Anc B Φ.F ∨ B ∈ Φ.viableTree Φ.tree)

/-- Event agreement alone does not give extension by the same reader. Keep these
obligations distinct. A useful execution makes two honest confirmations, a later
ready read, an AC-to-FG report and a ready proposal followed by a six-delay read.
Proposal coverage promises the beacon; FULL still needs an envelope and sample. -/
structure SleepyLayer1 (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop where
  frames : ∀ (r : (epbsSystem ep V).Run), SleepyRun r → AnchoredFrames r
  EventSafety : ∀ (r : (epbsSystem ep V).Run), SleepyRun r → ACServiceBefore r r.2.horizon →
    AnchoredFrames r → ∀ i x y, i ≤ r.2.events.length →
    EventWithin r i x → EventWithin r i y → CompatibleNodes r x y
  OutputProvenance : ∀ (r : (epbsSystem ep V).Run), CleanRun r → ∀ y i, HonestCut r y i →
    let c := confirmedReadAtCut r y i
    let L := Reads.atCut r y i
    (∃ B ∈ L.node.fg.tree, B.root = c.root) ∧
      (Anchored r i c ∨ RunExtends r c ⟨L.node.fg.F.root,.pending⟩)
  Extension : ∀ (r : (epbsSystem ep V).Run), SleepyRun r → ACServiceBefore r r.2.horizon →
    AnchoredFrames r → ∀ y i j, i ≤ j → ReadyCut r y i → ReadyCut r y j →
    RunExtends r (confirmedReadAtCut r y i) (confirmedReadAtCut r y j)
  SourceProvenance : ∀ (r : (epbsSystem ep V).Run), CleanRun r → ∀ y i p Φ B,
    r.2.point.HonestAt y (evtTime r i) → ReportEntry r y i p Φ B →
    ∃ R ∈ Φ.tree, eraseBlock R = B ∧ (R.root = ep.genesisRoot ∨ Φ.Anc R Φ.F ∨
      ∃ j q x, Earlier j q i p ∧ r.2.point.HonestAt y (evtTime r j) ∧ ConfirmedEvent r y j q x ∧
        RunExtends r ⟨R.root,.pending⟩ x)
  ProposalCoverage : ∀ (r : (epbsSystem ep V).Run), SleepyRun r → ACServiceBefore r r.2.horizon →
    AnchoredFrames r → ∀ i B, Proposed ep r i B →
    let t := evtTime r i
    ReadyRead ep r (r.2.key B.proposer) t → r.2.point.HonestAt (r.2.key B.proposer) (t + r.1.ΔAC) →
    ∀ y u, t + 6*r.1.ΔAC ≤ u →
    ReadyRead ep r y u → RunExtends r ⟨B.root,.pending⟩ (confirmedRead r y u)

end Consensus.EpbsGoldilocks

end
