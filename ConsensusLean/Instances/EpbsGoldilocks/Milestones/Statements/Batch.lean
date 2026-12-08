module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol

@[expose] public section

/-! # The four reads of G4(b)

The six-delay obligation is split by regime, so Sleepy does not inherit Healthy's
committee bound or prompt votes. Only the optimistic reads require a recovered batch start. -/

namespace Consensus.EpbsGoldilocks.Batch

variable {V : Type} [Fintype V] [DecidableEq V] (ep : EpbsParams)

/-- Common G4(b) quantifiers: every valid excuse-free execution, every actual proposal, with its
proposer ready at that slot's start. -/
def ForProposal (claim : (epbsSystem ep V).Run → Beacon (Fintype.card V) → Prop) : Prop :=
  ∀ r, (epbsSystem ep V).Valid r → ¬ (epbsSystem ep V).Excuse r →
    ∀ i b, Proposed ep r i b →
    ReadyRead ep r (r.2.key b.proposer) (4 * r.1.ΔAC * b.slot) → claim r b

/-- Regular beacon inclusion is at the exact six-delay read, with no restriction on the
status and no batch-start readiness condition on the reader. -/
def BeaconAtSix (r : (epbsSystem ep V).Run) (b : Beacon (Fintype.card V)) : Prop :=
  let Δ := r.1.ΔAC
  let t : Time := 4 * Δ * b.slot
  ∀ v, ReadyRead ep r v (t + 6*Δ) → ∃ status, OnChain ep r .confirmed v (t + 6*Δ) b status

/-- Conjunct 1, Healthy (B1–B3): a prompt batch with fewer than one third faulty seats
puts the beacon on every ready reader's confirmed chain six delays after proposal. It holds on
every valid excuse-free run, with no availability predicate: the proof uses no part of
`Admissible`. -/
def HealthyBeacon : Prop := ∀ r, (epbsSystem ep V).Valid r → ¬ (epbsSystem ep V).Excuse r →
  ∀ i b, Proposed ep r i b → ReadyRead ep r (r.2.key b.proposer) (4 * r.1.ΔAC * b.slot) →
  let Δ := r.1.ΔAC
  let t : Time := 4 * Δ * b.slot
  HealthyBatch ep r b.slot 3 ⟨b.root,.pending⟩ → FGDrained ep r b.slot (t+6*Δ) →
    r.2.point.HonestAt (r.2.key b.proposer) (t+Δ) → BeaconAtSix ep r b

/-- Conjunct 1, Sleepy (B5): if the ready proposer is still honest one delay later,
the same six-delay read holds without assuming a Healthy batch or `PromptHeads`. It holds on
every valid excuse-free run, with no availability predicate. -/
def SleepyBeacon : Prop := ∀ r, (epbsSystem ep V).Valid r → ¬ (epbsSystem ep V).Excuse r →
  ∀ i b, Proposed ep r i b → ReadyRead ep r (r.2.key b.proposer) (4 * r.1.ΔAC * b.slot) →
  (epbsSystem ep V).Sleepy (epbsProgress ep V).toExternal (epbsContract ep) r →
  r.2.point.HonestAt (r.2.key b.proposer) (4 * r.1.ΔAC * b.slot + r.1.ΔAC) → BeaconAtSix ep r b

/-- Every represented integer time from batch start through cutoff has an awake, joined
reader. This is the existing optimistic-read guard; it does not imply start readiness. -/
def AwakeJoined (r : (epbsSystem ep V).Run) (v : V) (a z : Time) : Prop :=
  ∀ d, a ≤ d → d ≤ z → r.1.awake v d = true ∧
    let L := localAt ep r v d
    AC.joined (Family.params L) L.node.ac d

/-- Optimistic beacon read in a recovered batch. The earlier read
must be honest and in this slot's first two delays, strictly before the cutoff. It holds on every
valid excuse-free run, with no availability predicate. -/
def OptimisticBeacon : Prop := ∀ r, (epbsSystem ep V).Valid r → ¬ (epbsSystem ep V).Excuse r →
  ∀ i b, Proposed ep r i b → ReadyRead ep r (r.2.key b.proposer) (4 * r.1.ΔAC * b.slot) →
    let Δ := r.1.ΔAC
    let t : Time := 4 * Δ * b.slot
    HealthyBatch ep r b.slot 4 ⟨b.root,.pending⟩ → RecoveredDrained ep r b.slot (t+2*Δ) →
      r.2.point.HonestAt (r.2.key b.proposer) (t+Δ) → ∀ v,
      ReadyRead ep r v (t + 2*Δ) → AwakeJoined ep r v t (t + 2*Δ) →
      ∃ u, t ≤ u ∧ u < t + 2*Δ ∧ HonestRead r v u ∧ ∃ status, OnChain ep r .confirmed v u b status

/-- Prompt release and a recovered next batch give an honest FULL read in `[4Δ,6Δ)`. -/
def OptimisticFull : Prop := ForProposal (V := V) ep fun r b =>
  let Δ := r.1.ΔAC
  let t : Time := 4 * Δ * b.slot
  PromptRelease ep r b → HealthyBatch ep r (b.slot+1) 4 ⟨b.root,.full⟩ (some b) →
    RecoveredDrained ep r (b.slot+1) (t+6*Δ) → r.2.point.HonestAt (r.2.key b.proposer) (t+Δ) →
    ∀ v, ReadyRead ep r v (t + 6*Δ) →
    AwakeJoined ep r v (t + 4*Δ) (t + 6*Δ) →
    ∃ u, t + 4*Δ ≤ u ∧ u < t + 6*Δ ∧ HonestRead r v u ∧ OnChain ep r .confirmed v u b .full

/-- Conjunct 4 (B1, B3, B4): with prompt release and the next regular FULL batch, every
reader ready at ten delays reads FULL at that cutoff, even without start readiness. -/
def RegularFull : Prop := ForProposal (V := V) ep fun r b =>
  let Δ := r.1.ΔAC
  let t : Time := 4 * Δ * b.slot
  PromptRelease ep r b → HealthyBatch ep r (b.slot+1) 3 ⟨b.root,.full⟩ (some b) →
    FGDrained ep r (b.slot+1) (t+10*Δ) → r.2.point.HonestAt (r.2.key b.proposer) (t+Δ) →
    ∀ v, ReadyRead ep r v (t + 10*Δ) → OnChain ep r .confirmed v (t + 10*Δ) b .full

end Consensus.EpbsGoldilocks.Batch

end
