module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol

@[expose] public section

/-! # The four reads of G4(b)

The six-delay obligation is split by regime, so Sleepy does not inherit Healthy's
committee bound or prompt votes. The two optimistic obligations each have a separate
batch-start-ready variant. Stating either variant does not change `ProposalReads`. -/

namespace Consensus.EpbsGoldilocks.Batch

variable {V : Type} [Fintype V] [DecidableEq V] (ep : EpbsParams)

/-- Common G4(b) quantifiers: every valid excuse-free execution and admissible availability
predicate, every actual proposal, with its proposer ready at that slot's start. -/
def ForProposal (claim : (epbsSystem ep V).Run → Beacon (Fintype.card V) → Prop) : Prop :=
  ∀ r avail, (epbsSystem ep V).Valid r → ¬ (epbsSystem ep V).Excuse r →
    Admissible ep r avail → ∀ i b, Proposed ep r i b →
    ReadyRead ep r (r.2.key b.proposer) (4 * r.1.ΔAC * b.slot) → claim r b

/-- Regular beacon inclusion is at the exact six-delay read, with no restriction on the
status and no batch-start readiness condition on the reader. -/
def BeaconAtSix (r : (epbsSystem ep V).Run) (b : Beacon (Fintype.card V)) : Prop :=
  let Δ := r.1.ΔAC
  let t : Time := 4 * Δ * b.slot
  ∀ v, ReadyRead ep r v (t + 6*Δ) → ∃ status, OnChain ep r .confirmed v (t + 6*Δ) b status

/-- Conjunct 1, Healthy (B1–B3): a prompt batch with fewer than one third faulty seats
puts the beacon on every ready reader's confirmed chain six delays after proposal. -/
def HealthyBeacon : Prop := ForProposal (V := V) ep fun r b =>
  HealthyBatch ep r b.slot 3 ⟨b.root,.pending⟩ → BeaconAtSix ep r b

/-- Conjunct 1, Sleepy (B5): synchrony and sleepy participation suffice for the same
six-delay read without assuming a Healthy batch or `PromptHeads`. -/
def SleepyBeacon : Prop := ForProposal (V := V) ep fun r b =>
  (epbsSystem ep V).Sleepy (epbsProgress ep V).toExternal (epbsContract ep) r → BeaconAtSix ep r b

/-- Every represented integer time from batch start through cutoff has an awake, joined
reader. This is the existing optimistic-read guard; it does not imply start readiness. -/
def AwakeJoined (r : (epbsSystem ep V).Run) (v : V) (a z : Time) : Prop :=
  ∀ d, a ≤ d → d ≤ z → r.1.awake v d = true ∧
    let L := localAt ep r v d
    AC.joined (Family.params L) L.node.ac d

/-- Optimistic beacon read, scoped by a reader condition at batch start. The earlier read
must be honest and in this slot's first two delays, strictly before the cutoff. -/
def BeaconBeforeTwo (start : (epbsSystem ep V).Run → V → Time → Prop) : Prop :=
  ForProposal ep fun r b =>
    let Δ := r.1.ΔAC
    let t : Time := 4 * Δ * b.slot
    HealthyBatch ep r b.slot 4 ⟨b.root,.pending⟩ → ∀ v, start r v t →
      ReadyRead ep r v (t + 2*Δ) → AwakeJoined ep r v t (t + 2*Δ) →
      ∃ u, t ≤ u ∧ u < t + 2*Δ ∧ HonestRead r v u ∧ ∃ status, OnChain ep r .confirmed v u b status

/-- Conjunct 2 as currently claimed: no start-readiness premise (the late-waker target). -/
def OptimisticBeacon : Prop := BeaconBeforeTwo (V := V) ep fun _ _ _ => True

/-- D1 form of conjunct 2: require the very same reader to be ready at both ends. -/
def OptimisticBeaconReadyStart : Prop := BeaconBeforeTwo (V := V) ep (ReadyRead ep)

/-- Optimistic FULL read with the reader condition evaluated at the *next* batch start.
Keep prompt release, PTC support, and the continuous joined guard in both variants. -/
def FullBeforeSix (start : (epbsSystem ep V).Run → V → Time → Prop) : Prop :=
  ForProposal ep fun r b =>
  let Δ := r.1.ΔAC
  let t : Time := 4 * Δ * b.slot
  PromptRelease ep r b → HealthyBatch ep r (b.slot+1) 4 ⟨b.root,.full⟩ (some b) →
    ∀ v, start r v (t + 4*Δ) → ReadyRead ep r v (t + 6*Δ) →
    AwakeJoined ep r v (t + 4*Δ) (t + 6*Δ) →
    ∃ u, t + 4*Δ ≤ u ∧ u < t + 6*Δ ∧ HonestRead r v u ∧ OnChain ep r .confirmed v u b .full

/-- Conjunct 3 as currently claimed: prompt release plus the next optimistic FULL batch,
with reader readiness only at six delays, gives an honest FULL read in `[4Δ,6Δ)`. -/
def OptimisticFull : Prop := FullBeforeSix (V := V) ep fun _ _ _ => True

/-- D1 form of conjunct 3 (B1–B4): additionally ready four delays after proposal. -/
def OptimisticFullReadyStart : Prop := FullBeforeSix (V := V) ep (ReadyRead ep)

/-- Conjunct 4 (B1, B3, B4): with prompt release and the next regular FULL batch, every
reader ready at ten delays reads FULL at that cutoff, even without start readiness. -/
def RegularFull : Prop := ForProposal (V := V) ep fun r b =>
  let Δ := r.1.ΔAC
  let t : Time := 4 * Δ * b.slot
  PromptRelease ep r b → HealthyBatch ep r (b.slot+1) 3 ⟨b.root,.full⟩ (some b) →
    ∀ v, ReadyRead ep r v (t + 10*Δ) → OnChain ep r .confirmed v (t + 10*Δ) b .full

end Consensus.EpbsGoldilocks.Batch

end
