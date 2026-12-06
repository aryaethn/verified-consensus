module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReadPoint
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.ProtocolBlocks.Lemmas.Outage.Window
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCarrier

/-! Standalone proof targets for the remaining outage reader work. These are
propositions, not assumed facts, and are not inputs to the frozen theorem. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks Goldilocks.AC ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- Compare the actual finalized floors at the gate and the read cut. The
same proof also serves intervening cuts. `fast` is the producer line through
the read cut, not the bounded line at the end of the arming window. -/
def OutageReaderFloors (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (r : (epbsSystem ep V).Run) {avail T b₀ b₁ x y t},
    CleanRun r → Admissible ep r avail → OutagePolicy r T b₀ b₁ →
    ACServiceBefore r b₀ → PostStopService r b₁ → ReadyRead ep r x T →
    b₁ + 9 * r.1.ΔAC ≤ t → ReadyRead ep r y t →
    let k := ((epbsSystem ep V).trace r).endCut t
    let a := confirmedRead r x T
    OutageLiveFastCompatible r a k → ∀ i ≤ k,
      CompatibleNodes r a ⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩

/-- Later writes, including later entries of the gate event. The restored
regular comparator and temporal dispatch of historical/optimistic writes are
not replaced by a comparator for arbitrary historical raw results. -/
def OutageReaderLater (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (r : (epbsSystem ep V).Run) {avail T b₀ b₁ x y t} {s j : Nat},
    CleanRun r → Admissible ep r avail → OutagePolicy r T b₀ b₁ →
    ACServiceBefore r b₀ → PostStopService r b₁ → ReadyRead ep r x T →
    b₁ + 9 * r.1.ΔAC ≤ t → ReadyRead ep r y t →
    b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC →
    r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)) →
    let k := ((epbsSystem ep V).trace r).endCut t
    j < k → ∀ i p u, j ≤ i → i < k → (i = j → 0 < p) → ConfirmedEvent r y i p u →
      NodesComparable r (confirmedRead r x T) u

/-- The raw reader head, not its stored confirmation record. The consumer
already has this frame-local floor premise when it still needs head coverage. -/
def OutageReaderHead (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (r : (epbsSystem ep V).Run) {avail T b₀ b₁ x y t},
    CleanRun r → Admissible ep r avail → OutagePolicy r T b₀ b₁ →
    ACServiceBefore r b₀ → PostStopService r b₁ → ReadyRead ep r x T →
    b₁ + 9 * r.1.ΔAC ≤ t → ReadyRead ep r y t →
    let k := ((epbsSystem ep V).trace r).endCut t
    let a := confirmedRead r x T
    let Φ := Goldilocks.Node.frame (Reads.atCut r y k).node
    Extends Φ ⟨Φ.F.root, .pending⟩ a → Extends Φ a (headReadAtCut r y k)

/-- The first restored vote window is the exceptional predecessor case: its
preceding timeout need not be restored. Bridge from the fixed-window producer,
not from a post-stop service bound that requires a restored predecessor. -/
def OutageFirstRestoredCast (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (r : (epbsSystem ep V).Run) {avail T b₀ b₁ x} (hn : 0 < (Model.pubOf r.1).n),
    CleanRun r → Admissible ep r avail → OutagePolicy r T b₀ b₁ →
    ACServiceBefore r b₀ → PostStopService r b₁ → PrefixKernel r b₀ → ReadyRead ep r x T →
    let sp := clock ep (Model.pubOf r.1) hn
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let a := confirmedRead r x T
    ∀ (v : HeadVote (Fintype.card V)) (i : Nat) (d : Time), EmittedAt r v i →
      v.slot = outageRestoredLabel sp b₁ → evtTime r i ≤ d → d ≤ r.2.horizon →
      max 0 (d - η) ≤ sp.ts v.slot → r.2.key v.signer ∈ (r.2.point.retain d).readyAt c d →
      OutageHolderLine (r := r) hn T b₀ b₁ a i → OutageLiveFastCompatible r a i →
      RunExtends r a v.target

/-- Exact-call domain transfer from a previously emitted carrier. A proof must
provide FULL payload readiness and a viable head or status-binding child for
a terminal non-PENDING status. `ServedBy` alone does not provide either. The
predecessor must be strictly earlier, so this cannot use the cast it proves. -/
def OutageRestoredCallDomain (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (r : (epbsSystem ep V).Run) {avail T b₀ b₁ y i p j} {a : Node}
    {u v : HeadVote (Fintype.card V)},
    CleanRun r → Admissible ep r avail → OutagePolicy r T b₀ b₁ → PostStopService r b₁ →
    HonestHeadAt r y i p v → EmittedAt r u j → j < i → v.slot = u.slot + 1 →
    b₁ ≤ 4 * r.1.ΔAC * u.slot + r.1.ΔAC →
    r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * u.slot) (evtTime r i) →
    RunExtends r a u.target → OutageLiveFastCompatible r a i →
    ∀ (e : LogEntry (Family.params (Reads.atCut r y i)))
      (ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))),
      (eventLog r y i)[p]? = some e → e.cut = .ac ℓ →
      let Φ := eraseFrame ℓ.frame
      Extends Φ ⟨Φ.F.root, .pending⟩ a →
      AC.domain (Family.params (Reads.atCut r y i)) (eraseState e.acPre) Φ Φ.tree a

/-- Discharge the exact-call domain obligation using the replayed frame and
the preceding restored HEAD. -/
theorem outageRestoredCallDomain : OutageRestoredCallDomain ep V := by
  intro r avail T b₀ b₁ y i p j a u v clean adm hout post cast prior _ slot restore awake path
    locks e ℓ he hc
  exact restored_domain_at_call clean adm hout post cast prior slot restore awake path locks he hc

end Consensus.EpbsGoldilocks.Correct

end
