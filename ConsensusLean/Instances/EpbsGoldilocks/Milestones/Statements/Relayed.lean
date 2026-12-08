module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol

/-! # The availability facts the service rows use

The G4(a) proofs use three availability facts, each of which holds on every valid run
(`relayed_of_valid`): sample soundness, persistence of availability (`ServiceR`'s second
clause) and the receipt deadline (its third clause). A payload stamp is an envelope receipt.
Each honest stamp becomes availability, which persists and then forces another honest node's
stamp. `Relayed` names these three parts, so the rows need neither
the HEAD and PTC oracles nor honest release.

Availability read off honest stamps, `availFromSamples`, satisfies sample soundness and
persistence by construction. Hence some predicate satisfies all three parts exactly when
`availFromSamples` meets the receipt deadline (`SampleRelay`), which holds on every valid run
because receiving an envelope stamps its payload immediately.
-/

@[expose] public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- `ServiceR`'s third clause: the receipt deadline for an availability predicate. A node that
holds a binding envelope holds its payload stamp by the deadline. -/
def SampleDeadline (r : (epbsSystem ep V).Run) (avail : PayloadId → Time → Prop) : Prop :=
  ∀ B (P : Envelope (Fintype.card V)) e₀ t v w, P.Binds B id → avail (payloadId B) t → 0 ≤ w →
    let b := payloadId B
    let envelopes := (Reads.atCut r v r.2.events.length).node.ac.envelopes
    (P, e₀) ∈ envelopes → (∀ τ, (P, τ) ∈ envelopes → e₀ ≤ τ) →
    let a := max t w
    let d := if e₀ < a+r.1.ΔAC then a+r.1.ΔAC else e₀+r.1.ΔAC
    d ≤ r.2.horizon → r.2.point.HonestAt v d → r.2.point.AwakeOnClosed v w d →
      ∃ i ≤ r.2.events.length, let z := r.2.cutTime i
        max a e₀ ≤ z ∧ z < d ∧ (P, e₀) ∈ (Reads.atCut r v i).node.ac.envelopes ∧
          ∃ receipt ≤ z, (b, receipt) ∈ Reads.samples (Reads.atCut r v i).node.ac

/-- `ServiceR` without honest release: availability persists to the horizon, and the
receipt deadline holds. -/
def SampleService (r : (epbsSystem ep V).Run) (avail : PayloadId → Time → Prop) : Prop :=
  (∀ b t u, avail b t → t ≤ u → u ≤ r.2.point.horizon → avail b u) ∧ SampleDeadline r avail

/-- The parts of `Admissible` that the service rows use. -/
def Relayed (r : (epbsSystem ep V).Run) (avail : PayloadId → Time → Prop) : Prop :=
  SampleService r avail ∧ SampleSound r avail

/-- Payload `b` is available at `t` when some node, honest at an event cut, holds there a
stamp of `b` received by `t`. -/
def availFromSamples (r : (epbsSystem ep V).Run) (b : PayloadId) (t : Time) : Prop :=
  ∃ v i τ, i ≤ r.2.events.length ∧ r.2.point.HonestAt v (r.2.cutTime i) ∧
    (b, τ) ∈ Reads.samples (Reads.atCut r v i).node.ac ∧ τ ≤ t

/-- Sample relay: the receipt deadline for availability read off honest stamps. -/
def SampleRelay (r : (epbsSystem ep V).Run) : Prop :=
  SampleDeadline r (availFromSamples r)

theorem ServiceR.sampleService {r : (epbsSystem ep V).Run} {avail : PayloadId → Time → Prop}
    (h : ServiceR r avail) : SampleService r avail :=
  h.2

theorem Admissible.relayed {r : (epbsSystem ep V).Run} {avail : PayloadId → Time → Prop}
    (h : Admissible ep r avail) : Relayed r avail :=
  ⟨h.2.2.1.2, h.2.2.2⟩

theorem Admissible.exists_relayed {r : (epbsSystem ep V).Run}
    (h : ∃ avail, Admissible ep r avail) : ∃ avail, Relayed r avail :=
  h.imp fun _ => Admissible.relayed

/-- The bridge: sample relay gives every part the service rows use, at `availFromSamples`. -/
theorem SampleRelay.relayed {r : (epbsSystem ep V).Run} (h : SampleRelay r) :
    Relayed r (availFromSamples r) :=
  ⟨⟨fun _ _ _ ⟨v, i, τ, hi, hh, hs, hτ⟩ htu _ => ⟨v, i, τ, hi, hh, hs, hτ.trans htu⟩, h⟩,
    fun v i hi hh _ τ hs => ⟨v, i, τ, hi, hh, hs, le_rfl⟩⟩

/-- The converse: any predicate with the three parts contains `availFromSamples` up to the
horizon, and the deadline guard bounds its availability time by the horizon. -/
theorem Relayed.sampleRelay {r : (epbsSystem ep V).Run} {avail : PayloadId → Time → Prop}
    (h : Relayed r avail) : SampleRelay r := by
  intro B P e₀ t v w hB ⟨x, i, τ, hi, hh, hs, hτ⟩ hw
  dsimp only
  intro hP hfirst hd hhd haw
  have hΔ := r.1.ΔAC_pos
  have ht : t ≤ r.2.horizon := by
    refine le_trans ?_ hd
    split <;> simp only [Time] at * <;> omega
  exact h.1.2 B P e₀ t v w hB (h.1.1 _ τ t (h.2 x i hi hh _ τ hs) hτ ht) hw hP hfirst hd hhd haw

end Consensus.EpbsGoldilocks

end
