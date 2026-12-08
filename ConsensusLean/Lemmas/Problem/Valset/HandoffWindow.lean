module
public import ConsensusLean.Lemmas.Problem.Valset.Basic

public section

/-! # The time-indexed handoff window

`HandoffWindow S I X K W R`: from any time after the heal point, every reader ready at a cut `R`
delays later has a handoff entry in its final log with entry time in `[t, t + W·ΔAC]` and
finalized-entry time at least `t`. `HandoffLive` is its instance at `t := cutTime k`. -/

namespace Consensus.Valset
noncomputable section

/-- **Time-indexed handoff window** of width `W` and latency `R`: from any time `t` after the
heal point, every reader ready at a cut `R` delays later has a handoff entry in its final log
whose entry time lies in `[t, t + W·ΔAC]` and whose finalized-entry time is at least `t`.
`HandoffLive` is its instance at `t := cutTime k` when `R` is at most the handoff interval;
the upper bound separates the windows that Adoption needs. -/
def HandoffWindow {V : Type} [Fintype V] [DecidableEq V] (S : WSystem V) (I : Interface S)
    {Prog : Type} (X : Progress S.toSystem Prog) (K : Contract Prog) (W R : K.Idx → Nat) :
    Prop :=
  ∀ g, S.schema.output .final = some g → ∀ idx gst,
    S.Holds (fun r => S.Healthy X.toExternal K gst r ∧ FGObservationBudget S I r ∧
      S.prog X K .final idx (S.ready K gst r) (S.pt r).horizon r)
    (fun r => ∀ (t : Time) v i, i ≤ (S.trace r).cuts → S.heal K .final idx gst r ≤ t →
      t + (R idx : Time) * (S.pt r).env.ΔAC ≤ (S.trace r).cutTime i →
      (S.pt r).Ready (S.cDur K r) v ((S.trace r).cutTime i) →
      ∃ pre h f post, I.finalLog r g v i = pre ++ .handoff h f :: post ∧
        t ≤ I.entryTime r (I.readChain r g v i) pre.length ∧
        I.entryTime r (I.readChain r g v i) pre.length ≤ t + (W idx : Time) * (S.pt r).env.ΔAC ∧
        f = I.entryFinalizedEpoch r (I.readChain r g v i) pre.length ∧
        t ≤ I.entryFinalizedTime r (I.readChain r g v i) pre.length)

theorem handoffWindow_iff {V : Type} [Fintype V] [DecidableEq V] (S : WSystem V)
    (I : Interface S) {Prog : Type} (X : Progress S.toSystem Prog) (K : Contract Prog)
    (W R : K.Idx → Nat) :
    HandoffWindow S I X K W R ↔ ∀ g, S.schema.output .final = some g → ∀ idx gst,
      S.Holds (fun r => S.Healthy X.toExternal K gst r ∧ FGObservationBudget S I r ∧
        S.prog X K .final idx (S.ready K gst r) (S.pt r).horizon r)
      (fun r => ∀ (t : Time) v i, i ≤ (S.trace r).cuts → S.heal K .final idx gst r ≤ t →
        t + (R idx : Time) * (S.pt r).env.ΔAC ≤ (S.trace r).cutTime i →
        (S.pt r).Ready (S.cDur K r) v ((S.trace r).cutTime i) →
        ∃ pre h f post, I.finalLog r g v i = pre ++ .handoff h f :: post ∧
          t ≤ I.entryTime r (I.readChain r g v i) pre.length ∧
          I.entryTime r (I.readChain r g v i) pre.length ≤
            t + (W idx : Time) * (S.pt r).env.ΔAC ∧
          f = I.entryFinalizedEpoch r (I.readChain r g v i) pre.length ∧
          t ≤ I.entryFinalizedTime r (I.readChain r g v i) pre.length) := Iff.rfl

end
end Consensus.Valset
end
