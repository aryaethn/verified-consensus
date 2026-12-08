module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol

/-! # Local samples from the availability service

The regime-neutral core of local FULL readiness: `ServiceR`'s third clause
(`Statements/Protocol.lean`) gives a reader's sample of a payload strictly before
`if e₀ < a+Δ then a+Δ else e₀+Δ`, with `a = max t w`. When the reader's first receipt of the
binding envelope is by `a + Δ − 1`, that deadline is `a + Δ`. Stock Goldilocks has no payload
and needs no such step; it exists because ePBS separates the block from its payload. -/

public section

namespace Consensus.EpbsGoldilocks

/-- An envelope received by `a + Δ − 1` sets the service deadline to `a + Δ`. -/
theorem sample_deadline_eq (a e₀ Δ : Time) (he : e₀ ≤ a + Δ - 1) :
    (if e₀ < a + Δ then a + Δ else e₀ + Δ) = a + Δ := by
  have : e₀ < a + Δ := by unfold Time at *; omega
  exact ite_eq_left_of_eq_true _ _ (eq_true this)

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **A sample strictly before the availability point plus one delay.** The reader first held
the envelope binding `B` at `e₀ ≤ max t w + Δ − 1`, the payload is available at `t`, and the
reader is honest at the deadline and awake from `w` to it. Then at some cut strictly before
`max t w + Δ` (and not before `max t w` and `e₀`), the reader holds the envelope and a sample
of the payload received by that cut. -/
theorem sample_before_of_service {r : (epbsSystem ep V).Run} {avail : PayloadId → Time → Prop}
    (hS : SampleService r avail) {B : Beacon (Fintype.card V)} {P : Envelope (Fintype.card V)}
    (hP : P.Binds B id) {t w e₀ : Time} {v : V} (ht : avail (payloadId B) t) (hw : 0 ≤ w)
    (hheld : (P, e₀) ∈ (Reads.atCut r v r.2.events.length).node.ac.envelopes)
    (hfirst : ∀ τ, (P, τ) ∈ (Reads.atCut r v r.2.events.length).node.ac.envelopes → e₀ ≤ τ)
    (he₀ : e₀ ≤ max t w + r.1.ΔAC - 1) (hH : max t w + r.1.ΔAC ≤ r.2.horizon)
    (hHon : r.2.point.HonestAt v (max t w + r.1.ΔAC))
    (hAwake : r.2.point.AwakeOnClosed v w (max t w + r.1.ΔAC)) :
    ∃ i ≤ r.2.events.length, max (max t w) e₀ ≤ r.2.cutTime i ∧
      r.2.cutTime i < max t w + r.1.ΔAC ∧
      (P, e₀) ∈ (Reads.atCut r v i).node.ac.envelopes ∧
      ∃ receipt ≤ r.2.cutTime i,
        (payloadId B, receipt) ∈ Reads.samples (Reads.atCut r v i).node.ac := by
  have hd := sample_deadline_eq (max t w) e₀ r.1.ΔAC he₀
  have h3 := hS.2 B P e₀ t v w hP ht hw hheld hfirst
  simp only [hd] at h3
  exact h3 hH hHon hAwake

/-- Today's deadline is never later than `max a e₀ + Δ`. -/
theorem sample_deadline_le (a e₀ Δ : Time) :
    (if e₀ < a + Δ then a + Δ else e₀ + Δ) ≤ max a e₀ + Δ := by
  split
  · have := le_max_left a e₀; unfold Time at *; omega
  · have := le_max_right a e₀; unfold Time at *; omega

/-- **A sample strictly before the later of the availability point and the first envelope
receipt, plus one delay.** This form holds for both the current deadline of `ServiceR` and the
relaxed `max a e₀ + Δ`; downstream timing should use it. -/
theorem sample_before_max {r : (epbsSystem ep V).Run} {avail : PayloadId → Time → Prop}
    (hS : SampleService r avail) {B : Beacon (Fintype.card V)} {P : Envelope (Fintype.card V)}
    (hP : P.Binds B id) {t w e₀ : Time} {v : V} (ht : avail (payloadId B) t) (hw : 0 ≤ w)
    (hheld : (P, e₀) ∈ (Reads.atCut r v r.2.events.length).node.ac.envelopes)
    (hfirst : ∀ τ, (P, τ) ∈ (Reads.atCut r v r.2.events.length).node.ac.envelopes → e₀ ≤ τ)
    (hH : max (max t w) e₀ + r.1.ΔAC ≤ r.2.horizon)
    (hHon : r.2.point.HonestAt v (max (max t w) e₀ + r.1.ΔAC))
    (hAwake : r.2.point.AwakeOnClosed v w (max (max t w) e₀ + r.1.ΔAC)) :
    ∃ i ≤ r.2.events.length, max (max t w) e₀ ≤ r.2.cutTime i ∧
      r.2.cutTime i < max (max t w) e₀ + r.1.ΔAC ∧
      (P, e₀) ∈ (Reads.atCut r v i).node.ac.envelopes ∧
      ∃ receipt ≤ r.2.cutTime i,
        (payloadId B, receipt) ∈ Reads.samples (Reads.atCut r v i).node.ac := by
  have hle := sample_deadline_le (max t w) e₀ r.1.ΔAC
  obtain ⟨i, hi, h1, h2, h3⟩ := hS.2 B P e₀ t v w hP ht hw hheld hfirst (hle.trans hH)
    (fun hf => hHon (r.2.point.faultyAt_mono hle hf))
    (fun τ h₁ h₂ => hAwake τ h₁ (h₂.trans hle))
  exact ⟨i, hi, h1, lt_of_lt_of_le h2 hle, h3⟩

end Consensus.EpbsGoldilocks

end
