module
public import ConsensusLean.Spec.Shape.Claims
public import ConsensusLean.Lemmas.Shape.Payload
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Ledger-trace bridges (L2)

`ledgerTrace`: the compiled ledger trace is the chain trace mapped by `ledgerOf`.
`proposalLive_txLive_above` and `proposalLive_txLive`: reader-conditional proposal liveness and
partial synchrony with a GST at or before the start give transaction liveness (the payload
bridge). `psync_of_sys` and `gst_le_heal` are the regime facts these bridges consume. -/

namespace Consensus.Shape

open Blocks
open Consensus.Model (pubOf protoOf sysOf Obj)

variable {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]
  {F : ChainShapeFamily O Info} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- The compiled ledger trace is the chain trace mapped by `ledgerOf`. -/
theorem ledgerTrace (rho : Model.Run (compiled F) E) :
    (sysOf O (compiled F) V).trace ⟨E, rho⟩ = (chainTrace rho).map ledgerOf := by
  rw [Trace.map_eq]
  rfl

/-- Transaction bridge (at the release time `τ`) for the deadlines `t' ≥ b`: apply the
proposal liveness of `ProposalLiveReady`, needed only for the deadlines `≥ b`, at `t' − D·Δ`,
with the reader `v` ready at the deadline `t'` as the witness that a ready reader exists; the
honest proposal is released at `τ > max t start + Δ` (strictly), within the horizon, by a key
ready at `τ` with catch-up `c₀·Δ ≥ Δ` (`1 ≤ c₀`, which admissible numbers give), so awake throughout
`[τ − Δ, τ − 1]`. Partial synchrony with GST `gst ≤ start` (L0 delivery, held strictly
before `max a gst + Δ`) at the start `a := τ − Δ > max t start ≥ gst`, whose delivery
interval is `[τ − Δ, τ − 1]`, puts the transaction in that key's inbox by the deadline
`τ − 1`, so in its mempool at the tick `τ`, which is the proposal's payload. The strict
`τ > …` of `ProposalLiveReady` makes the start `τ − Δ` lie after the submission. Every
submission is served, including those before `start` (deadline `max t start + Δ + D·Δ`). -/
theorem proposalLive_txLive_above {rho : Model.Run (compiled F) E} {c₀ : Nat} {g : O.Id}
    {start gst b : Time} {D : Nat} (hv : rho.ExecutionValid) (hc₀ : 1 ≤ c₀)
    (hs : CommLog.PSync rho.point rho.log gst) (hgs : gst ≤ start)
    (hl : ∀ t, start ≤ t → b ≤ t + (D : Time) * E.ΔAC → t + (D : Time) * E.ΔAC ≤ rho.horizon →
      (∃ v, rho.point.Ready (((c₀ : Nat) : Time) * E.ΔAC) v (t + (D : Time) * E.ΔAC)) →
      ∃ τ k h, t < τ ∧ rho.point.Ready (((c₀ : Nat) : Time) * E.ΔAC) (rho.key k) τ ∧
        HonestProposal rho τ k h ∧
        InBy rho (((c₀ : Nat) : Time) * E.ΔAC) g h (t + (D : Time) * E.ΔAC)) :
    ∀ x t t', rho.point.SubmittedToSome x t → max t start + E.ΔAC + (D : Time) * E.ΔAC ≤ t' →
      b ≤ t' → t' ≤ rho.horizon → ∀ v, rho.point.Ready (((c₀ : Nat) : Time) * E.ΔAC) v t' →
      x ∈ ledgerOf ((chainTrace rho).readAt g v t') := by
  intro x t t' hsub hdt hbt hh v hv'
  have hΔ := E.ΔAC_pos
  have hmt := le_max_left t start
  have hms := le_max_right t start
  obtain ⟨τ, k, h, hτ, hready, hprop, hin⟩ := hl (t' - (D : Time) * E.ΔAC)
    (by dsimp only [Time] at *; omega) (by rw [sub_add_cancel]; exact hbt)
    (by dsimp only [Time] at *; omega) ⟨v, by rw [sub_add_cancel]; exact hv'⟩
  have he : t' - (D : Time) * E.ΔAC + (D : Time) * E.ΔAC = t' := sub_add_cancel _ _
  rw [he] at hin
  have hmem : x ∈ decodeTxs h.input := by
    rw [honestProposal_payload hv hprop, decode_encodeTxs]
    obtain ⟨u, τ₀, hτ₀, hτ₀t, hu, haw, hx⟩ := hsub
    have hτa : τ₀ ≤ τ - E.ΔAC := by dsimp only [Time] at *; omega
    have hga : gst ≤ τ - E.ΔAC := by dsimp only [Time] at *; omega
    have hdl : max (τ - E.ΔAC) gst + E.ΔAC - 1 = τ - 1 := by
      rw [max_eq_left hga]; dsimp only [Time] at *; omega
    have hτh : τ ≤ rho.horizon := by
      obtain ⟨-, -, -, -, i, hi | ⟨_, hi⟩, -⟩ := hprop <;>
        exact (hv.in_horizon _ (List.mem_of_getElem? hi)).2
    have hawake : rho.point.AwakeOnClosed (rho.key k) (τ - E.ΔAC) (τ - 1) := by
      intro u hu₁ hu₂
      refine hready.2 u ?_ ?_
      · have hm : E.ΔAC ≤ ((c₀ : Nat) : Int) * E.ΔAC :=
          le_mul_of_one_le_left hΔ.le (by exact_mod_cast hc₀)
        apply max_le <;> dsimp only [Time] at * <;> omega
      · dsimp only [Time] at *; omega
    have hτ1 : τ - 1 ≤ rho.point.horizon := by
      change τ - 1 ≤ rho.horizon; dsimp only [Time] at *; omega
    have held : CommLog.TxHeld rho.log (rho.key k) x (max (τ - E.ΔAC) gst + E.ΔAC - 1) :=
      hs.txs u x τ₀ hτ₀ hu haw hx (rho.key k) (τ - E.ΔAC) hτa
        (by change _ + E.ΔAC - 1 ≤ _; rw [hdl]; exact hτ1)
        (by change _ + E.ΔAC - 1 ≤ _; rw [hdl]; exact hτ1)
        (by
          intro hmem
          apply hready.1
          exact rho.faultyAt_mono (by
            change max _ _ + E.ΔAC - 1 ≤ τ
            rw [hdl]
            dsimp only [Time]
            omega) hmem)
        (by change rho.point.AwakeOnClosed _ _ (_ + E.ΔAC - 1); rw [hdl]; exact hawake)
    rw [hdl] at held
    exact rho.txHeld_mem_mempool held (by dsimp only [Time]; omega)
  exact (mem_ledgerOf _ _).mpr ⟨h, hin v hv', hmem⟩

/-- Transaction bridge: `proposalLive_txLive_above` for each deadline `t'`, at `b := t'`. -/
theorem proposalLive_txLive {rho : Model.Run (compiled F) E} {c₀ : Nat} {g : O.Id}
    {start gst : Time} {D : Nat} (hv : rho.ExecutionValid) (hc₀ : 1 ≤ c₀)
    (hs : CommLog.PSync rho.point rho.log gst) (hgs : gst ≤ start)
    (hl : ProposalLiveReady rho (((c₀ : Nat) : Time) * E.ΔAC) g start D) :
    ((chainTrace rho).map ledgerOf).TxLive (((c₀ : Nat) : Time) * E.ΔAC) g start
      (((D : Nat) : Time) * E.ΔAC) := by
  rw [Trace.map_eq]
  intro x t t' hsub hdt hh v hv'
  exact proposalLive_txLive_above hv hc₀ hs hgs (fun t h₁ _ h₂ h₃ => hl t h₁ h₂ h₃) x t t' hsub
    hdt le_rfl hh v hv'

/-- Partial synchrony of the compiled system's log is partial synchrony of
the run's log. -/
theorem psync_of_sys {rho : Model.Run (compiled F) E} {gst : Time}
    (h : CommLog.PSync ((sysOf O (compiled F) V).trace ⟨E, rho⟩).point
      ((sysOf O (compiled F) V).log ⟨E, rho⟩) gst) :
    CommLog.PSync rho.point rho.log gst :=
  (Model.sysOf_delivers_iff rho _ _ _).mp h

/-- The heal point is at or after the GST. -/
theorem gst_le_heal (K : Contract ProgressReq) (rho : Model.Run (compiled F) E)
    (cap : Capability) (i : K.Idx) (gst : Time) : gst ≤ (Sys F V).heal K cap i gst ⟨E, rho⟩ := by
  change gst ≤ max gst 0 + ((K.params.heal cap i : Nat) : Time) * E.ΔAC
  have : (0 : Time) ≤ ((K.params.heal cap i : Nat) : Time) * E.ΔAC :=
    mul_nonneg (by positivity) E.ΔAC_pos.le
  have := le_max_left gst 0
  linarith

end Consensus.Shape

end
