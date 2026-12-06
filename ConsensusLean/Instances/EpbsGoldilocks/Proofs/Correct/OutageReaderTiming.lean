module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import ConsensusLean.ProtocolBlocks.Lemmas.Outage.Window
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The outage reader: event timing below a regular gate

Every event strictly before a regular gate tick at `g = ts(s) + 6Δ` happens by `g`, and its
slot's timeout is by `ts(s + 1) + Δ = ts(s) + 5Δ < g`. So when the gate is no later than the
outage window end `b₁ + (4k + 6)Δ`, every such event and its slot timeout are within the
horizon-clipped window end (`outage_holder_window_of_regular_gate`), the `window` premise of the
in-window holder line. At the first restored label the gate is within the window end
(`outage_restored_gate_le_winEnd`); a later reader gate need not be. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **Events before a regular gate within the outage window end.** Every event before the gate
tick of slot `s` (at `ts(s) + 6Δ`), and its slot's timeout, are no later than the
horizon-clipped window end, when the gate is no later than `b₁ + (4k + 6)Δ`. -/
theorem outage_holder_window_of_regular_gate {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) {b₁ : Time} {y : V} {s j cut : Nat}
    (gate : r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)))
    (hcut : cut ≤ j)
    (hgate : 4 * r.1.ΔAC * s + 6 * r.1.ΔAC ≤ b₁ + (4 * (ep.k : Time) + 6) * r.1.ΔAC) :
    ∀ v i, i < cut →
      let sp := Family.params (Reads.atCut r v i)
      let z := ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon
      evtTime r i ≤ z ∧ sp.ts (sp.slot (evtTime r i)) + sp.Δ ≤ z := by
  intro v i hi sp z
  have hΔ := r.1.ΔAC_pos
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp gate).1
  have hjt : evtTime r j = 4 * r.1.ΔAC * s + 6 * r.1.ΔAC := by
    simp only [evtTime, Model.Run.cutTime, gate, Model.Event.time]
  have hhor : 4 * r.1.ΔAC * s + 6 * r.1.ΔAC ≤ r.2.horizon :=
    (hv.in_horizon _ (List.mem_of_getElem? gate)).2
  have hit : evtTime r i ≤ 4 * r.1.ΔAC * s + 6 * r.1.ΔAC :=
    hjt ▸ evtTime_mono hv (by omega) hjl
  have hi0 : 0 ≤ evtTime r i := by
    have hil : i < r.2.events.length := by omega
    have hv' : r.2.ExecutionValid := hv
    simp only [evtTime, Model.Run.cutTime, List.getElem?_eq_getElem hil]
    exact (hv'.in_horizon _ (List.getElem_mem hil)).1
  have hz : z = min (b₁ + (4 * (ep.k : Time) + 6) * r.1.ΔAC) r.2.horizon := by
    change ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon = _
    rw [ProtocolBlocks.outageWinEnd_eq]; rfl
  have hgz : 4 * r.1.ΔAC * s + 6 * r.1.ΔAC ≤ z := hz ▸ le_min hgate hhor
  -- the gate's slot is `s + 1`, so every earlier slot's timeout is by `ts(s) + 5Δ`
  have hgs : sp.slot (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) = s + 1 := by
    apply ProtocolBlocks.slot_of_mem _ (s + 1)
    · change 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) ≤ 4 * r.1.ΔAC * s + 6 * r.1.ΔAC
      push_cast; linarith
    · change 4 * r.1.ΔAC * s + 6 * r.1.ΔAC < 4 * r.1.ΔAC * ((s + 1 + 1 : Nat) : Int)
      push_cast; linarith
  have hsl : sp.slot (evtTime r i) ≤ s + 1 :=
    hgs ▸ ProtocolBlocks.slot_mono sp hi0 hit
  have hts : sp.ts (sp.slot (evtTime r i)) ≤ sp.ts (s + 1 : Nat) :=
    (ProtocolBlocks.ts_le_iff sp).2 (by exact_mod_cast hsl)
  refine ⟨hit.trans hgz, le_trans ?_ hgz⟩
  change sp.ts (sp.slot (evtTime r i)) + r.1.ΔAC ≤ _
  have h1 : sp.ts (s + 1 : Nat) = 4 * r.1.ΔAC * s + 4 * r.1.ΔAC := by
    change 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) = _
    push_cast; ring
  linarith

/-- **The first restored gate is within the outage window end.** At the first restored label
`j₁` (the least `s` with `b₁ ≤ ts(s) + Δ`), `ts(j₁) + 6Δ ≤ b₁ + (4k + 6)Δ`: by minimality
`ts(j₁) − 3Δ < b₁` when `j₁ > 0`, and `k ≥ 2`. -/
theorem outage_restored_gate_le_winEnd {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n) :
    let j₁ := ProtocolBlocks.outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁
    4 * r.1.ΔAC * j₁ + 6 * r.1.ΔAC ≤ b₁ + (4 * (ep.k : Time) + 6) * r.1.ΔAC := by
  intro j₁
  let sp := clock ep (Model.pubOf r.1) hn
  have hΔ := r.1.ΔAC_pos
  have hk2 : (2 : Time) ≤ ep.k := by exact_mod_cast ep.two_le_k
  obtain ⟨hT, hlag, hstop, hbud⟩ := hout.1
  change T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ at hlag
  change b₁ ≤ b₀ + ((4 * ep.k - 5 : Nat) : Time) * r.1.ΔAC at hbud
  have hk := ep.two_le_k
  push_cast [Nat.cast_sub (show 5 ≤ 4 * ep.k by omega)] at hlag hbud
  have hmin := (ProtocolBlocks.outageRestoredLabel_spec (sp := sp) hT hlag hstop hbud).2
  have hb₁ : 0 ≤ b₁ := by nlinarith
  rcases Nat.eq_zero_or_pos j₁ with h0 | hpos
  · change 4 * r.1.ΔAC * ((j₁ : Nat) : Int) + 6 * r.1.ΔAC ≤ _
    rw [h0]; push_cast; nlinarith
  · have hlt : ¬ b₁ ≤ sp.ts (j₁ - 1 : Nat) + sp.Δ := fun h => by
      have h1 : ProtocolBlocks.outageRestoredLabel sp b₁ ≤ j₁ - 1 := hmin (j₁ - 1) h
      have h2 : j₁ = ProtocolBlocks.outageRestoredLabel sp b₁ := rfl
      omega
    change ¬ b₁ ≤ 4 * r.1.ΔAC * ((j₁ - 1 : Nat) : Int) + r.1.ΔAC at hlt
    push_cast [Nat.cast_sub (show 1 ≤ j₁ by omega)] at hlt
    nlinarith

end Consensus.EpbsGoldilocks.Correct

end
