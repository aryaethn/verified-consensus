module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FinalWindow.FinalHealHorizon
import ConsensusLean.ProtocolBlocks.Lemmas.FinalWindow.WindowAnchorRoute
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

public section

/-! # Timing of the four final-window duties

Progress supplies duties, not proposals. The last duty leaves a full AC delay before
the read deadline, so all four proposer honesty holds are unclamped.
-/

namespace Consensus.EpbsGoldilocks

open Blocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  {r : (epbsSystem ep V).Run}

private def finalRecurrence (ep : EpbsParams) (X : ℕ+) : Recurrence :=
  ⟨⟨[0, ep.fgSlots, 2 * ep.fgSlots, 3 * ep.fgSlots], by simp⟩, X, 1⟩

private theorem finalRecurrence_len (X : ℕ+) : (finalRecurrence ep X).len = X + 3 * ep.fgSlots := by
  unfold finalRecurrence Recurrence.len Pattern.span
  have h₂ : 2 * ep.fgSlots ≤ 3 * ep.fgSlots := by omega
  have h₁ : ep.fgSlots ≤ 3 * ep.fgSlots := by omega
  simp [max_eq_right h₂, max_eq_right h₁]

/-- Reuse the available reset supplier: a singleton query ending by heal can be
extended to a final-pattern query using the horizon through the fourth anchor. -/
theorem finalProg_to_available {X : ℕ+} {g : Time} {s : Nat} :
    let S := epbsSystem ep V
    let K := epbsContract ep
    let P := epbsProgress ep V
    S.prog P K .final X (S.ready K g r) r.2.horizon r →
    S.heal K .final X g r < slotStart r s →
    slotStart r (s + 3 * ep.fgSlots) + r.1.ΔAC ≤ r.2.horizon →
    S.prog P K .available X (S.ready K g r) (S.heal K .available X g r) r := by
  intro S K P hp hs hhor
  let Δ := r.1.ΔAC
  let G : TimeGrid := ⟨4 * Δ, Int.mul_pos (by decide) r.1.ΔAC_pos⟩
  let four := finalRecurrence ep X
  let one : Recurrence := ⟨Pattern.single, X, 1⟩
  let c := S.cDur K r
  let start := S.ready K g r
  let heal := S.heal K .available X g r
  have hp' : PatternRecurrence r.2.point r.2.key (fun u => r.2.sel (.proposer u)) G four
      c start r.2.horizon := hp
  change PatternRecurrence r.2.point r.2.key (fun u => r.2.sel (.proposer u)) G one c start heal
  intro t ht hend _
  have hsingle : one.len = X := by simp [one, Recurrence.len, Pattern.single, Pattern.span]
  rw [hsingle] at hend
  have hs' : heal < (4 * Δ) * (s : Time) := hs
  have hbound : (4 * Δ) * ((s + 3 * ep.fgSlots : Nat) : Time) + Δ ≤ r.2.horizon := hhor
  have hfit : t + (four.len : Time) * G.slotLen ≤ r.2.horizon := by
    rw [finalRecurrence_len]
    change t + ((X + 3 * ep.fgSlots : Nat) : Time) * (4 * Δ) ≤ r.2.horizon
    change t + (X : Time) * (4 * Δ) ≤ heal at hend
    push_cast at hbound ⊢
    linarith only [hend, hs', hbound, r.1.ΔAC_pos]
  obtain ⟨u, hafter, hgap, hready⟩ := hp' t ht hfit hfit
  refine ⟨u, hafter, hgap, ?_⟩
  intro j hj
  have hj0 : j = 0 := by simpa [one, Pattern.single] using hj
  subst j
  exact hready 0 (by simp [four, finalRecurrence])

/-- At the exact relay deadline the accepting event precedes the reader's call.
Normalize the deadline at both the consuming call and possible processing calls. -/
theorem finalRelay_at_deadline {g z : Time} {x y : V} {i j : Nat}
    {B : Beacon (Fintype.card V)} (net : NetService r g z)
    (hx : r.2.point.HonestAt x (evtTime r i)) (accept : AcceptAt r x i B)
    (hg : g ≤ evtTime r i) (hy : r.2.point.HonestAt y (evtTime r j))
    (call : IsCall r y j) (hz : evtTime r j ≤ z)
    (ht : evtTime r j = evtTime r i + r.1.ΔAC)
    (normalized : ∀ k ≤ j, deadline r y k (max (evtTime r i) g) r.1.ΔAC = evtTime r j)
    (hfloor : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F B) :
    ∃ k < j, AcceptAt r y k B ∧ evtTime r k < evtTime r i + r.1.ΔAC := by
  obtain ⟨k, hk, hB, htime⟩ := NetService.relay r net hx accept hg hy call hz
    (normalized j le_rfl).le hfloor
  rw [normalized k hk] at htime
  exact ⟨k, lt_of_le_of_ne hk (fun he => (lt_irrefl _ (he ▸ htime))), hB, ht ▸ htime⟩

end Consensus.EpbsGoldilocks

end
