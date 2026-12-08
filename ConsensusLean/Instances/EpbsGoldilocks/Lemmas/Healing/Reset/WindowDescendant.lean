module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks FGProjection.RunCuts

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- A viable descendant at an honest HEAD cast is held at a consuming call two slots later
if the descendant itself was accepted or proposed by an honest node by the emitting event.
The counted HEAD may name an ancestor: service of the HEAD alone is not service of the witness. -/
theorem held_lineHeight_descendant_of_window {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J P W : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hwindow : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {a : HeadVote (Fintype.card V)} {i p : Nat} (ha : EmittedAt r a i) (hwarm : s₀ ≤ a.slot)
    (hp : p < (eventLog r (r.2.key a.signer) i).length)
    (hW : W ∈ (fgBeforeCall r (r.2.key a.signer) i p).tree)
    (hV : (fgBeforeCall r (r.2.key a.signer) i p).IsViable W)
    (hPW : Anc (HonestBlocks r) P W)
    (hrelay : ∃ u j, r.2.point.HonestAt u (evtTime r j) ∧
      (AcceptAt r u j W ∨ OwnBlockAt r u j W) ∧ evtTime r j ≤ evtTime r i)
    {w : V} {k q : Nat} (hq : q < (eventLog r w k).length)
    (hw : r.2.point.HonestAt w (evtTime r k))
    (hk : slotStart r (a.slot + 2) ≤ evtTime r k) (hkN : evtTime r k ≤ slotStart r N) :
    ∃ D ∈ (fgBeforeCall r w k q).tree, Anc (HonestBlocks r) P D ∧
      LineHeight r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J D := by
  have hΔ := r.1.ΔAC_pos
  have hmono {u v : Nat} (huv : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huv) (by linarith only [hΔ])
  have hstep : slotStart r (a.slot + 2) = slotStart r a.slot + 8 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_ofNat, mul_add]
    linarith
  obtain ⟨t, ht, hta, hah⟩ := emittedAt_iff.mp ha
  obtain ⟨-, hit, hlo, hhi⟩ := head_cast_sends hh.1.1 ht hta
  rw [← slotStart] at hlo hhi
  have hx : r.2.point.HonestAt (r.2.key a.signer) (evtTime r i) := hit ▸ hah
  have hil := (hmono hwarm).trans hlo
  have hih : evtTime r i ≤ slotStart r N + 2 * r.1.ΔAC := by
    linarith only [hhi, hstep, hk, hkN, hΔ]
  have hkl : slotStart r s₀ ≤ evtTime r k := by
    linarith only [hmono hwarm, hstep, hk, hΔ]
  have hkh : evtTime r k ≤ slotStart r N + 2 * r.1.ΔAC := by linarith only [hkN, hΔ]
  obtain ⟨u, j, hu, hj, hjbefore⟩ := hrelay
  have hd : max (evtTime r j) (max g 0) + r.1.ΔAC ≤ evtTime r k := by
    rcases max_cases (evtTime r j) (max g 0) with ⟨he, _⟩ | ⟨he, _⟩
    · rw [he]; linarith only [hjbefore, hhi, hstep, hk, hΔ]
    · rw [he]; linarith only [hg, hkl, hΔ]
  have hheld := rooted_viable_at_close_of_service hwindow hh hp hq hx hw hil hih hkl hkh
    hW hV hnet hu hj (hkh.trans hNb) hd
  exact ⟨W, hheld.1, hPW, lineHeight_of_viable hwindow hh.1 hp hx hil hih hW hV⟩

end Consensus.EpbsGoldilocks

end
