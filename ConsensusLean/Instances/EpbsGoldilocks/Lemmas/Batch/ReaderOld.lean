module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.OldLift
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast

/-! # Older locks over a node's cuts in a slot's window

`Family.OldLift` (Batch/OldLift) carried over a range of a node's cuts whose events are all in
the window `[ts(lo+1), ts(lo+1) + 2Δ)` of slot `lo + 1` and none a restart of the node
(`oldLift_cuts`); with the guard passing `lo + 1` in the range, every lock of a slot below `lo` at
the end is below an admissible unlock destination against the views of a voter tally appended at
an event of the range (`old_lock_unlocked`). -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **`OldLift` over a window of a node's cuts.** -/
theorem oldLift_cuts (hv : (epbsSystem ep V).Valid r) (v : V) (lo i0 : Nat) :
    ∀ n, (∀ k, i0 ≤ k → k < i0 + n →
      (∀ e, r.2.events[k]? = some e → e.node = v →
        4 * r.1.ΔAC * (lo + 1 : Nat) ≤ e.time ∧
          e.time < 4 * r.1.ΔAC * (lo + 1 : Nat) + 2 * r.1.ΔAC) ∧
      ∀ t, r.2.events[k]? ≠ some (.restart v t)) →
    Family.OldLift lo (Reads.atCut r v i0) (Reads.atCut r v (i0 + n)) := by
  intro n
  induction n with
  | zero => intro _; exact Family.oldLift_refl lo _
  | succ n ih =>
    intro h
    have hk := h (i0 + n) (by omega) (by omega)
    exact Family.nodeStepOn_succ_exact r hv (Family.oldLift_step lo _ _) v (i0 + n) hk.1 hk.2
      (ih fun k h₁ h₂ => h k h₁ (by omega))

/-- **An older lock after the guard passes is below an unlock destination of the window.** Over
a window range from cut `i0` to cut `i0 + n` of `v`, when the guard is below `lo + 1` at `i0` and
at least `lo + 1` at the end, every lock of a slot below `lo` at the end is below (in the end
store) an admissible unlock destination against the views of a voter tally of slot at least `lo`
appended at an event before the end, whose frame is the erased frame of a reachable store
inside the end store. -/
theorem old_lock_unlocked (hv : (epbsSystem ep V).Valid r) (v : V) (lo i0 n : Nat)
    (hwin : ∀ k, i0 ≤ k → k < i0 + n →
      (∀ e, r.2.events[k]? = some e → e.node = v →
        4 * r.1.ΔAC * (lo + 1 : Nat) ≤ e.time ∧
          e.time < 4 * r.1.ΔAC * (lo + 1 : Nat) + 2 * r.1.ΔAC) ∧
      ∀ t, r.2.events[k]? ≠ some (.restart v t))
    (hlo : (Reads.atCut r v i0).node.ac.voted < ((lo + 1 : Nat) : Int))
    (hhi : ((lo + 1 : Nat) : Int) ≤ (Reads.atCut r v (i0 + n)).node.ac.voted) :
    ∃ q : Tally (Fintype.card V), (∃ j < i0 + n, q ∈ Reads.talliesAt r v j) ∧
      q.kind = .voter ∧ lo ≤ q.slot ∧
      (∀ l ∈ (Reads.atCut r v (i0 + n)).node.ac.locks, l.slot < lo →
        ∃ x, LocalExtends (Reads.atCut r v (i0 + n)) l.target x ∧
          AC.UnlockOk (sp := Family.params (Reads.atCut r v (i0 + n))) q.frame q.heads x) ∧
      ∃ st : Goldilocks.Store (Family.params (Reads.atCut r v (i0 + n))).toParams
          (Header (Fintype.card V)),
        st.Reachable (epbsAC (Family.params (Reads.atCut r v (i0 + n)))).genesisPayload ∧
        BoundTree st.tree ∧ q.frame = eraseFrame st.toFrame ∧
        st.tree ⊆ (Reads.atCut r v (i0 + n)).node.fg.tree := by
  obtain ⟨qs, hqs, -, hun⟩ := Family.oldLift_iff.mp (oldLift_cuts hv v lo i0 n hwin)
  obtain ⟨q, hq, hk, hlq, hall, hst⟩ := hun hlo hhi
  have hmem : q ∈ (Reads.atCut r v (i0 + n)).node.ac.tallies := by
    rw [hqs]; exact List.mem_append_left _ hq
  exact ⟨q, exists_talliesAt_of_mem v _ q hmem, hk, hlq, hall, hst⟩

end Consensus.EpbsGoldilocks

end
