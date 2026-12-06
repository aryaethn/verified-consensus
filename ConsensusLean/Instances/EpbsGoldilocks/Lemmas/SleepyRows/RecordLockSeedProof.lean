module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SameSlotCover
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticWriteLock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.WriteDomainSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadDomainProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.DeadlineClip
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

/-!
# The record's lock seed on the Sleepy path

`RecordLockSeed` from the selection's own lock (`optimistic_select_held_prefix_of_frames`). The
record `c` was selected optimistically at `(j₀, q)` (a regular selection happens in the next
slot, so the slot condition rules it out). While the floor after the selection's event does not
cover the earlier read `x`, every AC frame of the event from the selection on holds `x`'s block
above its finalized tip and keeps `x` in its walk domain (`readDomainAlong_of_sleepy_le`), so
the write domain (`writeDomain_of_sleepy`) and the held-frames premise hold; the deadline clip is
`deadlineClip_of_write`. The selection stability of `x` is the named input
`RecordSelectionStable`.
-/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **Named input: the earlier read is stable under the record's optimistic selection**
(`SelectionStable` at the selection's entry), in the setting of `RecordLockSeed`. -/
def RecordSelectionStable (r : (epbsSystem ep V).Run) : Prop :=
  ∀ y i, ReadyCut r y i → ∀ j₀ q s, j₀ < i →
    SlottedConfirmation r y j₀ q s (Reads.atCut r y i).node.ac.latestConfirmed →
    s = (Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀) →
    let x := confirmedReadAtCut r y i
    let c := (Reads.atCut r y i).node.ac.latestConfirmed
    RunExtends r x c → (x ≠ c ∨ x.status ≠ .full) →
    ¬ RunExtends r x ⟨(Reads.atCut r y (j₀ + 1)).node.fg.F.root, .pending⟩ →
    SelectionStable r y j₀ q x

theorem recordSelectionStable_iff {r : (epbsSystem ep V).Run} : RecordSelectionStable r ↔
    ∀ y i, ReadyCut r y i → ∀ j₀ q s, j₀ < i →
      SlottedConfirmation r y j₀ q s (Reads.atCut r y i).node.ac.latestConfirmed →
      s = (Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀) →
      let x := confirmedReadAtCut r y i
      let c := (Reads.atCut r y i).node.ac.latestConfirmed
      RunExtends r x c → (x ≠ c ∨ x.status ≠ .full) →
      ¬ RunExtends r x ⟨(Reads.atCut r y (j₀ + 1)).node.fg.F.root, .pending⟩ →
      SelectionStable r y j₀ q x := Iff.rfl

variable {r : (epbsSystem ep V).Run}

private theorem toFrame_anc {sp : Goldilocks.AC.ACParams}
    {st : Goldilocks.Store sp.toParams (Header sp.n)} {B : Beacon sp.n} (hFB : st.Anc st.F B) :
    st.toFrame.Anc st.F B := by
  induction hFB with
  | refl => exact .refl
  | @tail Y C hFY hYC ih => exact ih.tail ⟨⟨hYC.1, hFY⟩, ⟨hYC.2.1, hFY.tail hYC⟩, hYC.2.2⟩

/-- A node above the finalized tip of an erased call frame is named by a frame block above
the tip. -/
private theorem held_of_extends_F {y : V} {j p : Nat} {x : Node}
    (h : Extends (eraseFrame (fgBeforeCall r y j p).toFrame)
      ⟨(eraseFrame (fgBeforeCall r y j p).toFrame).F.root, .pending⟩ x) :
    ∃ X ∈ (eraseFrame (fgBeforeCall r y j p).toFrame).tree,
      (eraseFrame (fgBeforeCall r y j p).toFrame).Anc
        (eraseFrame (fgBeforeCall r y j p).toFrame).F X ∧ X.root = x.root := by
  have hr := reachable_fgBeforeCall (r := r) y j p
  obtain ⟨_, ⟨X, ⟨hX, hFX⟩, rfl⟩, hXr⟩ := root_of_extends ⟨_, AC.erase_F_mem hr, rfl⟩ h
  exact ⟨eraseBlock X, ⟨X, ⟨hX, hFX⟩, rfl⟩, anc_erase (toFrame_anc hFX), hXr⟩

/-- A regular tally appended at a logged AC entry is taken at the event's time. -/
private theorem regular_time_at_call (hv : (epbsSystem ep V).Valid r) {y : V} {i p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y i))} (he : (eventLog r y i)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y i)))} (hℓ : e.cut = .ac ℓ)
    {q : Tally (Fintype.card V)}
    (hq : q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length))
    (hk : q.kind = .regular) :
    q.time = evtTime r i ∧ AC.RegTally (sp := Family.params (Reads.atCut r y i)) e.acPre q := by
  obtain ⟨self, hstep⟩ := eventLog_ac_step (r := r) hv (List.mem_of_getElem? he) hℓ
  by_cases hr : ℓ.call = .restart
  · have h : e.acPost.tallies = e.acPre.tallies := by
      rw [hr] at hstep
      exact (congrArg (fun z => z.1.tallies) hstep).symm
    rw [h, Nat.sub_self, List.take_zero] at hq
    cases hq
  · obtain ⟨qs, hqs, hs⟩ := AC.regular_step e.acPre ℓ.frame (evtTime r i) self ℓ.call hr
    rw [congrArg Prod.fst hstep] at hqs
    rw [hqs, List.length_append, Nat.add_sub_cancel, List.take_left] at hq
    exact (hs q hq hk).2

/-- **`RecordLockSeed` on the Sleepy path**, from the selection stability of the earlier read. -/
theorem recordLockSeed_of_sleepy (hrun : SleepyRun r) (hfr : AnchoredFrames r)
    (hsafe : ∀ i x y, i ≤ r.2.events.length → EventWithin r i x → EventWithin r i y →
      CompatibleNodes r x y)
    (hstab : RecordSelectionStable r) : RecordLockSeed r := by
  rw [recordLockSeed_iff]
  intro y i hi j₀ q s hj₀ hS hopt x c hxc hres hnf
  have hv := hrun.1.1
  have hnc := hrun.1.2
  have hci : HonestCut r y i := ⟨hi.1, hi.2.1⟩
  have hj1 : HonestCut r y (j₀ + 1) := honestCut_of_le hv (by omega) hci
  have hva : r.2.point.HonestAt y (evtTime r j₀) := hj1.2
  have hdom := readDomainAlong_of_sleepy_le hrun hfr hsafe y i i le_rfl hi hi j₀ q s hj₀ hS
    hxc hres j₀ le_rfl hj₀ hnf
  obtain ⟨e, he, ℓ, hℓ, hreg | ⟨hs, U, hU, hsel⟩⟩ := slottedConfirmation_iff.mp hS
  · -- a regular selection of slot `s` happens at `ts(s + 1) + 2Δ`, in slot `s + 1`
    exfalso
    obtain ⟨qt, hqt, hk, hqs, -⟩ := hreg
    obtain ⟨htq, hrt⟩ := regular_time_at_call hv he hℓ hqt hk
    have heq := htq.symm.trans (AC.regTally_iff.mp hrt).1
    change evtTime r j₀ = 4 * r.1.ΔAC * (qt.slot + 1 : Nat) + 2 * r.1.ΔAC at heq
    have hΔ := r.1.ΔAC_pos
    have h0 : (0 : Time) ≤ evtTime r j₀ := by rw [heq]; positivity
    have := (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y j₀)) h0
      ((s : Int) + 1)).mp (by
        change 4 * r.1.ΔAC * ((s : Int) + 1) ≤ _
        rw [heq, hqs]; push_cast; linarith)
    omega
  -- the frames of the event hold `x`'s block from the selection on
  have hA : ∀ p' (e' : LogEntry (Family.params (Reads.atCut r y j₀))) ℓ', q ≤ p' →
      (eventLog r y j₀)[p']? = some e' → e'.cut = .ac ℓ' →
      ∃ X ∈ (eraseFrame ℓ'.frame).tree,
        (eraseFrame ℓ'.frame).Anc (eraseFrame ℓ'.frame).F X ∧ X.root = x.root := by
    intro p' e' ℓ' hp he' hc'
    have h := (hdom p' e' he' (fun _ => hp) ℓ' hc').1
    rw [acCall_frame_eq_replay he' hc'] at h ⊢
    exact held_of_extends_F h
  -- `x` below `c` in the selection's frame
  have hxcΦ : Extends (eraseFrame ℓ.frame) x c := by
    have hr := reachable_fgBeforeCall (r := r) y j₀ q
    have hsub : (fgBeforeCall r y j₀ q).tree ⊆ HonestBlocks r := fun _ h =>
      store_subset_honestBlocks hv hj1.1 hj1.2 ((fgBeforeCall_tree_bounds y j₀ q).2 h)
    have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
      (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
    have hcΦ : ∃ B ∈ (eraseFrame ℓ.frame).tree, B.root = c.root := by
      simp only [Confirmation.optimisticSelect] at hsel
      split at hsel
      · obtain ⟨B, hB, -, hBr, -⟩ := (Confirmation.deepest_spec hsel).1.1
        exact ⟨B, hB, hBr⟩
      · contradiction
    obtain ⟨X, hX, -, hXr⟩ := hA q e ℓ le_rfl he hℓ
    rw [acCall_frame_eq_replay he hℓ] at hcΦ ⊢
    exact frame_extends_of_runExtends hinj hr hsub ⟨X, by
      rw [acCall_frame_eq_replay he hℓ] at hX; exact hX, hXr⟩ hcΦ hxc
  have hD := writeDomain_of_sleepy hrun hfr hsafe hi hj₀ hS hxc hres hnf
  obtain ⟨l, hl, hf, hls, hle, hxl, -⟩ := optimistic_select_held_prefix_of_frames hv hnc he hℓ hva
    hU hsel hxcΦ (recordSelectionStable_iff.mp hstab y i hi j₀ q s hj₀ hS hopt hxc hres hnf) hD
    (deadlineClip_of_write hv he hℓ hva hU x) hA
  exact ⟨l, hl, hf, hls.trans hs.symm, hs ▸ hle, hxl⟩

end Consensus.EpbsGoldilocks

end
