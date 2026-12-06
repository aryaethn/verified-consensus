module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SameSlotCover
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticWriteLock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.WriteDomainSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadDomainProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.DeadlineClip
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SelectionStableProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Lemmas.Model.Laws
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
`deadlineClip_of_write`; the selection stability of `x` is `selectionStable_of_select`, with
fewer than half of the slot's committee compromised by the committee clause's look-ahead
(`committee_half_at`).
-/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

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

open Classical in
/-- **Sleepy's committee clause at any time of a slot**: fewer than half of the slot's committee
is compromised by the clause's look-ahead `min (t + 5Δ) horizon`, for `t` in the slot and within
the horizon (`committee_bound_capped` at an arbitrary time of the slot). -/
private theorem committee_half_at (hrun : SleepyRun r) (y : V) {m : Nat} {t : Time} (ht0 : 0 ≤ t)
    (hlo : 4 * r.1.ΔAC * m ≤ t) (hhi : t < 4 * r.1.ΔAC * (m + 1 : Nat)) (hth : t ≤ r.2.horizon) :
    2 * ((r.2.sel (.c1 m)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) (min (t + 5 * r.1.ΔAC) r.2.horizon)).card <
      min (Fintype.card V) ep.headSeats := by
  have hΔ := r.1.ΔAC_pos
  let K := (r.2.sel (.c1 m)).map r.2.key.toEmbedding
  let d := min (t + 5 * r.1.ΔAC) r.2.horizon
  have hslot : (t / (4 * r.1.ΔAC)).toNat = m := by
    have h1 : (m : Int) ≤ t / (4 * r.1.ΔAC) := (Int.le_ediv_iff_mul_le (by positivity)).mpr
      (by linarith)
    have h2 : t / (4 * r.1.ΔAC) < ((m + 1 : Nat) : Int) :=
      (Int.ediv_lt_iff_lt_mul (by positivity)).mpr (by push_cast at hhi ⊢; linarith)
    push_cast at h2
    have heq : t / (4 * r.1.ΔAC) = m := le_antisymm (Int.lt_add_one_iff.mp h2) h1
    rw [heq]
    simp
  have hrole : (Model.protoOf (epbsFamily ep) r.1).participationRole t = some (.c1 m) := by
    change some (Role.c1 (t / (4 * r.1.ΔAC)).toNat) = _
    rw [hslot]
    rfl
  have hK : (epbsProgress ep V).selected ((epbsSystem ep V).pt r).env ((epbsProgress ep V).ext r) t
      = K := by
    dsimp only [epbsProgress, Model.sysExternal]
    rw [show (Model.protoOf (epbsFamily ep) ((epbsSystem ep V).pt r).env).participationRole t =
      some (.c1 m) from hrole]
  have hcard := hrun.1.1.selValid (Role.c1 m)
  change (r.2.sel (.c1 m)).card = min ep.headSeats (Fintype.card V) at hcard
  have hne : K.Nonempty := by
    rw [Finset.map_nonempty, ← Finset.card_pos, hcard]
    exact lt_min ep.headSeats_pos (Fintype.card_pos_iff.mpr ⟨y⟩)
  have hc := hrun.2.2.2.2 t ht0 hth (hK.symm ▸ hne)
  simp only [le_refl, ↓reduceIte] at hc
  rw [hK] at hc
  have hla : ((epbsSystem ep V).pt r).lookAhead ((epbsSystem ep V).committeeAheadDur
      (epbsContract ep) r) t = d := by
    change min (t + ((5 : Nat) : Time) * r.1.ΔAC) r.2.horizon = _
    push_cast; rfl
  rw [hla] at hc
  have hR : (((epbsSystem ep V).pt r).retain d).readyAt
      ((epbsSystem ep V).cDur (epbsContract ep) r) t ∩ K ⊆
      K.filter fun v => r.2.point.HonestAt v d := by
    intro v hv
    rw [Finset.mem_inter] at hv
    refine Finset.mem_filter.mpr ⟨hv.2, ?_⟩
    have hmem : ∀ (q : EnvPoint V) c t, v ∈ q.readyAt c t ↔ q.Ready c v t := by
      intro q c t
      unfold EnvPoint.readyAt
      simp
    exact ((hmem _ _ _).mp hv.1).1
  have hF : (((epbsSystem ep V).pt r).retain d).faultyAt t ∩ K =
      K.filter fun v => ¬ r.2.point.HonestAt v d := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_filter, EnvPoint.retain, EnvPoint.HonestAt, not_not]
    exact and_comm
  rw [hF] at hc
  have hθ : (epbsContract ep).params.θ = 1 / 2 := rfl
  rw [hθ] at hc
  push_cast at hc
  have hle := Finset.card_le_card hR
  have hsplit := Finset.card_filter_add_card_filter_not (s := K)
    (p := fun v => r.2.point.HonestAt v d)
  have hlt : ((K.filter fun v => ¬ r.2.point.HonestAt v d).card : ℚ) <
      (K.filter fun v => r.2.point.HonestAt v d).card := by
    have := (Nat.cast_le (α := ℚ)).mpr hle
    linarith
  have hmap : (K.filter fun v => ¬ r.2.point.HonestAt v d).card =
      ((r.2.sel (.c1 m)).filter fun k => ¬ r.2.point.HonestAt (r.2.key k) d).card := by
    rw [Finset.filter_map, Finset.card_map]
    rfl
  have hKc : K.card = (r.2.sel (.c1 m)).card := Finset.card_map _
  have hlt' := (Nat.cast_lt (α := ℚ)).mp hlt
  rw [← hmap, min_comm, ← hcard, ← hKc]
  omega

/-- **`RecordLockSeed` on the Sleepy path.** -/
theorem recordLockSeed_of_sleepy (hrun : SleepyRun r) (hfr : AnchoredFrames r)
    (hsafe : ∀ i x y, i ≤ r.2.events.length → EventWithin r i x → EventWithin r i y →
      CompatibleNodes r x y)
 : RecordLockSeed r := by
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
  -- the selection is stable: fewer than half of the committee is compromised by the look-ahead
  have hjl : j₀ < r.2.events.length := lt_of_lt_of_le hj₀ hi.1
  have hth : evtTime r j₀ ≤ r.2.horizon :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon (j₀ + 1) hjl
  have h0 : (0 : Time) ≤ evtTime r j₀ := evtTime_nonneg hv j₀
  let sp := Family.params (Reads.atCut r y j₀)
  have hlo : 4 * r.1.ΔAC * ((sp.slot (evtTime r j₀) : Nat) : Int) ≤ evtTime r j₀ :=
    (ProtocolBlocks.ts_le_iff_le_slot sp h0 _).mpr le_rfl
  have hhi : evtTime r j₀ < 4 * r.1.ΔAC * ((sp.slot (evtTime r j₀) + 1 : Nat) : Int) := by
    by_contra hn
    have := (ProtocolBlocks.ts_le_iff_le_slot sp h0 ((sp.slot (evtTime r j₀) + 1 : Nat) : Int)).mp
      (by change 4 * r.1.ΔAC * _ ≤ _; exact not_lt.mp hn)
    omega
  have hHalf := committee_half_at hrun y h0 hlo hhi hth
  have hd : evtTime r j₀ ≤ min (evtTime r j₀ + 5 * r.1.ΔAC) r.2.horizon :=
    le_min (by linarith [r.1.ΔAC_pos]) hth
  obtain ⟨l, hl, hf, hls, hle, hxl, -⟩ := optimistic_select_held_prefix_of_frames hv hnc he hℓ hva
    hU hsel hxcΦ (selectionStable_of_select hv hnc he hℓ hva hU hsel hxcΦ hd hHalf) hD
    (deadlineClip_of_write hv he hℓ hva hU x) hA
  exact ⟨l, hl, hf, hls.trans hs.symm, hs ▸ hle, hxl⟩

end Consensus.EpbsGoldilocks

end
