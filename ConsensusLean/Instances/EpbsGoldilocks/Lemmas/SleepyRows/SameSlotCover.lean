module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadHeadCoverProof
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SameSlotLock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadDomainProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadClock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.OutageArmedCall
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadProtection
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The lock half of `SameSlotCoverAt`

A same-slot optimistic record `c` of the reader, selected at `(j₀, q)`, leaves a fast lock above
the earlier read `x ⪯ c` at the cut after its event, of the selection's slot `s` and expiring no
earlier than `s + 2` (`RecordLockSeed`, the prefix form of `optimistic_select_held_expiry`). Each
later AC call of the reader up to the read cut keeps a lock of the same label above `x`
(`armed_lock_call`):
`x` is in the call's walk domain above its floor (`readDomainAlong_of_sleepy`, when `x ≠ c` or `x`
is not FULL), the lock target is held by the call's store (`entry_lock_held`), and the call's slot
is at most `s + 1` (the reader's clock, `clock_ge_of_event`). D3's fold carries it to the read cut,
or the floor covers `x` first (`floor_or_stored_lock_of_retention`). The case `x = c` FULL is the
separate named input `SameSlotFullCover` (lock or wildcard cover). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **Named input: an optimistic record leaves an armed fast lock above the earlier read** at
the cut after its selection's event: for a reader ready at `i`, whose record `c` at `i` was
selected optimistically at `(j₀, q)` in slot `s`, and whose earlier read `x` is below `c` and is
not `c` itself at FULL, a fast lock of slot `s`, expiring no earlier than `s + 2`, above `x`,
unless the reader's floor after the selection's event already covers `x`.
The prefix form of `optimistic_select_held_expiry` (a lock above `c` itself can be clipped when
`c` is FULL and the reader has not yet sampled its payload). -/
def RecordLockSeed (r : (epbsSystem ep V).Run) : Prop :=
  ∀ y i, ReadyCut r y i → ∀ j₀ q s, j₀ < i →
    SlottedConfirmation r y j₀ q s (Reads.atCut r y i).node.ac.latestConfirmed →
    s = (Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀) →
    let x := confirmedReadAtCut r y i
    let c := (Reads.atCut r y i).node.ac.latestConfirmed
    RunExtends r x c → (x ≠ c ∨ x.status ≠ .full) →
    ¬ RunExtends r x ⟨(Reads.atCut r y (j₀ + 1)).node.fg.F.root, .pending⟩ →
    ∃ l ∈ (Reads.atCut r y (j₀ + 1)).node.ac.locks, l.fast = true ∧ l.slot = s ∧
      s + 2 ≤ l.expiry ∧ RunExtends r x l.target

theorem recordLockSeed_iff {r : (epbsSystem ep V).Run} : RecordLockSeed r ↔
    ∀ y i, ReadyCut r y i → ∀ j₀ q s, j₀ < i →
      SlottedConfirmation r y j₀ q s (Reads.atCut r y i).node.ac.latestConfirmed →
      s = (Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀) →
      let x := confirmedReadAtCut r y i
      let c := (Reads.atCut r y i).node.ac.latestConfirmed
      RunExtends r x c → (x ≠ c ∨ x.status ≠ .full) →
      ¬ RunExtends r x ⟨(Reads.atCut r y (j₀ + 1)).node.fg.F.root, .pending⟩ →
      ∃ l ∈ (Reads.atCut r y (j₀ + 1)).node.ac.locks, l.fast = true ∧ l.slot = s ∧
        s + 2 ≤ l.expiry ∧ RunExtends r x l.target := Iff.rfl

/-- **Named input: a same-slot FULL record that is itself the earlier read is covered** by its
lock or by the score view's wildcard cover (adv6 §43a; the reader may select it before its own
payload sample, so its walk domain need not hold at the intermediate calls). -/
def SameSlotFullCover (r : (epbsSystem ep V).Run) : Prop :=
  ∀ y i k, i ≤ k → ReadyCut r y i → ReadyCut r y k →
    ∀ j₀ q s, j₀ < i →
      SlottedConfirmation r y j₀ q s (Reads.atCut r y i).node.ac.latestConfirmed →
      s = (Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀) →
    let x := confirmedReadAtCut r y i
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    x = (Reads.atCut r y i).node.ac.latestConfirmed → x.status = .full →
    (Family.params L).slot L.time ≤ s + 1 → ¬ RunExtends r x ⟨Φ.F.root, .pending⟩ →
      (∃ l₀ : Lock, l₀ ∈ L.node.ac.locks ∧ (Family.params L).slot L.time ≤ l₀.expiry ∧
        (∃ C ∈ Φ.tree, C.root = l₀.target.root) ∧ Extends Φ x l₀.target) ∨
      ReadWildcardCover r y k x

theorem sameSlotFullCover_iff {r : (epbsSystem ep V).Run} : SameSlotFullCover r ↔
    ∀ y i k, i ≤ k → ReadyCut r y i → ReadyCut r y k →
      ∀ j₀ q s, j₀ < i →
        SlottedConfirmation r y j₀ q s (Reads.atCut r y i).node.ac.latestConfirmed →
        s = (Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀) →
      let x := confirmedReadAtCut r y i
      let L := Reads.atCut r y k
      let Φ := Goldilocks.Node.frame L.node
      x = (Reads.atCut r y i).node.ac.latestConfirmed → x.status = .full →
      (Family.params L).slot L.time ≤ s + 1 → ¬ RunExtends r x ⟨Φ.F.root, .pending⟩ →
        (∃ l₀ : Lock, l₀ ∈ L.node.ac.locks ∧ (Family.params L).slot L.time ≤ l₀.expiry ∧
          (∃ C ∈ Φ.tree, C.root = l₀.target.root) ∧ Extends Φ x l₀.target) ∨
        ReadWildcardCover r y k x := Iff.rfl

/-- `runExtends_to_frame` with the target only held by the store: the path from a frame node
stays above the frame's root. -/
theorem runExtends_to_frame_of_held {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {L : Family.Local ep (Model.pubOf r.1)}
    {st : Goldilocks.Store (Family.params L).toParams (Header (Fintype.card V))}
    {acp₀ : Header (Fintype.card V)} (hr : st.Reachable acp₀) (hsub : st.tree ⊆ HonestBlocks r)
    {x y : Node} (hx : ∃ X ∈ st.toFrame.tree, X.root = x.root)
    (hy : ∃ Y ∈ st.tree, Y.root = y.root) (h : RunExtends r x y) :
    Extends (eraseFrame st.toFrame) x y := by
  have hcoh : Goldilocks.Coherent (HonestBlocks r) := by
    obtain ⟨h1, h2⟩ := heldBlocks_coherent hv hnc
    exact ⟨h1.mono honestBlocks_subset_held,
      fun B hB C hC => h2 B (honestBlocks_subset_held hB) C (honestBlocks_subset_held hC)⟩
  obtain ⟨R, -, hΓ⟩ := runExtends_iff.mp h
  obtain ⟨X, ⟨hXs, hFX⟩, hXr⟩ := hx
  obtain ⟨Y, hYs, hYr⟩ := hy
  refine extends_erase_map (extends_transport_between (Ψ := st.toFrame) ?_ hΓ)
  intro Z hZ i hxz hzy
  obtain ⟨C, hC, hCr, hZC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, R, ∅⟩) hcoh.1 hZ hzy
  obtain rfl : C = Y := hcoh.1 hC (hsub hYs) (hCr.trans hYr.symm)
  have hZY : st.Anc Z C := Store.anc_of_honest hcoh hr hsub hZC hYs
  have hZs : Z ∈ st.tree := anc_mem_left hZY hYs
  have hxz' : Extends ⟨HonestBlocks r, R, ∅⟩ ⟨X.root, x.status⟩ ⟨Z.root, i⟩ := by
    rw [hXr]; exact hxz
  obtain ⟨D, hD, hDr, hXD⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, R, ∅⟩) hcoh.1
    (hsub hXs) hxz'
  obtain rfl : D = Z := hcoh.1 hD hZ hDr
  exact ⟨hZs, hFX.trans (Store.anc_of_honest hcoh hr hsub hXD hZs)⟩

/-- A node of an erased frame is rooted in the frame. -/
private theorem root_of_erase_root {n : Nat} {Φ : Frame n} {x : Node}
    (h : ∃ B ∈ (eraseFrame Φ).tree, B.root = x.root) : ∃ B ∈ Φ.tree, B.root = x.root := by
  obtain ⟨_, ⟨B, hB, rfl⟩, hr⟩ := h
  exact ⟨B, hB, hr⟩

open Classical in
/-- **The lock half of `SameSlotCoverAt`**, from `RecordLockSeed` and the FULL tip case
`SameSlotFullCover`. -/
theorem sameSlotCoverAt_of_seed {r : (epbsSystem ep V).Run} (hrun : SleepyRun r)
    (hfr : AnchoredFrames r)
    (hsafe : ∀ i x y, i ≤ r.2.events.length → EventWithin r i x → EventWithin r i y →
      CompatibleNodes r x y)
    (hseed : RecordLockSeed r) (hfull : SameSlotFullCover r) : SameSlotCoverAt r := by
  rw [sameSlotCoverAt_iff]
  intro y i k hik hi hk j₀ q s hj₀ hS hopt x L Φ hsl hF
  have hclean := hrun.1
  have hv := hclean.1
  have hnc := hclean.2
  by_cases hfc : x = (Reads.atCut r y i).node.ac.latestConfirmed ∧ x.status = .full
  · exact sameSlotFullCover_iff.mp hfull y i k hik hi hk j₀ q s hj₀ hS hopt hfc.1 hfc.2 hsl hF
  have hres : x ≠ (Reads.atCut r y i).node.ac.latestConfirmed ∨ x.status ≠ .full := by
    by_contra h
    push Not at h
    exact hfc h
  refine Or.inl ?_
  have hci : HonestCut r y i := ⟨hi.1, hi.2.1⟩
  have hck : HonestCut r y k := ⟨hk.1, hk.2.1⟩
  have hFk : ¬ RunExtends r x ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ := hF
  -- the read is below the record
  have hFiHB := store_subset_honestBlocks hv hci.1 hci.2
    ((blockCorrespondence_iff.mp (blockCorrespondence_atCut r y i)).2.2.2)
  obtain ⟨-, htip | hxc⟩ := confirmedReadAtCut_record_or_floor r y i
  · exact (hFk (floor_coverage_mono hclean hik hck (htip ▸ ⟨_, hFiHB, .refl⟩))).elim
  have hxcR : RunExtends r x (Reads.atCut r y i).node.ac.latestConfirmed :=
    runExtends_of_honestCut hv hci hxc
  -- the seed lock
  obtain ⟨l, hl, -, hls, hle, hxl⟩ :=
    recordLockSeed_iff.mp hseed y i hi j₀ q s hj₀ hS hopt hxcR hres
      fun h => hFk (floor_coverage_mono hclean (by omega) hck h)
  have hdom := readDomainAlong_of_sleepy hrun hfr hsafe y i k hik hi hk j₀ q s hj₀ hS hxcR hres
  -- the reader's call slots are at most `s + 1`
  have hcallSlot : ∀ (j p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))), j < k →
      (eventLog r y j)[p]? = some e →
      (Family.params (Reads.atCut r y j)).slot (evtTime r j) ≤ s + 1 := by
    intro j p e hjk he
    obtain ⟨ev, hev, hn⟩ := eventLog_node he
    have hle' := clock_ge_of_event hv hev hn hjk
    rw [← Family.evtTime_of hev] at hle'
    have h0 : (0 : Time) ≤ evtTime r j := evtTime_nonneg hv j
    exact (ProtocolBlocks.slot_mono (Family.params (Reads.atCut r y j)) h0 hle').trans hsl
  -- carry the lock to the read cut
  rcases floor_or_stored_lock_of_retention hclean
      (Nat.succ_le_of_lt (lt_of_lt_of_le hj₀ hik)) hck hl hxl
      (fun j hj hjk hnf p e he ℓ hc z hz hxz => by
        have hj1 : HonestCut r y (j + 1) := honestCut_of_le hv (by omega) hck
        obtain ⟨self, hstep⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hc
        obtain ⟨hFa, hD⟩ := hdom j (by omega) hjk hnf p e he (fun h => by omega) ℓ hc
        have hframe := acCall_frame_eq_replay he hc
        have hr := reachable_fgBeforeCall (r := r) y j p
        have hsub : (fgBeforeCall r y j p).tree ⊆ HonestBlocks r := fun _ h =>
          store_subset_honestBlocks hv hj1.1 hj1.2 ((fgBeforeCall_tree_bounds y j p).2 h)
        have hzS := entry_lock_held hv y j p e he _ hz
        have hxS : ∃ X ∈ (fgBeforeCall r y j p).toFrame.tree, X.root = x.root := by
          have := root_of_extends ⟨_, hframe ▸ AC.erase_F_mem hr, rfl⟩ hFa
          rw [hframe] at this
          exact root_of_erase_root this
        have hal : Extends (eraseFrame ℓ.frame) x z := by
          rw [hframe]
          exact runExtends_to_frame_of_held hv hnc hr hsub hxS hzS hxz
        have hslot := hcallSlot j p e hjk he
        obtain ⟨w, hxw, hw⟩ := armed_lock_call (l := {l with target := z}) (t := evtTime r j) self
          ℓ.call
          (hframe ▸ AC.erase_finite hr) (hframe ▸ AC.erase_injOn hr)
          (hframe ▸ AC.erase_F_mem hr) hFa hD hz (by simp only; omega) hal
          (by simp only; omega)
        rw [hstep] at hw
        exact ⟨w, by simpa using hw, hxw⟩) with hF' | ⟨z, hz, hxz⟩
  · exact (hFk hF').elim
  -- the lock at the read cut
  have hreach := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1
  have hsubk : (Reads.atCut r y k).node.fg.tree ⊆ HonestBlocks r :=
    fun _ h => store_subset_honestBlocks hv hck.1 hck.2 h
  have hzS := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).2.2.1 _ hz
  obtain ⟨B, hB, hBr, -⟩ := readDomainAt_iff.mp (readDomainAt_of_sleepy hrun hfr hsafe)
    y i k hik hi hk hF
  have hxΦ : ∃ X ∈ Φ.tree, X.root = x.root := ⟨B, Goldilocks.Frame.viableTree_subset hB, hBr⟩
  have hext : Extends Φ x z :=
    extends_raw_of_erase (runExtends_to_frame_of_held hv hnc hreach hsubk hxΦ hzS hxz)
  exact ⟨{l with target := z}, hz, by simp only; omega, root_of_extends hxΦ hext, hext⟩

end Consensus.EpbsGoldilocks

end
