module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteBlockViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusNoSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Attest
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant

/-! # The call-site inputs of `writeBlockViable_of_lineTargets`

For an optimistic selection `x` of the writer `v` at entry `p` of its event `a`, with the
current-slot honest block `C` above it: `C`'s height at the cut after the event is above the reset
height when `x`'s root is high (`writeBlock_height`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **`hHC`: the current-slot block above a high node is high at the cut after the event.** With
`x`'s root high, `x` below `⟨C, PENDING⟩` in the run and `C` in the store of the write's entry, `C`
is above the reset height in `v`'s store at cut `a + 1` (heights grow along ancestry and agree
across stores, `highAt_of_runExtends`). -/
theorem writeBlock_height (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g : Time} {v : V} {a p : Nat} {x : Node} {C : Beacon (Fintype.card V)}
    (ha : a < r.2.events.length) (hon : r.2.point.HonestAt v (evtTime r a))
    (hH : HighAt r (resetHeight r g) x.root) (hxC : RunExtends r x ⟨C.root, .pending⟩)
    (hCp : C ∈ (fgBeforeCall r v a p).tree) :
    resetHeight r g + 1 ≤ ((Reads.atCut r v (a + 1)).node.fg.σ C.root).h := by
  have hcoh := heldBlocks_coherent hv hnc
  have hreach (w : V) (m : Nat) := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w m)).1
  have hheld (w : V) (m : Nat) :
      (Reads.atCut r w m).node.fg.tree ⊆ FGProjection.RunCuts.HeldBlocks r :=
    fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, m, h⟩
  have hCK : C ∈ (Reads.atCut r v (a + 1)).node.fg.tree :=
    (fgBeforeCall_tree_bounds (r := r) v a p).2 hCp
  have hon' : r.2.point.HonestAt v (r.2.cutTime (a + 1)) := hon
  obtain ⟨w, i, -, -, Y, hY, hYr, hYh⟩ := highAt_iff.mp
    (highAt_of_runExtends hv hnc hH (s := x.status) (y := ⟨C.root, .pending⟩)
      (by cases x; exact hxC) (Nat.succ_le_of_lt ha) hon' ⟨C, hCK, rfl⟩)
  obtain rfl : Y = C := hcoh.1 (hheld w i hY) (hheld v (a + 1) hCK) hYr
  rw [ProtocolBlocks.σ_eq_of_mem (hreach w i) (hreach v (a + 1)) hcoh.1 (hheld w i)
    (hheld v (a + 1)) hY hCK] at hYh
  exact hYh

/-- **Named input: the fast locks at an early attest tick are older than `C`.** At every tick
before cut `k` that releases an FG attestation of a node honest through the horizon, every fast
lock of its state when it attests (after the duties before `attest`) is of a slot below `C`'s, or
has a target comparable with `C`. Before `C`'s slot's HEAD deadline such a tick is at a public
time `t ≤ ts(C.slot)` (`Δ ∣ t`), where no fast lock of `C`'s slot exists unless the committee has
one seat and its member's own ballot is `C`'s. -/
def EarlyAttestLocksOld (r : (epbsSystem ep V).Run) (C : Beacon (Fintype.card V)) (k : Nat) :
    Prop :=
  ∀ j < k, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
    ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) →
    r.2.point.HonestAt w r.2.horizon →
    ∀ pre post, (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ .attest :: post →
    ∀ l ∈ (Family.tickPre r w j t pre).1.st.node.ac.locks, l.fast = true →
      l.slot < C.slot ∨ RootsComparable r l.target.root C.root

theorem earlyAttestLocksOld_iff {C : Beacon (Fintype.card V)} {k : Nat} :
    EarlyAttestLocksOld r C k ↔
    ∀ j < k, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
      ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) →
      r.2.point.HonestAt w r.2.horizon →
      ∀ pre post, (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ .attest :: post →
      ∀ l ∈ (Family.tickPre r w j t pre).1.st.node.ac.locks, l.fast = true →
        l.slot < C.slot ∨ RootsComparable r l.target.root C.root :=
  Iff.rfl

/-- **`hTL`: honest attestations before the write's cut name blocks on `C`'s line.** Each honest
attestation above the reset height released before cut `k` is sourced by the attester's high fast
lock (`highLock_of_release`), older than `C` or comparable with it (`EarlyAttestLocksOld`); an older
lock is carried by `C`'s honest ballot (`highCarry_of_drained`), hence comparable with `C`. -/
theorem writeBlock_lineTargets (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    {C : Beacon (Fintype.card V)} (hVoted : LineVotedBy r C z) {k : Nat}
    (hk : k ≤ r.2.events.length) (hkz : r.2.cutTime k ≤ z)
    (hOld : EarlyAttestLocksOld r C k) :
    HonestTargetsOnLineBefore r (resetHeight r g) C k := by
  have hcoh := heldBlocks_coherent hv hnc
  have hRC := resetCut_le_horizon hD
  have hfloor := highSourceFloor_of hv hnc hD hF
  rw [honestTargetsOnLineBefore_iff]
  intro j hj w t o hs ho hwH a hm hH z' i _ st X hX hXr Y hY hYr
  obtain ⟨pre, post, hds, he, haw, l, hlm, hl, T, hT, hTr, L, hL, hLr, hTL⟩ :=
    highLock_of_release hv hnc hfloor hs ho hm hH fun he hft => hwH
      (r.2.point.faultyAt_mono (max_le hRC (by
        have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
        have h := (show r.2.ExecutionValid from hv).in_horizon _ (List.getElem_mem hjl)
        rw [show r.2.events[j] = .tick w t from Option.some.inj
          ((List.getElem?_eq_getElem hjl).symm.trans he)] at h
        exact h.2)) hft)
  have hfast : l.fast = true := by
    rcases jointLock_iff.mp (highLock_iff.mp hl).1 with h | h
    · obtain ⟨_, _, _, _, hf, _⟩ := honestFastLock_iff.mp h
      exact hf
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hf, _⟩ := h
      exact hf
  have hcmp : RootsComparable r l.target.root C.root := by
    rcases hOld j hj w t o hs ho a hm hwH pre post hds l hlm hfast with hls | hcmp
    · obtain ⟨b, jb, hb, hbz, hCb, hbA⟩ := lineVotedBy_iff.mp hVoted
      have hn : j + 1 ≤ r.2.events.length := hj.trans_le hk
      exact rootsComparable_of_common_ballot hcoh
        (highCarry_of_drained hv hnc hD hF hK l (j + 1) hl hn
          ((cutTime_le hv hj hk).trans hkz) b jb hb hbz (by omega)) hbA
    · exact hcmp
  have hXh : X ∈ FGProjection.RunCuts.HeldBlocks r :=
    FGProjection.RunCuts.mem_heldBlocks.mpr ⟨z', i, hX⟩
  have hYh : Y ∈ FGProjection.RunCuts.HeldBlocks r :=
    FGProjection.RunCuts.mem_heldBlocks.mpr ⟨z', i, hY⟩
  obtain rfl : T = X := hcoh.1 hT hXh (hTr.trans hXr.symm)
  rcases comparable_of_anc_comparable hcoh.1 hTL (rootsComparable_iff.mp hcmp L hL hLr Y hYh hYr)
    with h | h
  · exact Or.inl (store_anc_of_held_anc hcoh h hY)
  · exact Or.inr (store_anc_of_held_anc hcoh h hX)

/-- The locks before a tick's attest duty have slot at most the tick's slot (as PostReset's
`tickPre_lock_slot`). -/
private theorem tickPre_lock_slot' (hv : (epbsSystem ep V).Valid r) {w : V} {j : Nat} {t : Time}
    (he : r.2.events[j]? = some (.tick w t)) (hw : r.1.awake w t = true) {pre post : List Duty}
    (hds : (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ post) {l : Lock}
    (hl : l ∈ (Family.tickPre r w j t pre).1.st.node.ac.locks) :
    l.slot ≤ (t / (4 * r.1.ΔAC)).toNat := by
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hevj : r.2.events[j] = .tick w t :=
    Option.some.inj ((List.getElem?_eq_getElem hjl).symm.trans he)
  have h0 : 0 ≤ t := by
    have h := (show r.2.ExecutionValid from hv).in_horizon _ (List.getElem_mem hjl)
    rw [hevj] at h
    exact h.1
  set c := (t / (4 * r.1.ΔAC)).toNat with hc
  have hd : (0 : Int) < 4 * r.1.ΔAC := Int.mul_pos (by decide) r.1.ΔAC_pos
  have hts : t < 4 * r.1.ΔAC * (c + 1 : Nat) := by
    have h1 := Int.lt_ediv_add_one_mul_self t hd
    have hq0 : 0 ≤ t / (4 * r.1.ΔAC) := Int.ediv_nonneg h0 hd.le
    have hcq : ((c : Nat) : Int) = t / (4 * r.1.ΔAC) := Int.toNat_of_nonneg hq0
    push_cast
    rw [hcq]
    linarith
  have hT : ∀ k < j, ∀ ev, r.2.events[k]? = some ev → ev.node = w → ev.phase ≠ 0 →
      ev.time < 4 * r.1.ΔAC * (c + 1 : Nat) := by
    intro k hk ev hke _ _
    have hkl : k < r.2.events.length := hk.trans hjl
    have hsort := List.pairwise_iff_getElem.mp (show r.2.ExecutionValid from hv).sorted k j hkl
      hjl hk
    rw [Option.some.inj ((List.getElem?_eq_getElem hkl).symm.trans hke), hevj] at hsort
    rcases hsort with hlt | ⟨heq, -⟩
    · exact lt_trans hlt hts
    · exact heq ▸ hts
  have hLS := (Family.nodeStepOn_tickPre r (Family.lockSlot_lift _ c).toStep w he hw hts
    (pre := pre) (post := post) hds (Family.lockSlot_atCut r hv w hjl.le c hT)).1
  exact ((AC.lockSlot_iff.mp hLS).2 l hl).1

/-- **Named residual: the fast locks at an attest tick in the first `Δ` of `C`'s slot.** As
`EarlyAttestLocksOld`, for the releasing ticks before cut `k` at a time in
`[ts(C.slot), ts(C.slot) + Δ)`, given an honest ballot of `C`'s slot targeting `C`. Attestations
are released at public times `Δ ∣ t`, so this is the tick at `ts(C.slot)` itself. There the
attester's pool holds no ballot of `C`'s slot but its own (early ballots are dropped as future
slot, and deliveries at `ts` come after ticks), so a fast lock of `C`'s slot forces a one-seat
committee, and the lock is below the ballot for `C`. -/
def SlotStartAttestLocks (r : (epbsSystem ep V).Run) (C : Beacon (Fintype.card V)) (k : Nat) :
    Prop :=
  (∃ b jb, EmittedAt r b jb ∧ b.slot = C.slot ∧
    r.2.point.HonestAt (r.2.key b.signer) r.2.horizon ∧ b.target.root = C.root) →
  ∀ j < k, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
    ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) →
    r.2.point.HonestAt w r.2.horizon → 4 * r.1.ΔAC * (C.slot : Int) ≤ t →
    t < 4 * r.1.ΔAC * (C.slot : Int) + r.1.ΔAC →
    ∀ pre post, (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ .attest :: post →
    ∀ l ∈ (Family.tickPre r w j t pre).1.st.node.ac.locks, l.fast = true →
      l.slot < C.slot ∨ RootsComparable r l.target.root C.root

theorem slotStartAttestLocks_iff {C : Beacon (Fintype.card V)} {k : Nat} :
    SlotStartAttestLocks r C k ↔
    ((∃ b jb, EmittedAt r b jb ∧ b.slot = C.slot ∧
      r.2.point.HonestAt (r.2.key b.signer) r.2.horizon ∧ b.target.root = C.root) →
    ∀ j < k, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
      ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) →
      r.2.point.HonestAt w r.2.horizon → 4 * r.1.ΔAC * (C.slot : Int) ≤ t →
      t < 4 * r.1.ΔAC * (C.slot : Int) + r.1.ΔAC →
      ∀ pre post, (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ .attest :: post →
      ∀ l ∈ (Family.tickPre r w j t pre).1.st.node.ac.locks, l.fast = true →
        l.slot < C.slot ∨ RootsComparable r l.target.root C.root) :=
  Iff.rfl

/-- **`EarlyAttestLocksOld` from the slot-start residual.** A releasing tick before `C`'s slot
starts has every lock of slot at most the tick's slot, below `C`'s (`tickPre_lock_slot'`); from
the slot start, for a cut `k` before the slot's HEAD deadline, `SlotStartAttestLocks`. -/
theorem earlyAttestLocksOld_of_slotStart (hv : (epbsSystem ep V).Valid r)
    {C : Beacon (Fintype.card V)} {k : Nat} (hS : SlotStartAttestLocks r C k)
    (hCb : ∃ b jb, EmittedAt r b jb ∧ b.slot = C.slot ∧
      r.2.point.HonestAt (r.2.key b.signer) r.2.horizon ∧ b.target.root = C.root)
    (hk : k ≤ r.2.events.length) (hkt : r.2.cutTime k < 4 * r.1.ΔAC * (C.slot : Int) + r.1.ΔAC) :
    EarlyAttestLocksOld r C k := by
  intro j hj w t o hs ho a hm hwH pre post hds l hl hf
  by_cases ht : 4 * r.1.ΔAC * (C.slot : Int) ≤ t
  · obtain ⟨he, -, -, -⟩ := FGProjection.RunCuts.released_fg_attest r.2 hs ho hm
    have htj : r.2.cutTime (j + 1) = t := by simp only [Model.Run.cutTime, he]; rfl
    have hlt : t < 4 * r.1.ΔAC * (C.slot : Int) + r.1.ΔAC :=
      lt_of_le_of_lt (htj ▸ cutTime_le hv hj hk) hkt
    exact hS hCb j hj w t o hs ho a hm hwH ht hlt pre post hds l hl hf
  · left
    obtain ⟨he, -, haw, -⟩ := FGProjection.RunCuts.released_fg_attest r.2 hs ho hm
    have hsl := tickPre_lock_slot' hv he haw hds hl
    have hd : (0 : Int) < 4 * r.1.ΔAC := Int.mul_pos (by decide) r.1.ΔAC_pos
    have hlt : t / (4 * r.1.ΔAC) < (C.slot : Int) := by
      rw [Int.ediv_lt_iff_lt_mul hd]; linarith
    have h1 : ((t / (4 * r.1.ΔAC)).toNat : Int) < (C.slot : Int) := by
      have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
      have ht0 : 0 ≤ t := by
        have h := (show r.2.ExecutionValid from hv).in_horizon _ (List.getElem_mem hjl)
        rw [show r.2.events[j] = .tick w t from
          Option.some.inj ((List.getElem?_eq_getElem hjl).symm.trans he)] at h
        exact h.1
      rw [Int.toNat_of_nonneg (Int.ediv_nonneg ht0 hd.le)]; exact hlt
    have h2 : (l.slot : Int) ≤ ((t / (4 * r.1.ΔAC)).toNat : Int) := by exact_mod_cast hsl
    exact_mod_cast lt_of_le_of_lt h2 h1

end Consensus.EpbsGoldilocks

end
