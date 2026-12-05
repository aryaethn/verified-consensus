module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.FGLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.NoEarlyCopyRun
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.Lemmas.Model.Laws

public section

/-! # Post-reset FG heights rest on honest high fast locks

Above the reset height, a held chain leaves a height only with a quorum of rows naming that
height's entry, one of them honest (`ProtocolBlocks.entry_att_of_lt`). An honest row names its
signer's source entry, which `ac_to_fg` takes below the target of a live fast lock of the
signer (`highLock_of_release`), written no later than the release's slot (`LockSlot`); above
the reset height that lock is a high joint lock (`highSourceFloor_of`). So the entry one height
below a held block of height at least `resetHeight + 2` lies, among the honest blocks, below
the target of an honest high fast lock released no later than the store's cut
(`postReset_entry_lock`). -/

namespace Consensus.EpbsGoldilocks

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- A block in the store of a node honest at a cut is an honest block. -/
private theorem honest_of_cut (hv : (epbsSystem ep V).Valid r) {v : V} {i : Nat}
    (hi : i ≤ r.2.events.length) (hvi : r.2.point.HonestAt v (r.2.cutTime i))
    {B : Beacon (Fintype.card V)} (hB : B ∈ (Reads.atCut r v i).node.fg.tree) :
    B ∈ HonestBlocks r := by
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  refine ⟨v, i, r.2.cutTime i, hi, hl.cutTime_mono 0 i (Nat.zero_le i) hi, fun j hj => ?_,
    hvi, hB⟩
  exact hl.cutTime_mono (j + 1) i (Nat.succ_le_of_lt hj) hi

/-- The locks before a tick's attest duty have slot at most the tick's slot (the `LockSlot`
invariant at the duty prefix). -/
private theorem tickPre_lock_slot (hv : (epbsSystem ep V).Valid r) {w : V} {j : Nat} {t : Time}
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

/-- **The entry below a high held block rests on an honest high fast lock** (`PostResetCoherent`,
with the lock bounded by its release). In the store of any node at any cut `i`, let `W` be a
block of height at least `resetHeight + 2` and `X` the self-entry one height below it on `W`'s
chain. Then a high joint lock `l`, written no later than the slot of its holder's release at a
cut `n ≤ i`, has its target above `X` among the honest blocks. -/
theorem postReset_entry_lock (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3)) :
    ∀ y i, i ≤ r.2.events.length → 4 * r.1.ΔAC * ((u + 1 : Nat) : Int) ≤ r.2.cutTime i →
      r.2.cutTime i ≤ z → r.2.point.HonestAt y (r.2.cutTime i) →
      let st := (Reads.atCut r y i).node.fg
      ∀ W ∈ st.tree, resetHeight r g + 2 ≤ (st.σ W.root).h →
      ∀ X ∈ st.tree, st.Anc X W → (st.σ X.root).h + 1 = (st.σ W.root).h →
        (st.σ X.root).Th = X.root →
        ∃ l n, n ≤ i ∧ HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n ∧
          l.slot ≤ (r.2.cutTime n / (4 * r.1.ΔAC)).toNat ∧
          ∃ Xh ∈ HonestBlocks r, Xh.root = X.root ∧
            ∃ L ∈ HonestBlocks r, L.root = l.target.root ∧
              Goldilocks.Anc (HonestBlocks r) Xh L := by
  intro y i _ _ _ _ st W hW hWh X hX hXW hXh hXT
  have hRC := resetCut_le_horizon hD
  have hfloor := highSourceFloor_of hv hnc hD hF
  have hfault : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V :=
    hD.2.2.1.2.1.1
  -- fewer than `q` validators are faulty at the horizon
  let Hs : Set (Fin (Fintype.card V)) := {x | r.2.point.HonestAt (r.2.key x) r.2.horizon}
  have hq : Hsᶜ.ncard < (Family.params (Reads.atCut r y i)).toParams.fg.q := by
    have he : Hsᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
      ext x
      simp [Hs, EnvPoint.HonestAt]
    have hc : Hsᶜ.ncard = r.2.point.faultCount r.2.horizon := by
      rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective,
        Set.ncard_coe_finset]
      · rfl
      · rw [r.2.key.surjective.range_eq]
        exact Set.subset_univ _
    have hf' : 3 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
      exact_mod_cast (show (3 : ℚ) * r.2.point.faultCount r.2.horizon < Fintype.card V by
        linarith only [hfault])
    rw [hc]
    change r.2.point.faultCount r.2.horizon < (2 * Fintype.card V + 2) / 3
    omega
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
  -- an honest row of `X`'s height naming `X`
  obtain ⟨Z, -, hZW, hZh, Y, hY, a, ha, haH, hah, haT⟩ :=
    ProtocolBlocks.entry_att_of_lt hr hq hW (st.σ X.root).h (by omega)
      (by change (st.σ X.root).h < (st.σ W.root).h; omega)
  have hZT : (st.σ Z.root).Th = X.root := by
    have hcoh := (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.1
    rcases Goldilocks.Anc.total hcoh hZW hXW with h | h
    · exact (Goldilocks.Healing.Th_eq_of_anc hr h hZh.symm).symm.trans hXT
    · exact (Goldilocks.Healing.Th_eq_of_anc hr h hZh).trans hXT
  -- its release, and the high lock of its source
  obtain ⟨j, hj, t, o, hs, ho, hom⟩ :=
    held_att_released hv (Fintype.card_pos_iff.mpr ⟨y⟩) hY ha haH
  obtain ⟨pre, post, hds, he, hw, l, hlk, hl, T, hT, hTr, L, hL, hLr, hTL⟩ :=
    highLock_of_release hv hnc hfloor hs ho hom (by omega) fun he hft => haH
      (r.2.point.faultyAt_mono (max_le hRC (by
        have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
        have h := (show r.2.ExecutionValid from hv).in_horizon _ (List.getElem_mem hjl)
        rw [show r.2.events[j] = .tick _ t from Option.some.inj
          ((List.getElem?_eq_getElem hjl).symm.trans he)] at h
        exact h.2)) hft)
  have hct : r.2.cutTime (j + 1) = t := by simp only [Model.Run.cutTime, he]; rfl
  -- the lock's target is in an honest store, and so is `T` below it
  obtain ⟨x, k, hk, hxk, Lh, hLh, hLhr, -⟩ := highAt_iff.mp (highLock_iff.mp hl).2
  have hcoh := heldBlocks_coherent hv hnc
  have hheld : ∀ B ∈ (Reads.atCut r x k).node.fg.tree, B ∈ FGProjection.RunCuts.HeldBlocks r :=
    fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨x, k, h⟩
  have hLL : L = Lh := hcoh.1 hL (hheld _ hLh) (hLr.trans hLhr.symm)
  subst hLL
  have hrk := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r x k)).1
  have hTLk := storeAnc_of_held_anc hcoh hrk hheld hTL hLh
  have hTk : T ∈ (Reads.atCut r x k).node.fg.tree := by
    rcases Relation.ReflTransGen.cases_head hTLk with rfl | ⟨Z', hZ', -⟩
    · exact hLh
    · exact hZ'.1
  refine ⟨l, j + 1, by omega, hl, by rw [hct]; exact tickPre_lock_slot hv he hw hds hlk,
    T, honest_of_cut hv hk hxk hTk, hTr.trans (haT.trans hZT),
    L, honest_of_cut hv hk hxk hLh, hLr,
    Goldilocks.Anc.mono (fun _ h => honest_of_cut hv hk hxk h) hTLk⟩

/-- **`PostResetCoherent` with the lock bounded by the store's cut** (`postReset_entry_lock`, as
the release precedes the cut). -/
theorem postReset_entry_lock_cut (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3)) :
    ∀ y i, i ≤ r.2.events.length → 4 * r.1.ΔAC * ((u + 1 : Nat) : Int) ≤ r.2.cutTime i →
      r.2.cutTime i ≤ z → r.2.point.HonestAt y (r.2.cutTime i) →
      let st := (Reads.atCut r y i).node.fg
      ∀ W ∈ st.tree, resetHeight r g + 2 ≤ (st.σ W.root).h →
      ∀ X ∈ st.tree, st.Anc X W → (st.σ X.root).h + 1 = (st.σ W.root).h →
        (st.σ X.root).Th = X.root →
        ∃ l n, n ≤ i ∧ HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n ∧
          l.slot ≤ (r.2.cutTime i / (4 * r.1.ΔAC)).toNat ∧
          ∃ Xh ∈ HonestBlocks r, Xh.root = X.root ∧
            ∃ L ∈ HonestBlocks r, L.root = l.target.root ∧
              Goldilocks.Anc (HonestBlocks r) Xh L := by
  intro y i hi hu hz hy st W hW hWh X hX hXW hXh hXT
  obtain ⟨l, n, hni, hl, hls, rest⟩ :=
    postReset_entry_lock hv hnc hD hF y i hi hu hz hy W hW hWh X hX hXW hXh hXT
  have hl' := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hd : (0 : Int) < 4 * r.1.ΔAC := Int.mul_pos (by decide) r.1.ΔAC_pos
  refine ⟨l, n, hni, hl, hls.trans (Int.toNat_le_toNat (Int.ediv_le_ediv hd
    (hl'.cutTime_mono n i hni hi))), rest⟩

end Consensus.EpbsGoldilocks

end
