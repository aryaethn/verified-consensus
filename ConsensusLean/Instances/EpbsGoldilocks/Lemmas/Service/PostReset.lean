module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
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
signer (`attSourcedByLock_high`); above the reset height that lock is a high joint lock
(`HighSourceFloor`). So the entry one height below a held block of height at least
`resetHeight + 2` lies, among the honest blocks, below the target of an honest high fast lock
held no later than the store's cut (`postReset_entry_lock`). -/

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

/-- **The entry below a high held block rests on an honest high fast lock.** In the store of any
node at any cut `i`, let `W` be a block of height at least `resetHeight + 2` and `X` the
self-entry one height below it on `W`'s chain. Then an honest high joint lock `l`, held at a cut
`n ≤ i`, has its target above `X` among the honest blocks. -/
theorem postReset_entry_lock (hclean : CleanRun r)
    (hfault : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V) {g : Time}
    (hRC : resetCut r g ≤ r.2.horizon) (hfloor : HighSourceFloor r g)
    (y : V) (i : Nat) :
    let st := (Reads.atCut r y i).node.fg
    ∀ W ∈ st.tree, resetHeight r g + 2 ≤ (st.σ W.root).h →
    ∀ X ∈ st.tree, st.Anc X W → (st.σ X.root).h + 1 = (st.σ W.root).h →
      (st.σ X.root).Th = X.root →
      ∃ l n, n ≤ i ∧ HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n ∧
        ∃ Xh ∈ HonestBlocks r, Xh.root = X.root ∧
          ∃ L ∈ HonestBlocks r, L.root = l.target.root ∧ Goldilocks.Anc (HonestBlocks r) Xh L := by
  intro st W hW hWh X hX hXW hXh hXT
  have hv := hclean.1
  have hnc := hclean.2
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
    ProtocolBlocks.entry_att_of_lt hr hq hW (st.σ X.root).h (by change 1 ≤ (st.σ X.root).h; omega)
      (by change (st.σ X.root).h < (st.σ W.root).h; omega)
  have hZT : (st.σ Z.root).Th = X.root := by
    have hcoh := (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.1
    rcases Goldilocks.Anc.total hcoh hZW hXW with h | h
    · exact (Goldilocks.Healing.Th_eq_of_anc hr h hZh.symm).symm.trans hXT
    · exact (Goldilocks.Healing.Th_eq_of_anc hr h hZh).trans hXT
  -- its release, and the high lock of its source
  obtain ⟨j, hj, t, o, hs, ho, hom⟩ :=
    held_att_released hv (Fintype.card_pos_iff.mpr ⟨y⟩) hY ha haH
  obtain ⟨l, hl, T, hT, hTr, L, hL, hLr, hTL⟩ :=
    attSourcedByLock_iff.mp (attSourcedByLock_high hv hnc hRC hfloor) j _ t o hs ho haH a hom
      (by omega)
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
  refine ⟨l, j + 1, by omega, hl, T, honest_of_cut hv hk hxk hTk, hTr.trans (haT.trans hZT),
    L, honest_of_cut hv hk hxk hLh, hLr,
    Goldilocks.Anc.mono (fun _ h => honest_of_cut hv hk hxk h) hTLk⟩

end Consensus.EpbsGoldilocks

end
