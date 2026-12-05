module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier

/-! # Honest attestation targets on a FULL candidate's line

`honestTargetsFull_of_lines`: the node-level line hypothesis `hCst` of `status_domain_substore_slot`
and `full_domain_at_read` (Healthy/FullDomain), for `⟨b, FULL⟩`. When every high lock's target
block before cut `k` is at or below `b`, or above a FULL-binding child of `b`, every honest
attestation target above the reset height is too (it is below such a lock target,
`AttSourcedByLock`). The FULL analogue of `honestTargetsOnLineBefore_of_lines`. -/

public section

namespace Consensus.EpbsGoldilocks

open FGProjection.RunCuts

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

omit [DecidableEq V] in
/-- An ancestor of a child of `b` is the child or an ancestor of `b`. -/
private theorem anc_child_cases {S : Set (Beacon (Fintype.card V))}
    (hS : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) S) {b C T : Beacon (Fintype.card V)}
    (hb : b ∈ S) (hCb : C.parent = some b.root) (h : Goldilocks.Anc S T C) :
    T = C ∨ Goldilocks.Anc S T b := by
  rcases h.cases_tail with rfl | ⟨Y, hTY, hY, -, hp⟩
  · exact Or.inl rfl
  · right
    obtain rfl : Y = b := hS hY hb (Option.some.inj (hp.symm.trans hCb))
    exact hTY

/-- **Honest targets are on `⟨b, FULL⟩`'s line before cut `k`** when every high lock's target
block before `k` is at or below `b`, or above a FULL-binding child of `b`. -/
theorem honestTargetsFull_of_lines (hcoh : Goldilocks.Coherent (HeldBlocks r))
    {Q : Lock → Nat → Prop} {H : Nat} (hA : AttSourcedByLock r Q H)
    {b : Beacon (Fintype.card V)} (hb : b ∈ HeldBlocks r) {k : Nat}
    (hlines : ∀ l n, n ≤ k → Q l n → ∀ L ∈ HeldBlocks r, L.root = l.target.root →
      Goldilocks.Anc (HeldBlocks r) L b ∨
        ∃ C ∈ HeldBlocks r, ChildBinds b C .full ∧ Goldilocks.Anc (HeldBlocks r) C L) :
    ∀ j < k, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
      r.2.point.HonestAt w r.2.horizon →
      ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → H < a.h →
        ∀ z i, i ≤ r.2.events.length → let st := (Reads.atCut r z i).node.fg
          ∀ X ∈ st.tree, X.root = a.T → b ∈ st.tree →
            st.Anc X b ∨ ∃ C ∈ st.tree, ChildBinds b C .full ∧ st.Anc C X := by
  intro j hj w t o hs ho hw a hm hH z i _ st X hX hXr hbst
  obtain ⟨l, hl, T, hT, hTr, L, hL, hLr, hTL⟩ := attSourcedByLock_iff.mp hA j w t o hs ho hw a hm hH
  have hXh : X ∈ HeldBlocks r := mem_heldBlocks.mpr ⟨z, i, hX⟩
  obtain rfl : T = X := hcoh.1 hT hXh (hTr.trans hXr.symm)
  rcases hlines l (j + 1) hj hl L hL hLr with hLb | ⟨C, hC, hbind, hCL⟩
  · exact Or.inl (store_anc_of_held_anc hcoh (hTL.trans hLb) hbst)
  · rcases comparable_of_anc_comparable hcoh.1 hTL (Or.inr hCL) with hTC | hCT
    · rcases anc_child_cases hcoh.1 hb hbind.1 hTC with rfl | hTb
      · exact Or.inr ⟨T, hX, hbind, .refl⟩
      · exact Or.inl (store_anc_of_held_anc hcoh hTb hbst)
    · have hCX := store_anc_of_held_anc hcoh hCT hX
      have hCst : C ∈ st.tree := by
        rcases hCX.cases_head with rfl | ⟨Y, hY, -⟩
        · exact hX
        · exact hY.1
      exact Or.inr ⟨C, hCst, hbind, hCX⟩

end Consensus.EpbsGoldilocks

end
