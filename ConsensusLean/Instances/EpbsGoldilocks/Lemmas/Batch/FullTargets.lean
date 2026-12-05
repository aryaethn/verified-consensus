module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
import ConsensusLean.Lemmas.Tactic.Linarith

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

omit [DecidableEq V] in
/-- A block below a block on `⟨b, FULL⟩`'s line is on it too. -/
private theorem fullLine_of_anc {S : Set (Beacon (Fintype.card V))}
    (hS : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) S) {b R T : Beacon (Fintype.card V)}
    (hb : b ∈ S) (hRT : Goldilocks.Anc S R T)
    (hT : Goldilocks.Anc S T b ∨ ∃ C ∈ S, ChildBinds b C .full ∧ Goldilocks.Anc S C T) :
    Goldilocks.Anc S R b ∨ ∃ C ∈ S, ChildBinds b C .full ∧ Goldilocks.Anc S C R := by
  rcases hT with hTb | ⟨C, hC, hbind, hCT⟩
  · exact Or.inl (hRT.trans hTb)
  · rcases comparable_of_anc_comparable hS hRT (Or.inr hCT) with hRC | hCR
    · rcases anc_child_cases hS hb hbind.1 hRC with rfl | hRb
      · exact Or.inr ⟨R, hC, hbind, .refl⟩
      · exact Or.inl hRb
    · exact Or.inr ⟨C, hC, hbind, hCR⟩

/-- **A high joint lock's target is on `⟨b, FULL⟩`'s line, from the ballots after `b`'s slot.**
`rootsComparable_high_next` at node level: a lock of a slot after `b`'s is below its counted
ballot, kept on the line (`hkept`); an older lock is carried by a later ballot on the line
(`hVoted`, `highCarry_of_drained`). -/
theorem highLock_fullLine (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {b : Beacon (Fintype.card V)} (hb : b ∈ HonestBlocks r)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    (hVoted : ∃ a j, EmittedAt r a j ∧ r.2.cutTime (j + 1) ≤ z ∧ b.slot + 1 ≤ a.slot ∧
      ∀ T ∈ HonestBlocks r, T.root = a.target.root →
        ∃ C ∈ HonestBlocks r, ChildBinds b C .full ∧ Goldilocks.Anc (HonestBlocks r) C T)
    {l : Lock} {n : Nat}
    (hl : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n)
    (hn : n ≤ r.2.events.length) (hnz : r.2.cutTime n ≤ z)
    (hkept : ∀ c jc, EmittedAt r c jc → r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
      jc < n → b.slot + 1 ≤ c.slot →
      ∀ T ∈ HonestBlocks r, T.root = c.target.root →
        Goldilocks.Anc (HonestBlocks r) T b ∨
          ∃ C ∈ HonestBlocks r, ChildBinds b C .full ∧ Goldilocks.Anc (HonestBlocks r) C T) :
    ∀ L ∈ HonestBlocks r, L.root = l.target.root →
      Goldilocks.Anc (HonestBlocks r) L b ∨
        ∃ C ∈ HonestBlocks r, ChildBinds b C .full ∧ Goldilocks.Anc (HonestBlocks r) C L := by
  intro L hL hLr
  have hcoh := heldBlocks_coherent hv hnc
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  obtain ⟨c, jc, hjc, hc, hcs, hcl, hcH⟩ := countedBallot_joint hv hF (highLock_iff.mp hl).1
  by_cases hs : b.slot + 1 ≤ l.slot
  · obtain ⟨R, hR, hRr, T, hT, hTr, hRT⟩ := ballotAbove_iff.mp hcl
    obtain rfl : R = L := hinj hR hL (hRr.trans hLr.symm)
    exact fullLine_of_anc hinj hb hRT (hkept c jc hc hcH hjc (hcs ▸ hs) T hT hTr)
  · obtain ⟨a, ja, ha, haz, haP, haA⟩ := hVoted
    obtain ⟨R, hR, hRr, T, hT, hTr, hRT⟩ := ballotAbove_iff.mp
      (highCarry_of_drained hv hnc hD hF hK l n hl hn hnz a ja ha haz (by omega))
    obtain rfl : R = L := hinj hR hL (hRr.trans hLr.symm)
    exact fullLine_of_anc hinj hb hRT (Or.inr (haA T hT hTr))

end Consensus.EpbsGoldilocks

end
