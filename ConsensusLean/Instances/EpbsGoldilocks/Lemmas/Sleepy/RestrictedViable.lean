module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Run
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Restricted FG viability at a sleepy cast

At an honest cast, a candidate `P` of the cast store whose line above the finalized tip lies in
the frozen voter set `S` has a frozen viable descendant `W`, and every frame block on `P`'s line
is in the frame's viable tree restricted to `S`. Only the high honest rows matter: fewer than an
FG quorum are faulty at the horizon (`sleepy_faults_half`), so each left entry of positive height
has an honest row on its root (`cast_left_entry_row`), and the row premise puts that entry below
`P` or below a frozen descendant of `P` (`castWalkDomain` with `H = 0`). There is no height-zero
branch: every store block has positive height, `hj < h` (`ProtocolBlocks.hj_lt_h`). -/

public section

namespace Consensus.EpbsGoldilocks

open FGProjection.RunCuts Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Call-time FG viability.** A block of the replay frame compatible with all
confirmation events strictly before the call's event has a viable descendant in
that frame. The post-event cut supplies provenance for stored rows, not their
viability. Pairwise agreement of the confirmation events is not needed. -/
theorem anchoredCallFrames_of_sleepy (sleepy : SleepyRun r) {y : V} {j : Nat}
    (hj : HonestCut r y (j + 1)) (p : Nat) :
    let st := fgBeforeCall r y j p
    let Φ := st.toFrame
    ∀ B ∈ Φ.tree, (∀ x, EventWithin r j x → CompatibleNodes r ⟨B.root, .pending⟩ x) →
      B ∈ Φ.viableTree Φ.tree := by
  intro st Φ B hB hP
  obtain ⟨hBt, hFB⟩ : B ∈ st.tree ∧ st.Anc st.F B := hB
  have hv := sleepy.1.1
  have hr := reachable_fgBeforeCall (r := r) y j p
  have hhi := (fgBeforeCall_tree_bounds (r := r) y j p).2
  have hHon : st.tree ⊆ HonestBlocks r := fun _ h => honestBlocks_of_cut hv hj (hhi h)
  have hHeld : st.tree ⊆ HeldBlocks r := fun _ h => honestBlocks_subset_held (hHon h)
  have hcoh := heldBlocks_coherent hv sleepy.1.2
  have hg := genesis_le_store hv hj (hhi hBt)
  let H : Set (Fin (Fintype.card V)) := {i | r.2.point.HonestAt (r.2.key i) r.2.horizon}
  have hq : Hᶜ.ncard < (Family.params (Reads.atCut r y j)).toParams.fg.q := by
    have he : Hᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
      ext i
      simp [H, EnvPoint.HonestAt]
    rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective, Set.ncard_coe_finset]
    · have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
      have h0 := laws.cutTime_zero ▸ (laws.cutTime_mono 0 (j + 1) (Nat.zero_le _) hj.1).trans
        (laws.cutTime_le_horizon (j + 1) hj.1)
      have := sleepy_faults_half sleepy h0
      change r.2.point.faultCount r.2.horizon < (2 * Fintype.card V + 2) / 3
      omega
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  obtain ⟨_, hFB', W, _, hW, hBW⟩ := ProtocolBlocks.mem_viableTree_of_line hr hq 0 (Pb := B)
    (fun Y hY row hrow hrowH _ E hE hEr => by
      obtain ⟨i, hi, t, o, hs, ho, hm⟩ := held_att_released_before hv
        (Fintype.card_pos_iff.mpr ⟨y⟩) (hhi hY) hrow hrowH
      have hcmp := rootsComparable_of_nodesComparable hv sleepy.1.2 ⟨B, hHon hBt, rfl⟩
        ⟨E, hHon hE, hEr⟩ (nodesComparable_iff.mpr
          (compatible_of_attestation_before_cast sleepy.1 hP hg hs ho hm hi hrowH))
      rcases rootsComparable_iff.mp hcmp B (hHeld hBt) rfl E (hHeld hE) hEr with h | h
      · exact Or.inr (storeAnc_of_held_anc hcoh hr hHeld h hE)
      · exact Or.inl (storeAnc_of_held_anc hcoh hr hHeld h hBt))
    hBt hFB .refl (Goldilocks.Store.entry_input hr B.root).1
  exact ⟨⟨hBt, hFB⟩, hFB', W, ⟨hW.1, hW.2.1⟩, hW, hBW⟩

/-- **Restricted FG viability of a candidate's line at a sleepy cast.** At an honest cast whose
frame is the erased cast store `st`, a candidate `P` above the finalized tip, whose line is in
the frozen set `S` (`hLine`), has a frozen viable descendant `W` in `S`, provided every honest
row of positive height whose target entry is not below `P` names a target below a frozen
descendant of `P` satisfying `good` (`hRow`; `good P` holds), the witness satisfies `good`;
and every frame block on `P`'s line is in the viable tree restricted to `S`. The horizon fault bound
gives the honest rows (`cast_left_entry_row`). -/
theorem sleepy_restricted_viable_line (sleepy : SleepyRun r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    {st : Goldilocks.Store (Family.params (Reads.atCut r v (j + 1))).toParams
      (Header (Fintype.card V))}
    (hr : st.Reachable (epbsAC (Family.params (Reads.atCut r v (j + 1)))).genesisPayload)
    (hf : q.frame = eraseFrame st.toFrame)
    {P : Beacon (Fintype.card V)} (hP : P ∈ st.tree) (hFP : st.Anc st.F P)
    {good : Beacon (Fintype.card V) → Prop} (hGood : good P)
    {S : Set (Beacon (Fintype.card V))}
    (hLine : ∀ B ∈ st.tree, st.Anc st.F B → st.Anc B P → eraseBlock B ∈ S)
    (hRow : ∀ Y ∈ st.tree, ∀ att ∈ Y.fgPayload,
      r.2.point.HonestAt (r.2.key att.val) r.2.horizon → 0 < att.h →
      ∀ E ∈ st.tree, E.root = att.T → ¬ st.Anc E P →
        ∃ W ∈ st.tree, eraseBlock W ∈ S ∧ good W ∧ st.Anc P W ∧ st.Anc E W) :
    ∃ W ∈ st.tree, eraseBlock W ∈ S ∧ good W ∧ st.Anc P W ∧
      eraseBlock W ∈ q.frame.viableHeads ∧
      ∀ B ∈ q.frame.tree, q.frame.Anc q.frame.F B →
        q.frame.Anc B (eraseBlock P) → B ∈ q.frame.viableTree S := by
  have hv := sleepy.1.1
  -- fewer than an FG quorum are faulty at the horizon
  let Hs : Set (Fin (Fintype.card V)) := {x | r.2.point.HonestAt (r.2.key x) r.2.horizon}
  have hq' : Hsᶜ.ncard < (Family.params (Reads.atCut r v (j + 1))).toParams.fg.q := by
    have he : Hsᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
      ext x
      simp [Hs, EnvPoint.HonestAt]
    have hc : Hsᶜ.ncard = r.2.point.faultCount r.2.horizon := by
      rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective,
        Set.ncard_coe_finset]
      · rfl
      · rw [r.2.key.surjective.range_eq]
        exact Set.subset_univ _
    obtain ⟨ev, hev, -⟩ := cast_event r hv hq ha
    have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
    have h0 : 0 ≤ r.2.horizon := by
      have hlaws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
      have h1 : r.2.cutTime 0 ≤ r.2.cutTime (j + 1) := hlaws.cutTime_mono 0 (j + 1) (by omega) hjl
      have h2 : r.2.cutTime (j + 1) ≤ r.2.horizon := hlaws.cutTime_le_horizon (j + 1) hjl
      exact (show (0 : Time) ≤ r.2.cutTime 0 from le_refl 0).trans (h1.trans h2)
    have hf2 := sleepy_faults_half sleepy h0
    rw [hc]
    change r.2.point.faultCount r.2.horizon < (2 * Fintype.card V + 2) / 3
    omega
  have hPh : 0 + 1 ≤ (st.σ P.root).h := by
    have := ProtocolBlocks.hj_lt_h hr hP
    omega
  obtain ⟨W, hW, hWS, hgW, hPW, hWv⟩ := castWalkDomain hr hP hFP (hLine P hP hFP .refl) hPh
    hGood fun E hE C hC hET hEh hEC hlt => by
      obtain ⟨Y, hY, att, hatt, hattH, hah, haT⟩ := cast_left_entry_row hr hq' hC hET hEh hEC hlt
      by_cases hEP : st.Anc E P
      · exact Or.inl hEP
      · exact Or.inr (hRow Y hY att hatt hattH (by omega) E hE haT.symm hEP)
  refine ⟨W, hW, hWS, hgW, hPW, hf ▸ hWv, ?_⟩
  rw [hf]
  exact cast_frozen_line hr hP hFP hPW hWS hWv hLine

end Consensus.EpbsGoldilocks

end
