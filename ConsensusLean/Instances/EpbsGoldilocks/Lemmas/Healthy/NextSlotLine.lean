module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.FGLine
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant

/-! # Honest next-slot ballots are on the candidate's line (V2 consumer form)

G4(b) conjunct 1 at slot `s + 1`: under the Healthy batch premise for the candidate
`⟨b, PENDING⟩`, the FG drain to `ts(s) + 6Δ` and an honest proposal of `b`, every slot-`(s+1)`
HEAD ballot emitted by a seat honest at the horizon names a node comparable with `⟨b, PENDING⟩`
in the honest refined tree.

The FG side of the proof is the voter's walk domain at the cast: (H1) `LineAboveReset` and (H2)
`HighEntriesBelow` for `W = b` at the voter's store (`AC.highEntriesBelow_of_slots`, with the
comparability of high left entries from the honest targets on `b`'s line), then
`AC.tryHead_target_extends_of_reset`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Honest slot-`(s+1)` ballots are comparable with the candidate** (V2, consumer form). -/
theorem nextSlotBallot_comparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {b : Beacon (Fintype.card V)} {s den : Nat}
    {full : Option (Beacon (Fintype.card V))} (hs : b.slot = s)
    (hB : HealthyBatch ep r s den ⟨b.root, .pending⟩ full)
    (hD : FGDrained ep r s (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)) {i : Nat} (hP : Proposed ep r i b)
    (hPh : r.2.point.HonestAt (r.2.key b.proposer) (4 * r.1.ΔAC * s + r.1.ΔAC))
    (hb : b ∈ HonestBlocks r) (hH : 4 * r.1.ΔAC * (s + 1) + 2 * r.1.ΔAC ≤ r.2.horizon) :
    ∀ a j, EmittedAt r a j → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      a.slot = s + 1 → NodesComparable r ⟨b.root, .pending⟩ a.target := by
  sorry

/-- **(H1) and (H2) for the candidate at a store bounded by a cut store** (per-cast V2, `W = b`).
The store `st` (the voter's store at an in-event cast) is a reachable, bound subtree of the
voter's store at cut `k`, ancestry-closed in it and agreeing on `b`'s state. With the honest
targets above the reset height on `b`'s line before `k` (`honestTargetsOnLine_of_drained`), `b`'s
state above the reset height (H1, a named input) and the cut store's slots at most
`b.slot + 1`, both reset obligations of `AC.tryHead_target_extends_of_reset` hold at `st`. -/
theorem castStore_lineReset (hv : (epbsSystem ep V).Valid r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {b : Beacon (Fintype.card V)} {v : V} {k : Nat}
    (hk : k ≤ r.2.events.length) (hT : HonestTargetsOnLineBefore r (resetHeight r g) b k)
    (hHigh : resetHeight r g + 1 ≤ ((Reads.atCut r v k).node.fg.σ b.root).h)
    (hcut : ∀ B ∈ (Reads.atCut r v k).node.fg.tree, B.slot ≤ b.slot + 1)
    {st : Goldilocks.Store (Family.params (Reads.atCut r v k)).toParams
      (Header (Fintype.card V))} {acp₀ : Header (Fintype.card V)}
    (hr : st.Reachable acp₀) (hB : BoundTree st.tree)
    (hsub : st.tree ⊆ (Reads.atCut r v k).node.fg.tree)
    (hanc : ∀ X ∈ st.tree, ∀ Y ∈ st.tree, (Reads.atCut r v k).node.fg.Anc X Y → st.Anc X Y)
    (hσ : st.σ b.root = (Reads.atCut r v k).node.fg.σ b.root) (hb : b ∈ st.tree) :
    Goldilocks.Store.Growing.LineAboveReset st (resetHeight r g) b ∧
      Goldilocks.Store.Growing.HighEntriesBelow st (resetHeight r g) b := by
  -- fewer than `q` validators are faulty at the horizon
  let Hs : Set (Fin (Fintype.card V)) := {x | r.2.point.HonestAt (r.2.key x) r.2.horizon}
  have hq : Hsᶜ.ncard < (Family.params (Reads.atCut r v k)).toParams.fg.q := by
    have he : Hsᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
      ext x
      simp [Hs, EnvPoint.HonestAt]
    have hc : Hsᶜ.ncard = r.2.point.faultCount r.2.horizon := by
      rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective,
        Set.ncard_coe_finset]
      · rfl
      · rw [r.2.key.surjective.range_eq]
        exact Set.subset_univ _
    have hf : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V :=
      hD.2.2.1.2.1.1
    have hf' : 3 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
      exact_mod_cast (show (3 : ℚ) * r.2.point.faultCount r.2.horizon < Fintype.card V by
        linarith only [hf])
    rw [hc]
    change r.2.point.faultCount r.2.horizon < (2 * Fintype.card V + 2) / 3
    omega
  refine AC.lineReset_of_store hr hB (c := b.slot + 1) (fun B hB' => hcut B (hsub hB')) le_rfl
    hq (fun Y hY a ha haH hah E hE hEr => ?_) (hσ ▸ hHigh)
  obtain ⟨j, hj, t, x, hs, hx, hxm⟩ :=
    held_att_released hv (Fintype.card_pos_iff.mpr ⟨v⟩) (hsub hY) ha haH
  exact (honestTargetsOnLineBefore_iff.mp hT j hj _ t x hs hx haH a hxm hah v k hk E (hsub hE)
    hEr b (hsub hb) rfl).imp (hanc E hE b hb) (hanc b hb E hE)

/-- **(H1) from a high seed below an honest ballot's target.** A high joint lock `l` (its target
above the reset height in some honest store) of a slot below an honest ballot `a` emitted by `z`
is carried by `a` (`highCarry_of_drained`). When `a` names the honest block `b`, `l`'s target is
below `b`, so `b`'s state is above the reset height in every node's store holding `b`. -/
theorem hHigh_of_seed (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g aR : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    {l : Lock} {n : Nat}
    (hl : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (haz : r.2.cutTime (j + 1) ≤ z) (hlt : l.slot < a.slot) {b : Beacon (Fintype.card V)}
    (hb : b ∈ HonestBlocks r) (hab : a.target.root = b.root) {v : V} {k : Nat}
    (hbk : b ∈ (Reads.atCut r v k).node.fg.tree) :
    resetHeight r g + 1 ≤ ((Reads.atCut r v k).node.fg.σ b.root).h := by
  have hcoh := heldBlocks_coherent hv hnc
  have hsub := honestBlocks_subset_held (r := r)
  obtain ⟨R, hR, hRr, T, hT, hTr, hRT⟩ :=
    ballotAbove_iff.mp (highCarry_of_drained hv hnc hD hF hK l n hl a j ha haz hlt)
  obtain rfl : T = b := hcoh.1 (hsub hT) (hsub hb) (hTr.trans hab)
  have hRb := store_anc_of_held_anc hcoh (hRT.mono hsub) hbk
  have hreach (w : V) (m : Nat) := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w m)).1
  have hheld (w : V) (m : Nat) :
      (Reads.atCut r w m).node.fg.tree ⊆ FGProjection.RunCuts.HeldBlocks r :=
    fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, m, h⟩
  have hRk : R ∈ (Reads.atCut r v k).node.fg.tree := by
    rcases Relation.ReflTransGen.cases_head hRb with rfl | ⟨_, hp, _⟩
    · exact hbk
    · exact hp.1
  obtain ⟨x, i, -, -, X, hX, hXr, hXh⟩ := highAt_iff.mp (highLock_iff.mp hl).2
  obtain rfl : X = R := hcoh.1 (hheld x i hX) (hsub hR) (hXr.trans hRr.symm)
  rw [ProtocolBlocks.σ_eq_of_mem (hreach x i) (hreach v k) hcoh.1 (hheld x i) (hheld v k) hX
    hRk] at hXh
  exact hXh.trans_le (Goldilocks.Healing.h_le_of_store_anc (hreach v k) hRb)

/-- **V1: the candidate's line is viable at an honest cut store, below the reset height too.**
With the joint inputs, `B`'s line voted and kept by `z`, and `B`'s state above the reset height
at an honest cut `k` no later than `z` (`hHigh_of_seed`), `B` is in the viable tree
(`lineViable_of_drained`), and so is every block between the finalized tip and `B`: they share
`B`'s viable witness. -/
theorem readLine_viable (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g aR : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g aR u z)
    {B : Beacon (Fintype.card V)} (hB : B ∈ HonestBlocks r)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    (hVoted : LineVotedBy r B z) (hLine : LineKeptBy r B z) {k : Nat}
    (hk : k ≤ r.2.events.length) (hkz : r.2.cutTime k ≤ z) {v : V}
    (hvk : r.2.point.HonestAt v (r.2.cutTime k))
    (hBk : B ∈ (Reads.atCut r v k).node.fg.tree)
    (hFB : (Reads.atCut r v k).node.fg.Anc (Reads.atCut r v k).node.fg.F B)
    (hHigh : resetHeight r g + 1 ≤ ((Reads.atCut r v k).node.fg.σ B.root).h) :
    let st := (Reads.atCut r v k).node.fg
    ∀ C ∈ st.tree, st.toFrame.Anc st.toFrame.F C → st.toFrame.Anc C B →
      C ∈ st.toFrame.viableTree st.tree := by
  intro st C hC hFC hCB
  obtain ⟨-, -, W, hW, hWv, hBW⟩ :=
    lineViable_of_drained hv hnc hD hB hF hK hVoted hLine k hk hkz v hvk B hBk hFB .refl hHigh
  exact ⟨hC, hFC, W, hW, hWv, hCB.trans hBW⟩

end Consensus.EpbsGoldilocks

end
