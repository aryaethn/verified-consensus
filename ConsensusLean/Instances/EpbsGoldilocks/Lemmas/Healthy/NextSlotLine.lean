module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.FGLine
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryRun
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.ProtocolBlocks.Lemmas.FinalWindow.WindowAnchorRoute
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LowFinalized
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Entry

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

/-- **`castStore_lineReset` with the honest targets one cut earlier** (the store bounded by the cut
`j + 1`, the targets before `j`: held attestations were released before event `j`).

As for `castStore_lineReset`: **(H1) and (H2) for the candidate at a store bounded by a cut
store** (per-cast V2, `W = b`).
The store `st` (the voter's store at an in-event cast) is a reachable, bound subtree of the
voter's store at cut `k`, ancestry-closed in it and agreeing on `b`'s state. With the honest
targets above the reset height on `b`'s line before `k` (`honestTargetsOnLine_of_drained`), `b`'s
state above the reset height (H1, a named input) and the cut store's slots at most
`b.slot + 1`, both reset obligations of `AC.tryHead_target_extends_of_reset` hold at `st`. -/
theorem castStore_lineReset_before (hv : (epbsSystem ep V).Valid r) {g aR : Time} {u : Nat}
    {z : Time}
    (hD : DrainedAt ep r g aR u z) {b : Beacon (Fintype.card V)} {v : V} {j : Nat}
    (hk : j + 1 ≤ r.2.events.length) (hT : HonestTargetsOnLineBefore r (resetHeight r g) b j)
    (hHigh : resetHeight r g + 1 ≤ ((Reads.atCut r v (j + 1)).node.fg.σ b.root).h)
    (hcut : ∀ B ∈ (Reads.atCut r v (j + 1)).node.fg.tree, B.slot ≤ b.slot + 1)
    {st : Goldilocks.Store (Family.params (Reads.atCut r v (j + 1))).toParams
      (Header (Fintype.card V))} {acp₀ : Header (Fintype.card V)}
    (hr : st.Reachable acp₀) (hB : BoundTree st.tree)
    (hsub : st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree)
    (hanc : ∀ X ∈ st.tree, ∀ Y ∈ st.tree, (Reads.atCut r v (j + 1)).node.fg.Anc X Y → st.Anc X Y)
    (hσ : st.σ b.root = (Reads.atCut r v (j + 1)).node.fg.σ b.root) (hb : b ∈ st.tree) :
    Goldilocks.Store.Growing.LineAboveReset st (resetHeight r g) b ∧
      Goldilocks.Store.Growing.HighEntriesBelow st (resetHeight r g) b := by
  -- fewer than `q` validators are faulty at the horizon
  let Hs : Set (Fin (Fintype.card V)) := {x | r.2.point.HonestAt (r.2.key x) r.2.horizon}
  have hq : Hsᶜ.ncard < (Family.params (Reads.atCut r v (j + 1))).toParams.fg.q := by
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
  obtain ⟨j', hj', t, x, hs, hx, hxm⟩ :=
    held_att_released_before hv (Fintype.card_pos_iff.mpr ⟨v⟩) (hsub hY) ha haH
  exact (honestTargetsOnLineBefore_iff.mp hT j' hj' _ t x hs hx haH a hxm hah v (j + 1) hk E
    (hsub hE) hEr b (hsub hb) rfl).imp (hanc E hE b hb) (hanc b hb E hE)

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
    (hn : n ≤ r.2.events.length) (hnz : r.2.cutTime n ≤ z)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (haz : r.2.cutTime (j + 1) ≤ z) (hlt : l.slot < a.slot) {b : Beacon (Fintype.card V)}
    (hb : b ∈ HonestBlocks r) (hab : a.target.root = b.root) {v : V} {k : Nat}
    (hbk : b ∈ (Reads.atCut r v k).node.fg.tree) :
    resetHeight r g + 1 ≤ ((Reads.atCut r v k).node.fg.σ b.root).h := by
  have hcoh := heldBlocks_coherent hv hnc
  have hsub := honestBlocks_subset_held (r := r)
  obtain ⟨R, hR, hRr, T, hT, hTr, hRT⟩ :=
    ballotAbove_iff.mp (highCarry_of_drained hv hnc hD hF hK l n hl hn hnz a j ha haz hlt)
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

section FinalizedTip

open Goldilocks

/-- The height events finalize the old finalization or a pending root. -/
private theorem heightEvents_F' (gp : FG.FGParams) (σ : FG.ChainState gp.n) :
    (gp.heightEvents σ).F = σ.F ∨ ∃ p ∈ σ.pending, (gp.heightEvents σ).F = p.2 := by
  obtain ⟨F, hF, σ₁, rfl, hc, hcase⟩ := gp.heightEvents_cases σ
  have hFe : (gp.heightEvents σ).F = F := by
    rcases hcase with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h] <;> rfl
  rcases hc with ⟨h1, -⟩ | ⟨hm, -⟩
  · exact Or.inl (hFe.trans h1)
  · exact Or.inr ⟨(hF, F), hm, hFe⟩

/-- A state transition finalizes the parent's finalization or one of its pending roots. -/
private theorem transition_F' {gp : FG.FGParams} {σ σ' : FG.ChainState gp.n}
    {B : FG.FGBlock gp.n} (h : gp.stateTransition σ B = some σ') :
    σ'.F = σ.F ∨ ∃ p ∈ σ.pending, σ'.F = p.2 := by
  obtain ⟨-, he⟩ := gp.stateTransition_eq_some.1 h
  obtain ⟨f, p, t, hf⟩ := FG.ChainState.foldl_processAtt_eq { σ with s := B.slot } B.atts
  rw [hf] at he
  subst he
  exact heightEvents_F' gp _

/-- The finalized tip of a reachable store is genesis, or below a held block's slot (a copy of
`ParentSplit`'s private `store_F_genesis_or_lt`). -/
private theorem store_F_genesis_or_lt' {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
    {st : Goldilocks.Store P ACP} (hr : st.Reachable acp₀) :
    st.F = P.genesisBlock acp₀ ∨ ∃ W ∈ st.tree, st.F.slot < W.slot := by
  obtain ⟨hF, -, -, -, -, -, W, hW, hWF⟩ := Goldilocks.Store.cache_invariants P ACP acp₀ st hr
  obtain ⟨-, hcoh, hg, hgW⟩ := Goldilocks.Store.accepted_tree P ACP acp₀ st hr
  cases hp : W.parent with
  | none =>
    have hWg : W = P.genesisBlock acp₀ := by
      rcases Relation.ReflTransGen.cases_tail (hgW W hW) with h | ⟨Y, -, hY⟩
      · exact h
      · rw [hY.2.2] at hp; cases hp
    left
    apply hcoh.1 hF hg
    rw [← hWF, hWg]
    change (st.σ P.genesisRoot).F = P.genesisRoot
    rw [hr.σ_genesis]
    rfl
  | some pr =>
    right
    obtain ⟨X, hX, rfl, ht⟩ := hr.step_σ hW hp
    have hXW : X.slot < W.slot := hcoh.2 X hX W hW hp
    obtain ⟨c, hc, hl, hlast, hσ⟩ := Goldilocks.Store.chain_state_of_chain P ACP acp₀ st hr X hX
    have hroots := P.fg.mem_roots_of_chainState hσ
    have hanc := Goldilocks.Store.anc_of_linked c _ hg hc hl X (by
      rcases hlast with ⟨rfl, rfl⟩ | h
      · rfl
      · simp [List.getLast?_cons, h])
    have hmem : st.F.root ∈ P.fg.roots (c.map Block.fgView) := by
      rw [← hWF]
      rcases transition_F' ht with h | ⟨q, hq, h⟩
      · rw [h]; exact hroots.2.2.1
      · rw [h]; exact hroots.2.2.2.2 q hq
    obtain ⟨Y, hY, hYr⟩ : ∃ Y ∈ P.genesisBlock acp₀ :: c, Y.root = st.F.root := by
      simpa [FG.FGParams.roots, Block.fgView, Params.fg, Params.genesisBlock, eq_comm] using hmem
    have hYt : Y ∈ st.tree := by
      rcases List.mem_cons.1 hY with rfl | h
      exacts [hg, hc _ h]
    rw [← hcoh.1 hYt hF hYr]
    exact ⟨W, hW, lt_of_le_of_lt ((hanc Y hY).slot_le hcoh).1 hXW⟩

end FinalizedTip

/-- **D: the finalized tip of an honest cut store in the next slot is below the candidate.** Let
`b` be held above the reset height at an honest cut `i`, honest attestations above the reset
height be sourced by locks of `Q`, all comparable with `b` up to cut `j`. At an honest cut `j`
whose store holds `b` and only blocks of slot at most `b.slot + 1`, the finalized tip is an
ancestor of `b`: it is comparable with `b` (`voterFinalized_comparable`), and strictly above `b`
it would be finalized below a block of slot above `b.slot + 1`. -/
theorem finalized_anc_candidate (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {Q : Lock → Nat → Prop}
    (hA : AttSourcedByLock r Q (resetHeight r g)) {b : Beacon (Fintype.card V)} {x : V}
    {i : Nat} (hi : i ≤ r.2.events.length) (hx : r.2.point.HonestAt x (r.2.cutTime i))
    (hbx : b ∈ (Reads.atCut r x i).node.fg.tree)
    (hbh : resetHeight r g < ((Reads.atCut r x i).node.fg.σ b.root).h) {y : V} {j : Nat}
    (hj : j ≤ r.2.events.length) (hy : r.2.point.HonestAt y (r.2.cutTime j))
    (hlines : ∀ l n, n ≤ j → Q l n → RootsComparable r l.target.root b.root)
    (hbj : b ∈ (Reads.atCut r y j).node.fg.tree)
    (hslot : ∀ B ∈ (Reads.atCut r y j).node.fg.tree, B.slot ≤ b.slot + 1) :
    (Reads.atCut r y j).node.fg.Anc (Reads.atCut r y j).node.fg.F b := by
  have hcoh := heldBlocks_coherent hv hnc
  obtain ⟨hR, hBd, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)
  have hH := store_subset_honestBlocks hv hj hy
  have hFm := (Goldilocks.Store.cache_invariants _ _ _ _ hR).1
  rcases voterFinalized_comparable hv hnc hD hA hi hx hbx hbh hj hy hlines with h | h
  · have hbF := store_anc_of_held_anc hcoh (h.mono honestBlocks_subset_held) hFm
    rcases AC.slot_lt_of_store_anc hBd hbF with rfl | hlt
    · exact .refl
    rcases store_F_genesis_or_lt' hR with hg | ⟨W, hW, hFW⟩
    · rw [hg]; exact (Goldilocks.Store.accepted_tree _ _ _ _ hR).2.2.2 b hbj
    · have := hslot W hW
      omega
  · exact store_anc_of_held_anc hcoh (h.mono honestBlocks_subset_held) hbj

/-- **D in the honest tree, before the candidate is stored.** As `finalized_anc_candidate`, without
`b` in the cut store: the finalized tip of an honest cut whose blocks have slot at most
`b.slot + 1` is an honest ancestor of `b`. -/
theorem finalized_anc_candidate_run (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {Q : Lock → Nat → Prop}
    (hA : AttSourcedByLock r Q (resetHeight r g)) {b : Beacon (Fintype.card V)} {x : V}
    {i : Nat} (hi : i ≤ r.2.events.length) (hx : r.2.point.HonestAt x (r.2.cutTime i))
    (hbx : b ∈ (Reads.atCut r x i).node.fg.tree)
    (hbh : resetHeight r g < ((Reads.atCut r x i).node.fg.σ b.root).h) {y : V} {j : Nat}
    (hj : j ≤ r.2.events.length) (hy : r.2.point.HonestAt y (r.2.cutTime j))
    (hlines : ∀ l n, n ≤ j → Q l n → RootsComparable r l.target.root b.root)
    (hslot : ∀ B ∈ (Reads.atCut r y j).node.fg.tree, B.slot ≤ b.slot + 1) :
    Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F b := by
  have hcoh := heldBlocks_coherent hv hnc
  obtain ⟨hR, hBd, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)
  have hH := store_subset_honestBlocks hv hj hy
  have hFm := (Goldilocks.Store.cache_invariants _ _ _ _ hR).1
  rcases voterFinalized_comparable hv hnc hD hA hi hx hbx hbh hj hy hlines with h | h
  · have hbF := store_anc_of_held_anc hcoh (h.mono honestBlocks_subset_held) hFm
    rcases AC.slot_lt_of_store_anc hBd hbF with rfl | hlt
    · exact .refl
    rcases store_F_genesis_or_lt' hR with hg | ⟨W, hW, hFW⟩
    · rw [hg] at hlt
      exact absurd hlt (by simp [Goldilocks.Params.genesisBlock])
    · have := hslot W hW
      omega
  · exact h

section Before

open FGProjection.RunCuts

/-- `voterFinalized_comparable` at cut `j + 1` with the locks only up to cut `j`: the honest
attestation of the justification was released before event `j` (`held_att_released_before`). -/
private theorem voterFinalized_comparable_before (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {Q : Lock → Nat → Prop}
    (hA : AttSourcedByLock r Q (resetHeight r g)) {P : Beacon (Fintype.card V)} {x : V}
    {i : Nat} (hi : i ≤ r.2.events.length) (hx : r.2.point.HonestAt x (r.2.cutTime i))
    (hPx : P ∈ (Reads.atCut r x i).node.fg.tree)
    (hPh : resetHeight r g < ((Reads.atCut r x i).node.fg.σ P.root).h) {y : V} {j : Nat}
    (hj : j + 1 ≤ r.2.events.length) (hy : r.2.point.HonestAt y (r.2.cutTime (j + 1)))
    (hlines : ∀ l n, n ≤ j → Q l n → RootsComparable r l.target.root P.root) :
    Goldilocks.Anc (HonestBlocks r) P (Reads.atCut r y (j + 1)).node.fg.F ∨
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y (j + 1)).node.fg.F P := by
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
  have hcoh := heldBlocks_coherent hv hnc
  have hR₁ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))).1
  have hR₂ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r x i)).1
  have hheld : ∀ (w : V) (k : Nat), (Reads.atCut r w k).node.fg.tree ⊆ HeldBlocks r :=
    fun w k _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, k, h⟩
  have hH₁ := store_subset_honestBlocks hv hj hy
  have hH₂ := store_subset_honestBlocks hv hi hx
  have hFm : (Reads.atCut r y (j + 1)).node.fg.F ∈ (Reads.atCut r y (j + 1)).node.fg.tree :=
    (Goldilocks.Store.cache_invariants _ _ _ _ hR₁).1
  -- fewer than `2q − n`, so fewer than `q`, validators are faulty at the horizon
  let Hs : Set (Fin (Fintype.card V)) := {k | r.2.point.HonestAt (r.2.key k) r.2.horizon}
  have hf' : 3 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
    have hf : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V :=
      hD.2.2.1.2.1.1
    exact_mod_cast (show (3 : ℚ) * r.2.point.faultCount r.2.horizon < Fintype.card V by
      linarith only [hf])
  have hc : Hsᶜ.ncard = r.2.point.faultCount r.2.horizon := by
    have he : Hsᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
      ext k
      simp [Hs, EnvPoint.HonestAt]
    rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective,
      Set.ncard_coe_finset]
    · rfl
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  have hV : Hsᶜ.ncard < 2 * (Family.params (Reads.atCut r y (j + 1))).toParams.fg.q -
      (Family.params (Reads.atCut r y (j + 1))).toParams.n := by
    rw [hc]
    change r.2.point.faultCount r.2.horizon <
      2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V
    omega
  have hq : Hsᶜ.ncard < (Family.params (Reads.atCut r y (j + 1))).toParams.fg.q := by
    rw [hc]
    change r.2.point.faultCount r.2.horizon < (2 * Fintype.card V + 2) / 3
    omega
  by_cases hhigh : resetHeight r g + 1 ≤ (Reads.atCut r y (j + 1)).node.fg.hj
  · -- the justification is honestly attested above `H`, by a lock on `P`'s line
    obtain ⟨Y, hY, a, ha, haH, hah, haT⟩ := ProtocolBlocks.J_honest_att hR₁ hq hhigh
    obtain ⟨j', hj', t, o, hs, ho, hom⟩ := held_att_released_before hv hn hY ha haH
    obtain ⟨l, hl, T, hT, hTr, L, hL, hLr, hTL⟩ :=
      attSourcedByLock_iff.mp hA j' _ t o hs ho haH a hom hah
    have hJm : (Reads.atCut r y (j + 1)).node.fg.J ∈ (Reads.atCut r y (j + 1)).node.fg.tree :=
      (Goldilocks.Store.cache_invariants _ _ _ _ hR₁).2.1
    obtain rfl : T = (Reads.atCut r y (j + 1)).node.fg.J :=
      hcoh.1 hT (hheld y (j + 1) hJm) (hTr.trans haT)
    have hJP := comparable_of_anc_comparable hcoh.1 hTL
      (rootsComparable_iff.mp (hlines l (j' + 1) hj' hl) L hL hLr P
        (honestBlocks_subset_held (hH₂ hPx)) rfl)
    have hFJ : Goldilocks.Anc (HeldBlocks r) (Reads.atCut r y (j + 1)).node.fg.F
        (Reads.atCut r y (j + 1)).node.fg.J :=
      Goldilocks.Anc.mono (hheld y (j + 1)) (Goldilocks.Store.cache_invariants _ _ _ _ hR₁).2.2.1
    rcases comparable_of_anc_comparable hcoh.1 hFJ hJP with h | h
    · exact Or.inr (Goldilocks.Anc.mono hH₂ (store_anc_of_held_anc hcoh h hPx))
    · exact Or.inl (Goldilocks.Anc.mono hH₁ (store_anc_of_held_anc hcoh h hFm))
  · -- a low justification: `F` is finalized at most at `H`, below `P` (G1.2)
    refine Or.inr (Goldilocks.Anc.mono hH₂ ?_)
    exact ProtocolBlocks.F_anc_of_hj_lt_h_of_safe hR₁ hR₂ hcoh (hheld y (j + 1)) (hheld x i) hV
      (fun a b ha hb hav => FGProjection.RunCuts.held_atts_not_slashable r hv (S := HeldBlocks r)
        (fun _ h => h) (let ⟨Y, hY, h⟩ := ha; ⟨Y, hheld y (j + 1) hY, h⟩)
        (let ⟨Y, hY, h⟩ := hb; ⟨Y, hheld x i hY, h⟩) hav) hPx (by omega)

/-- **D before the event** (`finalized_anc_candidate` at cut `j + 1` with the locks up to `j`). -/
theorem finalized_anc_candidate_before (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {Q : Lock → Nat → Prop}
    (hA : AttSourcedByLock r Q (resetHeight r g)) {b : Beacon (Fintype.card V)} {x : V}
    {i : Nat} (hi : i ≤ r.2.events.length) (hx : r.2.point.HonestAt x (r.2.cutTime i))
    (hbx : b ∈ (Reads.atCut r x i).node.fg.tree)
    (hbh : resetHeight r g < ((Reads.atCut r x i).node.fg.σ b.root).h) {y : V} {j : Nat}
    (hj : j + 1 ≤ r.2.events.length) (hy : r.2.point.HonestAt y (r.2.cutTime (j + 1)))
    (hlines : ∀ l n, n ≤ j → Q l n → RootsComparable r l.target.root b.root)
    (hbj : b ∈ (Reads.atCut r y (j + 1)).node.fg.tree)
    (hslot : ∀ B ∈ (Reads.atCut r y (j + 1)).node.fg.tree, B.slot ≤ b.slot + 1) :
    (Reads.atCut r y (j + 1)).node.fg.Anc (Reads.atCut r y (j + 1)).node.fg.F b := by
  have hcoh := heldBlocks_coherent hv hnc
  obtain ⟨hR, hBd, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))
  have hFm := (Goldilocks.Store.cache_invariants _ _ _ _ hR).1
  rcases voterFinalized_comparable_before hv hnc hD hA hi hx hbx hbh hj hy hlines with h | h
  · have hbF := store_anc_of_held_anc hcoh (h.mono honestBlocks_subset_held) hFm
    rcases AC.slot_lt_of_store_anc hBd hbF with rfl | hlt
    · exact .refl
    rcases store_F_genesis_or_lt' hR with hg | ⟨W, hW, hFW⟩
    · rw [hg]; exact (Goldilocks.Store.accepted_tree _ _ _ _ hR).2.2.2 b hbj
    · have := hslot W hW
      omega
  · exact store_anc_of_held_anc hcoh (h.mono honestBlocks_subset_held) hbj

end Before

/-- **(H1) in a drained run** (`hHigh_of_seed` with Joint's `highSeed_of_drained`): an honest
ballot of slot at least `u` emitted by `z` and naming the honest block `b` puts `b`'s state above
the reset height in every node's store holding `b`. -/
theorem hHigh_of_drained (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g aR : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (haz : r.2.cutTime (j + 1) ≤ z) (hau : u ≤ a.slot) {b : Beacon (Fintype.card V)}
    (hb : b ∈ HonestBlocks r) (hab : a.target.root = b.root) {v : V} {k : Nat}
    (hbk : b ∈ (Reads.atCut r v k).node.fg.tree) :
    resetHeight r g + 1 ≤ ((Reads.atCut r v k).node.fg.σ b.root).h := by
  obtain ⟨l, n, hl, hn, hnz, hlu⟩ := highSeed_of_drained_held hv hnc hD hF
  exact hHigh_of_seed hv hnc hD hF hK hl hn hnz ha haz (by omega) hb hab hbk

/-- **(H1) from an honest ballot above `b`, possibly through a child** (`hHigh_of_drained` with
the ballot's target only extending `⟨b, ·⟩`). The seed lock's target `R` is below the ballot's
target (`highCarry_of_drained`), and so is `b`; `R`'s slot is at most the seed's slot, below `u`,
as `R` is below the target of the seed's counted ballot (`countedBallot_joint`,
`emitted_target_slot_le`). With `u ≤ b.slot + 1`, `R` is not strictly above `b`, so `R` is
below `b` and `b`'s state is above the reset height wherever `b` is held. -/
theorem hHigh_of_drained_ext (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g aR : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (haz : r.2.cutTime (j + 1) ≤ z) (hau : u ≤ a.slot) {b : Beacon (Fintype.card V)}
    (hb : b ∈ HonestBlocks r) {st : Status} (hab : RunExtends r ⟨b.root, st⟩ a.target)
    (hbu : u ≤ b.slot + 1) {v : V} {k : Nat} (hbk : b ∈ (Reads.atCut r v k).node.fg.tree) :
    resetHeight r g + 1 ≤ ((Reads.atCut r v k).node.fg.σ b.root).h := by
  have hcoh := heldBlocks_coherent hv hnc
  have hsub := honestBlocks_subset_held (r := r)
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono hsub
  have hreach (w : V) (m : Nat) := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w m)).1
  have hheld (w : V) (m : Nat) :
      (Reads.atCut r w m).node.fg.tree ⊆ FGProjection.RunCuts.HeldBlocks r :=
    fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, m, h⟩
  obtain ⟨l, n, hl, hn, hnz, -, hlu⟩ := highSeed_of_drained_held hv hnc hD hF
  obtain ⟨R, hR, hRr, T, hT, hTr, hRT⟩ :=
    ballotAbove_iff.mp (highCarry_of_drained hv hnc hD hF hK l n hl hn hnz a j ha haz (by omega))
  -- `b` is below the ballot's target
  obtain ⟨B₀, -, hext⟩ := runExtends_iff.mp hab
  obtain ⟨C, hC, hCr, hbC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B₀, ∅⟩) hinj hb hext
  obtain rfl : C = T := hinj hC hT (hCr.trans hTr.symm)
  -- the seed's target is of a slot below `u`
  obtain ⟨c, jc, -, hc, hcs, hcab, -⟩ := countedBallot_joint hv hF (highLock_iff.mp hl).1
  obtain ⟨R', hR', hR'r, T', hT', hT'r, hR'T'⟩ := ballotAbove_iff.mp hcab
  obtain rfl : R' = R := hinj hR' hR (hR'r.trans hRr.symm)
  obtain ⟨T₀, hT₀, hT₀r, hT₀s⟩ := emitted_target_slot_le hv hc
  obtain rfl : T' = T₀ := hcoh.1 (hsub hT') (hheld _ _ hT₀) (hT'r.trans hT₀r.symm)
  have hRT₀ := store_anc_of_held_anc hcoh (hR'T'.mono hsub) hT₀
  have hRs : R' ∈ (Reads.atCut r (r.2.key c.signer) (jc + 1)).node.fg.tree := by
    by_cases h : R' = T'
    · exact h ▸ hT₀
    · exact (Goldilocks.Anc.mem hRT₀ h).1
  have hRslot := ProtocolBlocks.slot_le_of_anc (hreach _ _) hRT₀
  -- so the seed's target is below `b`
  have hRb : Goldilocks.Anc (HonestBlocks r) R' b := by
    rcases anc_comparable_of_common hinj hRT hbC with h | h
    · exact h
    · obtain ⟨-, hBd, -, -⟩ := AC.nodeChain_iff.mp
        (Family.nodeChain_atCut r (r.2.key c.signer) (jc + 1))
      rcases AC.slot_lt_of_store_anc hBd (store_anc_of_held_anc hcoh (h.mono hsub) hRs) with
        he | hlt
      · exact he ▸ .refl
      · omega
  have hRbk := store_anc_of_held_anc hcoh (hRb.mono hsub) hbk
  have hRk : R' ∈ (Reads.atCut r v k).node.fg.tree := by
    rcases Relation.ReflTransGen.cases_head hRbk with rfl | ⟨_, hp, _⟩
    · exact hbk
    · exact hp.1
  obtain ⟨x, i, -, -, X, hX, hXr, hXh⟩ := highAt_iff.mp (highLock_iff.mp hl).2
  obtain rfl : X = R' := hcoh.1 (hheld x i hX) (hsub hR') (hXr.trans hR'r.symm)
  rw [ProtocolBlocks.σ_eq_of_mem (hreach x i) (hreach v k) hcoh.1 (hheld x i) (hheld v k) hX
    hRk] at hXh
  exact hXh.trans_le (Goldilocks.Healing.h_le_of_store_anc (hreach v k) hRbk)

end Consensus.EpbsGoldilocks

end
