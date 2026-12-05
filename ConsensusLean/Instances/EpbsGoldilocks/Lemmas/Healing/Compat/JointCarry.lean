module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockWrite
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.DeclCorrespondence
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Carry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LowFinalized
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The AC carry step for the joint locks, at the cast

`JointCarryStep` (Joint.lean) is the induction step of the carry of a joint lock into a later
honest HEAD ballot: stock's transfers, `first_transfer_stored` and `next_transfer_from`
(Goldilocks/Lemmas/Growing/AC/Transfer.lean:139, Next.lean:18), as used by the clean
fast-source induction (Goldilocks/Lemmas/Growing/Healing/Clean/FastVotes.lean:96-121).

The beacon-level argument is `AC.tryHead_carry` (Carry.lean), at the state `A` that the
emitting `tryHead` reads (`walkInput_of_head_cast_decl`). This file reduces the run-level step to
that call:
* the vote-domain disjunction: when the lock's beacon `P` is below the voter's finalized block
  at the cut, or at the cast, the ballot is above `P` (`ballotAbove_of_le_F`, and the first
  disjunct of `CastCover`), as in stock's first branch (FastVotes.lean:83-85);
* otherwise `CastCover` supplies `tryHead_carry`'s premises in the cast frame, and the
  conclusion, ancestry in the erased cast frame, is moved to the honest blocks
  (`ballotAbove_of_cast`). -/

public section

namespace Consensus.EpbsGoldilocks

open Family FGProjection.RunCuts

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The cast state** of the HEAD ballot `a` emitted by `v` at event `j` through tally `q`: the
state `A` its `tryHead` reads, with the facts `walkInput_of_head_cast_decl` gives. -/
def CastState (r : (epbsSystem ep V).Run) (v : V) (j : Nat) (q : Tally (Fintype.card V))
    (a : HeadVote (Fintype.card V)) (A : State (Fintype.card V)) : Prop :=
  let sp := Family.params (Reads.atCut r v j)
  let L := (Reads.atCut r v j).node.ac
  let L' := (Reads.atCut r v (j+1)).node.ac
  (L.heads ⊆ A.heads ∧ (∀ e ∈ L.blocks, e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) ∧
    (∀ x ∈ L.envelopes, x ∈ A.envelopes) ∧ ∀ x ∈ L.observations, x ∈ A.observations) ∧
    q.kind = .voter ∧ a.slot = sp.slot q.time ∧
    q.time ≤ sp.ts (sp.slot q.time) + sp.Δ ∧ AC.joined sp A q.time ∧
    Set.InjOn Goldilocks.Block.root q.frame.tree ∧
    WalkInput sp q false A ∧ A.heads ⊆ L'.heads ∧ A.ptc ⊆ L'.ptc ∧
    (∀ B ∈ q.frame.tree, ∃ t, (B,t) ∈ A.blocks) ∧
    (∀ B t, (B,t) ∈ A.blocks → ∀ D ∈ q.frame.tree, D.root = B.root → D = B) ∧
    (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head a) ∧
    A.proposalReceipts ⊆ L'.proposalReceipts ∧
    A.envelopes ⊆ L'.envelopes ∧ A.observations ⊆ L'.observations ∧
    ∀ B ∈ q.frame.tree, A.declarations B.root = declOf B

theorem castState_iff {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    {a : HeadVote (Fintype.card V)} {A : State (Fintype.card V)} :
    CastState r v j q a A ↔
      let sp := Family.params (Reads.atCut r v j)
      let L := (Reads.atCut r v j).node.ac
      let L' := (Reads.atCut r v (j+1)).node.ac
      (L.heads ⊆ A.heads ∧ (∀ e ∈ L.blocks, e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) ∧
        (∀ x ∈ L.envelopes, x ∈ A.envelopes) ∧ ∀ x ∈ L.observations, x ∈ A.observations) ∧
        q.kind = .voter ∧ a.slot = sp.slot q.time ∧
        q.time ≤ sp.ts (sp.slot q.time) + sp.Δ ∧ AC.joined sp A q.time ∧
        Set.InjOn Goldilocks.Block.root q.frame.tree ∧
        WalkInput sp q false A ∧ A.heads ⊆ L'.heads ∧ A.ptc ⊆ L'.ptc ∧
        (∀ B ∈ q.frame.tree, ∃ t, (B,t) ∈ A.blocks) ∧
        (∀ B t, (B,t) ∈ A.blocks → ∀ D ∈ q.frame.tree, D.root = B.root → D = B) ∧
        (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head a) ∧
        A.proposalReceipts ⊆ L'.proposalReceipts ∧
        A.envelopes ⊆ L'.envelopes ∧ A.observations ⊆ L'.observations ∧
        ∀ B ∈ q.frame.tree, A.declarations B.root = declOf B := Iff.rfl

/-- A cast state keeps the cut's HEAD pool, blocks (possibly erased), envelopes and
observations. -/
theorem castState_keeps {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    {a : HeadVote (Fintype.card V)} {A : State (Fintype.card V)} (h : CastState r v j q a A) :
    let L := (Reads.atCut r v j).node.ac
    L.heads ⊆ A.heads ∧ (∀ e ∈ L.blocks, e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) ∧
      (∀ x ∈ L.envelopes, x ∈ A.envelopes) ∧ ∀ x ∈ L.observations, x ∈ A.observations :=
  (castState_iff.mp h).1

/-- Every emitted HEAD has a cast state. -/
theorem castState_of_tally (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (hqa : q.emittedHead = some a) :
    ∃ A, CastState r v j q a A :=
  walkInput_of_head_cast_decl r hv hq hqa

/-- **The cast frame** of an emitted HEAD is the erasure of a store between the voter's stores at
the cut and the next cut: finite, root-injective, holding its root, and anchored at it. -/
theorem castFrame_facts (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (hqa : q.emittedHead = some a) :
    ∃ st : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams
        (epbsAC (Family.params (Reads.atCut r v j))).Payload,
      q.frame = eraseFrame st.toFrame ∧ st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree ∧
      Goldilocks.Anc (Reads.atCut r v (j + 1)).node.fg.tree (Reads.atCut r v j).node.fg.F st.F ∧
      q.frame.tree.Finite ∧ Set.InjOn Goldilocks.Block.root q.frame.tree ∧
      q.frame.F ∈ q.frame.tree ∧
      ∀ y : Node, (∃ B ∈ q.frame.tree, B.root = y.root) →
        Extends q.frame ⟨q.frame.F.root, .pending⟩ y := by
  obtain ⟨-, -, -, hfa⟩ := mem_talliesAt hv hq hqa
  obtain ⟨st, hst, hT, hA, -, -⟩ := frameAbove_iff.mp hfa
  obtain ⟨hreach, hbound, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r v (j + 1))
  have hfin := (Goldilocks.Store.accepted_tree _ _ _ _ hreach).1
  have hinj := (Goldilocks.Store.accepted_tree _ _ _ _ hreach).2.1.1
  obtain ⟨A, -, -, -, -, -, hRoot, -⟩ := castState_of_tally hv hq hqa
  refine ⟨st, hst, fun X h => hT X h, hA, ?_, hRoot, cast_frame_F_mem r hv hq hqa, ?_⟩
  · rw [hst]
    exact (hfin.subset fun X h => hT X h.1).image _
  · intro y hy
    rw [hst] at hy ⊢
    exact AC.erase_anchored (boundTree_iff.mpr fun C hC P hP =>
      boundTree_iff.mp hbound C (hT C hC) P (hT P hP)) y hy

/-- **A cast above `b` in the cast frame is above `P`.** If the target of the HEAD ballot `a`,
emitted through tally `q`, extends in the cast frame the PENDING node of a frame block `b` with
`P`'s root, the target names an honest block descending from `P`. -/
theorem ballotAbove_of_cast (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {a : HeadVote (Fintype.card V)} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j) (hqa : q.emittedHead = some a)
    (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) {b : Beacon (Fintype.card V)}
    (hb : b ∈ q.frame.tree) (hbr : b.root = P.root)
    (hext : Extends q.frame ⟨b.root, .pending⟩ a.target) : BallotAbove r P.root a := by
  obtain ⟨st, hst, hT, -, -, hRoot, -, -⟩ := castFrame_facts hv hq hqa
  obtain ⟨C, hC, hCr, hbC⟩ := anc_of_extends hRoot hb hext
  obtain ⟨hreach, -, -, -⟩ :=
    AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key a.signer) (j + 1))
  have hinj := (Goldilocks.Store.accepted_tree _ _ _ _ hreach).2.1.1
  have hRoot₀ : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) st.toFrame.tree :=
    fun _ hX _ hY he => hinj (hT hX.1) (hT hY.1) he
  rw [hst] at hb hbC hC
  obtain ⟨b₀, hb₀, rfl⟩ := hb
  obtain ⟨C₀, hC₀, rfl, hbC₀⟩ := anc_of_anc_erase hRoot₀ hb₀ hbC
  have hcut : r.2.cutTime (j + 1) = q.time := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hq hqa
    simp only [Model.Run.cutTime, hev]; exact het
  have hsub := store_subset_honestBlocks hv (z := r.2.key a.signer) (k := j + 1)
    (emittedAt_lt_length hv (emittedAt_iff.mpr ⟨q, hq, hqa, hqh⟩)) (hcut ▸ hqh)
  have hb₀H : b₀ ∈ HonestBlocks r := hsub (hT hb₀.1)
  obtain rfl : b₀ = P := (heldBlocks_coherent hv hnc).1 (honestBlocks_subset_held hb₀H)
    (honestBlocks_subset_held hP) hbr
  refine ballotAbove_iff.mpr ⟨b₀, hP, rfl, C₀, hsub (hT hC₀.1), hCr, ?_⟩
  exact Goldilocks.Anc.mono (fun _ h => hsub (hT h.1)) hbC₀

/-! ### FG facts at the cast store

The store a cast reads can differ from the voter's store at the cut (a retry after an FG block
or attestation within the event); stock reads the cast frame (`ell.frame`,
Goldilocks/Lemmas/Growing/Healing/Clean/FastVotes.lean:43). The FG arguments are store-generic
given reachability: restated here for a reachable store below the voter's next cut store. -/

/-- Ancestry among the held blocks, down to a block of a reachable store of held blocks, is
store ancestry (`store_anc_of_held_anc` for any such store). -/
theorem storeAnc_of_held_anc (hcoh : Goldilocks.Coherent (HeldBlocks r))
    {L : Family.Local ep (Model.pubOf r.1)}
    {st : Goldilocks.Store (Family.params L).toParams (Header (Fintype.card V))}
    (hr : st.Reachable (epbsAC (Family.params L)).genesisPayload)
    (hsub : ∀ B ∈ st.tree, B ∈ HeldBlocks r)
    {X Y : Beacon (Fintype.card V)} (h : Goldilocks.Anc (HeldBlocks r) X Y) (hY : Y ∈ st.tree) :
    st.Anc X Y := by
  induction h with
  | refl => exact .refl
  | tail _ hYC ih =>
    rcases ((Goldilocks.Store.accepted_tree _ _ _ _ hr).2.2.2 _ hY).cases_tail with
      hg | ⟨Z, -, hZ⟩
    · exact absurd hYC.2.2 (by rw [hg]; simp [Goldilocks.Params.genesisBlock])
    · obtain rfl : Z = _ := hcoh.1 (hsub _ hZ.1) hYC.1
        (Option.some.inj (hZ.2.2.symm.trans hYC.2.2))
      exact (ih hZ.1).tail hZ

/-- **`P`'s line is FG-viable at a cast store** (`fg_line_viable_step`, FGLine.lean, at a
reachable store `st` below the next cut store of a node honest there): honest attestations in
`st`'s blocks were released before event `j` (`held_att_released_before`), so honest targets on
`P`'s line before cut `j` suffice (`ProtocolBlocks.mem_viableTree_of_line`). -/
theorem castLine_viable (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    (hf : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V) {H : Nat}
    {P : Beacon (Fintype.card V)} {v : V} {j : Nat} (hj : j < r.2.events.length)
    (hT : HonestTargetsOnLineBefore r H P j)
    {st : Goldilocks.Store (Family.params (Reads.atCut r v (j + 1))).toParams
      (Header (Fintype.card V))}
    (hst : st.Reachable (epbsAC (Family.params (Reads.atCut r v (j + 1)))).genesisPayload)
    (hsub : st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree) :
    ∀ W ∈ st.tree, st.Anc st.F W → st.Anc W P → H + 1 ≤ (st.σ W.root).h →
      W ∈ st.toFrame.viableTree st.tree := by
  intro W hW hF hWP hh
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨v⟩
  have hcoh := heldBlocks_coherent hv hnc
  have hheld : ∀ B ∈ st.tree, B ∈ HeldBlocks r :=
    fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨v, j + 1, hsub h⟩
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
    have hf' : 3 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
      exact_mod_cast (show (3 : ℚ) * r.2.point.faultCount r.2.horizon < Fintype.card V by
        linarith only [hf])
    rw [hc]
    change r.2.point.faultCount r.2.horizon < (2 * Fintype.card V + 2) / 3
    omega
  have hPt : P ∈ st.tree := by
    rcases Relation.ReflTransGen.cases_tail hWP with he | ⟨_, _, hp⟩
    · exact he ▸ hW
    · exact hp.2.1
  refine ProtocolBlocks.mem_viableTree_of_line hst hq H (Pb := P)
    (fun Y hY a ha haH hH E hE hEr => ?_) hW hF hWP hh
  obtain ⟨j', hj', t, x, hs, hx, hxm⟩ := held_att_released_before hv hn (hsub hY) ha haH
  have hU := honestTargetsOnLineBefore_iff.mp hT j' hj' _ t x hs hx haH a hxm hH v (j + 1) hj
    E (hsub hE) hEr P (hsub hPt) rfl
  have hmono : ∀ {A B : Beacon (Fintype.card V)},
      (Reads.atCut r v (j + 1)).node.fg.Anc A B → Goldilocks.Anc (HeldBlocks r) A B :=
    fun h => Goldilocks.Anc.mono (fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr
      ⟨v, j + 1, h⟩) h
  rcases hU with h | h
  · exact Or.inl (storeAnc_of_held_anc hcoh hst hheld (hmono h) hPt)
  · exact Or.inr (storeAnc_of_held_anc hcoh hst hheld (hmono h) hE)

/-- **The cast store's finalized block is on a high lock's line** (`voterFinalized_comparable`,
CarryRun.lean, at a reachable store `st` below the next cut store of a node honest there; stock's
`hdomain` at the cast frame, Goldilocks/Lemmas/Growing/Healing/Kernel/VoteDomain.lean:33-185).
Honest attestations of `st`'s blocks were released before event `j`
(`held_att_released_before`), so the lines of the locks up to cut `j` suffice. -/
theorem castFinalized_comparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    (hf : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V) {H : Nat}
    {Q : Lock → Nat → Prop}
    (hA : AttSourcedByLock r Q H) {P : Beacon (Fintype.card V)} {x : V}
    {i : Nat} (hi : i ≤ r.2.events.length) (hx : r.2.point.HonestAt x (r.2.cutTime i))
    (hPx : P ∈ (Reads.atCut r x i).node.fg.tree)
    (hPh : H < ((Reads.atCut r x i).node.fg.σ P.root).h) {v : V} {j : Nat}
    (hj : j < r.2.events.length) (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {st : Goldilocks.Store (Family.params (Reads.atCut r v (j + 1))).toParams
      (Header (Fintype.card V))}
    (hst : st.Reachable (epbsAC (Family.params (Reads.atCut r v (j + 1)))).genesisPayload)
    (hsub : st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree)
    (hlines : ∀ l n, n ≤ j → Q l n → RootsComparable r l.target.root P.root) :
    Goldilocks.Anc (HonestBlocks r) P st.F ∨ Goldilocks.Anc (HonestBlocks r) st.F P := by
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨v⟩
  have hcoh := heldBlocks_coherent hv hnc
  have hR₂ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r x i)).1
  have hheld : ∀ (w : V) (k : Nat), (Reads.atCut r w k).node.fg.tree ⊆ HeldBlocks r :=
    fun w k _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, k, h⟩
  have hheldS : st.tree ⊆ HeldBlocks r := fun _ h => hheld v (j + 1) (hsub h)
  have hH₁ : st.tree ⊆ HonestBlocks r :=
    fun _ h => store_subset_honestBlocks hv hj hvh (hsub h)
  have hH₂ := store_subset_honestBlocks hv hi hx
  have hFm : st.F ∈ st.tree := (Goldilocks.Store.cache_invariants _ _ _ _ hst).1
  let Hs : Set (Fin (Fintype.card V)) := {k | r.2.point.HonestAt (r.2.key k) r.2.horizon}
  have hf' : 3 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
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
  have hV : Hsᶜ.ncard < 2 * (Family.params (Reads.atCut r v (j + 1))).toParams.fg.q -
      (Family.params (Reads.atCut r v (j + 1))).toParams.n := by
    rw [hc]
    change r.2.point.faultCount r.2.horizon <
      2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V
    omega
  have hq : Hsᶜ.ncard < (Family.params (Reads.atCut r v (j + 1))).toParams.fg.q := by
    rw [hc]
    change r.2.point.faultCount r.2.horizon < (2 * Fintype.card V + 2) / 3
    omega
  by_cases hhigh : H + 1 ≤ st.hj
  · obtain ⟨Y, hY, a, ha, haH, hah, haT⟩ := ProtocolBlocks.J_honest_att hst hq hhigh
    obtain ⟨j', hj', t, o, hs, ho, hom⟩ := held_att_released_before hv hn (hsub hY) ha haH
    obtain ⟨l, hl, T, hT, hTr, L, hL, hLr, hTL⟩ :=
      attSourcedByLock_iff.mp hA j' _ t o hs ho haH a hom hah
    have hJm : st.J ∈ st.tree := (Goldilocks.Store.cache_invariants _ _ _ _ hst).2.1
    obtain rfl : T = st.J := hcoh.1 hT (hheldS hJm) (hTr.trans haT)
    have hJP := comparable_of_anc_comparable hcoh.1 hTL
      (rootsComparable_iff.mp (hlines l (j' + 1) hj' hl) L hL hLr P
        (honestBlocks_subset_held (hH₂ hPx)) rfl)
    have hFJ : Goldilocks.Anc (HeldBlocks r) st.F st.J :=
      Goldilocks.Anc.mono hheldS (Goldilocks.Store.cache_invariants _ _ _ _ hst).2.2.1
    rcases comparable_of_anc_comparable hcoh.1 hFJ hJP with h | h
    · exact Or.inr (Goldilocks.Anc.mono hH₂ (store_anc_of_held_anc hcoh h hPx))
    · exact Or.inl (Goldilocks.Anc.mono hH₁ (storeAnc_of_held_anc hcoh hst hheldS h hFm))
  · refine Or.inr (Goldilocks.Anc.mono hH₂ ?_)
    exact ProtocolBlocks.F_anc_of_hj_lt_h_of_safe hst hR₂ hcoh hheldS (hheld x i) hV
      (fun a b ha hb hav => FGProjection.RunCuts.held_atts_not_slashable r hv (S := HeldBlocks r)
        (fun _ h => h) (let ⟨Y, hY, h⟩ := ha; ⟨Y, hheldS hY, h⟩)
        (let ⟨Y, hY, h⟩ := hb; ⟨Y, hheld x i hY, h⟩) hav) hPx (by omega)

/-- **Named input (C-AC): the voter cover at the cast** for the joint locks of slot at least
`σ` (stock's three cover sources: the honest seats of the batch committee, `next_transfer_from`;
an optimistic lock's three-quarter quorum, `optimistic_transfer_stored`; a regular lock's counted
supporters, `first_transfer_stored`). Under the fault bound from `σ` on, the healthy regime from
`g ≤ ts σ`, a drain to `z` (its network service relays the counted, possibly faulty, ballots of
a first transfer both ways; stock's `hsync`), for a joint lock `l` held by `z` (so its writing
read is within the drain) with beacon `P`, an honest HEAD `a` of a later slot emitted at event
`j` by `z`, the earlier honest ballots of later slots above `P`, the relayed and resolved ballots
of slot `a.slot − 1`, and at a cast state `A` a frame block `b` with `P`'s root at or above the
frame's root: a set `S` of at least half of the committee, each a participant of the voter's
merged view that equivocates there or holds a resolved ballot at or above `b`, outnumbering the
participants outside `S` or equivocating. -/
def CastVoterCover (r : (epbsSystem ep V).Run) (σ : Nat) (g z : Time) : Prop :=
  ∀ aR u, DrainedAt ep r g aR u z → CommitteeHonestHalf r σ → g ≤ 4 * r.1.ΔAC * σ →
  ∀ l n, JointLock r σ l n → n ≤ r.2.events.length → r.2.cutTime n ≤ z →
    ∀ P ∈ HonestBlocks r, P.root = l.target.root →
    ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      RelayedHeads r (a.slot - 1) (r.2.key a.signer) j →
      RelayedResolved r (a.slot - 1) (r.2.key a.signer) j →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        r.2.point.HonestAt (r.2.key a.signer) q.time →
      ∀ A, CastState r (r.2.key a.signer) j q a A →
        let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
        let Φ := q.frame
        let t := q.time
        ∀ b ∈ Φ.tree, b.root = P.root →
          Extends Φ ⟨Φ.F.root, .pending⟩ ⟨b.root, .pending⟩ →
          ∃ S : Finset (Fin sp.n), sp.committeeSize ≤ 2 * S.card ∧
            (∀ k ∈ S, k ∈ (AC.views sp A Φ t false).participants ∧
              (1 < ((AC.views sp A Φ t false).held.filter
                  fun (v : HeadVote sp.n) => v.signer = k).card ∨
                ∃ c ∈ (AC.views sp A Φ t false).held, c.signer = k ∧
                  c ∈ (AC.views sp A Φ t false).support ∧
                  Extends Φ ⟨b.root, .pending⟩ c.target)) ∧
            ((AC.views sp A Φ t false).participants.filter fun k => k ∉ S ∨
              1 < ((AC.views sp A Φ t false).held.filter
                fun (v : HeadVote sp.n) => v.signer = k).card).card < S.card

theorem castVoterCover_iff {σ : Nat} {g z : Time} : CastVoterCover r σ g z ↔
    ∀ aR u, DrainedAt ep r g aR u z → CommitteeHonestHalf r σ → g ≤ 4 * r.1.ΔAC * σ →
    ∀ l n, JointLock r σ l n → n ≤ r.2.events.length → r.2.cutTime n ≤ z →
      ∀ P ∈ HonestBlocks r, P.root = l.target.root →
      ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
        (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
        RelayedHeads r (a.slot - 1) (r.2.key a.signer) j →
        RelayedResolved r (a.slot - 1) (r.2.key a.signer) j →
        ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
          r.2.point.HonestAt (r.2.key a.signer) q.time →
        ∀ A, CastState r (r.2.key a.signer) j q a A →
          let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
          let Φ := q.frame
          let t := q.time
          ∀ b ∈ Φ.tree, b.root = P.root →
            Extends Φ ⟨Φ.F.root, .pending⟩ ⟨b.root, .pending⟩ →
            ∃ S : Finset (Fin sp.n), sp.committeeSize ≤ 2 * S.card ∧
              (∀ k ∈ S, k ∈ (AC.views sp A Φ t false).participants ∧
                (1 < ((AC.views sp A Φ t false).held.filter
                    fun (v : HeadVote sp.n) => v.signer = k).card ∨
                  ∃ c ∈ (AC.views sp A Φ t false).held, c.signer = k ∧
                    c ∈ (AC.views sp A Φ t false).support ∧
                    Extends Φ ⟨b.root, .pending⟩ c.target)) ∧
              ((AC.views sp A Φ t false).participants.filter fun k => k ∉ S ∨
                1 < ((AC.views sp A Φ t false).held.filter
                  fun (v : HeadVote sp.n) => v.signer = k).card).card < S.card := Iff.rfl

/-- **Named input (R): the walk domain at the cast holds `P`'s line** (stock's vote-domain
assembly, `held_target_vote_domain_before_of_quarantine_at`,
Goldilocks/Lemmas/Growing/Healing/Kernel/VoteDomain.lean:32-226). For an honest HEAD `a` cast by
`z` at event `j` in a drained run, at a cast state `A` and cast store `st` holding `P` strictly
above its finalized block, with `P` held early (by `ts l + Δ`, `l < a.slot`) and above the reset
height `H`, the honest high attestations of `st`'s blocks sourced by locks of a family `Q₀`
with honest counted ballots (`CountedBefore`, which give the early holders of their targets)
whose lines are comparable with `P` up to cut `j`, each source of slot below the cast's (stock's
row bound, `row_origin_label_lt_at`) or of the cast's slot with the attestation's target below
`P` or below a cast-slot block of `st` above `P` (a voter may cast as late as `ts s + Δ` and
attestations are made at every tick, so a same-slot source is possible in ePBS), and honest
targets on `P`'s line before `j`: the recorded walk domain contains the refined line from the
frame's root to the erased `P`. -/
def CastWalkDomain (r : (epbsSystem ep V).Run) (g z : Time) : Prop :=
  ∀ aR u, DrainedAt ep r g aR u z →
  ∀ (a : HeadVote (Fintype.card V)) j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z →
    g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) →
  ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
    r.2.point.HonestAt (r.2.key a.signer) q.time →
  ∀ A, CastState r (r.2.key a.signer) j q a A →
  ∀ st : Goldilocks.Store (Family.params (Reads.atCut r (r.2.key a.signer) (j + 1))).toParams
      (Header (Fintype.card V)),
    st.Reachable
      (epbsAC (Family.params (Reads.atCut r (r.2.key a.signer) (j + 1)))).genesisPayload →
    q.frame = eraseFrame st.toFrame →
    (Reads.atCut r (r.2.key a.signer) j).node.fg.tree ⊆ st.tree →
    st.tree ⊆ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree →
  ∀ P ∈ HonestBlocks r, P ∈ st.tree → st.Anc st.F P →
    ¬ Goldilocks.Anc (HonestBlocks r) P st.F →
    (∃ l < a.slot, ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
      P ∈ (Reads.atCut r x i).node.fg.tree ∧ r.2.cutTime i ≤ 4 * r.1.ΔAC * l + r.1.ΔAC) →
    HighAt r (resetHeight r g) P.root →
    (∃ Q₀ : Lock → Nat → Prop, CountedBefore r Q₀ ∧
      (∀ Y ∈ st.tree, ∀ att ∈ Y.fgPayload,
        r.2.point.HonestAt (r.2.key att.val) r.2.horizon → resetHeight r g < att.h →
        ∃ l' n', n' ≤ j ∧ Q₀ l' n' ∧ l'.slot ≤ a.slot ∧
          (l'.slot < a.slot ∨ ∃ T ∈ st.tree, T.root = att.T ∧ (st.Anc T P ∨
            ∃ W ∈ st.tree, W.slot = a.slot ∧ st.Anc T W ∧ st.Anc P W)) ∧
          ∃ T ∈ HeldBlocks r, T.root = att.T ∧
            ∃ L ∈ HeldBlocks r, L.root = l'.target.root ∧ Goldilocks.Anc (HeldBlocks r) T L) ∧
      ∀ l' n', n' ≤ j → Q₀ l' n' → RootsComparable r l'.target.root P.root) →
    HonestTargetsOnLineBefore r (resetHeight r g) P j →
    let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
    ∀ a' d, (AC.walk sp A q.frame q.time false).1.tallies.head?.bind Tally.walkDomain =
        some (a', d) →
      ∀ x, Extends q.frame ⟨q.frame.F.root, .pending⟩ x →
        Extends q.frame x ⟨(eraseBlock P).root, .pending⟩ → d x

theorem castWalkDomain_iff {g z : Time} : CastWalkDomain r g z ↔
    ∀ aR u, DrainedAt ep r g aR u z →
    ∀ (a : HeadVote (Fintype.card V)) j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z →
      g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) →
    ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
      r.2.point.HonestAt (r.2.key a.signer) q.time →
    ∀ A, CastState r (r.2.key a.signer) j q a A →
    ∀ st : Goldilocks.Store (Family.params (Reads.atCut r (r.2.key a.signer) (j + 1))).toParams
        (Header (Fintype.card V)),
      st.Reachable
        (epbsAC (Family.params (Reads.atCut r (r.2.key a.signer) (j + 1)))).genesisPayload →
      q.frame = eraseFrame st.toFrame →
      (Reads.atCut r (r.2.key a.signer) j).node.fg.tree ⊆ st.tree →
      st.tree ⊆ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree →
    ∀ P ∈ HonestBlocks r, P ∈ st.tree → st.Anc st.F P →
      ¬ Goldilocks.Anc (HonestBlocks r) P st.F →
      (∃ l < a.slot, ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
        P ∈ (Reads.atCut r x i).node.fg.tree ∧ r.2.cutTime i ≤ 4 * r.1.ΔAC * l + r.1.ΔAC) →
      HighAt r (resetHeight r g) P.root →
      (∃ Q₀ : Lock → Nat → Prop, CountedBefore r Q₀ ∧
        (∀ Y ∈ st.tree, ∀ att ∈ Y.fgPayload,
          r.2.point.HonestAt (r.2.key att.val) r.2.horizon → resetHeight r g < att.h →
          ∃ l' n', n' ≤ j ∧ Q₀ l' n' ∧ l'.slot ≤ a.slot ∧
            (l'.slot < a.slot ∨ ∃ T ∈ st.tree, T.root = att.T ∧ (st.Anc T P ∨
              ∃ W ∈ st.tree, W.slot = a.slot ∧ st.Anc T W ∧ st.Anc P W)) ∧
            ∃ T ∈ HeldBlocks r, T.root = att.T ∧
              ∃ L ∈ HeldBlocks r, L.root = l'.target.root ∧ Goldilocks.Anc (HeldBlocks r) T L) ∧
        ∀ l' n', n' ≤ j → Q₀ l' n' → RootsComparable r l'.target.root P.root) →
      HonestTargetsOnLineBefore r (resetHeight r g) P j →
      let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
      ∀ a' d, (AC.walk sp A q.frame q.time false).1.tallies.head?.bind Tally.walkDomain =
          some (a', d) →
        ∀ x, Extends q.frame ⟨q.frame.F.root, .pending⟩ x →
          Extends q.frame x ⟨(eraseBlock P).root, .pending⟩ → d x := Iff.rfl

/-- **A cast above the cast store's finalized block** is above every honest block below it
(`ballotAbove_of_le_F` at the cast store): the cast target names a block of the cast frame, which
descends from the frame's finalized block. -/
theorem ballotAbove_of_le_castF (hv : (epbsSystem ep V).Valid r)
    {a : HeadVote (Fintype.card V)} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j) (hqa : q.emittedHead = some a)
    (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {st : Goldilocks.Store (Family.params (Reads.atCut r (r.2.key a.signer) (j + 1))).toParams
      (Header (Fintype.card V))}
    (hst : q.frame = eraseFrame st.toFrame)
    (hsub : st.tree ⊆ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r)
    (hPF : Goldilocks.Anc (HonestBlocks r) P st.F) : BallotAbove r P.root a := by
  have hF := cast_frame_F_mem r hv hq hqa
  obtain ⟨A, -, -, -, -, -, -, -, -, -, -, ⟨self, e, he, hm⟩, -⟩ :=
    walkInput_of_head_cast r hv hq hqa
  obtain ⟨B, hB, hBr⟩ := tryHead_target_root A q.frame q.time self hF e he a hm
  rw [hst] at hB
  obtain ⟨D, ⟨hD, hFD⟩, rfl⟩ := hB
  have hcut : r.2.cutTime (j + 1) = q.time := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hq hqa
    simp only [Model.Run.cutTime, hev]; exact het
  have hH := store_subset_honestBlocks hv (z := r.2.key a.signer) (k := j + 1)
    (emittedAt_lt_length hv (emittedAt_iff.mpr ⟨q, hq, hqa, hqh⟩)) (hcut ▸ hqh)
  refine ballotAbove_iff.mpr ⟨P, hP, rfl, D, hH (hsub hD), hBr, hPF.trans ?_⟩
  exact Goldilocks.Anc.mono (fun _ h => hH (hsub h)) hFD

/-- **Named input: the carry premises at the cast.** For a lock of `Q` with beacon `P`, an honest
HEAD ballot `a` of a later slot emitted at event `j`, the locks of `Q` held by `j` comparable with
`P`, the earlier honest ballots of later slots above `P`, the relayed and resolved ballots of slot
`a.slot − 1`, at every cast state `A` and cast store `st` (`castStore_of_cast`) that holds `P`
strictly above its finalized block: `tryHead_carry`'s cover holds at the erased `P`, and the walk
domain contains its line. -/
def CastCover (r : (epbsSystem ep V).Run) (z : Time) (Q : Lock → Nat → Prop) : Prop :=
  ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
    ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      RelayedHeads r (a.slot - 1) (r.2.key a.signer) j →
      RelayedResolved r (a.slot - 1) (r.2.key a.signer) j →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        r.2.point.HonestAt (r.2.key a.signer) q.time →
      ∀ A, CastState r (r.2.key a.signer) j q a A →
      ∀ st : Goldilocks.Store (Family.params (Reads.atCut r (r.2.key a.signer) (j + 1))).toParams
          (Header (Fintype.card V)),
        st.Reachable
          (epbsAC (Family.params (Reads.atCut r (r.2.key a.signer) (j + 1)))).genesisPayload →
        q.frame = eraseFrame st.toFrame →
        (Reads.atCut r (r.2.key a.signer) j).node.fg.tree ⊆ st.tree →
        st.tree ⊆ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree →
        P ∈ st.tree → st.Anc st.F P → ¬ Goldilocks.Anc (HonestBlocks r) P st.F →
        let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
        let Φ := q.frame
        let t := q.time
        let b := eraseBlock P
        (∃ S : Finset (Fin sp.n), sp.committeeSize ≤ 2 * S.card ∧
            (∀ k ∈ S, k ∈ (AC.views sp A Φ t false).participants ∧
              (1 < ((AC.views sp A Φ t false).held.filter
                  fun (v : HeadVote sp.n) => v.signer = k).card ∨
                ∃ c ∈ (AC.views sp A Φ t false).held, c.signer = k ∧
                  c ∈ (AC.views sp A Φ t false).support ∧
                  Extends Φ ⟨b.root, .pending⟩ c.target)) ∧
            ((AC.views sp A Φ t false).participants.filter fun k => k ∉ S ∨
              1 < ((AC.views sp A Φ t false).held.filter
                fun (v : HeadVote sp.n) => v.signer = k).card).card < S.card) ∧
          (∀ a d, (AC.walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
            ∀ x, Extends Φ ⟨Φ.F.root, .pending⟩ x → Extends Φ x ⟨b.root, .pending⟩ → d x)

theorem castCover_iff {z : Time} {Q : Lock → Nat → Prop} :
    CastCover r z Q ↔
  ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
    ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      RelayedHeads r (a.slot - 1) (r.2.key a.signer) j →
      RelayedResolved r (a.slot - 1) (r.2.key a.signer) j →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        r.2.point.HonestAt (r.2.key a.signer) q.time →
      ∀ A, CastState r (r.2.key a.signer) j q a A →
      ∀ st : Goldilocks.Store (Family.params (Reads.atCut r (r.2.key a.signer) (j + 1))).toParams
          (Header (Fintype.card V)),
        st.Reachable
          (epbsAC (Family.params (Reads.atCut r (r.2.key a.signer) (j + 1)))).genesisPayload →
        q.frame = eraseFrame st.toFrame →
        (Reads.atCut r (r.2.key a.signer) j).node.fg.tree ⊆ st.tree →
        st.tree ⊆ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree →
        P ∈ st.tree → st.Anc st.F P → ¬ Goldilocks.Anc (HonestBlocks r) P st.F →
        let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
        let Φ := q.frame
        let t := q.time
        let b := eraseBlock P
        (∃ S : Finset (Fin sp.n), sp.committeeSize ≤ 2 * S.card ∧
            (∀ k ∈ S, k ∈ (AC.views sp A Φ t false).participants ∧
              (1 < ((AC.views sp A Φ t false).held.filter
                  fun (v : HeadVote sp.n) => v.signer = k).card ∨
                ∃ c ∈ (AC.views sp A Φ t false).held, c.signer = k ∧
                  c ∈ (AC.views sp A Φ t false).support ∧
                  Extends Φ ⟨b.root, .pending⟩ c.target)) ∧
            ((AC.views sp A Φ t false).participants.filter fun k => k ∉ S ∨
              1 < ((AC.views sp A Φ t false).held.filter
                fun (v : HeadVote sp.n) => v.signer = k).card).card < S.card) ∧
          (∀ a d, (AC.walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
            ∀ x, Extends Φ ⟨Φ.F.root, .pending⟩ x → Extends Φ x ⟨b.root, .pending⟩ → d x) :=
  Iff.rfl

/-- **Named input: the pre-cast locks are on `P`'s line** (the source of stock's `hlocks`,
`locks_compatibleU`, Goldilocks/Lemmas/AC/Steps/Unlock.lean:115; the later-slot form of S4's
`castLocks_comparable`, Batch/CastLocksLine.lean). Under the premises of `LockCarryCore`, at a
pre-cast state `A` of the cast with the lock provenance of `walkInput_of_head_cast_locks_own`
that has not voted in the cast's slot nor pooled the cast, every lock of `A` of the batch slot or
later is refined-comparable with `⟨P, PENDING⟩` among the honest blocks. -/
def CastLockLine (r : (epbsSystem ep V).Run) (z : Time) (Q : Lock → Nat → Prop) : Prop :=
  ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
    ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      RelayedHeads r (a.slot - 1) (r.2.key a.signer) j →
      RelayedResolved r (a.slot - 1) (r.2.key a.signer) j →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        r.2.point.HonestAt (r.2.key a.signer) q.time →
      ∀ A : State (Fintype.card V), (∀ u, (a, u) ∉ A.heads) →
        A.voted ≠ ((Family.params (Reads.atCut r (r.2.key a.signer) j)).slot q.time : Int) →
        (∀ l ∈ A.locks,
          (∃ l₀ ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.locks, l₀.slot = l.slot ∧
            l₀.fast = l.fast ∧ l₀.expiry = l.expiry ∧
            LocalExtends (Reads.atCut r (r.2.key a.signer) (j + 1)) l.target l₀.target) ∨
          ∃ q' ∈ Reads.talliesAt r (r.2.key a.signer) j, q'.slot = l.slot ∧
            (q'.kind = .optimistic → l.fast = true) ∧
            (∃ x, Compat.Confirms (Family.params (Reads.atCut r (r.2.key a.signer) j)) q' x ∧
              LocalExtends (Reads.atCut r (r.2.key a.signer) (j + 1)) l.target x) ∧
            (∀ B ∈ q'.frame.tree, ∃ D ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree,
              eraseBlock D = eraseBlock B) ∧
            ∀ c ∈ q'.heads.held ∪ q'.heads.support, c.slot = q'.slot ∧ ∃ u, (c, u) ∈ A.heads) →
        ∀ l' ∈ A.locks, a.slot - 1 ≤ l'.slot → NodesComparable r ⟨P.root, .pending⟩ l'.target

theorem castLockLine_iff {z : Time} {Q : Lock → Nat → Prop} :
    CastLockLine r z Q ↔
  ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
    ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      RelayedHeads r (a.slot - 1) (r.2.key a.signer) j →
      RelayedResolved r (a.slot - 1) (r.2.key a.signer) j →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        r.2.point.HonestAt (r.2.key a.signer) q.time →
      ∀ A : State (Fintype.card V), (∀ u, (a, u) ∉ A.heads) →
        A.voted ≠ ((Family.params (Reads.atCut r (r.2.key a.signer) j)).slot q.time : Int) →
        (∀ l ∈ A.locks,
          (∃ l₀ ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.locks, l₀.slot = l.slot ∧
            l₀.fast = l.fast ∧ l₀.expiry = l.expiry ∧
            LocalExtends (Reads.atCut r (r.2.key a.signer) (j + 1)) l.target l₀.target) ∨
          ∃ q' ∈ Reads.talliesAt r (r.2.key a.signer) j, q'.slot = l.slot ∧
            (q'.kind = .optimistic → l.fast = true) ∧
            (∃ x, Compat.Confirms (Family.params (Reads.atCut r (r.2.key a.signer) j)) q' x ∧
              LocalExtends (Reads.atCut r (r.2.key a.signer) (j + 1)) l.target x) ∧
            (∀ B ∈ q'.frame.tree, ∃ D ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree,
              eraseBlock D = eraseBlock B) ∧
            ∀ c ∈ q'.heads.held ∪ q'.heads.support, c.slot = q'.slot ∧ ∃ u, (c, u) ∈ A.heads) →
        ∀ l' ∈ A.locks, a.slot - 1 ≤ l'.slot → NodesComparable r ⟨P.root, .pending⟩ l'.target :=
  Iff.rfl

/-- **Named input: FG at the cast.** For a lock of `Q` with beacon `P` and an honest HEAD ballot
`a` of a later slot emitted at event `j`, given the induction's facts at `j` (the locks of `Q`
held by `j` comparable with `P`, the earlier honest ballots of later slots above `P`), the
finalized block of the frame each tally emitting `a` reads is an honest block comparable with `P`
(stock's vote-domain disjunction `hdomain` at the cast frame,
Goldilocks/Lemmas/Growing/Healing/Kernel/VoteDomain.lean:33-185). After the reset it follows
from the attestation sources (`fgAtCast_of_sources`); in a frame window from the window, where
the call store's finalized block is below `P` (`fgAtCast_of_frameWindow`, D1). -/
def FGAtCast (r : (epbsSystem ep V).Run) (z : Time) (Q : Lock → Nat → Prop) : Prop :=
  ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
    ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        r.2.point.HonestAt (r.2.key a.signer) q.time →
        ∃ X ∈ HonestBlocks r, X.root = q.frame.F.root ∧
          (Goldilocks.Anc (HonestBlocks r) P X ∨ Goldilocks.Anc (HonestBlocks r) X P)

theorem fgAtCast_iff {z : Time} {Q : Lock → Nat → Prop} : FGAtCast r z Q ↔
    ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
      ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
        (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
        (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
        ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
          r.2.point.HonestAt (r.2.key a.signer) q.time →
          ∃ X ∈ HonestBlocks r, X.root = q.frame.F.root ∧
            (Goldilocks.Anc (HonestBlocks r) P X ∨ Goldilocks.Anc (HonestBlocks r) X P) :=
  Iff.rfl

/-- **The cast frame's finalized block is comparable with a high honest block** `P`, under the
horizon fault bound, given the lines up to the cast of a family `Q` sourcing the honest
attestations above `H`: it names the cast store's finalized block, which is comparable with `P`
(`castFinalized_comparable`). No slot bound on the store is needed; when the frame's finalized
block is above `P`, every HEAD of the cast is above `P` (`castF_anc_or_ballotAbove`). -/
theorem castFrameFinalized_comparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    (hf : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V) {H : Nat}
    {Q : Lock → Nat → Prop} (hA : AttSourcedByLock r Q H) {P : Beacon (Fintype.card V)}
    {x : V} {i : Nat} (hi : i ≤ r.2.events.length) (hx : r.2.point.HonestAt x (r.2.cutTime i))
    (hPx : P ∈ (Reads.atCut r x i).node.fg.tree)
    (hPh : H < ((Reads.atCut r x i).node.fg.σ P.root).h) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (hqa : q.emittedHead = some a)
    (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    (hlines : ∀ l n, n ≤ j → Q l n → RootsComparable r l.target.root P.root) :
    ∃ X ∈ HonestBlocks r, X.root = q.frame.F.root ∧
      (Goldilocks.Anc (HonestBlocks r) P X ∨ Goldilocks.Anc (HonestBlocks r) X P) := by
  obtain ⟨e, he, -⟩ := cast_event r hv hq hqa
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨st, hst, -, hfr, -, hhi, -⟩ := Family.castStore_of_cast hq hqa
  have hsubH := store_subset_honestBlocks hv hjl hvh
  refine ⟨st.F, hsubH (hhi (Goldilocks.Store.cache_invariants _ _ _ st hst).1), ?_,
    castFinalized_comparable hv hnc hf hA hi hx hPx hPh hjl hvh hst hhi hlines⟩
  rw [hfr]; rfl

/-- **At an honest cast, the frame's finalized block is below a high honest block `P`, or the
cast is above `P`** (`castFrameFinalized_comparable`, `ballotAbove_of_le_castF`). -/
theorem castF_anc_or_ballotAbove (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    (hf : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V) {H : Nat}
    {Q : Lock → Nat → Prop} (hA : AttSourcedByLock r Q H) {P : Beacon (Fintype.card V)}
    (hP : P ∈ HonestBlocks r)
    {x : V} {i : Nat} (hi : i ≤ r.2.events.length) (hx : r.2.point.HonestAt x (r.2.cutTime i))
    (hPx : P ∈ (Reads.atCut r x i).node.fg.tree)
    (hPh : H < ((Reads.atCut r x i).node.fg.σ P.root).h) {j : Nat}
    {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j) (hqa : q.emittedHead = some a)
    (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    (hlines : ∀ l n, n ≤ j → Q l n → RootsComparable r l.target.root P.root) :
    (∃ X ∈ HonestBlocks r, X.root = q.frame.F.root ∧ Goldilocks.Anc (HonestBlocks r) X P) ∨
      BallotAbove r P.root a := by
  have hcut : r.2.cutTime (j + 1) = q.time := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hq hqa
    simp only [Model.Run.cutTime, hev]; exact het
  obtain ⟨X, hX, hXr, hPX | hXP⟩ :=
    castFrameFinalized_comparable hv hnc hf hA hi hx hPx hPh hq hqa (hcut ▸ hqh) hlines
  · right
    obtain ⟨e, he, -⟩ := cast_event r hv hq hqa
    have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
    obtain ⟨st, hst, -, hfr, -, hhi, -⟩ := Family.castStore_of_cast hq hqa
    have hsubH := store_subset_honestBlocks hv hjl (hcut ▸ hqh)
    have hcoh := heldBlocks_coherent hv hnc
    obtain rfl : st.F = X := hcoh.1
      (honestBlocks_subset_held (hsubH (hhi (Goldilocks.Store.cache_invariants _ _ _ st hst).1)))
      (honestBlocks_subset_held hX) (show st.F.root = X.root by rw [hXr, hfr]; rfl)
    exact ballotAbove_of_le_castF hv hq hqa hqh hfr hhi hP hPX
  · exact Or.inl ⟨X, hX, hXr, hXP⟩

/-- **FG at the cast after the reset**, under the horizon fault bound, from a family `Qs` of
attestation sources above `H` whose locks held by `z` are in `Q`, with `Q`'s beacons above `H`
(`castFrameFinalized_comparable`). -/
theorem fgAtCast_of_sources (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    (hf : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V) {H : Nat}
    {z : Time} {Q Qs : Lock → Nat → Prop} (hA : AttSourcedByLock r Qs H)
    (hQs : ∀ l n, Qs l n → n ≤ r.2.events.length → r.2.cutTime n ≤ z → Q l n)
    (hQh : ∀ l n, Q l n → HighAt r H l.target.root) : FGAtCast r z Q := by
  intro l n hl P hP hPr a j ha hjz _ hlinesQ _ q hq hqa hqh
  have hcoh := heldBlocks_coherent hv hnc
  have hjl := emittedAt_lt_length hv ha
  have hcut : r.2.cutTime (j + 1) = q.time := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hq hqa
    simp only [Model.Run.cutTime, hev]; exact het
  have hlines : ∀ l' n', n' ≤ j → Qs l' n' → RootsComparable r l'.target.root P.root :=
    fun l' n' hn' h => hlinesQ l' n' hn' (hQs l' n' h (by omega)
      ((cutTime_le hv (by omega) (by omega)).trans hjz))
  obtain ⟨x, i, hi, hx, X, hX, hXr, hXh⟩ := highAt_iff.mp (hPr ▸ hQh l n hl)
  have hXP : X = P := hcoh.1 (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨x, i, hX⟩)
    (honestBlocks_subset_held hP) hXr
  rw [hXP] at hX hXh
  exact castFrameFinalized_comparable hv hnc hf hA hi hx hX hXh hq hqa (hcut ▸ hqh) hlines

/-- **The carry step from FG at the cast and the cast premises** (stock's transfer shape,
FastVotes.lean:83-121). The cast frame's finalized block is comparable with `P` (`FGAtCast`):
when `P` is below it, the cast is above `P` (`ballotAbove_of_le_castF`); otherwise the voter's
finalized block at the cut, below the frame's, is below `P`, so `P` is held at the cut with its
line ready (`CastLineReady`), held by the cast store, and `AC.tryHead_carry` at the erased `P`
with `CastCover` and `CastLockLine` makes the cast above `P` (`ballotAbove_of_cast`). -/
theorem lockCarryCore_of_castCover (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {z : Time} {Q : Lock → Nat → Prop}
    (hFG : FGAtCast r z Q) (hC : CastCover r z Q) (hL : CastLockLine r z Q) :
    LockCarryCore r z Q := by
  refine lockCarryCore_iff.mpr ?_
  intro l n hl P hP hPr a j ha hjz hlt hlinesQ hprior hRH hRR hLR
  have hFGa := hFG l n hl P hP hPr a j ha hjz hlt hlinesQ hprior
  rw [← hPr]
  set v := r.2.key a.signer
  obtain ⟨q, hq, hqa, hqh⟩ := emittedAt_iff.mp ha
  obtain ⟨X, hX, hXr, hPX⟩ := hFGa q hq hqa hqh
  have hcoh := heldBlocks_coherent hv hnc
  have hjl := emittedAt_lt_length hv ha
  have hcut : r.2.cutTime (j + 1) = q.time := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hq hqa
    simp only [Model.Run.cutTime, hev]; exact het
  have hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)) := hcut ▸ hqh
  have hsubH : (Reads.atCut r v (j + 1)).node.fg.tree ⊆ HonestBlocks r :=
    store_subset_honestBlocks hv hjl hvh
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  obtain ⟨st, hst, -, hfr, hlo, hhi, -⟩ := Family.castStore_of_cast hq hqa
  have hXs : st.F = X := hinj (hsubH (hhi (Goldilocks.Store.cache_invariants _ _ _ st hst).1)) hX
    (show st.F.root = X.root by rw [hXr, hfr]; rfl)
  subst hXs
  by_cases hnPF : Goldilocks.Anc (HonestBlocks r) P st.F
  · exact ballotAbove_of_le_castF hv hq hqa hqh hfr hhi hP hnPF
  have hFP' := hPX.resolve_left hnPF
  -- the voter's finalized block at the cut is below the frame's
  have hRj := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v j)).1
  obtain ⟨st₀, hfr₀, -, hF₀, -, -, -, -⟩ := castFrame_facts hv hq hqa
  have hFj := store_tree_mono_atCut r v hjl (Goldilocks.Store.cache_invariants _ _ _ _ hRj).1
  have hst₀F : st₀.F ∈ (Reads.atCut r v (j + 1)).node.fg.tree := by
    by_cases he : (Reads.atCut r v j).node.fg.F = st₀.F
    · exact he ▸ hFj
    · exact (Goldilocks.Anc.mem hF₀ he).2
  have h₀ : st₀.F = st.F := hinj (hsubH hst₀F)
    (hsubH (hhi (Goldilocks.Store.cache_invariants _ _ _ st hst).1))
    (show st₀.F.root = st.F.root by
      have h1 : q.frame.F.root = st₀.F.root := by rw [hfr₀]; rfl
      have h2 : q.frame.F.root = st.F.root := by rw [hfr]; rfl
      exact h1.symm.trans h2)
  have hFP : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F P :=
    (h₀ ▸ hF₀.mono hsubH).trans hFP'
  obtain ⟨hPs, hPj, hready⟩ := castLineReady_iff.mp (hLR hFP)
  obtain ⟨A, hOwn, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hvot,
    hlocksA, -⟩ :=
    walkInput_of_head_cast_locks_own hv hq hqa hvh
  have hA' : CastState r v j q a A :=
    ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  obtain ⟨⟨-, -, hE, hO⟩, -, -, -, -, -, -, -, -, -, -, ⟨self, e, he, hm⟩, -⟩ := id hA'
  have hPst := hlo hPj
  have hheldS : ∀ B ∈ st.tree, B ∈ HeldBlocks r :=
    fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨v, j + 1, hhi h⟩
  have hFPst : st.Anc st.F P :=
    storeAnc_of_held_anc hcoh hst hheldS (hFP'.mono honestBlocks_subset_held) hPst
  obtain ⟨-, -, -, -, hTree, hRoot, hF, hAnch⟩ := castFrame_facts hv hq hqa
  have hb : eraseBlock P ∈ q.frame.tree := by rw [hfr]; exact ⟨P, ⟨hPst, hFPst⟩, rfl⟩
  have hFb := hAnch ⟨(eraseBlock P).root, .pending⟩ ⟨_, hb, rfl⟩
  -- the voter's live locks are on `P`'s line, in the cast frame
  have hLA := hL l n hl P hP hPr a j ha hjz hlt hlinesQ hprior hRH hRR q hq hqa hqh
    A hOwn hvot hlocksA
  have hstH : st.tree ⊆ HonestBlocks r := fun _ h => hsubH (hhi h)
  have hLocks : ∀ l' ∈ A.locks, (Family.params (Reads.atCut r v j)).slot q.time - 1 ≤ l'.slot →
      (Family.params (Reads.atCut r v j)).slot q.time ≤ l'.expiry →
      (∃ B ∈ q.frame.tree, B.root = l'.target.root) →
      Extends q.frame ⟨(eraseBlock P).root, .pending⟩ l'.target ∨
        Extends q.frame l'.target ⟨(eraseBlock P).root, .pending⟩ := by
    intro l' hl' hsl _ hroot
    rw [← h2] at hsl
    have hc : NodesComparable r ⟨P.root, .pending⟩ l'.target := hLA l' hl' hsl
    have hPf : ∃ X ∈ (eraseFrame st.toFrame).tree, X.root = (⟨P.root, .pending⟩ : Node).root :=
      ⟨eraseBlock P, hfr ▸ hb, rfl⟩
    have hlf : ∃ X ∈ (eraseFrame st.toFrame).tree, X.root = l'.target.root := hfr ▸ hroot
    rw [hfr]
    rcases nodesComparable_iff.mp hc with h | h
    · exact Or.inl (frame_extends_of_runExtends hinj hst hstH hPf hlf h)
    · exact Or.inr (frame_extends_of_runExtends hinj hst hstH hlf hPf h)
  have hbs : (eraseBlock P).slot < (Family.params (Reads.atCut r v j)).slot q.time :=
    h2 ▸ hPs
  obtain ⟨⟨S, hc, hS, hCount⟩, hWalk⟩ := hC l n hl P hP hPr a j ha hjz hlt hlinesQ hprior hRH
    hRR q hq hqa hqh A hA' st hst hfr hlo hhi hPst hFPst hnPF
  refine ballotAbove_of_cast hv hnc hq hqa hqh hP hb rfl ?_
  exact AC.tryHead_carry hTree hRoot hF hb hbs hFb S hc hS hCount hLocks hWalk hAnch
    (hready q hq hqa A hE hO) self e he a hm

end Consensus.EpbsGoldilocks

end
