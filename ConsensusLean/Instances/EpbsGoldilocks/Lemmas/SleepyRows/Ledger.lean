module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Economics
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant

/-! # From run ancestry to the confirmed ledger

A proposal whose PENDING node is a run ancestor of a ready reader's confirmed tip is
on that reader's confirmed chain, with some status. Its input transactions are then in
the reader's confirmed ledger, whatever the status. -/

public section

namespace Consensus.EpbsGoldilocks

/-- **Refined ancestry moves to a smaller frame, from the tip down.** The smaller tree holds
the tip, shares roots with the larger tree only on equal blocks, and holds the parent of each
of its blocks that the larger tree holds. -/
theorem extends_pullback {n : Nat} {Φ Ψ : Frame n}
    (hSame : ∀ X ∈ Φ.tree, ∀ Y ∈ Ψ.tree, X.root = Y.root → X = Y)
    (hParent : ∀ Y ∈ Ψ.tree, ∀ X ∈ Φ.tree, Y.parent = some X.root → X ∈ Ψ.tree)
    {x y : Node} (hy : ∃ Y ∈ Ψ.tree, Y.root = y.root) (h : Extends Φ x y) :
    Extends Ψ x y ∧ ∃ X ∈ Ψ.tree, X.root = x.root := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨.refl, hy⟩
  | head he _ ih =>
    obtain ⟨ih, Z, hZ, hZr⟩ := ih
    obtain ⟨A, hA, hAr, he⟩ := he
    rcases he with he | ⟨hp, C, hC, hCr, hbind⟩
    · obtain rfl := hSame A hA Z hZ (he.2.1.symm.trans hZr.symm)
      exact ⟨.head ⟨A, hZ, hAr, Or.inl he⟩ ih, A, hZ, hAr⟩
    · obtain rfl := hSame C hC Z hZ (hCr.trans hZr.symm)
      have hA' := hParent C hZ A hA hbind.1
      exact ⟨.head ⟨A, hA', hAr, Or.inr ⟨hp, C, hZ, hCr, hbind⟩⟩ ih, A, hA', hAr⟩

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

/-- Every block an honest node holds is a wire proposal or the genesis block. -/
theorem honestBlock_cases {X : Beacon (Fintype.card V)} (hX : X ∈ HonestBlocks r) :
    WireProposal ep r X ∨ (X.parent = none ∧ X.root = ep.genesisRoot) := by
  obtain ⟨y, i, t, -, -, -, -, hXt⟩ := hX
  have hmem : X ∈ (Reads.atCut r y i).node.ac.blocks.map Prod.fst :=
    (Family.store_header_retained r y i X).mp hXt
  by_cases hg : X.parent.isSome = true ∨ X.root ≠ ep.genesisRoot
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
    have hs := (Family.seenFrom_iff _ _ _).mp (Family.seenFrom_atCut r y i)
    obtain ⟨o, ho, it, hm, ha, hb⟩ := hs.2.2.2 e he hg
    obtain ⟨w, τ, outer, hc, hp⟩ := hs.1 o ho
    exact Or.inl ⟨w, τ, outer, hc, o, hp, it, hm, ha, hb⟩
  · push Not at hg
    exact Or.inr ⟨Option.not_isSome_iff_eq_none.mp (by simp [hg.1]), hg.2⟩

private theorem taggedRoot_ne (g h : Nat) : Wire.taggedRoot g h ≠ g := by
  unfold Wire.taggedRoot
  split <;> omega

private theorem wire_root_ne {X : Beacon (Fintype.card V)} (h : WireProposal ep r X) :
    X.root ≠ ep.genesisRoot := by
  obtain ⟨-, -, -, -, -, -, it, -, -, hb⟩ := h
  have he : X.root = (it.beacon ep.genesisRoot (r.2.hash it) X.proposer).root := congrArg _ hb
  rw [he]
  exact taggedRoot_ne _ _

/-- Honest blocks carry no payment evidence: the store holds the retained AC headers. -/
private theorem erase_honest {X : Beacon (Fintype.card V)} (hX : X ∈ HonestBlocks r) :
    eraseBlock X = X := by
  obtain ⟨y, i, -, -, -, -, -, hXt⟩ := hX
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ((Family.store_header_retained r y i X).mp hXt)
  have h := ((Family.headers_iff _).mp (Family.headers_atCut r y i) e he).2.1
  obtain ⟨⟨_, _, _, _, _, _, ⟨_, _, _, ev⟩⟩, _⟩ := e
  change ev = [] at h
  subst h
  rfl

/-- A block in an honest node's store is honest and equals its erasure. -/
theorem store_honest_erased (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    (hj : HonestCut r v j) {Q : Beacon (Fintype.card V)}
    (hQ : Q ∈ (Reads.atCut r v j).node.fg.tree) :
    eraseBlock Q ∈ HonestBlocks r ∧ eraseBlock Q = Q := by
  have hh := honestBlocks_of_cut hv hj hQ
  obtain ⟨e, he, hee⟩ := List.mem_map.mp ((Family.store_header_retained r v j Q).mp hQ)
  have h := ((Family.headers_iff _).mp (Family.headers_atCut r v j) e he).2.1
  have hQe : eraseBlock Q = Q := by
    subst hee
    obtain ⟨⟨_, _, _, _, _, _, ⟨_, _, _, ev⟩⟩, _⟩ := e
    change ev = [] at h
    subst h
    rfl
  exact ⟨hQe ▸ hh, hQe⟩

/-- The erased frame of an honest cut holds only honest blocks. -/
theorem frame_honest (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat} (hj : HonestCut r v j) :
    ∀ X ∈ (eraseFrame (Goldilocks.Node.frame (Reads.atCut r v j).node)).tree,
      X ∈ HonestBlocks r := by
  rintro _ ⟨Q, hQ, rfl⟩
  exact (store_honest_erased hv hj hQ.1).1

/-- **Honest blocks have distinct roots** on an excuse-free run: `honestBlocks_same_header`
without the erasure. -/
theorem honestBlocks_root_inj (hclean : CleanRun r) :
    Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
  fun X hX Y hY hr => by
    rw [← erase_honest hX, ← erase_honest hY]
    exact honestBlocks_same_header hclean.1 hclean.2 hX hY hr

/-- The cuts before the end cut of a nonnegative time are at most that time. -/
private theorem cutTime_le_of_lt_endCut (hv : (epbsSystem ep V).Valid r) {u : Time} (hu : 0 ≤ u)
    {k : Nat} (hk : k < ((epbsSystem ep V).trace r).endCut u) : evtTime r k ≤ u := by
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  let tr := (epbsSystem ep V).trace r
  have hspec : tr.cutTime (tr.endCut u) ≤ u :=
    Nat.findGreatest_spec (P := fun i => tr.cutTime i ≤ u) (Nat.zero_le _)
      (by rw [hl.cutTime_zero]; exact hu)
  have hle : tr.endCut u ≤ tr.cuts := Nat.findGreatest_le _
  exact (hl.cutTime_mono (k + 1) _ hk hle).trans hspec

/-- The end cut of a nonnegative time is at that time or earlier. -/
theorem cutTime_endCut_le (hv : (epbsSystem ep V).Valid r) {u : Time} (hu : 0 ≤ u) :
    r.2.cutTime (((epbsSystem ep V).trace r).endCut u) ≤ u := by
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  let tr := (epbsSystem ep V).trace r
  exact Nat.findGreatest_spec (P := fun i => tr.cutTime i ≤ u) (Nat.zero_le _)
    (by rw [hl.cutTime_zero]; exact hu)

/-- A reader honest at a nonnegative time reads at an honest cut. -/
theorem honestCut_endCut (hv : (epbsSystem ep V).Valid r) {y : V} {u : Time} (hu : 0 ≤ u)
    (hy : r.2.point.HonestAt y u) : HonestCut r y (((epbsSystem ep V).trace r).endCut u) :=
  ⟨Nat.findGreatest_le _, fun hf => hy (r.2.faultyAt_mono (cutTime_endCut_le hv hu) hf)⟩

/-- The FG store of a reader honest at its read holds only honest blocks. -/
theorem store_honest (hv : (epbsSystem ep V).Valid r) {y : V} {u : Time} (hu : 0 ≤ u)
    (hy : r.2.point.HonestAt y u) {X : Beacon (Fintype.card V)}
    (hX : X ∈ (localAt ep r y u).node.fg.tree) : X ∈ HonestBlocks r :=
  ⟨y, _, u, Nat.findGreatest_le _, hu, fun _ hk => cutTime_le_of_lt_endCut hv hu hk, hy, hX⟩

/-- Refined ancestry in a frame is ancestry in any frame whose tree is larger. -/
theorem extends_mono {n : Nat} {Φ Ψ : Frame n} (hsub : ∀ X ∈ Φ.tree, X ∈ Ψ.tree)
    {x y : Node} (h : Extends Φ x y) : Extends Ψ x y := by
  induction h with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨B, hB, hBr, he⟩ := he
    refine ih.tail ⟨B, hsub B hB, hBr, he.imp id fun ⟨hp, C, hC, hCr, hb⟩ =>
      ⟨hp, C, hsub C hC, hCr, hb⟩⟩

/-- **The confirmed read of an honest reader extends its finalized root**, in the run. -/
theorem F_le_confirmedRead (hv : (epbsSystem ep V).Valid r) {y : V} {u : Time} (hu : 0 ≤ u)
    (hy : r.2.point.HonestAt y u) :
    RunExtends r ⟨(localAt ep r y u).node.fg.F.root, .pending⟩ (confirmedRead r y u) := by
  classical
  let j := ((epbsSystem ep V).trace r).endCut u
  let L := Reads.atCut r y j
  let Φ := Goldilocks.Node.frame L.node
  obtain ⟨-, -, ⟨Z, hZ, -⟩, -, -⟩ := Family.frame_wellFormed_atCut r y j
  have hloc : Extends Φ ⟨Φ.F.root, .pending⟩ (confirmedRead r y u) := by
    change Extends Φ _ (AC.refinedTip (Family.params L) L.node.ac Φ L.time)
    unfold AC.refinedTip
    dsimp only
    have getD : ∀ (o : Option Node) (d : Node), Extends Φ ⟨Φ.F.root, .pending⟩ d →
        (∀ x, o = some x → Extends Φ ⟨Φ.F.root, .pending⟩ x) →
        Extends Φ ⟨Φ.F.root, .pending⟩ (o.getD d)
    | none, _, hd, _ => hd
    | some x, _, _, hx => hx x rfl
    exact getD _ _ .refl fun x hd => (Confirmation.deepest_spec hd).1.1
  exact ⟨Z, store_honest hv hu hy hZ.1,
    extends_mono (Ψ := ⟨HonestBlocks r, Z, ∅⟩)
      (fun X (hX : X ∈ Φ.tree) => store_honest hv hu hy hX.1) hloc⟩

/-- Genesis is below every block an honest node holds, in the run. -/
theorem genesis_le_store (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    (hj : HonestCut r v j) {B : Beacon (Fintype.card V)}
    (hB : B ∈ (Reads.atCut r v j).node.fg.tree) :
    RunExtends r ⟨ep.genesisRoot, .pending⟩ ⟨B.root, .pending⟩ := by
  let S := (Reads.atCut r v j).node.fg
  obtain ⟨hr, hb, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r v j)
  have hacc := Goldilocks.Store.accepted_tree _ _ _ _ hr
  have hmem : ∀ X ∈ S.tree, X ∈ HonestBlocks r := fun X hX => honestBlocks_of_cut hv hj hX
  have hg := hacc.2.2.1
  refine ⟨_, hmem _ hg, ?_⟩
  have h := hacc.2.2.2 B hB
  clear hB
  induction h with
  | refl => exact .refl
  | tail _ edge ih =>
    obtain ⟨hP, hC, hpar⟩ := edge
    obtain ⟨s, hs⟩ := boundTree_iff.mp hb _ hC _ hP hpar
    have hn : s ≠ .pending := by rintro rfl; exact hs.2.2
    have e₁ : RefinedEdge ⟨HonestBlocks r, S.F, ∅⟩ ⟨_, .pending⟩ ⟨_, s⟩ :=
      ⟨_, hmem _ hP, rfl, Or.inl ⟨rfl, rfl, hn⟩⟩
    have e₂ : RefinedEdge ⟨HonestBlocks r, S.F, ∅⟩ ⟨_, s⟩ ⟨_, .pending⟩ :=
      ⟨_, hmem _ hP, rfl, Or.inr ⟨rfl, _, hmem _ hC, rfl, hs⟩⟩
    exact (ih.tail e₁).tail e₂

/-- The erased store of a node, as a frame rooted at its finalized block. -/
noncomputable def storeFrame (r : (epbsSystem ep V).Run) (v : V) (j : Nat) :
    Frame (Fintype.card V) :=
  ⟨eraseBlock '' (Reads.atCut r v j).node.fg.tree, eraseBlock (Reads.atCut r v j).node.fg.F, ∅⟩

theorem storeFrame_tree (v : V) (j : Nat) :
    (storeFrame r v j).tree = eraseBlock '' (Reads.atCut r v j).node.fg.tree := by rfl

/-- **Run ancestry down to a node of an honest store is ancestry in that store.** -/
theorem extends_store_of_run (hclean : CleanRun r) {v : V} {j : Nat} (hj : HonestCut r v j)
    {x z : Node} (hz : ∃ Z ∈ (storeFrame r v j).tree, Z.root = z.root) (h : RunExtends r x z) :
    Extends (storeFrame r v j) x z ∧ ∃ X ∈ (storeFrame r v j).tree, X.root = x.root := by
  have hv := hclean.1
  have hinj := honestBlocks_root_inj hclean
  have hΨ : ∀ X ∈ (storeFrame r v j).tree, X ∈ HonestBlocks r := by
    rintro _ ⟨Q, hQ, rfl⟩
    exact (store_honest_erased hv hj hQ).1
  have hSame : ∀ X ∈ HonestBlocks r, ∀ Y ∈ (storeFrame r v j).tree, X.root = Y.root → X = Y :=
    fun X hX Y hY he => hinj hX (hΨ Y hY) he
  obtain ⟨hr, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r v j)
  have hParent : ∀ Y ∈ (storeFrame r v j).tree, ∀ X ∈ HonestBlocks r, Y.parent = some X.root →
      X ∈ (storeFrame r v j).tree := by
    rintro _ ⟨Q, hQ, rfl⟩ X hX hp
    obtain ⟨C, hC, hCr⟩ := Store.parent_held hr hQ hp
    have hC' := store_honest_erased hv hj hC
    have hXC : X = eraseBlock C := hinj hX hC'.1 (show X.root = (eraseBlock C).root from hCr.symm)
    exact ⟨C, hC, hXC.symm⟩
  obtain ⟨C, hC, hext⟩ := h
  exact extends_pullback (Φ := ⟨HonestBlocks r, C, ∅⟩) hSame hParent hz hext

/-- **Store ancestry from a node of the frame stays in the frame.** -/
theorem extends_frame_of_store (hclean : CleanRun r) {v : V} {j : Nat} (hj : HonestCut r v j)
    {x z : Node}
    (hx : ∃ X ∈ (eraseFrame (Goldilocks.Node.frame (Reads.atCut r v j).node)).tree, X.root = x.root)
    (h : Extends (storeFrame r v j) x z) :
    Extends (eraseFrame (Goldilocks.Node.frame (Reads.atCut r v j).node)) x z ∧
      ∃ Z ∈ (eraseFrame (Goldilocks.Node.frame (Reads.atCut r v j).node)).tree,
        Z.root = z.root := by
  have hv := hclean.1
  have hinj := honestBlocks_root_inj hclean
  have hΨ : ∀ X ∈ (storeFrame r v j).tree, X ∈ HonestBlocks r := by
    rintro _ ⟨Q, hQ, rfl⟩
    exact (store_honest_erased hv hj hQ).1
  have hΦΨ : ∀ X ∈ (eraseFrame (Goldilocks.Node.frame (Reads.atCut r v j).node)).tree,
      X ∈ (storeFrame r v j).tree := by
    rintro _ ⟨Q, hQ, rfl⟩
    exact ⟨Q, hQ.1, rfl⟩
  refine extends_transport ?_ ?_ hx h
  · intro X hX Y hY he
    exact hinj (hΨ X hX) (hΨ Y (hΦΨ Y hY)) he
  · rintro _ ⟨QB, hQB, rfl⟩ _ ⟨QC, hQC, rfl⟩ hp
    exact ⟨QC, ⟨hQC, hQB.2.tail ⟨hQB.1, hQC, hp⟩⟩, rfl⟩

/-- **Run ancestry between two nodes of an honest frame is ancestry in that frame.** -/
theorem extends_frame_of_run (hclean : CleanRun r) {v : V} {j : Nat} (hj : HonestCut r v j)
    {x z : Node}
    (hx : ∃ X ∈ (eraseFrame (Goldilocks.Node.frame (Reads.atCut r v j).node)).tree, X.root = x.root)
    (hz : ∃ Z ∈ (eraseFrame (Goldilocks.Node.frame (Reads.atCut r v j).node)).tree, Z.root = z.root)
    (h : RunExtends r x z) :
    Extends (eraseFrame (Goldilocks.Node.frame (Reads.atCut r v j).node)) x z := by
  obtain ⟨Z, hZ, hZr⟩ := hz
  obtain ⟨Q, hQ, rfl⟩ := hZ
  have h1 := extends_store_of_run hclean hj ⟨eraseBlock Q, ⟨Q, hQ.1, rfl⟩, hZr⟩ h
  exact (extends_frame_of_store hclean hj hx h1.1).1

/-- **Pending ancestry gives the exact proposal on the confirmed chain.** -/
theorem onChain_of_runExtends (hclean : CleanRun r) {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : Proposed ep r i B) {v : V} {u : Time} (hu : ReadyRead ep r v u)
    (h : RunExtends r ⟨B.root, .pending⟩ (confirmedRead r v u)) :
    ∃ status, OnChain ep r .confirmed v u B status := by
  classical
  have hv := hclean.1
  let j := ((epbsSystem ep V).trace r).endCut u
  let L := Reads.atCut r v j
  let blocks := L.node.ac.blocks.map Prod.fst
  let Ψ : Frame (Fintype.card V) := ⟨{X | X ∈ blocks}, L.node.fg.F, ∅⟩
  have hinj := honestBlocks_root_inj hclean
  have hjlen : j ≤ r.2.events.length := Nat.findGreatest_le _
  -- the reader's retained headers are honest blocks
  have hT : ∀ X ∈ Ψ.tree, X ∈ HonestBlocks r := fun X hX =>
    ⟨v, j, u, hjlen, hu.1, fun k hk => cutTime_le_of_lt_endCut hv hu.1 hk, hu.2.2.1,
      (Family.store_header_retained r v j X).mpr hX⟩
  have hSame : ∀ X ∈ HonestBlocks r, ∀ Y ∈ Ψ.tree, X.root = Y.root → X = Y :=
    fun X hX Y hY he => hinj hX (hT Y hY) he
  have hParent : ∀ Y ∈ Ψ.tree, ∀ X ∈ HonestBlocks r, Y.parent = some X.root → X ∈ Ψ.tree := by
    intro Y hY X hX hp
    obtain ⟨hr, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r v j)
    obtain ⟨Q, hQ, hQr⟩ := Store.parent_held hr ((Family.store_header_retained r v j Y).mpr hY) hp
    have hQ' : Q ∈ Ψ.tree := (Family.store_header_retained r v j Q).mp hQ
    rw [hinj hX (hT Q hQ') hQr.symm]
    exact hQ'
  -- the confirmed tip is named by a retained header
  have htip : ∃ Y ∈ Ψ.tree, Y.root = (confirmedRead r v u).root := by
    obtain ⟨-, -, ⟨Z, hZ, hZe⟩, -, -⟩ := Family.frame_wellFormed_atCut r v j
    have hZr : Z.root = (Goldilocks.Node.frame L.node).F.root := by
      have h := congrArg Goldilocks.Block.root hZe
      exact h
    have hroot : ∃ Y : Beacon (Fintype.card V), Y ∈ (Goldilocks.Node.frame L.node).tree ∧
        Y.root = (confirmedRead r v u).root := by
      change ∃ Y : Beacon (Fintype.card V), _ ∧ Y.root = (AC.refinedTip (Family.params L) L.node.ac
        (Goldilocks.Node.frame L.node) L.time).root
      unfold AC.refinedTip
      dsimp only
      have getD : ∀ (o : Option Node) (d : Node), (∃ Y ∈ (Goldilocks.Node.frame L.node).tree,
          Y.root = d.root) → (∀ x, o = some x → ∃ Y ∈ (Goldilocks.Node.frame L.node).tree,
          Y.root = x.root) → ∃ Y ∈ (Goldilocks.Node.frame L.node).tree, Y.root = (o.getD d).root
      | none, _, hd, _ => hd
      | some x, _, _, hx => hx x rfl
      exact getD _ _ ⟨Z, hZ, hZr⟩ fun x hd =>
        root_of_extends ⟨Z, hZ, hZr⟩ (Confirmation.deepest_spec hd).1.1
    obtain ⟨Y, hY, hYr⟩ := hroot
    exact ⟨Y, Family.frame_header_retained r v j Y hY, hYr⟩
  obtain ⟨C, hC, hext⟩ := h
  obtain ⟨hΨ, X, hX, hXr⟩ := extends_pullback (Φ := ⟨HonestBlocks r, C, ∅⟩) hSame hParent htip hext
  have hBw : WireProposal ep r B := ⟨r.2.key B.proposer, 4 * r.1.ΔAC * B.slot, _,
    Or.inl ⟨i, Or.inl hB.1, hB.2.choose_spec.1⟩, _,
    by rw [Model.Obj.parts_eq]; exact List.mem_cons_self, hB.2.choose_spec.2⟩
  have hXB : X = B := by
    rcases honestBlock_cases (hT X hX) with hw | ⟨-, hg⟩
    · exact Family.wire_proposal_unique r hv hclean.2 hw hBw hXr
    · exact absurd (hXr.symm.trans hg) (wire_root_ne hBw)
  subst hXB
  have hUnique := (Family.retained_headers r v j).2
  obtain ⟨status, -, hm⟩ := mem_refinedPath_of_extends (Φ := Ψ) (blocks := blocks)
    (fun _ h => h) hUnique hX hΨ
  exact ⟨status, hm⟩

/-- The input of a positive-slot beacon on the confirmed chain is in the confirmed ledger. -/
theorem mem_readAt_of_onChain {v : V} {u : Time} {B : Beacon (Fintype.card V)} {status : Status}
    (hpos : 0 < B.slot) (h : OnChain ep r .confirmed v u B status) {x : Tx}
    (hx : x ∈ Blocks.decodeTxs B.input) :
    x ∈ ((epbsSystem ep V).trace r).readAt .confirmed v u := by
  classical
  change x ∈ (Family.out (localAt ep r v u) .confirmed)
  unfold Family.out
  rw [List.mem_eraseDups, List.mem_flatMap]
  refine ⟨(B, status), h, ?_⟩
  simp only [Nat.pos_iff_ne_zero.mp hpos, ↓reduceIte]
  exact List.mem_append_left _ hx

end Consensus.EpbsGoldilocks

end
