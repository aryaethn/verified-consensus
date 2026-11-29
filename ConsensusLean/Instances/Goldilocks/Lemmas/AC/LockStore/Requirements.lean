module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Proposal.Stable
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Frame.Specific
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks.Stable
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.ToFG.Specific
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Chain
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks AC: the interface requirements 1–3 (A0.6)

The heads of the duties extend `F` (the anchor does, and the walk only descends) and end in
`viable_heads` when they start in the viable tree of their domain (a walk inside a viable tree
whose domain is closed under ancestors stops only at a viable head: below any other block of it,
the child towards a viable head is eligible, so there is a best child); the block for the FG is a
candidate below the anchor; the confirmed tip is between `Φ.F` and the head. The proposal parent
is computed on a virtually unlocked working copy, not the unchanged stored state. -/

namespace Consensus.Goldilocks.AC

variable {sp : ACParams} {FGP : Type}

/-- A nonempty set of blocks of the tree has a best block for any score. -/
private theorem exists_isBest {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ) {S : Set (Blk sp.n FGP)}
    (hS : S ⊆ Φ.tree) (hne : S.Nonempty) (score : Blk sp.n FGP → Nat) :
    ∃ C, IsBest sp score S C := by
  have hfin : S.Finite := hΦ.finite.subset hS
  obtain ⟨D, hD, hmax⟩ := hfin.exists_maximalFor score S hne
  obtain ⟨D', ⟨hD'S, hD'd⟩, hmin⟩ :=
    (hfin.subset (Set.sep_subset S fun C => score C = score D)).exists_minimalFor
      Block.root _ ⟨D, hD, rfl⟩
  refine ⟨D', hD'S, fun C hC hne => ?_⟩
  rcases lt_or_ge (score C) (score D') with h | h
  · exact Or.inl h
  have hCd : score C = score D' := le_antisymm (hD'd ▸ hmax hC (hD'd ▸ h)) h
  refine Or.inr ⟨hCd, lt_of_le_of_ne ?_ fun hr => hne (hΦ.coherent.1 (hS hC) (hS hD'S) hr.symm)⟩
  exact le_of_not_gt fun hlt => (hmin ⟨hC, hCd.trans hD'd⟩ hlt.le).not_gt hlt

/-- **A walk inside a viable tree stops at a viable head**, when its domain is closed under
ancestors and the fuel covers the blocks below its start. -/
private theorem ghost_viableHead {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ) {dom : Set (Blk sp.n FGP)}
    (hdom : dom ⊆ Φ.tree) (hdomA : ∀ B ∈ dom, ∀ X, Φ.Anc X B → X ∈ dom) (t : Time)
    (V : View sp.n) (σ : Int) :
    ∀ (fuel : Nat) (H : Blk sp.n FGP), H ∈ Φ.viableTree dom →
      {X | X ∈ Φ.viableTree dom ∧ Φ.Anc H X ∧ X ≠ H}.ncard ≤ fuel →
      ghost sp (Φ.viableTree dom) (headScore sp Φ V σ) (headEligible sp Φ t V σ) fuel H ∈
        Φ.viableHeads := by
  have hfin : ∀ H : Blk sp.n FGP, {X | X ∈ Φ.viableTree dom ∧ Φ.Anc H X ∧ X ≠ H}.Finite :=
    fun H => hΦ.finite.subset fun _ hX => hdom (Frame.viableTree_subset hX.1)
  -- below a block of the viable tree that is not a viable head, there is a viable head
  have below : ∀ H, H ∈ Φ.viableTree dom → H ∉ Φ.viableHeads →
      ∃ W ∈ Φ.viableTree dom, Φ.Anc H W ∧ W ≠ H ∧ W ∈ Φ.viableHeads := by
    intro H hH hnv
    obtain ⟨W, hWd, hWv, hHW⟩ := Frame.viableTree_witness hH
    exact ⟨W, Frame.mem_viableTree_iff.mpr
      ⟨hWd, (Frame.forkRoot_anc_of_viableTree hH).trans hHW, W, hWd, hWv, .refl⟩,
      hHW, fun h => hnv (h ▸ hWv), hWv⟩
  intro fuel
  induction fuel with
  | zero =>
    intro H hH hD
    rw [ghost]
    by_contra hnv
    obtain ⟨W, hW, hHW, hWH, -⟩ := below H hH hnv
    have := (Set.ncard_pos (hfin H)).2 ⟨W, hW, hHW, hWH⟩
    omega
  | succ f ih =>
    intro H hH hD
    rw [ghost]
    split_ifs with hb
    · obtain ⟨⟨hCv, hCp, -⟩, -⟩ := hb.choose_spec
      have hHt : H ∈ Φ.tree := hdom (Frame.viableTree_subset hH)
      have hCt : hb.choose ∈ Φ.tree := hdom (Frame.viableTree_subset hCv)
      have hHC : Φ.Anc H hb.choose := Relation.ReflTransGen.single ⟨hHt, hCt, hCp⟩
      have hCH : hb.choose ≠ H := by
        intro h
        have := hΦ.coherent.2 H hHt hb.choose hCt hCp
        rw [h] at this
        exact lt_irrefl _ this
      refine ih _ hCv (Nat.le_of_lt_succ (lt_of_lt_of_le ?_ hD))
      refine Set.ncard_lt_ncard ⟨fun X ⟨hX, hCX, hXC⟩ => ⟨hX, hHC.trans hCX, fun hXH => ?_⟩,
        fun hsub => (hsub ⟨hCv, hHC, hCH⟩).2.2 rfl⟩ (hfin H)
      subst hXH
      exact hCH (Anc.antisymm hΦ.coherent hHC hCX).symm
    · by_contra hnv
      obtain ⟨W, hW, hHW, hWH, hWv⟩ := below H hH hnv
      have hWd := Frame.viableTree_subset hW
      rcases Relation.ReflTransGen.cases_head hHW with h | ⟨c, hHc, hcW⟩
      · exact hWH h.symm
      refine hb (exists_isBest hΦ (S := {B | B ∈ Φ.viableTree dom ∧ B.parent = some H.root ∧
        headEligible sp Φ t V σ B}) (fun _ hB => hdom (Frame.viableTree_subset hB.1))
        ⟨c, ?_, hHc.2.2, ?_⟩ _)
      · exact Frame.mem_viableTree_iff.mpr ⟨hdomA W hWd c hcW,
          (Frame.forkRoot_anc_of_viableTree hH).tail hHc, W, hWd, hWv, hcW⟩
      · refine Or.inl fun ⟨W', hW', hp⟩ => hnv ?_
        have : W' = H := hΦ.coherent.1 (hΦ.viableHeads_subset hW') hHc.1
          (Option.some.inj (hp.symm.trans hHc.2.2))
        exact this ▸ hW'

/-- The finite viable-tree walk reaches a viable head in its domain if its anchor has
a viable descendant there; otherwise it stays at the anchor. -/
private theorem ghost_viable_dichotomy {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ)
    {dom : Set (Blk sp.n FGP)} (hdom : dom ⊆ Φ.tree)
    (hdomA : ∀ B ∈ dom, ∀ X, Φ.Anc X B → X ∈ dom)
    {A : Blk sp.n FGP} (hA : A ∈ Φ.tree) (hroot : Φ.Anc Φ.F A)
    (t : Time) (V : View sp.n) (σ : Int) {fuel : Nat} (hf : Φ.tree.ncard ≤ fuel) :
    let E := ghost sp (Φ.viableTree dom) (headScore sp Φ V σ)
      (headEligible sp Φ t V σ) fuel A
    ((∃ W ∈ dom, W ∈ Φ.viableHeads ∧ Φ.Anc A W) → E ∈ dom ∧ E ∈ Φ.viableHeads) ∧
    ((¬ ∃ W ∈ dom, W ∈ Φ.viableHeads ∧ Φ.Anc A W) → E = A) := by
  dsimp only
  constructor
  · intro hdesc
    have hAv : A ∈ Φ.viableTree dom := by
      obtain ⟨W, hW, hv, ha⟩ := hdesc
      exact Frame.mem_viableTree_iff.mpr
        ⟨hdomA W hW A ha, Frame.forkRoot_eq_F Φ ▸ hroot, W, hW, hv, ha⟩
    have hv := ghost_viableHead hΦ hdom hdomA t V σ fuel A hAv
      ((Set.ncard_le_ncard (fun _ hX => hdom (Frame.viableTree_subset hX.1)) hΦ.finite).trans hf)
    refine ⟨?_, hv⟩
    suffices hm : ∀ f B, B ∈ dom → ghost sp (Φ.viableTree dom)
        (headScore sp Φ V σ) (headEligible sp Φ t V σ) f B ∈ dom from
      hm fuel A (Frame.viableTree_subset hAv)
    intro f
    induction f with
    | zero => exact fun B hB => hB
    | succ f ih =>
      intro B hB
      rw [ghost]
      split_ifs with hb
      · exact ih _ (Frame.viableTree_subset hb.choose_spec.1.1)
      · exact hB
  · intro hnone
    have hn : ¬ ∃ C, IsBest sp (headScore sp Φ V σ)
        {B | B ∈ Φ.viableTree dom ∧ B.parent = some A.root ∧
          headEligible sp Φ t V σ B} C := by
      rintro ⟨C, ⟨hCv, hp, -⟩, -⟩
      obtain ⟨hCd, -, W, hW, hv, hCW⟩ := Frame.mem_viableTree_iff.mp hCv
      exact hnone ⟨W, hW, hv,
        (Relation.ReflTransGen.single ⟨hA, hdom hCd, hp⟩).trans hCW⟩
    cases fuel with
    | zero => rfl
    | succ f => simp only [ghost, dite_eq_right hn]

/-- The same dichotomy for `getHead`, with its frame-cardinality fuel. -/
theorem getHead_viable_dichotomy {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ)
    {dom : Set (Blk sp.n FGP)} (hdom : dom ⊆ Φ.tree)
    (hdomA : ∀ B ∈ dom, ∀ X, Φ.Anc X B → X ∈ dom)
    (A : ACState sp.n) (t : Time) (V : View sp.n) (σ : Int)
    (ha : getAnchor sp A Φ t ∈ Φ.tree) (hroot : Φ.Anc Φ.F (getAnchor sp A Φ t)) :
    let hasDesc := ∃ W ∈ dom, W ∈ Φ.viableHeads ∧ Φ.Anc (getAnchor sp A Φ t) W
    (hasDesc → getHead sp A Φ t (Φ.viableTree dom) V σ ∈ dom ∧
      getHead sp A Φ t (Φ.viableTree dom) V σ ∈ Φ.viableHeads) ∧
    (¬hasDesc → getHead sp A Φ t (Φ.viableTree dom) V σ = getAnchor sp A Φ t) :=
  by
    simpa only [getHead_eq_ghost] using
      ghost_viable_dichotomy hΦ hdom hdomA ha hroot t V σ le_rfl

/-- The walk only descends. -/
private theorem anc_ghost' {Φ : Frm sp.n FGP} {tree : Set (Blk sp.n FGP)} (hT : tree ⊆ Φ.tree)
    {score : Blk sp.n FGP → Nat} {eligible : Blk sp.n FGP → Prop} (fuel : Nat) {a : Blk sp.n FGP}
    (ha : a ∈ Φ.tree) : Φ.Anc a (ghost sp tree score eligible fuel a) := by
  induction fuel generalizing a with
  | zero => exact Relation.ReflTransGen.refl
  | succ f ih =>
    rw [ghost]
    split
    · rename_i h
      have hc := h.choose_spec.1
      exact Relation.ReflTransGen.head ⟨ha, hT hc.1, hc.2.1⟩ (ih (hT hc.1))
    · exact Relation.ReflTransGen.refl

/-- The head of a walk from the anchor over the viable tree of a domain closed under ancestors:
in the tree, above the anchor, and a viable head when the anchor is in that viable tree. -/
private theorem getHead_spec {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ) {A : ACState sp.n} {t : Time}
    {dom : Set (Blk sp.n FGP)} (hdom : dom ⊆ Φ.tree)
    (hdomA : ∀ B ∈ dom, ∀ X, Φ.Anc X B → X ∈ dom) (V : View sp.n) (σ : Int)
    (ha : getAnchor sp A Φ t ∈ Φ.tree) :
    getHead sp A Φ t (Φ.viableTree dom) V σ ∈ Φ.tree ∧
      Φ.Anc (getAnchor sp A Φ t) (getHead sp A Φ t (Φ.viableTree dom) V σ) ∧
      (getAnchor sp A Φ t ∈ Φ.viableTree dom →
        getHead sp A Φ t (Φ.viableTree dom) V σ ∈ Φ.viableHeads) := by
  have hT : Φ.viableTree dom ⊆ Φ.tree := Frame.viableTree_subset.trans hdom
  rw [getHead_eq_ghost]
  have hanc := anc_ghost' (score := headScore sp Φ V σ)
    (eligible := headEligible sp Φ t V σ) hT Φ.tree.ncard ha
  refine ⟨?_, hanc, fun hav => ghost_viableHead hΦ hdom hdomA t V σ _ _ hav
    (Set.ncard_le_ncard (fun _ hX => hT hX.1) hΦ.finite)⟩
  by_cases he : getAnchor sp A Φ t = ghost sp (Φ.viableTree dom) (headScore sp Φ V σ)
    (headEligible sp Φ t V σ) Φ.tree.ncard (getAnchor sp A Φ t)
  · exact he ▸ ha
  · exact (Anc.mem hanc he).2

/-- **A duty head is good** (requirement 1) when its walk starts at the anchor of a state with
the lock invariant and runs over the viable tree of a domain closed under ancestors. -/
private theorem headOK_of {U : Set (Blk sp.n FGP)} (hU : Coherent U)
    {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ) (hΦU : Φ.tree ⊆ U) {A : ACState sp.n}
    (h : LockInv U A Φ) {t : Time} {dom : Set (Blk sp.n FGP)} (hdom : dom ⊆ Φ.tree)
    (hdomA : ∀ B ∈ dom, ∀ X, Φ.Anc X B → X ∈ dom) (V : View sp.n) (σ : Int) :
    (goldilocksAC sp FGP).HeadOK Φ
      ⟨getHead sp A Φ t (Φ.viableTree dom) V σ, getAnchor sp A Φ t, dom⟩ := by
  obtain ⟨ha, hanc⟩ := anc_getAnchor hΦ (h.liveBlocks_chain hU hΦ hΦU (t := t))
  obtain ⟨-, hah, hv⟩ := getHead_spec hΦ hdom hdomA V σ ha
  exact ⟨(hanc Φ.F (Or.inr rfl)).trans hah, hv⟩

/-- The block `ac_to_fg` considers is a fast-lock candidate, or, with deep sources on and no
fast-lock candidate, a deep candidate under the deep anchor. -/
theorem fgSource_spec {A : ACState sp.n} {Φ : Frm sp.n FGP} {t : Time} {C : Blk sp.n FGP}
    (h : fgSource sp A Φ t = some C) :
    C ∈ toFGCandidates sp A Φ t ∨ ∃ D a, sp.deepDepth = some D ∧ deepAnchor sp A Φ t = some a ∧
      deepest Φ (toFGCandidates sp A Φ t) = none ∧ C ∈ toFGDeepCandidates sp D a A Φ t := by
  unfold fgSource at h
  split at h
  · exact Or.inl (deepest_mem h).1
  · rename_i D hD
    cases hf : deepest Φ (toFGCandidates sp A Φ t) with
    | some C' =>
      rw [hf] at h
      cases h
      exact Or.inl (deepest_mem hf).1
    | none =>
      rw [hf] at h
      cases ha : deepAnchor sp A Φ t with
      | none => rw [ha] at h; cases h
      | some a =>
        rw [ha] at h
        exact Or.inr ⟨D, a, hD, rfl, rfl, (deepest_mem h).1⟩

/-- The block `ac_to_fg` returns is the block `ac_to_fg` considers. -/
private theorem fgSource_of_toFG {A : ACState sp.n} {Φ : Frm sp.n FGP} {t : Time}
    {C : Blk sp.n FGP} (h : (acToFG sp A Φ t).2 = some C) : fgSource sp A Φ t = some C := by
  rw [acToFG_result] at h
  by_cases hj : joined sp A t
  · simpa only [hj, not_true_eq_false, ↓reduceIte] using h
  · simp only [hj, not_false_eq_true, ↓reduceIte] at h
    cases h

/-- **The source of a block that `ac_to_fg` returns:** a viable block that is a fast-lock
candidate, or, with deep sources on (`deepDepth = some D`) and no fast-lock candidate, a deep
candidate at depth `D` under the deep anchor. -/
theorem toFG_source {A : ACState sp.n} {Φ : Frm sp.n FGP} {t : Time} {C : Blk sp.n FGP}
    (h : (acToFG sp A Φ t).2 = some C) :
    C ∈ Φ.viableTree Φ.tree ∧ (C ∈ toFGCandidates sp A Φ t ∨
      ∃ D a, sp.deepDepth = some D ∧ deepAnchor sp A Φ t = some a ∧
        deepest Φ (toFGCandidates sp A Φ t) = none ∧ C ∈ toFGDeepCandidates sp D a A Φ t) := by
  have hs := fgSource_spec (fgSource_of_toFG h)
  refine ⟨?_, hs⟩
  rcases hs with hC | ⟨_, _, _, _, _, hC⟩
  · exact hC.1
  · exact hC.1

/-- A block that `ac_to_fg` returns is viable and at or below the block of a live lock. -/
theorem toFG_source_below_lock {A : ACState sp.n} {Φ : Frm sp.n FGP} {t : Time}
    {C : Blk sp.n FGP} (h : (acToFG sp A Φ t).2 = some C) :
    C ∈ Φ.viableTree Φ.tree ∧ ∃ a ∈ liveLockBlocks sp A.locks Φ t, Φ.Anc C a := by
  obtain ⟨hCv, hs⟩ := toFG_source h
  refine ⟨hCv, ?_⟩
  rcases hs with ⟨-, l, hl, hlb, -⟩ | ⟨D, a, -, ha, -, hC⟩
  · exact ⟨C, ⟨hCv.1, l, hl, hlb⟩, Relation.ReflTransGen.refl⟩
  · exact ⟨a, (deepest_mem ha).1, hC.2.1⟩

/-- With deep sources off, a block that `ac_to_fg` returns is a fast-lock candidate. -/
theorem toFG_candidate {A : ACState sp.n} {Φ : Frm sp.n FGP} {t : Time}
    {C : Blk sp.n FGP} (hD : sp.deepDepth = none) (h : (acToFG sp A Φ t).2 = some C) :
    C ∈ toFGCandidates sp A Φ t := by
  rcases (toFG_source h).2 with hC | ⟨_, _, hD', _⟩
  · exact hC
  · rw [hD] at hD'; cases hD'

/-- The voter block tree is closed under ancestors when block stamps grow along parent edges. -/
private theorem voterBlockTree_closed {A : ACState sp.n} {Φ : Frm sp.n FGP}
    (hsp : ∀ B ∈ Φ.tree, ∀ Pa ∈ Φ.tree, B.parent = some Pa.root →
      A.blockStamp Pa.root ≤ A.blockStamp B.root) (s : Nat) :
    ∀ B ∈ voterBlockTree sp A Φ s, ∀ X, Φ.Anc X B → X ∈ voterBlockTree sp A Φ s := by
  intro B hB X hX
  have hle : A.blockStamp X.root ≤ A.blockStamp B.root := by
    clear hB
    induction hX with
    | refl => exact le_rfl
    | tail _ hp ih => exact ih.trans (hsp _ hp.2.1 _ hp.1 hp.2.2)
  exact ⟨mem_of_anc hX hB.1, hB.2.imp hle.trans_lt
    fun ⟨P, hP, hPs, hBP⟩ => ⟨P, hP, hPs, hX.trans hBP⟩⟩

variable (sp)

/-- **A0.6** from a start up to the vote permission: the requirements 1–3 of the AC started at
`s₀`, i.e. at the states reachable from `s₀` (`ACInterface.reachableAtFrom_iff`). -/
theorem interface_requirements_from (FGP : Type) {s₀ : ACState sp.n}
    (h₀ : VoteStart sp.genesisRoot s₀) :
    ({ goldilocksAC sp FGP with initial := s₀ } : ACInterface sp.toParams FGP).ReqHeads ∧
      ({ goldilocksAC sp FGP with initial := s₀ } : ACInterface sp.toParams FGP).ReqSource ∧
      ({ goldilocksAC sp FGP with initial := s₀ } : ACInterface sp.toParams FGP).ReqOutputs := by
  have hall : ∀ (Φ : Frm sp.n FGP), ∀ B ∈ Φ.tree, ∀ X, Φ.Anc X B → X ∈ Φ.tree :=
    fun Φ B hB X hX => mem_of_anc hX hB
  refine ⟨?_, ?_, ?_⟩
  · -- requirement 1: the heads of the duties
    intro x U hU A Φ t₀ hr
    replace hr := ACInterface.reachableAtFrom_iff.2 hr
    obtain ⟨⟨hΦ, hΦU⟩, ht₀, h⟩ := lockInv_of_reachable hU h₀ hr
    refine ⟨fun σ _ d p hp => ?_, fun t c Φ' ht hok e he d hd => ?_⟩
    · change (acProposal sp A Φ _).2 = _ at hp
      obtain ⟨rfl, -⟩ := acProposal_data hp
      exact headOK_of hU hΦ hΦU (h.unlock hU hΦ hΦU _ _ _) (fun _ h => h) (hall Φ) _ _
    · rw [ACInterface.step_ofStart] at he
      replace hok := ACInterface.callOK_ofStart.1 hok
      obtain ⟨A₁, V, σ, h1, h2, rfl⟩ := (h.callOK hU ⟨hΦ, hΦU⟩ hok).step_emits hU hok.1.1
        hok.1.2 x t (ht₀.trans ht) c.ofStart e he d hd
      have hsp := stamp_parentU sp FGP x U hU h₀ _ _ _
        (ACInterface.ReachableAtFrom.step c.ofStart hr ht hok).toU
      beta_reduce at hsp
      rw [← h2] at hsp
      exact headOK_of hU hok.1.1 hok.1.2 h1 (fun B hB => voteDomain_subset_tree hB)
        (voteDomain_anc_closed (voterBlockTree_closed hsp _)) V σ
  · -- requirement 2: the block for the FG
    intro x U hU A Φ t₀ hr t ht C hC
    change (acToFG sp A Φ t).2 = some C at hC
    exact (toFG_source hC).1
  · -- requirement 3: the head and the confirmed tip
    intro x U hU A Φ t₀ hr t _
    obtain ⟨⟨hΦ, hΦU⟩, -, h⟩ :=
      lockInv_of_reachable hU h₀ (ACInterface.reachableAtFrom_iff.2 hr)
    change Φ.Anc Φ.F (acHead sp A Φ t) ∧ Φ.Anc Φ.F (acConfirmed sp A Φ t) ∧
      Φ.Anc (acConfirmed sp A Φ t) (acHead sp A Φ t)
    obtain ⟨ha, -⟩ := anc_getAnchor hΦ (h.liveBlocks_chain hU hΦ hΦU (t := t))
    have hHt := (getHead_spec hΦ (fun _ h => h) (hall Φ) (latestView sp A Φ t).1
      (latestView sp A Φ t).2 ha).1
    have hOK := (headOK_of hU hΦ hΦU h (t := t) (fun _ h => h) (hall Φ)
      (latestView sp A Φ t).1 (latestView sp A Φ t).2).1
    refine ⟨hOK, ?_⟩
    unfold acConfirmed
    dsimp only
    rcases hd : deepest Φ {X | X ∈ Φ.tree ∧ Φ.Anc X ((lookup Φ A.latestConfirmed).getD Φ.F) ∧
        Φ.Anc X (acHead sp A Φ t)} with _ | D
    · exact ⟨.refl, hΦ.rooted.2 _ hHt⟩
    · obtain ⟨⟨hDt, -, hDH⟩, -⟩ := deepest_mem hd
      exact ⟨hΦ.rooted.2 D hDt, hDH⟩

/-- **A0.6**: `interface_requirements_from` at the initial state. -/
theorem interface_requirements : InterfaceRequirements sp := fun FGP =>
  interface_requirements_from sp FGP (s₀ := ACState.initial sp.genesisRoot) (voteStart_initial _)

end Consensus.Goldilocks.AC

end
