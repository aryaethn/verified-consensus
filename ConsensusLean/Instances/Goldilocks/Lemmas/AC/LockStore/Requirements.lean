module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.BestChild
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Walk
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks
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

/-- A full walk from a viable block stays in the viable tree and stops at a viable head. -/
private theorem ghost_viableHead {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ) {dom : Set (Blk sp.n FGP)}
    (hdom : dom ⊆ Φ.tree) (hdomA : ∀ B ∈ dom, ∀ X, Φ.Anc X B → X ∈ dom) (t : Time)
    (V : View sp.n) (σ : Int) {fuel : Nat} (hf : Φ.tree.ncard ≤ fuel)
    {A : Blk sp.n FGP} (hA : A ∈ Φ.viableTree dom) :
    let E := ghost sp (Φ.viableTree dom) (headScore sp Φ V σ) (headEligible sp Φ t V σ) fuel A
    E ∈ dom ∧ E ∈ Φ.viableHeads := by
  intro E
  have hT : Φ.viableTree dom ⊆ Φ.tree := Frame.viableTree_subset.trans hdom
  have hE : E ∈ Φ.viableTree dom := by
    by_cases he : A = E
    · exact he ▸ hA
    · exact (Anc.mem (anc_ghost (Set.Subset.rfl) fuel hA) he).2
  obtain ⟨hEd, hrE, W, hWd, hWv, hEW⟩ := Frame.mem_viableTree_iff.mp hE
  refine ⟨hEd, ?_⟩
  by_contra hnv
  rcases Relation.ReflTransGen.cases_head hEW with he | ⟨c, hEc, hcW⟩
  · exact hnv (he ▸ hWv)
  apply ghost_stopped hΦ.coherent hT (hΦ.finite.subset hT)
    ((Set.ncard_le_ncard hT hΦ.finite).trans hf) A
  apply exists_isBest hΦ (S := {B | B ∈ Φ.viableTree dom ∧ B.parent = some E.root ∧
    headEligible sp Φ t V σ B}) (fun _ hB => hT hB.1)
  refine ⟨c, Frame.mem_viableTree_iff.mpr ⟨hdomA W hWd c hcW, hrE.tail hEc, W, hWd, hWv, hcW⟩,
    hEc.2.2, Or.inl fun ⟨W', hW', hp⟩ => hnv ?_⟩
  have he : W' = E := hΦ.coherent.1 (hΦ.viableHeads_subset hW') hEc.1
    (Option.some.inj (hp.symm.trans hEc.2.2))
  exact he ▸ hW'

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
        ⟨hdomA W hW A ha, hroot, W, hW, hv, ha⟩
    exact ghost_viableHead hΦ hdom hdomA t V σ hf hAv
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
  refine ⟨getHead_mem_of_finalized_mem hΦ.rooted.1 hT A t V σ, ?_⟩
  rw [getHead_eq_ghost]
  exact ⟨anc_ghost hT _ ha, fun hav => (ghost_viableHead hΦ hdom hdomA t V σ le_rfl hav).2⟩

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

/-- On well-formed frames the common viability guard is exactly the original candidate
selection. The exposed sets also retain their meaning when the viable tree is empty. -/
theorem fgSource_eq_candidates {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ)
    (A : ACState sp.n) (t : Time) :
    fgSource sp A Φ t = match sp.deepDepth with
      | none => deepest Φ (toFGCandidates sp A Φ t)
      | some D => (deepest Φ (toFGCandidates sp A Φ t)).orElse fun _ =>
          deepest Φ (toFGDeepCandidates sp D (getAnchor sp A Φ t) A Φ t) := by
  classical
  by_cases hn : (Φ.viableTree Φ.tree).Nonempty
  · have hf : toFGCandidates sp A Φ t =
        {B | B ∈ Φ.tree ∧ ∃ l ∈ liveLocks sp A.locks Φ t,
          l.block = B.root ∧ l.fast = true ∧ sp.slot t ≤ l.slot + 2} := by
      ext B
      constructor
      · rintro ⟨hv, h⟩; exact ⟨hv.1, h⟩
      · rintro ⟨hB, l, hl, hr, hf, hs⟩
        exact ⟨liveLockBlock_viable hΦ hn ⟨hB, l, hl, hr⟩, l, hl, hr, hf, hs⟩
    have hd : ∀ D, toFGDeepCandidates sp D (getAnchor sp A Φ t) A Φ t =
        {B | B ∈ Φ.tree ∧ Φ.Anc B (getAnchor sp A Φ t) ∧ B.root ≠ sp.genesisRoot ∧
          A.blockStamp B.root ≤ ETime.of (sp.ts ((sp.slot t : Int) - D))} := by
      intro D
      ext B
      constructor
      · rintro ⟨hv, ha, hg, hs⟩; exact ⟨hv.1, ha, hg, hs⟩
      · rintro ⟨hB, ha, hg, hs⟩
        exact ⟨viable_of_anc hΦ hB ha (getAnchor_viable hΦ hn A t), ha, hg, hs⟩
    simp only [fgSource, hn, not_true_eq_false, ↓reduceIte, hf, hd]
    rfl
  · have hf : toFGCandidates sp A Φ t = ∅ := by
      ext B
      exact ⟨fun h => (hn ⟨B, h.1⟩).elim, fun h => h.elim⟩
    have hd : ∀ D, toFGDeepCandidates sp D (getAnchor sp A Φ t) A Φ t = ∅ := by
      intro D
      ext B
      exact ⟨fun h => (hn ⟨B, h.1⟩).elim, fun h => h.elim⟩
    have he : deepest Φ ∅ = none := by
      unfold deepest
      simp only [IsDeepest, Set.notMem_empty, false_and, exists_false, ↓reduceDIte]
    simp only [fgSource, hn, not_false_eq_true, ↓reduceIte, hf, hd, he]
    cases sp.deepDepth <;> rfl

/-- A returned block is held in the call's frame, without a frame well-formedness premise. -/
theorem toFG_mem_frame {A : ACState sp.n} {Φ : Frm sp.n FGP}
    {t : Time} {C : Blk sp.n FGP} (h : (acToFG sp A Φ t).2 = some C) : C ∈ Φ.tree := by
  rw [acToFG_result] at h
  split at h
  · cases h
  · unfold fgSource at h
    split at h
    · cases h
    · split at h
      · exact (deepest_mem h).1.1
      · rcases (Option.orElse_eq_some _ _ _).mp h with hf | ⟨_, hd⟩
        · exact (deepest_mem hf).1.1
        · exact (deepest_mem hd).1.1

/-- The block `ac_to_fg` considers is a fast-lock candidate, or, with deep sources on and no
fast-lock candidate, a deep candidate under `getAnchor`. -/
theorem fgSource_spec {A : ACState sp.n} {Φ : Frm sp.n FGP} {t : Time} {C : Blk sp.n FGP}
    (hΦ : FrameOK Φ)
    (h : fgSource sp A Φ t = some C) :
    C ∈ toFGCandidates sp A Φ t ∨ ∃ D, sp.deepDepth = some D ∧
      deepest Φ (toFGCandidates sp A Φ t) = none ∧
      C ∈ toFGDeepCandidates sp D (getAnchor sp A Φ t) A Φ t := by
  rw [fgSource_eq_candidates hΦ] at h
  split at h
  · exact Or.inl (deepest_mem h).1
  · rename_i D hD
    rcases (Option.orElse_eq_some _ _ _).mp h with hf | ⟨hf, ha⟩
    · exact Or.inl (deepest_mem hf).1
    · exact Or.inr ⟨D, hD, hf, (deepest_mem ha).1⟩

/-- With a fast-lock candidate, `ac_to_fg` considers the deepest one, deep sources on or off. -/
theorem fgSource_of_fast {A : ACState sp.n} {Φ : Frm sp.n FGP} {t : Time} {C : Blk sp.n FGP}
    (hΦ : FrameOK Φ)
    (h : deepest Φ (toFGCandidates sp A Φ t) = some C) : fgSource sp A Φ t = some C := by
  rw [fgSource_eq_candidates hΦ]
  split <;> simp [h]

/-- **The source of a block that `ac_to_fg` returns:** a viable block that is a fast-lock
candidate, or, with deep sources on (`deepDepth = some D`) and no fast-lock candidate, a deep
candidate at depth `D` under `getAnchor`. -/
theorem toFG_source {A : ACState sp.n} {Φ : Frm sp.n FGP} {t : Time} {C : Blk sp.n FGP}
    (hΦ : FrameOK Φ)
    (h : (acToFG sp A Φ t).2 = some C) :
    C ∈ Φ.viableTree Φ.tree ∧ (C ∈ toFGCandidates sp A Φ t ∨
      ∃ D, sp.deepDepth = some D ∧ deepest Φ (toFGCandidates sp A Φ t) = none ∧
        C ∈ toFGDeepCandidates sp D (getAnchor sp A Φ t) A Φ t) := by
  rw [acToFG_result] at h
  split at h
  · cases h
  · have hs := fgSource_spec hΦ h
    exact ⟨hs.elim (fun hC => hC.1) (fun ⟨_, _, _, hC⟩ => hC.1), hs⟩

/-- A returned block is viable and below a live lock block, or is a deep candidate from
the finalized tip when there is no highest live lock. -/
theorem toFG_source_below_lock_or_finalized {A : ACState sp.n} {Φ : Frm sp.n FGP} {t : Time}
    {C : Blk sp.n FGP} (hΦ : FrameOK Φ) (h : (acToFG sp A Φ t).2 = some C) :
    C ∈ Φ.viableTree Φ.tree ∧
      ((∃ a ∈ liveLockBlocks sp A.locks Φ t, Φ.Anc C a) ∨
        highestLiveLock sp A.locks Φ t = none ∧ ∃ D, sp.deepDepth = some D ∧
          C ∈ toFGDeepCandidates sp D Φ.F A Φ t) := by
  obtain ⟨hCv, hs⟩ := toFG_source hΦ h
  refine ⟨hCv, ?_⟩
  rcases hs with ⟨-, l, hl, hlb, -⟩ | ⟨D, hD, -, hC⟩
  · exact Or.inl ⟨C, ⟨hCv.1, l, hl, hlb⟩, Relation.ReflTransGen.refl⟩
  · cases ha : highestLiveLock sp A.locks Φ t with
    | none =>
      exact Or.inr ⟨rfl, D, hD, by simpa only [getAnchor, ha, Option.getD_none] using hC⟩
    | some a =>
      exact Or.inl ⟨a, (deepest_mem ha).1,
        by simpa only [getAnchor, ha, Option.getD_some] using hC.2.1⟩

/-- With deep sources off, a block that `ac_to_fg` returns is a fast-lock candidate. -/
theorem toFG_candidate {A : ACState sp.n} {Φ : Frm sp.n FGP} {t : Time}
    {C : Blk sp.n FGP} (hΦ : FrameOK Φ) (hD : sp.deepDepth = none)
    (h : (acToFG sp A Φ t).2 = some C) :
    C ∈ toFGCandidates sp A Φ t := by
  rcases (toFG_source hΦ h).2 with hC | ⟨_, hD', _⟩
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

/-- The confirmed tip is in the tree and is an ancestor of both the effective record and head. -/
theorem acConfirmed_lower {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ) (A : ACState sp.n) (t : Time) :
    acConfirmed sp A Φ t ∈ Φ.tree ∧
      Φ.Anc (acConfirmed sp A Φ t) ((lookup Φ A.latestConfirmed).getD Φ.F) ∧
      Φ.Anc (acConfirmed sp A Φ t) (acHead sp A Φ t) := by
  unfold acConfirmed
  dsimp only
  cases hd : deepest Φ _ with
  | some D => exact (deepest_mem hd).1
  | none =>
    refine ⟨hΦ.rooted.1, hΦ.rooted.2 _ ?_, hΦ.rooted.2 _ ?_⟩
    · cases hr : lookup Φ A.latestConfirmed with
      | none => exact hΦ.rooted.1
      | some R => exact (lookup_eq_some hr).1
    · exact getHead_mem_of_finalized_mem hΦ.rooted.1 (fun _ h => h.1) _ _ _ _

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
    obtain ⟨⟨hΦ, -⟩, -, -⟩ :=
      lockInv_of_reachable hU h₀ (ACInterface.reachableAtFrom_iff.2 hr)
    exact (toFG_source hΦ hC).1
  · -- requirement 3: the head and the confirmed tip
    intro x U hU A Φ t₀ hr t _
    obtain ⟨⟨hΦ, -⟩, -, -⟩ :=
      lockInv_of_reachable hU h₀ (ACInterface.reachableAtFrom_iff.2 hr)
    change Φ.Anc Φ.F (acHead sp A Φ t) ∧ Φ.Anc Φ.F (acConfirmed sp A Φ t) ∧
      Φ.Anc (acConfirmed sp A Φ t) (acHead sp A Φ t)
    obtain ⟨hC, -, hCH⟩ := acConfirmed_lower hΦ A t
    have hFC := hΦ.rooted.2 _ hC
    exact ⟨hFC.trans hCH, hFC, hCH⟩

/-- **A0.6**: `interface_requirements_from` at the initial state. -/
theorem interface_requirements : InterfaceRequirements sp := fun FGP =>
  interface_requirements_from sp FGP (s₀ := ACState.initial sp.genesisRoot) (voteStart_initial _)

end Consensus.Goldilocks.AC

end
