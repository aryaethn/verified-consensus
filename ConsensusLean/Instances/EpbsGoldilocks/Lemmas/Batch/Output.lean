module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import Mathlib.Data.Finset.Max

/-! # The recorded prefix at a refined output read -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

private theorem split_extends {n : Nat} {Φ : Frame n} {B : Beacon n} (hB : B ∈ Φ.tree)
    (initial selected : Status) (hSelected : initial ≠ .pending → selected = initial) :
    Extends Φ ⟨B.root, initial⟩ ⟨B.root, selected⟩ := by
  by_cases h : selected = initial
  · rw [h]
  have hi : initial = .pending := by by_contra hn; exact h (hSelected hn)
  exact .single ⟨B, hB, rfl, Or.inl ⟨hi, rfl, hi ▸ h⟩⟩

private theorem headWalk_extends {n : Nat} {Φ : Frame n} (a : Node) (s : Nat)
    (H V : Declaration n Node) (P : PtcDeclaration n) (dom : Node → Prop)
    (held : Envelope n → Prop) (fuel : Nat) (B : Beacon n) (i : Status) (hB : B ∈ Φ.tree) :
    Extends Φ ⟨B.root, i⟩ (headWalk Φ a s H P V dom held id fuel B i) := by
  classical
  induction fuel generalizing B i with
  | zero =>
    rw [headWalk]
    exact split_extends hB _ _ (fun h => ite_eq_right h)
  | succ k ih =>
    let status := if i = .pending then chooseStatus Φ a s B H P dom held id V else i
    have hs : Extends Φ ⟨B.root, i⟩ ⟨B.root, status⟩ :=
      split_extends hB _ _ (fun h => ite_eq_right h)
    let score (C : Beacon n) := V.score (Extends Φ ⟨C.root, .pending⟩) true
    let eligible (C : Beacon n) := C ∈ Φ.tree ∧ dom ⟨C.root, .pending⟩ ∧
      ChildBinds B C status ∧ (B ∉ Φ.viableHeads ∨ C.slot = s ∨ V.participants.card < 2 * score C)
    rw [headWalk]
    change Extends Φ ⟨B.root, i⟩
      (if h : ∃ C, eligible C ∧ ∀ D, eligible D → score D < score C ∨
          (score D = score C ∧ C.root ≤ D.root) then
        headWalk Φ a s H P V dom held id k h.choose .pending else ⟨B.root, status⟩)
    split
    · rename_i h
      have hC := h.choose_spec.1
      exact (hs.tail ⟨B, hB, rfl, Or.inr ⟨rfl, h.choose, hC.1, rfl, hC.2.2.1⟩⟩).trans
        (ih _ _ hC.1)
    · exact hs

/-- Unlike presentation, the raw output keeps the refined path from its anchor,
including a status already fixed at that anchor. -/
theorem outputHead_extends_anchor {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} (hF : Φ.F ∈ Φ.tree) :
    Extends Φ (AC.anchor sp A Φ t) (AC.outputHead sp A Φ t) := by
  classical
  let a := AC.anchor sp A Φ t
  have ha : ∃ B ∈ Φ.tree, B.root = a.root := by
    simp only [a, AC.anchor, Confirmation.deepest]
    split
    · rename_i h
      obtain ⟨l, hl, hr⟩ := h.choose_spec.1
      unfold AC.live at hl
      obtain ⟨l₀, _, hl₀⟩ := List.mem_filterMap.mp hl
      split at hl₀
      · obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp hl₀
        have hrx : x = h.choose := (congrArg Lock.target he).trans hr
        simp only [Confirmation.deepest] at hx
        split at hx
        · rename_i hex
          cases hx
          obtain ⟨B, hB, hroot, _⟩ := hex.choose_spec.1.1
          exact ⟨B, hB.1, hroot.trans (congrArg Node.root hrx)⟩
        · contradiction
      · contradiction
    · exact ⟨Φ.F, hF, rfl⟩
  have hB : AC.beacon sp Φ a ∈ Φ.tree := by
    simp only [AC.beacon, dite_eq_left ha]
    exact ha.choose_spec.1
  have hr : (AC.beacon sp Φ a).root = a.root := by
    simp only [AC.beacon, dite_eq_left ha]
    exact ha.choose_spec.2
  have he : (⟨(AC.beacon sp Φ a).root, a.status⟩ : Node) = a := by
    rw [hr]
  have hw := headWalk_extends a (sp.slot t) (AC.views sp A Φ t false).1
    (if sp.ts (sp.slot t) + 2 * sp.Δ ≤ t then A.headView Φ (sp.slot t) ⊤
      else (AC.views sp A Φ t true).1) (AC.views sp A Φ t false).2
    (AC.domain sp A Φ Φ.tree) A.holds Φ.tree.ncard (AC.beacon sp Φ a) a.status hB
  rw [he] at hw
  exact hw

private theorem root_of_extends {n : Nat} {Φ : Frame n} {a b : Node}
    (ha : ∃ B ∈ Φ.tree, B.root = a.root) (h : Extends Φ a b) :
    ∃ B ∈ Φ.tree, B.root = b.root := by
  induction h with
  | refl => exact ha
  | tail _ he _ =>
    obtain ⟨B, hB, _, h | ⟨_, C, hC, hr, _⟩⟩ := he
    · exact ⟨B, hB, h.2.1.symm⟩
    · exact ⟨C, hC, hr⟩

private theorem slot_le_of_extends {n : Nat} {Φ : Frame n}
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {a b : Node} (h : Extends Φ a b)
    {A : Beacon n} (hA : A ∈ Φ.tree) (ha : A.root = a.root) :
    ∃ B ∈ Φ.tree, B.root = b.root ∧ A.slot ≤ B.slot := by
  induction h with
  | refl => exact ⟨A, hA, ha, le_rfl⟩
  | @tail x y _ he ih =>
    obtain ⟨B, hB, hBx, hAB⟩ := ih
    obtain ⟨C, hC, hCx, he | he⟩ := he
    · obtain rfl := hRoot hC hB (hCx.trans hBx.symm)
      exact ⟨C, hC, he.2.1.symm, hAB⟩
    · obtain ⟨_, D, hD, hDy, hCD⟩ := he
      obtain rfl := hRoot hC hB (hCx.trans hBx.symm)
      exact ⟨D, hD, hDy, hAB.trans hCD.2.1.le⟩

private theorem rank_lt_of_extends {n : Nat} {Φ : Frame n} (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {a b : Node}
    (h : Extends Φ a b) (hne : a ≠ b) : Confirmation.rank Φ a < Confirmation.rank Φ b := by
  have edge {a b} (hab : RefinedEdge Φ a b) : Confirmation.rank Φ a < Confirmation.rank Φ b := by
    let ancestors (x : Node) := {B ∈ Φ.tree | Extends Φ ⟨B.root, .pending⟩ x}
    have hFin : (ancestors b).Finite := hTree.subset Set.inter_subset_left
    have hsub : ancestors a ⊆ ancestors b := fun _ h => ⟨h.1, h.2.tail hab⟩
    change 2 * (ancestors a).ncard + _ < 2 * (ancestors b).ncard + _
    obtain ⟨A, hA, hAa, he | he⟩ := hab
    · have h := Set.ncard_le_ncard hsub hFin
      simp only [he.1, he.2.2, ite_true, ite_false]
      omega
    · obtain ⟨hb, B, hB, hBb, hAB⟩ := he
      have hStrict : ancestors a ⊂ ancestors b := by
        refine Set.ssubset_iff_exists.mpr ⟨hsub, B, ⟨hB, ?_⟩, ?_⟩
        · have e := (Node.mk.injEq ..).mpr ⟨hBb, hb.symm⟩
          rw [e]
        · intro h
          obtain ⟨D, hD, hDa, hBD⟩ := slot_le_of_extends hRoot h.2 hB rfl
          obtain rfl := hRoot hD hA (hDa.trans hAa.symm)
          exact (not_lt_of_ge hBD) hAB.2.1
      have hlt := Set.ncard_lt_ncard hStrict hFin
      simp only [hb, ite_true]
      split <;> omega
  induction h with
  | refl => contradiction
  | @tail x _ _ he ih =>
    have hstep := edge he
    by_cases h : a = x
    · rwa [h]
    · exact (ih h).trans hstep

private theorem extends_total {n : Nat} {Φ : Frame n}
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree)
    {a b tip : Node} (ha : Extends Φ a tip) (hb : Extends Φ b tip) :
    Extends Φ a b ∨ Extends Φ b a := by
  have unique : Relator.RightUnique (Function.swap (RefinedEdge Φ)) := by
    intro x a b ha hb
    obtain ⟨A, hA, hAr, ha | ha⟩ := ha
    · obtain ⟨B, _, hBr, hb | hb⟩ := hb
      · exact (Node.mk.injEq ..).mpr ⟨hAr.symm.trans (ha.2.1.symm.trans (hb.2.1.trans hBr)),
          ha.1.trans hb.1.symm⟩
      · exact (ha.2.2 hb.1).elim
    · obtain ⟨B, hB, hBr, hb | hb⟩ := hb
      · exact (hb.2.2 ha.1).elim
      · obtain ⟨_, X, hX, hXr, hAX⟩ := ha
        obtain ⟨_, Y, hY, hYr, hBY⟩ := hb
        obtain rfl := hRoot hX hY (hXr.trans hYr.symm)
        obtain rfl := hRoot hA hB (Option.some.inj (hAX.1.symm.trans hBY.1))
        have hs : a.status = b.status := by
          cases hsa : a.status <;> cases hsb : b.status <;> simp_all [ChildBinds]
        cases a; cases b
        exact (Node.mk.injEq ..).mpr ⟨hAr.symm.trans hBr, hs⟩
  have h := (Relation.reflTransGen_swap.mpr ha).total_of_right_unique unique
    (Relation.reflTransGen_swap.mpr hb)
  exact h.elim (fun h => Or.inr (Relation.reflTransGen_swap.mp h))
    (fun h => Or.inl (Relation.reflTransGen_swap.mp h))

/-- A candidate under the finalized root that is in both the record and the raw
head cannot be lost when the confirmed tip takes their deepest common prefix. -/
theorem extends_refinedTip_of_record_and_anchor {sp : Goldilocks.AC.ACParams}
    {A : State sp.n} {Φ : Frame sp.n} {t : Time} {x : Node}
    (hTree : Φ.tree.Finite) (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (hF : Φ.F ∈ Φ.tree) (hFx : Extends Φ ⟨Φ.F.root, .pending⟩ x)
    (hRec : Extends Φ x A.latestConfirmed) (hAnchor : Extends Φ x (AC.anchor sp A Φ t)) :
    Extends Φ x (AC.refinedTip sp A Φ t) := by
  classical
  let H := AC.outputHead sp A Φ t
  let good := fun y => Extends Φ ⟨Φ.F.root, .pending⟩ y ∧
    Extends Φ y A.latestConfirmed ∧ Extends Φ y H
  have hx : good x := ⟨hFx, hRec, hAnchor.trans (outputHead_extends_anchor hF)⟩
  let ns := ((hTree.toFinset.image (fun B => B.root)).product
    ({.pending, .empty, .full} : Finset Status)).image (fun p => Node.mk p.1 p.2)
  let S := ns.filter good
  have mem {y} : y ∈ S ↔ good y := by
    refine ⟨fun hy => (Finset.mem_filter.mp hy).2, fun hy => ?_⟩
    obtain ⟨B, hB, hr⟩ := root_of_extends ⟨Φ.F, hF, rfl⟩ hy.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(y.root, y.status), ?_, ?_⟩, hy⟩
    swap
    · cases y; rfl
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨B, by simpa using hB, hr⟩,
      by cases y.status <;> simp⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image S (Confirmation.rank Φ) ⟨x, mem.mpr hx⟩
  have rank_lt (y) (hy : good y) (hne : y ≠ m) : Confirmation.rank Φ y < Confirmation.rank Φ m := by
    rcases extends_total hRoot hy.2.2 (mem.mp hm).2.2 with he | he
    · exact rank_lt_of_extends hTree hRoot he hne
    · exact ((rank_lt_of_extends hTree hRoot he (Ne.symm hne)).not_ge
        (hmax y (mem.mpr hy))).elim
  have hExists : ∃ z, good z ∧ ∀ y, good y → Confirmation.rank Φ y < Confirmation.rank Φ z ∨
      (Confirmation.rank Φ y = Confirmation.rank Φ z ∧ (z.root < y.root ∨
        (z.root = y.root ∧ (z.status = y.status ∨ z.status = .empty)))) := by
    refine ⟨m, mem.mp hm, fun y hy => ?_⟩
    by_cases h : y = m
    · subst y
      exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl rfl⟩⟩
    · exact Or.inl (rank_lt y hy h)
  change Extends Φ x ((Confirmation.deepest Φ good).getD ⟨Φ.F.root, .pending⟩)
  simp only [Confirmation.deepest, dite_eq_left hExists, Option.getD_some]
  have hz := hExists.choose_spec
  rcases extends_total hRoot hx.2.2 hz.1.2.2 with he | he
  · exact he
  · by_cases eq : hExists.choose = x
    · rw [eq]
    · have hlt := rank_lt_of_extends hTree hRoot he eq
      rcases hz.2 x hx with h | ⟨h, _⟩
      · exact (hlt.asymm h).elim
      · exact (hlt.ne h.symm).elim

private theorem find_header {n : Nat} {blocks : List (Beacon n)} {B : Beacon n}
    (unique : ∀ D ∈ blocks, ∀ C ∈ blocks, D.root = C.root → D = C) (hB : B ∈ blocks)
    {test : Beacon n → Bool} (ht : test B = true)
    (hr : ∀ C, test C = true → C.root = B.root) : blocks.find? test = some B := by
  cases he : blocks.find? test with
  | none => exact ((List.find?_eq_none.mp he B hB) ht).elim
  | some C =>
    rw [unique C (List.mem_of_find?_eq_some he) B hB (hr C (List.find?_some he))]

/-- Path collection keeps the beacon of a PENDING ancestor and the exact status
of a resolved ancestor. The frame supplies the edges; the retained headers supply
the lookup results, including the parent binding used to decode each status. -/
theorem mem_refinedPath_of_extends {n : Nat} {Φ : Frame n} {blocks : List (Beacon n)}
    (held : ∀ B ∈ Φ.tree, B ∈ blocks)
    (unique : ∀ B ∈ blocks, ∀ C ∈ blocks, B.root = C.root → B = C)
    {B : Beacon n} (hB : B ∈ Φ.tree) {status : Status} {tip : Node}
    (h : Extends Φ ⟨B.root, status⟩ tip) :
    ∃ observed, (status = .pending ∨ status = observed) ∧
      (B, observed) ∈ refinedPath blocks tip := by
  classical
  let count (C : Beacon n) := (blocks.filter fun D => decide (D.slot ≤ C.slot)).length
  have root_unique : Set.InjOn (fun C : Beacon n => C.root) Φ.tree :=
    fun _ hC _ hD he => unique _ (held _ hC) _ (held _ hD) he
  have step {C D : Beacon n} (hD : D ∈ blocks) (hCD : C.slot < D.slot) : count C < count D := by
    have hsub : (blocks.filter fun E => decide (E.slot ≤ C.slot)).Sublist
        (blocks.filter fun E => decide (E.slot ≤ D.slot)) := by
      have he : (blocks.filter (fun E => decide (E.slot ≤ D.slot))).filter
          (fun E => decide (E.slot ≤ C.slot)) =
            blocks.filter (fun E => decide (E.slot ≤ C.slot)) := by
        rw [List.filter_filter]
        congr 1
        funext E
        by_cases h : E.slot ≤ C.slot
        · simp [h, h.trans hCD.le]
        · simp [h]
      rw [← he]
      exact List.filter_sublist
    apply lt_of_le_of_ne hsub.length_le
    intro he
    have hEq := hsub.eq_of_length he
    have hmem : D ∈ blocks.filter (fun E => decide (E.slot ≤ D.slot)) := by simp [hD]
    rw [← hEq] at hmem
    have hle : D.slot ≤ C.slot := of_decide_eq_true (List.mem_filter.mp hmem).2
    exact hCD.not_ge hle
  have go (k : Nat) (C : Beacon n) (hC : C ∈ Φ.tree) (i : Status)
      (hk : count C ≤ k) (hc : Extends Φ ⟨B.root, status⟩ ⟨C.root, i⟩) :
      ∃ observed, (status = .pending ∨ status = observed) ∧
        (B, observed) ∈ refinedPath.collect blocks k ⟨C.root, i⟩ := by
    induction k generalizing C i with
    | zero =>
      have hm : C ∈ blocks.filter (fun D => decide (D.slot ≤ C.slot)) := by simp [held C hC]
      have hpos : 0 < count C := List.length_pos_of_mem hm
      omega
    | succ k ih =>
      have hfind : blocks.find? (fun D => D.root == C.root) = some C :=
        find_header unique (held C hC) (by simp) (fun _ hd => beq_iff_eq.mp hd)
      simp only [refinedPath.collect, hfind]
      let before := match C.parent.bind (fun p => blocks.find? (fun D =>
          D.root == p && D.slot < C.slot)) with
        | none => []
        | some D => refinedPath.collect blocks k ⟨D.root,
            if C.acPayload.parentPayload = some D.acPayload.bid.digest then .full else .empty⟩
      change ∃ observed, (status = .pending ∨ status = observed) ∧
        (B, observed) ∈ before ++ [(C, i)]
      have top (hr : B.root = C.root) (hs : status = .pending ∨ status = i) :
          ∃ observed, (status = .pending ∨ status = observed) ∧
            (B, observed) ∈ before ++ [(C, i)] := by
        obtain rfl := root_unique hB hC hr
        exact ⟨i, hs, List.mem_append_right _ (List.mem_singleton_self _)⟩
      have descend {D : Beacon n} {j : Status} (hD : D ∈ Φ.tree) (hbind : ChildBinds D C j)
          (hp : Extends Φ ⟨B.root, status⟩ ⟨D.root, j⟩) :
          ∃ observed, (status = .pending ∨ status = observed) ∧
            (B, observed) ∈ before ++ [(C, i)] := by
        have hf : blocks.find? (fun E => E.root == D.root && decide (E.slot < C.slot)) = some D :=
          find_header unique (held D hD) (by simp [hbind.2.1])
            (fun _ he => by simpa only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using
              (show _ ∧ _ from Bool.and_eq_true_iff.mp he).1)
        have hd := step (held C hC) hbind.2.1
        obtain ⟨observed, hs, hm⟩ := ih D hD j (by omega) hp
        have hs' : (if C.acPayload.parentPayload = some D.acPayload.bid.digest then
            Status.full else Status.empty) = j := by
          cases j <;> simp_all [ChildBinds]
        simp only [before, hbind.1, Option.bind_some, hf, hs']
        exact ⟨observed, hs, List.mem_append_left _ hm⟩
      rcases hc.cases_tail with he | ⟨a, pre, edge⟩
      · exact top (congrArg Node.root he.symm) (Or.inr (congrArg Node.status he.symm))
      · obtain ⟨D, hD, hd, he | ⟨_, E, hE, hEr, hbind⟩⟩ := edge
        · have har : a.root = C.root := hd.symm.trans he.2.1.symm
          have has : a.status = .pending := he.1
          have hNode : a = ⟨C.root, .pending⟩ := by
            cases a; exact (Node.mk.injEq ..).mpr ⟨har, has⟩
          rw [hNode] at pre
          rcases pre.cases_tail with he' | ⟨a', pre', edge'⟩
          · exact top (congrArg Node.root he'.symm) (Or.inl (congrArg Node.status he'.symm))
          · obtain ⟨D', hD', hr, he' | ⟨_, E, hE, he', hbind⟩⟩ := edge'
            · exact (he'.2.2 rfl).elim
            · obtain rfl := root_unique hE hC he'
              have e : (⟨D'.root, a'.status⟩ : Node) = a' := by rw [hr]
              exact descend hD' hbind (by rw [e]; exact pre')
        · obtain rfl := root_unique hE hC hEr
          have e : (⟨D.root, a.status⟩ : Node) = a := by rw [hd]
          exact descend hD hbind (by rw [e]; exact pre)
  obtain ⟨C, hC, hr⟩ := root_of_extends ⟨B, hB, rfl⟩ h
  have he : (⟨C.root, tip.status⟩ : Node) = tip := by rw [hr]
  have hk : count C ≤ blocks.length := List.filter_sublist.length_le
  unfold refinedPath
  rw [← he]
  exact go _ C hC tip.status hk (he.symm ▸ h)

/-- At an output cut with a matching record and anchor, a pending candidate appears
with the status chosen by the path; a resolved candidate keeps its exact status. -/
theorem onChain_of_record_and_anchor {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {v : V} {t : Time}
    {B : Beacon (Fintype.card V)} {status : Status}
    (h : let L := localAt ep r v t
      let Φ := Goldilocks.Node.frame L.node
      let x : Node := ⟨B.root, status⟩
      Φ.F ∈ Φ.tree ∧ B ∈ Φ.tree ∧
        Extends Φ ⟨Φ.F.root, .pending⟩ x ∧ Extends Φ x L.node.ac.latestConfirmed ∧
        Extends Φ x (AC.anchor (Family.params L) L.node.ac Φ L.time)) :
    ∃ observed, (status = .pending ∨ status = observed) ∧
      OnChain ep r .confirmed v t B observed := by
  classical
  obtain ⟨hF, hB, hFx, hRec, hAnchor⟩ := h
  let i := ((epbsSystem ep V).trace r).endCut t
  have hHeld := Family.frame_header_retained r v i
  let retained := ((localAt ep r v t).node.ac.blocks.map Prod.fst).toFinset
  have hTree := (Finset.finite_toSet retained).subset
    (fun C hC => List.mem_toFinset.mpr (hHeld C hC))
  have hUnique := (Family.retained_headers r v i).2
  exact mem_refinedPath_of_extends hHeld hUnique hB
    (extends_refinedTip_of_record_and_anchor hTree
      (fun C hC D hD he => hUnique C (hHeld C hC) D (hHeld D hD) he) hF hFx hRec hAnchor)

end Consensus.EpbsGoldilocks

end
