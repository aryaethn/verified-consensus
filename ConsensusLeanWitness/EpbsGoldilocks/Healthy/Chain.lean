module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC

@[expose] public section

/-! # Healthy kit: chain frames

A frame whose tree is a chain of blocks `c[0] ← c[1] ← …`, oldest first, each block binding its
parent's status. On such a frame refined extension, ancestry and the refined rank have closed
forms that the kernel evaluates (`extends_iff`, `anc_iff`, `rank_eq`). -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks

variable {n : Nat}

/-- The frame of a chain `c` with finalized tip `F`, whose viable heads are the blocks of `c` with
a root in `hr`. -/
def chainFrame (c : List (Beacon n)) (F : Beacon n) (hr : List Nat) : Frame n :=
  ⟨{B | B ∈ c}, F, {B | B ∈ c ∧ B.root ∈ hr}⟩

theorem mem_tree {c : List (Beacon n)} {F : Beacon n} {hr : List Nat} {B : Beacon n} :
    B ∈ (chainFrame c F hr).tree ↔ B ∈ c := Iff.rfl

theorem mem_heads {c : List (Beacon n)} {F : Beacon n} {hr : List Nat} {B : Beacon n} :
    B ∈ (chainFrame c F hr).viableHeads ↔ B ∈ c ∧ B.root ∈ hr := Iff.rfl

/-- A chain: distinct roots, each block names its predecessor as parent at a larger slot and
binds its status (EMPTY or the parent's digest), and the first block's parent is outside. -/
structure Chain (c : List (Beacon n)) : Prop where
  nodup : (c.map Goldilocks.Block.root).Nodup
  link : ∀ i (h : i + 1 < c.length), c[i+1].parent = some c[i].root ∧ c[i].slot < c[i+1].slot ∧
    (c[i+1].acPayload.parentPayload = none ∨
      c[i+1].acPayload.parentPayload = some c[i].acPayload.bid.digest)
  first : ∀ (h : 0 < c.length), ∀ B ∈ c, c[0].parent ≠ some B.root

/-- The status that the successor of position `i` binds. -/
def bnd (c : List (Beacon n)) (i : Nat) : Option Status :=
  c[i+1]?.map fun C => if C.acPayload.parentPayload = none then .empty else .full

/-- The root at position `i`. -/
def rootAt (c : List (Beacon n)) (i : Nat) : Option Nat := c[i]?.map Goldilocks.Block.root

/-- Closed form of refined extension on a chain frame. -/
def Ext (c : List (Beacon n)) (x y : Node) : Prop :=
  x = y ∨ ∃ i < c.length, ∃ j < c.length, rootAt c i = some x.root ∧ rootAt c j = some y.root ∧
    ((i = j ∧ x.status = .pending ∧ y.status ≠ .pending) ∨
      (i < j ∧ (x.status = .pending ∨ bnd c i = some x.status)))

instance (c : List (Beacon n)) (x y : Node) : Decidable (Ext c x y) := by
  unfold Ext; infer_instance

variable {c : List (Beacon n)} {F : Beacon n} {hv : List Nat}

theorem rootAt_eq {i : Nat} (h : i < c.length) : rootAt c i = some c[i].root := by
  simp [rootAt, List.getElem?_eq_getElem h]

theorem rootAt_some {i r : Nat} (h : rootAt c i = some r) : ∃ hi : i < c.length, c[i].root = r := by
  unfold rootAt at h
  cases hc : c[i]? with
  | none => rw [hc] at h; cases h
  | some B =>
    rw [hc] at h
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hc
    exact ⟨hi, by simpa using h⟩

theorem Chain.root_inj (hc : Chain c) {i j : Nat} (hi : i < c.length) (hj : j < c.length)
    (h : c[i].root = c[j].root) : i = j := by
  have := hc.nodup
  rw [List.nodup_iff_injective_get] at this
  have h' := @this ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ (by simpa using h)
  simpa using h'

theorem mem_index {B : Beacon n} (h : B ∈ c) : ∃ i, ∃ hi : i < c.length, c[i] = B :=
  List.mem_iff_getElem.1 h

/-- A parent edge inside the chain is between consecutive positions. -/
theorem Chain.parent_index (hc : Chain c) {B C : Beacon n} (hB : B ∈ c) (hC : C ∈ c)
    (h : C.parent = some B.root) : ∃ i, ∃ hi : i + 1 < c.length, c[i] = B ∧ c[i+1] = C := by
  obtain ⟨j, hj, rfl⟩ := mem_index hC
  obtain ⟨k, hk, rfl⟩ := mem_index hB
  cases j with
  | zero => exact absurd h (hc.first (by omega) _ (List.getElem_mem hk))
  | succ i =>
    have hl := (hc.link i hj).1
    rw [hl, Option.some.injEq] at h
    have := hc.root_inj (by omega) hk h
    subst this
    exact ⟨i, hj, rfl, rfl⟩

theorem bnd_eq {i : Nat} (h : i + 1 < c.length) :
    bnd c i = some (if c[i+1].acPayload.parentPayload = none then .empty else .full) := by
  simp [bnd, List.getElem?_eq_getElem h]

/-- On a chain, a consecutive pair binds exactly the status `bnd`. -/
theorem Chain.childBinds_iff (hc : Chain c) {i : Nat} (h : i + 1 < c.length) (s : Status) :
    ChildBinds c[i] c[i+1] s ↔ bnd c i = some s := by
  obtain ⟨hp, hs, hpp⟩ := hc.link i h
  rw [bnd_eq h]
  unfold ChildBinds
  cases s <;> rcases hpp with hpp | hpp <;> simp [hp, hs, hpp]

/-- The edges of the refined tree on a chain frame. -/
theorem Chain.edge_iff (hc : Chain c) {a b : Node} :
    RefinedEdge (chainFrame c F hv) a b ↔ ∃ i, ∃ hi : i < c.length, c[i].root = a.root ∧
      ((a.status = .pending ∧ b.root = c[i].root ∧ b.status ≠ .pending) ∨
        (b.status = .pending ∧ ∃ h : i + 1 < c.length, c[i+1].root = b.root ∧
          bnd c i = some a.status)) := by
  constructor
  · rintro ⟨B, hB, hr, h | ⟨hb, C, hC, hcr, hcb⟩⟩
    · obtain ⟨i, hi, rfl⟩ := mem_index hB
      exact ⟨i, hi, hr, Or.inl h⟩
    · obtain ⟨i, hi, rfl, rfl⟩ := hc.parent_index hB hC hcb.1
      exact ⟨i, by omega, hr, Or.inr ⟨hb, hi, hcr, (hc.childBinds_iff hi _).1 hcb⟩⟩
  · rintro ⟨i, hi, hr, h | ⟨hb, h1, hcr, hbnd⟩⟩
    · exact ⟨c[i], List.getElem_mem hi, hr, Or.inl h⟩
    · exact ⟨c[i], List.getElem_mem hi, hr, Or.inr ⟨hb, c[i+1], List.getElem_mem h1, hcr,
        (hc.childBinds_iff h1 _).2 hbnd⟩⟩

theorem Chain.ext_tail (hc : Chain c) {x y z : Node} (hxy : Ext c x y)
    (hyz : RefinedEdge (chainFrame c F hv) y z) : Ext c x z := by
  obtain ⟨k, hk, hyr, he⟩ := hc.edge_iff.1 hyz
  rcases he with ⟨hyp, hzr, hzs⟩ | ⟨hzp, hk1, hzr, hb⟩
  · -- PENDING to a status at the same root.
    rcases hxy with rfl | ⟨i, hi, j, hj, hxi, hyj, h⟩
    · exact Or.inr ⟨k, hk, k, hk, by rw [rootAt_eq hk, hyr], by rw [rootAt_eq hk, hzr],
        Or.inl ⟨rfl, hyp, hzs⟩⟩
    · obtain ⟨_, hj'⟩ := rootAt_some hyj
      have hjk : j = k := hc.root_inj hj hk (hj'.trans hyr.symm)
      subst hjk
      rcases h with ⟨-, -, hyn⟩ | ⟨hij, hs⟩
      · exact absurd hyp hyn
      · exact Or.inr ⟨i, hi, j, hj, hxi, by rw [rootAt_eq hj, hzr], Or.inr ⟨hij, hs⟩⟩
  · -- A bound status to the next beacon.
    rcases hxy with rfl | ⟨i, hi, j, hj, hxi, hyj, h⟩
    · exact Or.inr ⟨k, hk, k + 1, hk1, by rw [rootAt_eq hk, hyr], by rw [rootAt_eq hk1, hzr],
        Or.inr ⟨by omega, Or.inr hb⟩⟩
    · obtain ⟨_, hj'⟩ := rootAt_some hyj
      have hjk : j = k := hc.root_inj hj hk (hj'.trans hyr.symm)
      subst hjk
      refine Or.inr ⟨i, hi, j + 1, hk1, hxi, by rw [rootAt_eq hk1, hzr], Or.inr ?_⟩
      rcases h with ⟨rfl, hxp, -⟩ | ⟨hij, hs⟩
      · exact ⟨by omega, Or.inl hxp⟩
      · exact ⟨by omega, hs⟩

theorem Chain.ext_of_extends (hc : Chain c) {x y : Node}
    (h : Extends (chainFrame c F hv) x y) : Ext c x y := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ he ih => exact hc.ext_tail ih he

/-- From a PENDING or bound status at position `i`, the PENDING node of every later position. -/
theorem Chain.extends_next (hc : Chain c) {i j : Nat} (hij : i < j) (hj : j < c.length)
    {s : Status} (hs : s = .pending ∨ bnd c i = some s) :
    Extends (chainFrame c F hv) ⟨c[i].root, s⟩ ⟨c[j].root, .pending⟩ := by
  induction j, hij using Nat.le_induction generalizing s with
  | base =>
    have hb : bnd c i = some (if c[i+1].acPayload.parentPayload = none then .empty else .full) :=
      bnd_eq hj
    have step : ∀ s', bnd c i = some s' →
        RefinedEdge (chainFrame c F hv) ⟨c[i].root, s'⟩ ⟨c[i+1].root, .pending⟩ :=
      fun s' h => hc.edge_iff.2 ⟨i, by omega, rfl, Or.inr ⟨rfl, hj, rfl, h⟩⟩
    rcases hs with rfl | hs
    · refine Relation.ReflTransGen.head (hc.edge_iff.2 ⟨i, by omega, rfl, Or.inl ⟨rfl, rfl, ?_⟩⟩)
        (Relation.ReflTransGen.single (step _ hb))
      split <;> simp
    · exact Relation.ReflTransGen.single (step _ hs)
  | succ j hij ih =>
    have h1 := ih (by omega) hs
    have hb := bnd_eq (c := c) (i := j) hj
    have e1 : RefinedEdge (chainFrame c F hv) ⟨c[j].root, .pending⟩
        ⟨c[j].root, if c[j+1].acPayload.parentPayload = none then .empty else .full⟩ :=
      hc.edge_iff.2 ⟨j, by omega, rfl, Or.inl ⟨rfl, rfl, by split <;> simp⟩⟩
    exact (h1.tail e1).tail (hc.edge_iff.2 ⟨j, by omega, rfl, Or.inr ⟨rfl, hj, rfl, hb⟩⟩)

theorem Chain.extends_of_ext (hc : Chain c) {x y : Node} (h : Ext c x y) :
    Extends (chainFrame c F hv) x y := by
  rcases h with rfl | ⟨i, hi, j, hj, hxi, hyj, h⟩
  · exact .refl
  obtain ⟨_, hx⟩ := rootAt_some hxi
  obtain ⟨_, hy⟩ := rootAt_some hyj
  rcases h with ⟨rfl, hxp, hyn⟩ | ⟨hij, hs⟩
  · exact .single (hc.edge_iff.2 ⟨i, hi, hx, Or.inl ⟨hxp, hy.symm, hyn⟩⟩)
  · have hp := hc.extends_next (F := F) (hv := hv) hij hj hs
    have hx' : (⟨c[i].root, x.status⟩ : Node) = x := by rw [hx]
    rw [hx'] at hp
    by_cases hyp : y.status = .pending
    · have : y = ⟨c[j].root, .pending⟩ := by cases y; simp_all
      rw [this]; exact hp
    · exact hp.tail (hc.edge_iff.2 ⟨j, hj, rfl, Or.inl ⟨rfl, hy.symm, hyp⟩⟩)

theorem Chain.extends_iff (hc : Chain c) {x y : Node} :
    Extends (chainFrame c F hv) x y ↔ Ext c x y :=
  ⟨hc.ext_of_extends, hc.extends_of_ext⟩

theorem Chain.nodup' (hc : Chain c) : c.Nodup := List.Nodup.of_map _ hc.nodup

/-! ## Ancestry -/

theorem Chain.anc_index (hc : Chain c) {i j : Nat} (hij : i ≤ j) (hj : j < c.length) :
    Anc {B | B ∈ c} c[i] c[j] := by
  induction j, hij using Nat.le_induction with
  | base => exact .refl
  | succ j hij ih =>
    exact (ih (by omega)).tail ⟨List.getElem_mem _, List.getElem_mem _, (hc.link j hj).1⟩

theorem Chain.index_le_of_anc (hc : Chain c) {B C : Beacon n} (h : Anc {B | B ∈ c} B C)
    (hC : C ∈ c) : B ∈ c ∧ ∀ i j (hi : i < c.length) (hj : j < c.length), c[i] = B → c[j] = C →
      i ≤ j := by
  induction h with
  | refl =>
    refine ⟨hC, fun i j hi hj h1 h2 => ?_⟩
    exact (hc.root_inj hi hj (by rw [h1, h2])).le
  | tail _ he ih =>
    obtain ⟨hb, hc', hp⟩ := he
    obtain ⟨hB, h⟩ := ih hb
    refine ⟨hB, fun i j hi hj h1 h2 => ?_⟩
    obtain ⟨k, hk, hkb, hkc⟩ := hc.parent_index hb hC (h2 ▸ hp)
    have hkj : k + 1 = j := hc.root_inj hk hj (by rw [hkc, h2])
    obtain ⟨k', hk', hk'b⟩ := mem_index hb
    have := h i k' hi hk' h1 hk'b
    have hkk : k' = k := hc.root_inj hk' (by omega) (by rw [hk'b, hkb])
    omega

theorem Chain.anc_iff (hc : Chain c) {i j : Nat} (hi : i < c.length) (hj : j < c.length) :
    Anc {B | B ∈ c} c[i] c[j] ↔ i ≤ j :=
  ⟨fun h => (hc.index_le_of_anc h (List.getElem_mem hj)).2 i j hi hj rfl rfl,
    fun h => hc.anc_index h hj⟩

/-! ## Rank -/

/-- The refined rank on a chain, by counting the chain. -/
def rankC (c : List (Beacon n)) (x : Node) : Nat :=
  2 * (c.filter fun B => decide (Ext c ⟨B.root, .pending⟩ x)).length +
    if x.status = .pending then 0 else 1

theorem ncard_filter_mem (hc : c.Nodup) (P : Beacon n → Prop) [DecidablePred P] :
    {B | B ∈ c ∧ P B}.ncard = (c.filter fun B => decide (P B)).length := by
  classical
  have : {B | B ∈ c ∧ P B} = ↑((c.filter fun B => decide (P B)).toFinset) := by
    ext B; simp
  rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup (hc.filter _)]

theorem Chain.rank_eq (hc : Chain c) (x : Node) :
    Confirmation.rank (chainFrame c F hv) x = rankC c x := by
  unfold Confirmation.rank rankC
  congr 2
  have : {B | B ∈ (chainFrame c F hv).tree ∧ Extends (chainFrame c F hv) ⟨B.root, .pending⟩ x} =
      {B | B ∈ c ∧ Ext c ⟨B.root, .pending⟩ x} := by
    exact Set.ext fun B => and_congr_right fun _ => hc.extends_iff
  exact (congrArg Set.ncard this).trans (ncard_filter_mem hc.nodup' _)

/-! ## Deepest -/

/-- `y` does not beat `x` in the order of `deepest`. -/
def Below (rk : Node → Nat) (y x : Node) : Prop :=
  rk y < rk x ∨ (rk y = rk x ∧ (x.root < y.root ∨
    (x.root = y.root ∧ (x.status = y.status ∨ x.status = .empty))))

instance (rk : Node → Nat) (y x : Node) : Decidable (Below rk y x) := by
  unfold Below; infer_instance

theorem below_antisymm {rk : Node → Nat} {x y : Node} (h1 : Below rk y x) (h2 : Below rk x y) :
    x = y := by
  unfold Below at h1 h2
  rcases h1 with h1 | ⟨e1, h1⟩
  · rcases h2 with h2 | ⟨e2, -⟩ <;> omega
  rcases h2 with h2 | ⟨-, h2⟩
  · omega
  rcases x with ⟨xr, xs⟩
  rcases y with ⟨yr, ys⟩
  simp only at h1 h2
  rcases h1 with h1 | ⟨rfl, h1⟩
  · rcases h2 with h2 | ⟨h2, -⟩ <;> omega
  rcases h2 with h2 | ⟨-, h2⟩
  · omega
  cases xs <;> cases ys <;> simp_all

/-- The computable `deepest` over an explicit candidate list. -/
def deepestC (cands : List Node) (p : Node → Bool) (rk : Node → Nat) : Option Node :=
  (cands.filter p).find? fun x => (cands.filter p).all fun y => decide (Below rk y x)

theorem deepest_eq {Φ : Frame n} {p : Node → Prop} (cands : List Node) (pb : Node → Bool)
    (rk : Node → Nat) (hp : ∀ x, p x ↔ pb x = true) (hc : ∀ x, p x → x ∈ cands)
    (hr : ∀ x ∈ cands, Confirmation.rank Φ x = rk x) :
    Confirmation.deepest Φ p = deepestC cands pb rk := by
  unfold Confirmation.deepest deepestC
  have hb : ∀ x y, p x → p y →
      ((Confirmation.rank Φ y < Confirmation.rank Φ x ∨ (Confirmation.rank Φ y =
        Confirmation.rank Φ x ∧ (x.root < y.root ∨ (x.root = y.root ∧
          (x.status = y.status ∨ x.status = .empty))))) ↔ Below rk y x) := by
    intro x y hx hy
    rw [hr x (hc x hx), hr y (hc y hy)]; rfl
  cases hf : (cands.filter pb).find? (fun x => (cands.filter pb).all fun y => decide (Below rk y x))
    with
  | none =>
    rw [List.find?_eq_none] at hf
    split
    · rename_i h
      obtain ⟨x, hx, hmax⟩ := h
      exfalso
      apply hf x (List.mem_filter.2 ⟨hc x hx, (hp x).1 hx⟩)
      rw [List.all_eq_true]; intro y hy
      have hy' := (hp y).2 (List.mem_filter.1 hy).2
      exact decide_eq_true ((hb x y hx hy').1 (hmax y hy'))
    · rfl
  | some x0 =>
    have h0 := List.find?_some hf
    obtain ⟨-, hpx⟩ := List.mem_filter.1 (List.mem_of_find?_eq_some hf)
    have px0 := (hp x0).2 hpx
    have hall : ∀ y, p y → Below rk y x0 := fun y hy =>
      of_decide_eq_true (List.all_eq_true.1 h0 y (List.mem_filter.2 ⟨hc y hy, (hp y).1 hy⟩))
    have hex : ∃ x, p x ∧ ∀ y, p y → (Confirmation.rank Φ y < Confirmation.rank Φ x ∨
        (Confirmation.rank Φ y = Confirmation.rank Φ x ∧ (x.root < y.root ∨ (x.root = y.root ∧
          (x.status = y.status ∨ x.status = .empty))))) :=
      ⟨x0, px0, fun y hy => (hb x0 y px0 hy).2 (hall y hy)⟩
    split
    · rename_i h
      obtain ⟨hpc, hmc⟩ := h.choose_spec
      exact congrArg some (below_antisymm (hall _ hpc) ((hb _ _ hpc px0).1 (hmc x0 px0))).symm
    · exact absurd hex ‹_›

end Consensus.EpbsGoldilocks.Healthy

end
