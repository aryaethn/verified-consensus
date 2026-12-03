module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Views

@[expose] public section

/-! # Healthy kit: frame reads on chain frames

On a chain frame rooted at its first block: ancestry is slot order (`anc_iff_slot`), the beacon
lookup is `find?` (`beacon_eq`), the viable tree of a decidable subset and the AC domain are
decidable (`mem_viableTree`, `domain_iff`), and `deepest`, `getConfirmation`, `actual` and
`optimisticSelect` have computable forms. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Goldilocks.AC

variable {n : Nat} {c : List (Beacon n)} {F : Beacon n} {hr : List Nat}

instance (B C : Beacon n) (s : Status) : Decidable (ChildBinds B C s) := by
  unfold ChildBinds; cases s <;> infer_instance

/-- A chain frame rooted at its first block. -/
structure Rooted (c : List (Beacon n)) (F : Beacon n) : Prop where
  chain : Chain c
  head : c[0]? = some F

theorem Chain.slot_lt (hc : Chain c) {i j : Nat} (hij : i < j) (hj : j < c.length) :
    c[i].slot < c[j].slot := by
  induction j, hij using Nat.le_induction with
  | base => exact (hc.link i hj).2.1
  | succ j hij ih => exact (ih (by omega)).trans (hc.link j hj).2.1

theorem Chain.eq_of_root (hc : Chain c) {B C : Beacon n} (hB : B ∈ c) (hC : C ∈ c)
    (h : B.root = C.root) : B = C := by
  obtain ⟨i, hi, rfl⟩ := mem_index hB
  obtain ⟨j, hj, rfl⟩ := mem_index hC
  obtain rfl := hc.root_inj hi hj h
  rfl

theorem Chain.anc_iff_slot (hc : Chain c) {B W : Beacon n} (hB : B ∈ c) (hW : W ∈ c) :
    Anc {B | B ∈ c} B W ↔ B.slot ≤ W.slot := by
  obtain ⟨i, hi, rfl⟩ := mem_index hB
  obtain ⟨j, hj, rfl⟩ := mem_index hW
  rw [hc.anc_iff hi hj]
  constructor
  · intro h
    rcases h.lt_or_eq with h | rfl
    · exact (hc.slot_lt h hj).le
    · exact le_rfl
  · intro h
    by_contra h'
    exact absurd h (not_le.2 (hc.slot_lt (by omega) hi))

theorem Rooted.mem (hc : Rooted c F) : F ∈ c := by
  have h := hc.head
  rw [List.getElem?_eq_some_iff] at h
  obtain ⟨h0, rfl⟩ := h
  exact List.getElem_mem h0

theorem Rooted.anc_F (hc : Rooted c F) {B : Beacon n} (hB : B ∈ c) : Anc {B | B ∈ c} F B := by
  have h := hc.head
  rw [List.getElem?_eq_some_iff] at h
  obtain ⟨h0, rfl⟩ := h
  obtain ⟨i, hi, rfl⟩ := mem_index hB
  exact hc.chain.anc_index (Nat.zero_le i) hi

/-! ## Beacon -/

/-- `AC.beacon`, computable. -/
def beaconC (c : List (Beacon n)) (F : Beacon n) (x : Node) : Beacon n :=
  (c.find? fun B => B.root == x.root).getD F

theorem beacon_eq {sp : ACParams} {c : List (Beacon sp.n)} {F : Beacon sp.n} (hc : Chain c)
    (x : Node) : AC.beacon sp (chainFrame c F hr) x = beaconC c F x := by
  unfold AC.beacon beaconC
  split
  · rename_i h
    obtain ⟨hm, hr'⟩ := h.choose_spec
    obtain ⟨B, hf⟩ : ∃ B, c.find? (fun B => B.root == x.root) = some B := by
      cases hf : c.find? (fun B => B.root == x.root) with
      | some B => exact ⟨B, rfl⟩
      | none =>
        rw [List.find?_eq_none] at hf
        exact absurd (by simpa using hr') (hf _ hm)
    rw [hf, Option.getD_some]
    have hB := List.mem_of_find?_eq_some hf
    have hBr : B.root = x.root := by simpa using List.find?_some hf
    exact hc.eq_of_root hm hB (hr'.trans hBr.symm)
  · rename_i h
    have : c.find? (fun B => B.root == x.root) = none := by
      rw [List.find?_eq_none]
      intro B hB hBr
      exact h ⟨B, hB, by simpa using hBr⟩
    rw [this]; rfl

/-! ## Viable tree and domain -/

/-- Membership in the viable tree of the subset of `c` cut out by `q`. -/
def vtP (c : List (Beacon n)) (hr : List Nat) (q : Beacon n → Prop) (B : Beacon n) : Prop :=
  B ∈ c ∧ q B ∧ ∃ W ∈ c, q W ∧ W.root ∈ hr ∧ B.slot ≤ W.slot

instance (q : Beacon n → Prop) [DecidablePred q] (B : Beacon n) : Decidable (vtP c hr q B) := by
  unfold vtP; infer_instance

theorem Rooted.mem_viableTree (hc : Rooted c F) (q : Beacon n → Prop) {B : Beacon n} :
    B ∈ (chainFrame c F hr).viableTree {B | B ∈ c ∧ q B} ↔ vtP c hr q B := by
  constructor
  · rintro ⟨⟨hB, hq⟩, -, W, ⟨hW, hqW⟩, ⟨-, hWr⟩, hanc⟩
    exact ⟨hB, hq, W, hW, hqW, hWr, (hc.chain.anc_iff_slot hB hW).1 hanc⟩
  · rintro ⟨hB, hq, W, hW, hqW, hWr, hs⟩
    exact ⟨⟨hB, hq⟩, hc.anc_F hB, W, ⟨hW, hqW⟩, ⟨hW, hWr⟩, (hc.chain.anc_iff_slot hB hW).2 hs⟩

theorem tree_eq_true : (chainFrame c F hr).tree = {B | B ∈ c ∧ (fun _ => True) B} := by
  ext B; simp [mem_tree]

/-- A locally sampled exact envelope for `B`, computable. -/
def readyC (A : State n) (B : Beacon n) : Prop :=
  ∃ e ∈ A.envelopes, e.1.Binds B id ∧ ∃ o ∈ A.observations, o.1 = ⟨e.1.slot, e.1.root, e.1.payload⟩

instance (A : State n) (B : Beacon n) : Decidable (readyC A B) := by
  unfold readyC; infer_instance

theorem ready_iff (A : State n) (B : Beacon n) :
    ReadyPayload B A.holds A.sampled id ↔ readyC A B := by
  constructor
  · rintro ⟨P, ⟨t, ht⟩, hb, u, hu⟩
    exact ⟨(P, t), ht, hb, (_, u), hu, rfl⟩
  · rintro ⟨⟨P, t⟩, ht, hb, ⟨o, u⟩, hu, rfl⟩
    exact ⟨P, ⟨t, ht⟩, hb, u, hu⟩

/-- `AC.domain` on the subset cut out by `q`, computable. -/
def domainC (A : State n) (c : List (Beacon n)) (hr : List Nat) (q : Beacon n → Prop) (x : Node) :
    Prop :=
  ∃ B ∈ c, vtP c hr q B ∧ B.root = x.root ∧ (x.status = .pending ∨
    ((x.status = .full → readyC A B) ∧
      (B.root ∈ hr ∨ ∃ C ∈ c, vtP c hr q C ∧ ChildBinds B C x.status)))

instance (A : State n) (q : Beacon n → Prop) [DecidablePred q] (x : Node) :
    Decidable (domainC A c hr q x) := by
  unfold domainC; infer_instance

theorem Rooted.domain_iff {sp : ACParams} {c : List (Beacon sp.n)} {F : Beacon sp.n}
    (hc : Rooted c F) (A : State sp.n) (q : Beacon sp.n → Prop) (x : Node) :
    AC.domain sp A (chainFrame c F hr) {B | B ∈ c ∧ q B} x ↔ domainC A c hr q x := by
  unfold AC.domain domainC
  simp only [hc.mem_viableTree, ready_iff, mem_heads]
  constructor
  · rintro ⟨B, hB, hr', h⟩
    refine ⟨B, hB.1, hB, hr', ?_⟩
    rcases h with h | ⟨h1, h2 | ⟨C, hC, hCb⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, Or.inl h2.2⟩
    · exact Or.inr ⟨h1, Or.inr ⟨C, hC.1, hC, hCb⟩⟩
  · rintro ⟨B, -, hB, hr', h⟩
    refine ⟨B, hB, hr', ?_⟩
    rcases h with h | ⟨h1, h2 | ⟨C, -, hC, hCb⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, Or.inl ⟨hB.1, h2⟩⟩
    · exact Or.inr ⟨h1, Or.inr ⟨C, hC, hCb⟩⟩

theorem Rooted.domain_tree_iff {sp : ACParams} {c : List (Beacon sp.n)} {F : Beacon sp.n}
    (hc : Rooted c F) (A : State sp.n) (x : Node) :
    AC.domain sp A (chainFrame c F hr) (chainFrame c F hr).tree x ↔
      domainC A c hr (fun _ => True) x := by
  rw [tree_eq_true]; exact hc.domain_iff A _ x

theorem domainC_root {A : State n} {q : Beacon n → Prop} {x : Node} (h : domainC A c hr q x) :
    ∃ B ∈ c, B.root = x.root := by
  obtain ⟨B, hB, -, hr', -⟩ := h
  exact ⟨B, hB, hr'⟩

/-! ## Deepest and the confirmation reads -/

/-- The refined nodes of a chain. -/
def nodes (c : List (Beacon n)) : List Node :=
  c.flatMap fun B => [⟨B.root, .pending⟩, ⟨B.root, .full⟩, ⟨B.root, .empty⟩]

theorem mem_nodes {x : Node} (h : ∃ B ∈ c, B.root = x.root) : x ∈ nodes c := by
  obtain ⟨B, hB, hr'⟩ := h
  refine List.mem_flatMap.2 ⟨B, hB, ?_⟩
  rcases x with ⟨r, s⟩
  simp only at hr'
  subst hr'
  cases s <;> simp

/-- `deepest` over the nodes of a chain. -/
def deepestN (c : List (Beacon n)) (q : Node → Prop) [DecidablePred q] : Option Node :=
  deepestC (nodes c) (fun x => decide (q x)) (rankC c)

theorem Chain.deepest_eq (hc : Chain c) {p : Node → Prop} (q : Node → Prop) [DecidablePred q]
    (hpq : ∀ x, p x ↔ q x) (hin : ∀ x, q x → ∃ B ∈ c, B.root = x.root) :
    Confirmation.deepest (chainFrame c F hr) p = deepestN c q :=
  Healthy.deepest_eq (nodes c) _ (rankC c) (fun x => by simp [hpq x])
    (fun x hx => mem_nodes (hin x ((hpq x).1 hx))) (fun x _ => hc.rank_eq x)

/-- `Confirmation.Candidate`, computable. -/
def candC (c : List (Beacon n)) (s : Nat) (x : Node) : Prop :=
  ∃ B ∈ c, B.root = x.root ∧ (x.status = .pending ∨ B.slot < s)

instance (s : Nat) (x : Node) : Decidable (candC c s x) := by unfold candC; infer_instance

theorem Rooted.candidate_iff (hc : Rooted c F) (s : Nat) (x : Node) :
    Confirmation.Candidate (chainFrame c F hr) s x ↔ candC c s x := by
  unfold Confirmation.Candidate candC
  constructor
  · rintro ⟨B, hB, -, h⟩; exact ⟨B, hB, h⟩
  · rintro ⟨B, hB, h⟩; exact ⟨B, hB, hc.anc_F hB, h⟩

theorem extends_eq (hc : Chain c) (x : Node) :
    Extends (chainFrame c F hr) x = Ext c x := funext fun _ => propext hc.extends_iff

theorem extends_eq' (hc : Chain c) (y : Node) :
    (fun x => Extends (chainFrame c F hr) x y) = fun x => Ext c x y :=
  funext fun _ => propext hc.extends_iff

/-- `Confirmation.getConfirmation`, computable. -/
def getConfirmationC (c : List (Beacon n)) (s : Nat) (V : Declaration n Node) : Option Node :=
  deepestN c fun x => candC c s x ∧ (participantsC V).card < 2 * scoreC V (Ext c x)

theorem Rooted.getConfirmation_eq (hc : Rooted c F) (s : Nat) (V : Declaration n Node) :
    Confirmation.getConfirmation (chainFrame c F hr) s V = getConfirmationC c s V := by
  unfold Confirmation.getConfirmation getConfirmationC
  refine hc.chain.deepest_eq _ (fun x => ?_)
    (fun x hx => by obtain ⟨B, hB, h, -⟩ := hx.1; exact ⟨B, hB, h⟩)
  rw [hc.candidate_iff, participants_eq, extends_eq hc.chain, score_eq]

/-- `Confirmation.actual`, computable. -/
def actualC (c : List (Beacon n)) (V : Declaration n Node) (x : Node) : Finset (Fin n) :=
  (V.held.filter fun v => Ext c x v.target ∧ ∃ B ∈ c, B.root = v.target.root).image Ballot.signer

theorem Chain.actual_eq (hc : Chain c) (V : Declaration n Node) (x : Node) :
    Confirmation.actual (chainFrame c F hr) V x = actualC c V x := by
  unfold Confirmation.actual actualC
  simp only [hc.extends_iff, mem_tree]

end Consensus.EpbsGoldilocks.Healthy

end
