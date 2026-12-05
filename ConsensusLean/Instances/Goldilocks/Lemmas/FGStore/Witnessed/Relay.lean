module
public import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Witnessed.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree

public section

/-! # Witnessed timeout: relay of dependency envelopes

A node forwards a block when it enters `K`, as a dependency envelope (`DepEnv`): the block with
the envelopes of its parent and of its witnesses nested inside, except genesis, which every
receiver keeps. A receiver hands the blocks of a received envelope to `KStore.onBlock` in
dependency-first order (`DepEnv.visit`, `KStore.process`; a refused block changes nothing).
`onBlock` succeeding means `K` admission, followed by `Σ.T` acceptance when the block extends
`Σ.F`; the delivery of the envelope (the network, AC delivery) is not modelled here.

`depEnv_kept`: when every node of the envelope is sound for the receiver (`NodeSound`: some store
with the same states as the receiver's on their shared roots kept it, and each of its parent and
gated roots is kept by the receiver before the visit or carried by a dependency), visiting the
envelope keeps its block at the receiver. There is no `Σ.F` premise: `K` admission reads only `K`
and `Σ.σ` (`keep_transfer`). The traversal is the parent-first one of `forward_receipt_held_at`,
with the witnesses as further children, anchored at the receiver's `K` (genesis for the leaves).
`depEnv_accepted_of_anc_F`: the block also enters `Σ.T` when it extends the receiver's `Σ.F`.

The `SameRootσ` premise against the receiver's store after the visit is discharged from
authenticated occurrence (`sameRootσ_of_sub_coherent` with `reachable_process` and
`process_keptSet_sub`): every `K` involved lies in one set of blocks without root collisions.
`HonestNode` is the shape of an honest release (each nested node `K`-admitted by its reachable
source, dependencies for every non-genesis parent and witness), and `depEnv_kept_of_honest`
relays such an envelope. `Witnessed/Inhabited` shows the premises inhabited. -/

namespace Consensus.Goldilocks

/-- A dependency envelope: a block with the envelopes of its dependencies. -/
inductive DepEnv (β : Type) where
  | mk (deps : List (DepEnv β)) (B : β)

namespace DepEnv

variable {β : Type}

/-- The block of an envelope. -/
def block : DepEnv β → β
  | mk _ B => B

/-- The dependency envelopes nested at the top of an envelope. -/
def deps : DepEnv β → List (DepEnv β)
  | mk ds _ => ds

theorem block_mk (ds : List (DepEnv β)) (B : β) : (mk ds B).block = B := by rfl

theorem deps_mk (ds : List (DepEnv β)) (B : β) : (mk ds B).deps = ds := by rfl

/-- The blocks of an envelope in dependency-first order: the blocks of each dependency in turn,
then the envelope's own block. -/
def visit : DepEnv β → List β
  | mk ds B => ds.flatMap visit ++ [B]

theorem visit_mk (ds : List (DepEnv β)) (B : β) :
    (mk ds B).visit = ds.flatMap visit ++ [B] := by
  rw [visit]

/-- Containment of envelopes: an envelope contains itself and whatever its dependencies
contain. -/
inductive Contains : DepEnv β → DepEnv β → Prop
  | refl (e : DepEnv β) : Contains e e
  | dep {ds : List (DepEnv β)} {B : β} {d e : DepEnv β} :
      d ∈ ds → Contains d e → Contains (mk ds B) e

/-- Induction over envelopes, with every dependency as a hypothesis. -/
theorem ind {motive : DepEnv β → Prop}
    (h : ∀ ds B, (∀ d ∈ ds, motive d) → motive (mk ds B)) : ∀ e, motive e
  | mk ds B => h ds B fun d _ => ind h d

end DepEnv

namespace KStore

variable {P : Params} {ACP : Type}
  (δ : FG.ChainState P.n → FG.FGBlock P.n → Option (FG.ChainState P.n))
  (gate : FG.ChainState P.n → FG.FGBlock P.n → List Nat)

/-- A receiver handles the blocks of a list in order with `onBlock`; a refused block changes
nothing. -/
noncomputable def process (st : KStore P ACP) (l : List (NodeBlock P ACP)) : KStore P ACP :=
  l.foldl (fun s B => (onBlock δ gate s B).getD s) st

theorem process_nil (st : KStore P ACP) : process δ gate st [] = st := by rfl

theorem process_cons (st : KStore P ACP) (B : NodeBlock P ACP) (l : List (NodeBlock P ACP)) :
    process δ gate st (B :: l) = process δ gate ((onBlock δ gate st B).getD st) l := by
  unfold process
  rw [List.foldl_cons]

theorem process_append (st : KStore P ACP) (l₁ l₂ : List (NodeBlock P ACP)) :
    process δ gate st (l₁ ++ l₂) = process δ gate (process δ gate st l₁) l₂ := by
  unfold process
  rw [List.foldl_append]

/-- `b` extends `a`: every block that `a` keeps, `b` keeps under the same root with the same
state. -/
def Extends (a b : KStore P ACP) : Prop :=
  ∀ r X, a.kept r = some X → b.kept r = some X ∧ a.σ r = b.σ r

theorem extends_iff {a b : KStore P ACP} :
    Extends a b ↔ ∀ r X, a.kept r = some X → b.kept r = some X ∧ a.σ r = b.σ r := Iff.rfl

theorem Extends.refl (a : KStore P ACP) : Extends a a := fun _ _ h => ⟨h, rfl⟩

theorem Extends.trans {a b c : KStore P ACP} (hab : Extends a b) (hbc : Extends b c) :
    Extends a c := fun r X h =>
  ⟨(hbc r X (hab r X h).1).1, (hab r X h).2.trans (hbc r X (hab r X h).1).2⟩

/-- A handled block only adds to `K`. -/
theorem extends_onBlock {st st' : KStore P ACP} {B : NodeBlock P ACP}
    (h : onBlock δ gate st B = some st') : Extends st st' := by
  obtain ⟨st₁, hkeep, rfl⟩ := (onBlock_eq_some_iff δ gate).1 h
  obtain ⟨-, σ', -, hnew, -, -, -, hk, hσ, -, -⟩ := keep_spec δ gate hkeep
  intro r X hX
  have hr : r ≠ B.root := by
    rintro rfl
    rw [hnew] at hX
    cases hX
  rw [acceptT_kept, acceptT_σ, hk, hσ, Function.update_of_ne hr, Function.update_of_ne hr]
  exact ⟨hX, rfl⟩

theorem extends_process (st : KStore P ACP) (l : List (NodeBlock P ACP)) :
    Extends st (process δ gate st l) := by
  induction l generalizing st with
  | nil => rw [process_nil]; exact Extends.refl st
  | cons B l ih =>
    rw [process_cons]
    refine Extends.trans ?_ (ih _)
    cases h : onBlock δ gate st B with
    | none => exact Extends.refl st
    | some st' => exact extends_onBlock δ gate h

theorem reachable_process {acp₀ : ACP} {st : KStore P ACP} (h : Reachable δ gate acp₀ st)
    (l : List (NodeBlock P ACP)) : Reachable δ gate acp₀ (process δ gate st l) := by
  induction l generalizing st with
  | nil => rwa [process_nil]
  | cons B l ih =>
    rw [process_cons]
    apply ih
    cases hB : onBlock δ gate st B with
    | none => exact h
    | some st' => exact Reachable.block B h hB

/-- Every block added by handling a list is a block of the list, under its own root. -/
theorem process_kept_cases (st : KStore P ACP) (l : List (NodeBlock P ACP)) {r : Nat}
    {X : NodeBlock P ACP} (h : (process δ gate st l).kept r = some X) :
    st.kept r = some X ∨ (X ∈ l ∧ X.root = r) := by
  induction l generalizing st with
  | nil => rw [process_nil] at h; exact Or.inl h
  | cons B l ih =>
    rw [process_cons] at h
    rcases ih _ h with h' | ⟨hX, hr⟩
    · cases hB : onBlock δ gate st B with
      | none => rw [hB, Option.getD_none] at h'; exact Or.inl h'
      | some st' =>
        rw [hB, Option.getD_some] at h'
        obtain ⟨st₁, hkeep, rfl⟩ := (onBlock_eq_some_iff δ gate).1 hB
        obtain ⟨-, -, -, -, -, -, -, hk, -⟩ := keep_spec δ gate hkeep
        rw [acceptT_kept, hk, Function.update_apply] at h'
        split_ifs at h' with hr
        · exact Or.inr ⟨Option.some.inj h' ▸ List.mem_cons_self, Option.some.inj h' ▸ hr.symm⟩
        · exact Or.inl h'
    · exact Or.inr ⟨List.mem_cons_of_mem _ hX, hr⟩

/-- A store with the same states on the roots of a store it extends. -/
theorem sameRootσ_of_extends {a b : KStore P ACP} (h : Extends a b) : SameRootσ a b := by
  rw [sameRootσ_iff]
  intro r ha _
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.1 ha
  exact (h r X hX).2

/-- **Same states from authenticated occurrence.** Two reachable stores (one transition, one
gate, one genesis) whose `K`s lie in one set of blocks without root collisions have the same
state at every root both keep. With `reachable_process`, this discharges the `SameRootσ src R`
premise of `NodeSound` against the receiver's store `R = process dst l` after a visit: `R` is
reachable when `dst` is, and its `K` lies in any root-injective set that holds the blocks of
`dst`'s `K` and of `l` (`process_kept_cases`). -/
theorem sameRootσ_of_sub_coherent {acp₀ : ACP} {a b : KStore P ACP}
    (ha : Reachable δ gate acp₀ a) (hb : Reachable δ gate acp₀ b) {U : Set (NodeBlock P ACP)}
    (hU : ∀ X ∈ U, ∀ Y ∈ U, X.root = Y.root → X = Y) (haU : a.keptSet ⊆ U)
    (hbU : b.keptSet ⊆ U) : SameRootσ a b := by
  refine sameRootσ_of_coherent ha hb fun r X Y hX hY => ?_
  have hXr := kept_keyed ha hX
  have hYr := kept_keyed hb hY
  exact hU X (haU (mem_keptSet.2 (hXr ▸ hX))) Y (hbU (mem_keptSet.2 (hYr ▸ hY)))
    (hXr.trans hYr.symm)

/-- The `K` of a receiver after a visit lies in a set holding its `K` before and the visited
blocks. -/
theorem process_keptSet_sub {st : KStore P ACP} (l : List (NodeBlock P ACP))
    {U : Set (NodeBlock P ACP)} (hst : st.keptSet ⊆ U)
    (hl : ∀ X ∈ l, X ∈ U) : (process δ gate st l).keptSet ⊆ U := by
  intro X hX
  rcases process_kept_cases δ gate st l (mem_keptSet.1 hX) with h' | ⟨h', -⟩
  · exact hst (mem_keptSet.2 h')
  · exact hl X h'

/-- A node of an envelope is *sound* for a receiver whose store is `D` before the visit and `R`
after it: some store `src` with the same states as `R` on their shared roots kept the node's
block, and the block's parent root, and every root that the gate names for it (read against
`src`'s state at the parent), is kept by `D` already or is the root of a dependency's block.
For a reachable `D` this holds for genesis, so a node whose parent is genesis needs no
dependency for it: the envelope's leaves are anchored in `D`. -/
def NodeSound (D R : KStore P ACP) (e : DepEnv (NodeBlock P ACP)) : Prop :=
  ∃ src src' : KStore P ACP, ∃ pr, e.block.parent = some pr ∧ keep δ gate src e.block = some src' ∧
    SameRootσ src R ∧ ((D.kept pr).isSome ∨ ∃ d ∈ e.deps, d.block.root = pr) ∧
    ∀ w ∈ gate (src.σ pr) e.block.fgView, (D.kept w).isSome ∨ ∃ d ∈ e.deps, d.block.root = w

theorem nodeSound_iff {D R : KStore P ACP} {e : DepEnv (NodeBlock P ACP)} :
    NodeSound δ gate D R e ↔
      ∃ src src' : KStore P ACP, ∃ pr, e.block.parent = some pr ∧
        keep δ gate src e.block = some src' ∧ SameRootσ src R ∧
        ((D.kept pr).isSome ∨ ∃ d ∈ e.deps, d.block.root = pr) ∧
        ∀ w ∈ gate (src.σ pr) e.block.fgView,
          (D.kept w).isSome ∨ ∃ d ∈ e.deps, d.block.root = w := Iff.rfl

/-- After the blocks of a dependency list are handled, the root of each dependency's block is
kept, given that it is kept after that dependency's own blocks. -/
private theorem deps_kept_root {D R : KStore P ACP} {ds : List (DepEnv (NodeBlock P ACP))}
    {st : KStore P ACP} (hD : Extends D st)
    (ih : ∀ d ∈ ds, ∀ st', Extends D st' → Extends (process δ gate st' d.visit) R →
      (process δ gate st' d.visit |>.kept d.block.root).isSome)
    (hR : Extends (process δ gate st (ds.flatMap DepEnv.visit)) R) :
    ∀ d ∈ ds, (process δ gate st (ds.flatMap DepEnv.visit) |>.kept d.block.root).isSome := by
  intro d hd
  obtain ⟨ds₁, ds₂, rfl⟩ := List.append_of_mem hd
  rw [List.flatMap_append, List.flatMap_cons, process_append, process_append] at hR ⊢
  set s₁ := process δ gate st (ds₁.flatMap DepEnv.visit)
  have hext := extends_process δ gate (process δ gate s₁ d.visit) (ds₂.flatMap DepEnv.visit)
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.1
    (ih d hd s₁ (hD.trans (extends_process δ gate st _)) (hext.trans hR))
  exact Option.isSome_iff_exists.2 ⟨X, (hext _ _ hX).1⟩

/-- **Visiting an envelope occupies its block's root in `K`.** -/
theorem visit_kept_root (D R : KStore P ACP) :
    ∀ (e : DepEnv (NodeBlock P ACP)) (st : KStore P ACP), Extends D st →
      (∀ d, e.Contains d → NodeSound δ gate D R d) → Extends (process δ gate st e.visit) R →
      (process δ gate st e.visit |>.kept e.block.root).isSome := by
  intro e
  induction e using DepEnv.ind with
  | h ds B ih =>
    intro st hD hs hR
    rw [DepEnv.visit_mk, process_append] at hR ⊢
    rw [DepEnv.block_mk]
    set s₀ := process δ gate st (ds.flatMap DepEnv.visit)
    have hD₀ : Extends D s₀ := hD.trans (extends_process δ gate st _)
    have hR₀ : Extends s₀ R := (extends_process δ gate s₀ [B]).trans hR
    have hdeps := deps_kept_root δ gate hD (fun d hd st' hD' hR' => ih d hd st' hD'
      (fun d' hd' => hs d' (DepEnv.Contains.dep hd hd')) hR') hR₀
    -- A root kept by `D` or carried by a dependency is kept before the block is handled.
    have hcarried : ∀ q, ((D.kept q).isSome ∨ ∃ d ∈ ds, d.block.root = q) → (s₀.kept q).isSome := by
      rintro q (hq | ⟨d, hd, rfl⟩)
      · obtain ⟨X, hX⟩ := Option.isSome_iff_exists.1 hq
        exact Option.isSome_iff_exists.2 ⟨X, (hD₀ _ _ hX).1⟩
      · exact hdeps d hd
    cases hB : s₀.kept B.root with
    | some X =>
      exact Option.isSome_iff_exists.2 ⟨X, (extends_process δ gate s₀ [B] _ _ hB).1⟩
    | none =>
      obtain ⟨src, src', pr, hpr, hkeep, hsame, hpc, hwit⟩ := hs _ (DepEnv.Contains.refl _)
      rw [DepEnv.block_mk] at hpr hkeep hwit
      rw [DepEnv.deps_mk] at hpc hwit
      have hpar : (s₀.kept pr).isSome := hcarried pr hpc
      have hstate : s₀.σ pr = src.σ pr := by
        obtain ⟨X, hX⟩ := Option.isSome_iff_exists.1 hpar
        obtain ⟨hRX, hσ⟩ := hR₀ _ _ hX
        obtain ⟨pr', -, hp', -, hsrc, -⟩ := keep_spec δ gate hkeep
        obtain rfl : pr' = pr := Option.some.inj (hp'.symm.trans hpr)
        exact hσ.trans (sameRootσ_iff.1 hsame _ hsrc (Option.isSome_iff_exists.2 ⟨X, hRX⟩)).symm
      have hw : ∀ w ∈ gate (src.σ pr) B.fgView, (s₀.kept w).isSome := fun w hw' =>
        hcarried w (hwit w hw')
      obtain ⟨s₁, hs₁⟩ := keep_transfer δ gate hkeep hpr hB hpar hstate hw
      have hon : onBlock δ gate s₀ B = some (acceptT s₁ B) :=
        (onBlock_eq_some_iff δ gate).2 ⟨s₁, hs₁, rfl⟩
      rw [process_cons, hon, Option.getD_some, process_nil, acceptT_kept]
      obtain ⟨-, -, -, -, -, -, -, hk, -⟩ := keep_spec δ gate hs₁
      rw [hk, Function.update_self]
      rfl

/-- **Relay of a dependency envelope into `K`.** A receiver with store `dst` that hands the
blocks of an envelope to `onBlock` keeps the envelope's block, when every node of the envelope is
sound for it (`NodeSound dst R`, with `R` its store after the visit), it holds no other block
under that root before the visit, and no other visited block has that root. No `Σ.F` premise.
(This is `K` admission by the FG handler; delivery of the envelope is not modelled.) -/
theorem depEnv_kept {dst : KStore P ACP} {e : DepEnv (NodeBlock P ACP)}
    (hs : ∀ d, e.Contains d → NodeSound δ gate dst (process δ gate dst e.visit) d)
    (hnew : ∀ X, dst.kept e.block.root = some X → X = e.block)
    (hnc : ∀ X ∈ e.visit, X.root = e.block.root → X = e.block) :
    e.block ∈ (process δ gate dst e.visit).keptSet := by
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.1
    (visit_kept_root δ gate dst _ e dst (Extends.refl _) hs (Extends.refl _))
  rw [mem_keptSet, hX]
  rcases process_kept_cases δ gate dst e.visit hX with h | ⟨hm, hr⟩
  · rw [hnew X h]
  · rw [hnc X hm hr]

/-- Ancestry in a set coherent with a reachable `K` ends in `K` stays inside `K`. -/
private theorem anc_kept_of_anc {acp₀ : ACP} {st : KStore P ACP} (h : Reachable δ gate acp₀ st)
    {U : Set (NodeBlock P ACP)}
    (hU : ∀ X ∈ U, ∀ Y ∈ st.keptSet, X.root = Y.root → X = Y) {A B : NodeBlock P ACP}
    (hAB : Goldilocks.Anc U A B) (hB : B ∈ st.keptSet) : Goldilocks.Anc st.keptSet A B := by
  induction hAB with
  | refl => exact Relation.ReflTransGen.refl
  | @tail Y Z _ e ih =>
    rcases kept_parent_closed h hB with rfl | ⟨W, hW, hWp⟩
    · cases e.2.2
    · obtain rfl : Y = W := hU Y e.1 W hW (Option.some.inj (e.2.2.symm.trans hWp))
      exact (ih hW).tail ⟨hW, hB, e.2.2⟩

/-- **Relay of a dependency envelope into `Σ.T`.** For a reachable receiver, in addition to the
premises of `depEnv_kept`: when the envelope's block extends the receiver's `Σ.F` (after the
visit) inside a set of blocks that holds no other block under a root of the receiver's `K`,
visiting the envelope puts the block in `Σ.T` (FG acceptance, not delivery). -/
theorem depEnv_accepted_of_anc_F {acp₀ : ACP} {dst : KStore P ACP} {e : DepEnv (NodeBlock P ACP)}
    (hdst : Reachable δ gate acp₀ dst)
    (hs : ∀ d, e.Contains d → NodeSound δ gate dst (process δ gate dst e.visit) d)
    (hnew : ∀ X, dst.kept e.block.root = some X → X = e.block)
    (hnc : ∀ X ∈ e.visit, X.root = e.block.root → X = e.block)
    {U : Set (NodeBlock P ACP)}
    (hU : ∀ X ∈ U, ∀ Y ∈ (process δ gate dst e.visit).keptSet, X.root = Y.root → X = Y)
    (hFB : Goldilocks.Anc U (process δ gate dst e.visit).F e.block) :
    e.block ∈ (process δ gate dst e.visit).tree := by
  have hreach := reachable_process δ gate hdst e.visit
  exact kept_ext_F_sub_tree hreach
    (anc_kept_of_anc δ gate hreach hU hFB (depEnv_kept δ gate hs hnew hnc))

/-- A node released by an honest source: a reachable source store `src` whose `K` lies in the
authenticated set `U` kept the node's block, and the node's dependencies carry its parent and
every root that the gate names for it, except genesis (which every receiver keeps). This is
the shape of a forwarding envelope built by an honest node at its `K` admissions (rule 6); the
remaining bridge to the run is that each nested envelope of an honest release was released,
hence `K`-admitted, by its signer (`released_forward_source_acceptance_at` for parents). -/
def HonestNode (acp₀ : ACP) (U : Set (NodeBlock P ACP)) (e : DepEnv (NodeBlock P ACP)) : Prop :=
  ∃ src src' : KStore P ACP, ∃ pr, Reachable δ gate acp₀ src ∧ src.keptSet ⊆ U ∧
    e.block.parent = some pr ∧ keep δ gate src e.block = some src' ∧
    (pr = P.genesisRoot ∨ ∃ d ∈ e.deps, d.block.root = pr) ∧
    ∀ w ∈ gate (src.σ pr) e.block.fgView, w = P.genesisRoot ∨ ∃ d ∈ e.deps, d.block.root = w

/-- **Honest nodes are sound.** A node released by an honest source is sound for any reachable
receiver whose `K` after the visit lies in the same root-injective authenticated set. -/
theorem nodeSound_of_honestNode {acp₀ : ACP} {U : Set (NodeBlock P ACP)}
    (hU : ∀ X ∈ U, ∀ Y ∈ U, X.root = Y.root → X = Y) {D R : KStore P ACP}
    (hD : Reachable δ gate acp₀ D) (hR : Reachable δ gate acp₀ R) (hRU : R.keptSet ⊆ U)
    {e : DepEnv (NodeBlock P ACP)} (he : HonestNode δ gate acp₀ U e) : NodeSound δ gate D R e := by
  obtain ⟨src, src', pr, hsrc, hsU, hpr, hkeep, hpc, hwit⟩ := he
  have hg : (D.kept P.genesisRoot).isSome :=
    Option.isSome_iff_exists.2 ⟨_, mem_keptSet.1 (genesis_mem_keptSet hD)⟩
  refine ⟨src, src', pr, hpr, hkeep, sameRootσ_of_sub_coherent δ gate hsrc hR hU hsU hRU, ?_, ?_⟩
  · rcases hpc with rfl | h
    · exact Or.inl hg
    · exact Or.inr h
  · intro w hw
    rcases hwit w hw with rfl | h
    · exact Or.inl hg
    · exact Or.inr h

/-- **Relay of an honest envelope into `K`.** A reachable receiver keeps the block of an
envelope whose every node was released by an honest source, when its `K` before the visit and
the visited blocks lie in one root-injective authenticated set with the envelope's block. -/
theorem depEnv_kept_of_honest {acp₀ : ACP} {U : Set (NodeBlock P ACP)}
    (hU : ∀ X ∈ U, ∀ Y ∈ U, X.root = Y.root → X = Y) {dst : KStore P ACP}
    (hdst : Reachable δ gate acp₀ dst) (hdU : dst.keptSet ⊆ U) {e : DepEnv (NodeBlock P ACP)}
    (hvU : ∀ X ∈ e.visit, X ∈ U) (hs : ∀ d, e.Contains d → HonestNode δ gate acp₀ U d) :
    e.block ∈ (process δ gate dst e.visit).keptSet := by
  have hbU : e.block ∈ U := by
    cases e with
    | mk ds B => exact hvU _ (by rw [DepEnv.visit_mk]; simp [DepEnv.block_mk])
  refine depEnv_kept δ gate (fun d hd => nodeSound_of_honestNode δ gate hU hdst
    (reachable_process δ gate hdst e.visit) (process_keptSet_sub δ gate e.visit hdU hvU)
    (hs d hd)) (fun X hX => ?_) (fun X hX hr => hU X (hvU X hX) _ hbU hr)
  have hXr := kept_keyed hdst hX
  exact hU X (hdU (mem_keptSet.2 (hXr ▸ hX))) _ hbU hXr

end KStore

end Consensus.Goldilocks

end
