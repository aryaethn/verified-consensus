module
public import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Witnessed.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree

public section

/-! # Witnessed timeout: relay of dependency envelopes

A node forwards a block when it enters `K`, as a dependency envelope (`DepEnv`): the block with
the envelopes of its parent and of its witnesses nested inside. A receiver hands the blocks of a
received envelope to `KStore.onBlock` in dependency-first order (`DepEnv.visit`, `KStore.process`;
a refused block changes nothing).

`depEnv_kept`: when every node of the envelope was kept by some store with the same states as the
receiver on their shared roots, and its dependencies carry its parent and every root the gate
names for it, visiting the envelope keeps its block at the receiver. There is no `Σ.F` premise:
`K` admission reads only `K` and `Σ.σ` (`keep_transfer`). The traversal is the parent-first one of
`forward_receipt_held_at`, with the witnesses as further children. `depEnv_accepted_of_anc_F`:
the block also enters `Σ.T` when it extends the receiver's `Σ.F`. -/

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

/-- A node of an envelope is *sound* against a store `R`: some store `src` with the same states
as `R` on their shared roots kept the node's block, and the node's dependencies carry blocks
with the block's parent root and with every root that the gate names for it (read against
`src`'s state at the parent). -/
def NodeSound (R : KStore P ACP) (e : DepEnv (NodeBlock P ACP)) : Prop :=
  ∃ src src' : KStore P ACP, ∃ pr, e.block.parent = some pr ∧ keep δ gate src e.block = some src' ∧
    SameRootσ src R ∧ (∃ d ∈ e.deps, d.block.root = pr) ∧
    ∀ w ∈ gate (src.σ pr) e.block.fgView, ∃ d ∈ e.deps, d.block.root = w

theorem nodeSound_iff {R : KStore P ACP} {e : DepEnv (NodeBlock P ACP)} :
    NodeSound δ gate R e ↔
      ∃ src src' : KStore P ACP, ∃ pr, e.block.parent = some pr ∧
        keep δ gate src e.block = some src' ∧ SameRootσ src R ∧
        (∃ d ∈ e.deps, d.block.root = pr) ∧
        ∀ w ∈ gate (src.σ pr) e.block.fgView, ∃ d ∈ e.deps, d.block.root = w := Iff.rfl

/-- After the blocks of a dependency list are handled, the root of each dependency's block is
kept, given that it is kept after that dependency's own blocks. -/
private theorem deps_kept_root {R : KStore P ACP} {ds : List (DepEnv (NodeBlock P ACP))}
    {st : KStore P ACP}
    (ih : ∀ d ∈ ds, ∀ st', Extends (process δ gate st' d.visit) R →
      (process δ gate st' d.visit |>.kept d.block.root).isSome)
    (hR : Extends (process δ gate st (ds.flatMap DepEnv.visit)) R) :
    ∀ d ∈ ds, (process δ gate st (ds.flatMap DepEnv.visit) |>.kept d.block.root).isSome := by
  intro d hd
  obtain ⟨ds₁, ds₂, rfl⟩ := List.append_of_mem hd
  rw [List.flatMap_append, List.flatMap_cons, process_append, process_append] at hR ⊢
  set s₁ := process δ gate st (ds₁.flatMap DepEnv.visit)
  have hext := extends_process δ gate (process δ gate s₁ d.visit) (ds₂.flatMap DepEnv.visit)
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.1 (ih d hd s₁ (hext.trans hR))
  exact Option.isSome_iff_exists.2 ⟨X, (hext _ _ hX).1⟩

/-- **Visiting an envelope occupies its block's root in `K`.** -/
theorem visit_kept_root (R : KStore P ACP) :
    ∀ (e : DepEnv (NodeBlock P ACP)) (st : KStore P ACP),
      (∀ d, e.Contains d → NodeSound δ gate R d) → Extends (process δ gate st e.visit) R →
      (process δ gate st e.visit |>.kept e.block.root).isSome := by
  intro e
  induction e using DepEnv.ind with
  | h ds B ih =>
    intro st hs hR
    rw [DepEnv.visit_mk, process_append] at hR ⊢
    rw [DepEnv.block_mk]
    set s₀ := process δ gate st (ds.flatMap DepEnv.visit)
    have hR₀ : Extends s₀ R := (extends_process δ gate s₀ [B]).trans hR
    have hdeps := deps_kept_root δ gate (fun d hd st' hR' => ih d hd st'
      (fun d' hd' => hs d' (DepEnv.Contains.dep hd hd')) hR') hR₀
    cases hB : s₀.kept B.root with
    | some X =>
      exact Option.isSome_iff_exists.2 ⟨X, (extends_process δ gate s₀ [B] _ _ hB).1⟩
    | none =>
      obtain ⟨src, src', pr, hpr, hkeep, hsame, ⟨dp, hdp, hdpr⟩, hwit⟩ :=
        hs _ (DepEnv.Contains.refl _)
      rw [DepEnv.block_mk] at hpr hkeep hwit
      rw [DepEnv.deps_mk] at hdp hwit
      have hpar : (s₀.kept pr).isSome := hdpr ▸ hdeps dp hdp
      have hstate : s₀.σ pr = src.σ pr := by
        obtain ⟨X, hX⟩ := Option.isSome_iff_exists.1 hpar
        obtain ⟨hRX, hσ⟩ := hR₀ _ _ hX
        obtain ⟨pr', -, hp', -, hsrc, -⟩ := keep_spec δ gate hkeep
        obtain rfl : pr' = pr := Option.some.inj (hp'.symm.trans hpr)
        exact hσ.trans (sameRootσ_iff.1 hsame _ hsrc (Option.isSome_iff_exists.2 ⟨X, hRX⟩)).symm
      have hw : ∀ w ∈ gate (src.σ pr) B.fgView, (s₀.kept w).isSome := fun w hw' => by
        obtain ⟨d, hd, rfl⟩ := hwit w hw'
        exact hdeps d hd
      obtain ⟨s₁, hs₁⟩ := keep_transfer δ gate hkeep hpr hB hpar hstate hw
      have hon : onBlock δ gate s₀ B = some (acceptT s₁ B) :=
        (onBlock_eq_some_iff δ gate).2 ⟨s₁, hs₁, rfl⟩
      rw [process_cons, hon, Option.getD_some, process_nil, acceptT_kept]
      obtain ⟨-, -, -, -, -, -, -, hk, -⟩ := keep_spec δ gate hs₁
      rw [hk, Function.update_self]
      rfl

/-- **Relay of a dependency envelope into `K`.** A receiver that visits an envelope keeps its
block, when every node of the envelope was kept by some store with the same states as the
receiver (after the visit) on their shared roots, and its dependencies carry its parent and every
root that the gate names for it; and the receiver holds no other block under the block's root.
No `Σ.F` premise. -/
theorem depEnv_kept {dst : KStore P ACP} {e : DepEnv (NodeBlock P ACP)}
    (hs : ∀ d, e.Contains d → NodeSound δ gate (process δ gate dst e.visit) d)
    (hroot : ∀ X, (process δ gate dst e.visit).kept e.block.root = some X → X = e.block) :
    e.block ∈ (process δ gate dst e.visit).keptSet := by
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.1
    (visit_kept_root δ gate _ e dst hs (Extends.refl _))
  rw [mem_keptSet, hX, hroot X hX]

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
premises of `depEnv_kept`: when the envelope's block extends the receiver's `Σ.F` inside a set of
blocks that holds no other block under a root of the receiver's `K`, visiting the envelope puts
the block in `Σ.T`. -/
theorem depEnv_accepted_of_anc_F {acp₀ : ACP} {dst : KStore P ACP} {e : DepEnv (NodeBlock P ACP)}
    (hdst : Reachable δ gate acp₀ dst)
    (hs : ∀ d, e.Contains d → NodeSound δ gate (process δ gate dst e.visit) d)
    {U : Set (NodeBlock P ACP)}
    (hU : ∀ X ∈ U, ∀ Y ∈ (process δ gate dst e.visit).keptSet, X.root = Y.root → X = Y)
    (hFB : Goldilocks.Anc U (process δ gate dst e.visit).F e.block) :
    e.block ∈ (process δ gate dst e.visit).tree := by
  have hreach := reachable_process δ gate hdst e.visit
  by_cases hFe : (process δ gate dst e.visit).F = e.block
  · exact hFe ▸ kept_ext_F_sub_tree hreach Relation.ReflTransGen.refl
  have heU : e.block ∈ U := (Anc.mem hFB hFe).2
  have hK := depEnv_kept δ gate hs fun X hX =>
    (hU _ heU X (mem_keptSet.2 ((kept_keyed hreach hX).symm ▸ hX)) (kept_keyed hreach hX).symm)
      |>.symm
  exact kept_ext_F_sub_tree hreach (anc_kept_of_anc δ gate hreach hU hFB hK)

end KStore

end Consensus.Goldilocks

end
