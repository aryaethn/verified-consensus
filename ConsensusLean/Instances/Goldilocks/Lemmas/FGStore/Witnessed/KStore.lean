module
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.Handlers
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.State
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Handlers

public section

/-! # Witnessed timeout: the dependency store `K` (standalone model)

A model of the dependency store of the witnessed-timeout rule, outside the trusted surface. The
FG state gets a store `K` of validated blocks, kept by root whatever `Σ.F` is; the tree `Σ.T`,
the caches and the pool are today's.

* `keep δ gate`: a block enters `K` when its root is new to `K`, its parent is in `K`, every root
  that the gate names for it (read against its parent's state) is in `K`, and its transition `δ`
  from its parent's state succeeds; `Σ.σ` records the new state. Nothing else changes.
* `acceptT`: a block just kept enters `Σ.T` exactly when it extends `Σ.F` (the ancestry guard of
  `fg_on_block`); then `update_finality` and `fg_on_attestation` run on `Σ.T` as today.
* `onBlock δ gate`: `keep`, then `acceptT`. Its success is `K` admission (and `Σ.T` acceptance
  when the block extends `Σ.F`); network or AC delivery is not modelled.

The store is parametric in the transition `δ` and the gate, so one set of lemmas covers today's
chain rules (`FGParams.stateTransition`) and the witnessed ones (`FGParams.stateTransitionW`).
The gate of the rule is `gated`: the roots named by the timeouts at the parent's current height.
Under today's `valid_attestation` such a timeout names the parent chain's entry, a block of the
parent's own chain (`gated_eq_Th_of_stateTransition`); under the witnessed rule it may name any
block (`validAttW`), whose state counts its progress bit at every chain of that height
(`processAttW`). -/

namespace Consensus.Goldilocks

namespace FG

namespace ChainState

variable {n : Nat}

/-- `valid_attestation` under the witnessed timeout: an attestation at the chain's height that
is a timeout (naming any block) or names the chain's entry, or an older vote whose finality pair
is pending. -/
def validAttW (σ : ChainState n) (a : Att n) : Prop :=
  (a.h = σ.h ∧ (a.timeout = true ∨ a.T = σ.Th)) ∨
    ∃ p ∈ a.fin.toList, p ∈ σ.pending ∧ p.1 < a.h ∧ a.h < σ.h

/-- `process_attestation` under the witnessed timeout: the finality bit as today; a timeout at
the chain's height sets the progress bit whatever block it names, and a target vote for the
chain's entry sets the progress and target bits. -/
def processAttW (σ : ChainState n) (a : Att n) : ChainState n :=
  let σ₁ : ChainState n :=
    match a.fin with
    | some p =>
        if p ∈ σ.pending then
          { σ with fin := Function.update σ.fin p.1 (insert a.val (σ.fin p.1)) }
        else σ
    | none => σ
  if a.h = σ.h ∧ (a.timeout = true ∨ a.T = σ.Th) then
    { σ₁ with prog := insert a.val σ₁.prog,
              target := if a.timeout then σ₁.target else insert a.val σ₁.target }
  else σ₁

/-- A timeout at the chain's height is counted as today's rule counts the same timeout naming the
chain's entry. -/
theorem processAttW_of_timeout {σ : ChainState n} {a : Att n} (ht : a.timeout = true)
    (hh : a.h = σ.h) : σ.processAttW a = σ.processAtt { a with T := σ.Th } := by
  unfold processAttW processAtt
  have h1 : a.h = σ.h ∧ (a.timeout = true ∨ a.T = σ.Th) := ⟨hh, Or.inl ht⟩
  have h2 : a.h = σ.h ∧ σ.Th = σ.Th := ⟨hh, rfl⟩
  rw [ite_eq_left h1, ite_eq_left h2]
  cases a.fin <;> rfl

/-- Any other attestation is counted as today's rule counts it. -/
theorem processAttW_of_not {σ : ChainState n} {a : Att n} (h : ¬ (a.timeout = true ∧ a.h = σ.h)) :
    σ.processAttW a = σ.processAtt a := by
  unfold processAttW processAtt
  have hiff : (a.h = σ.h ∧ (a.timeout = true ∨ a.T = σ.Th)) ↔ (a.h = σ.h ∧ a.T = σ.Th) := by
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact absurd ⟨h2, h1⟩ h
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, Or.inr h2⟩
  by_cases hc : a.h = σ.h ∧ a.T = σ.Th
  · rw [ite_eq_left (hiff.2 hc), ite_eq_left hc]
    cases a.fin <;> rfl
  · rw [ite_eq_right (mt hiff.1 hc), ite_eq_right hc]
    cases a.fin <;> rfl

end ChainState

/-- The roots that the gate requires for a block read against its parent's state `σ`: the block
named by each timeout at `σ`'s height (the witnesses of the progress-counting timeouts). -/
def gated {n : Nat} (σ : ChainState n) (B : FGBlock n) : List Nat :=
  (B.atts.filter fun a => a.timeout && decide (a.h = σ.h)).map Att.T

theorem mem_gated {n : Nat} {σ : ChainState n} {B : FGBlock n} {w : Nat} :
    w ∈ gated σ B ↔ ∃ a ∈ B.atts, a.timeout = true ∧ a.h = σ.h ∧ a.T = w := by
  unfold gated
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ⟨ha, ht, hh⟩, rfl⟩
    exact ⟨a, ha, ht, hh, rfl⟩
  · rintro ⟨a, ha, ht, hh, rfl⟩
    exact ⟨a, ⟨ha, ht, hh⟩, rfl⟩

namespace FGParams

variable (gp : FGParams)

open Classical in
/-- `state_transition` under the witnessed timeout: today's assertions with `validAttW`, the
attestations counted with `processAttW`, and today's height events. -/
noncomputable def stateTransitionW (σ : ChainState gp.n) (B : FGBlock gp.n) :
    Option (ChainState gp.n) :=
  if σ.s < B.slot ∧ ∀ a ∈ B.atts, a.WellFormed ∧ σ.validAttW a then
    some (gp.heightEvents
      { B.atts.foldl ChainState.processAttW { σ with s := B.slot } with L := B.root })
  else none

theorem validAttW_iff {σ : ChainState gp.n} {a : Att gp.n} :
    σ.validAttW a ↔ (a.h = σ.h ∧ (a.timeout = true ∨ a.T = σ.Th)) ∨
      ∃ p ∈ a.fin.toList, p ∈ σ.pending ∧ p.1 < a.h ∧ a.h < σ.h := Iff.rfl

/-- `stateTransitionW` succeeds exactly when its assertions hold. -/
theorem stateTransitionW_isSome_iff {σ : ChainState gp.n} {B : FGBlock gp.n} :
    (gp.stateTransitionW σ B).isSome ↔
      σ.s < B.slot ∧ ∀ a ∈ B.atts, a.WellFormed ∧ σ.validAttW a := by
  unfold stateTransitionW
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun e => (by cases e), fun h' => absurd h' h⟩

/-- `stateTransitionW` returns the height events of the witnessed counting when its assertions
hold. -/
theorem stateTransitionW_eq_some {σ σ' : ChainState gp.n} {B : FGBlock gp.n} :
    gp.stateTransitionW σ B = some σ' ↔
      (σ.s < B.slot ∧ ∀ a ∈ B.atts, a.WellFormed ∧ σ.validAttW a) ∧
      gp.heightEvents
        { B.atts.foldl ChainState.processAttW { σ with s := B.slot } with L := B.root } = σ' := by
  unfold stateTransitionW
  split_ifs with h
  · exact ⟨fun e => ⟨h, Option.some.inj e⟩, fun ⟨_, e⟩ => congrArg some e⟩
  · exact ⟨fun e => (nomatch e), fun ⟨h', _⟩ => absurd h' h⟩

/-- The chain state after a chain (oldest first) under a transition `δ` from `σ₀`, or `none` if
a block is refused. -/
def chainStateBy {n : Nat} (δ : ChainState n → FGBlock n → Option (ChainState n))
    (σ₀ : ChainState n) (c : List (FGBlock n)) : Option (ChainState n) :=
  c.foldl (fun o B => o.bind (fun σ => δ σ B)) (some σ₀)

/-- Under today's transition from the initial state, `chainStateBy` is the chain state of a
chain. -/
theorem chainStateBy_stateTransition :
    chainStateBy gp.stateTransition (ChainState.init gp) = gp.chainState := by rfl

theorem chainStateBy_nil {n : Nat} (δ : ChainState n → FGBlock n → Option (ChainState n))
    (σ₀ : ChainState n) : chainStateBy δ σ₀ [] = some σ₀ := by rfl

theorem chainStateBy_append_singleton {n : Nat}
    (δ : ChainState n → FGBlock n → Option (ChainState n)) (σ₀ : ChainState n)
    (c : List (FGBlock n)) (B : FGBlock n) :
    chainStateBy δ σ₀ (c ++ [B]) = (chainStateBy δ σ₀ c).bind (fun σ => δ σ B) := by
  unfold chainStateBy
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Under today's rules the gate is met by the parent chain itself: a block that today's
transition accepts names, in each timeout at its parent state's height, that state's entry. -/
theorem gated_eq_Th_of_stateTransition {σ σ' : ChainState gp.n} {B : FGBlock gp.n}
    (h : gp.stateTransition σ B = some σ') {w : Nat} (hw : w ∈ gated σ B) : w = σ.Th := by
  obtain ⟨a, ha, -, hh, rfl⟩ := mem_gated.1 hw
  unfold stateTransition at h
  split_ifs at h with hc
  rcases (hc.2 a ha).2 with ⟨-, hT⟩ | ⟨_, _, _, _, hlt⟩
  · exact hT
  · omega

/-- A block that today's transition accepts is accepted by the witnessed one with the same
attestation validity: `validAttW` only adds the current-height timeouts naming other blocks. -/
theorem validAttW_of_validAtt {σ : ChainState gp.n} {a : Att gp.n} (h : σ.validAtt a) :
    σ.validAttW a := by
  unfold ChainState.validAtt at h
  unfold ChainState.validAttW
  rcases h with ⟨hh, hT⟩ | h
  · exact Or.inl ⟨hh, Or.inr hT⟩
  · exact Or.inr h

end FGParams

end FG

/-- The FG state with a dependency store: today's `Σ` and the store `K` of validated blocks by
root. `Σ.σ` records the chain state of every block of `K` (`Σ.T ⊆ K`). -/
structure KStore (P : Params) (ACP : Type) extends Store P ACP where
  /-- `K` by root: the kept block with each root, if any. -/
  kept : Nat → Option (NodeBlock P ACP)

namespace KStore

variable {P : Params} {ACP : Type}
  (δ : FG.ChainState P.n → FG.FGBlock P.n → Option (FG.ChainState P.n))
  (gate : FG.ChainState P.n → FG.FGBlock P.n → List Nat)

/-- `K` as a set of blocks. -/
def keptSet (st : KStore P ACP) : Set (NodeBlock P ACP) := {B | st.kept B.root = some B}

theorem mem_keptSet {st : KStore P ACP} {B : NodeBlock P ACP} :
    B ∈ st.keptSet ↔ st.kept B.root = some B := Iff.rfl

/-- The initial state: today's initial `Σ`, and `K` holding genesis alone. -/
def init (acp₀ : ACP) : KStore P ACP :=
  { Store.init acp₀ with kept := (Store.init acp₀).blocks }

theorem init_toStore (acp₀ : ACP) : (init acp₀ : KStore P ACP).toStore = Store.init acp₀ := by rfl

theorem init_kept (acp₀ : ACP) :
    (init acp₀ : KStore P ACP).kept = (Store.init acp₀ : Store P ACP).blocks := by
  rfl

/-- Admission to `K`: refuse (`none`) a block without a parent, whose root is kept, whose parent
is not kept, for which some root that the gate names against its parent's state is not kept, or
whose transition from its parent's state fails; otherwise keep it and record its state. -/
def keep (st : KStore P ACP) (B : NodeBlock P ACP) : Option (KStore P ACP) :=
  match B.parent with
  | none => none
  | some pr =>
      if (st.kept B.root).isSome ∨ (st.kept pr).isNone ∨
          ∃ w ∈ gate (st.σ pr) B.fgView, (st.kept w).isNone then
        none
      else
        match δ (st.σ pr) B.fgView with
        | none => none
        | some σ' =>
            some { st with kept := Function.update st.kept B.root (some B),
                           σ := Function.update st.σ B.root σ' }

open Classical in
/-- Entry of a block just kept into `Σ.T`: when it extends `Σ.F`, add it to the tree, run
`update_finality` with its recorded state, then `fg_on_attestation` for its attestations;
otherwise nothing changes. `K` and `Σ.σ` are not written. -/
noncomputable def acceptT (st : KStore P ACP) (B : NodeBlock P ACP) : KStore P ACP :=
  if Goldilocks.Anc (insert B st.tree) st.F B then
    { st with toStore :=
        (Store.updateFinality
            { st.toStore with blocks := Function.update st.blocks B.root (some B) }
          (st.σ B.root)).addAtts B.fgPayload }
  else st

/-- The FG block handler with a dependency store: `keep`, then `acceptT`. Success is `K`
admission (with `Σ.T` acceptance when the block extends `Σ.F`), not delivery of the block. -/
noncomputable def onBlock (st : KStore P ACP) (B : NodeBlock P ACP) : Option (KStore P ACP) :=
  (keep δ gate st B).map (fun st' => acceptT st' B)

/-- `fg_on_attestation` on the FG part; `K` is not written. -/
def onAttestation (st : KStore P ACP) (a : FG.Att P.n) : KStore P ACP :=
  { st with toStore := st.toStore.onAttestation a }

/-! ## What the handlers write -/

theorem keep_eq_some_iff {st st' : KStore P ACP} {B : NodeBlock P ACP} :
    keep δ gate st B = some st' ↔
      ∃ pr, ∃ σ' : FG.ChainState P.n, B.parent = some pr ∧ st.kept B.root = none ∧
        (st.kept pr).isSome ∧ (∀ w ∈ gate (st.σ pr) B.fgView, (st.kept w).isSome) ∧
        δ (st.σ pr) B.fgView = some σ' ∧
        st' = { st with kept := Function.update st.kept B.root (some B),
                        σ := Function.update st.σ B.root σ' } := by
  constructor
  · intro h
    unfold keep at h
    split at h
    · cases h
    rename_i pr hpr
    split_ifs at h with hc
    split at h
    · cases h
    rename_i σ' hσ'
    simp only [not_or, not_exists, not_and, Bool.not_eq_true, Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none] at hc
    refine ⟨pr, σ', hpr, hc.1, Option.isSome_iff_ne_none.2 hc.2.1,
      fun w hw => Option.isSome_iff_ne_none.2 (hc.2.2 w hw), hσ', (Option.some.inj h).symm⟩
  · rintro ⟨pr, σ', hpr, hnew, hpar, hwit, hσ', rfl⟩
    unfold keep
    have hc : ¬ ((st.kept B.root).isSome ∨ (st.kept pr).isNone ∨
        ∃ w ∈ gate (st.σ pr) B.fgView, (st.kept w).isNone) := by
      simp only [not_or, not_exists, not_and, Bool.not_eq_true, Option.isNone_iff_eq_none]
      refine ⟨by simp [hnew], Option.isSome_iff_ne_none.1 hpar,
        fun w hw => Option.isSome_iff_ne_none.1 (hwit w hw)⟩
    simp only [hpr, hc, ↓reduceIte, hσ']

/-- The store a successful `keep` writes: `K` and `Σ.σ` at the new root, nothing else. -/
theorem keep_spec {st st' : KStore P ACP} {B : NodeBlock P ACP} (h : keep δ gate st B = some st') :
    ∃ pr, ∃ σ' : FG.ChainState P.n, B.parent = some pr ∧ st.kept B.root = none ∧
      (st.kept pr).isSome ∧ (∀ w ∈ gate (st.σ pr) B.fgView, (st.kept w).isSome) ∧
      δ (st.σ pr) B.fgView = some σ' ∧
      st'.kept = Function.update st.kept B.root (some B) ∧
      st'.σ = Function.update st.σ B.root σ' ∧ st'.blocks = st.blocks ∧ st'.F = st.F := by
  obtain ⟨pr, σ', hpr, hnew, hpar, hwit, hσ', rfl⟩ := (keep_eq_some_iff δ gate).1 h
  exact ⟨pr, σ', hpr, hnew, hpar, hwit, hσ', rfl, rfl, rfl, rfl⟩

/-- **Transfer of a `K`-admission.** A block that some store kept is kept by any store with the
same state at its parent's root, provided its root is new there and its parent and the roots the
gate names for it are kept there. No `Σ.F` premise. -/
theorem keep_transfer {src src' dst : KStore P ACP} {B : NodeBlock P ACP} {pr : Nat}
    (hsrc : keep δ gate src B = some src') (hparent : B.parent = some pr)
    (hnew : dst.kept B.root = none) (hheld : (dst.kept pr).isSome)
    (hstate : dst.σ pr = src.σ pr)
    (hwit : ∀ w ∈ gate (src.σ pr) B.fgView, (dst.kept w).isSome) :
    ∃ dst', keep δ gate dst B = some dst' := by
  obtain ⟨pr', σ', hp, -, -, -, hσ, -⟩ := keep_spec δ gate hsrc
  obtain rfl : pr' = pr := Option.some.inj (hp.symm.trans hparent)
  exact ⟨_, (keep_eq_some_iff δ gate).2
    ⟨pr', σ', hparent, hnew, hheld, hstate ▸ hwit, hstate ▸ hσ, rfl⟩⟩

theorem acceptT_kept (st : KStore P ACP) (B : NodeBlock P ACP) : (acceptT st B).kept = st.kept := by
  unfold acceptT
  split_ifs <;> rfl

theorem acceptT_σ (st : KStore P ACP) (B : NodeBlock P ACP) : (acceptT st B).σ = st.σ := by
  unfold acceptT
  split_ifs
  · obtain ⟨atts, he⟩ := Store.addAtts_eq (Store.updateFinality
      { st.toStore with blocks := Function.update st.blocks B.root (some B) } (st.σ B.root))
      B.fgPayload
    change (Store.addAtts _ _).σ = _
    rw [he]
    exact (Store.updateFinality_spec _ _).2.1
  · rfl

/-- A store whose blocks are those of `st` with `B` added under its new root has the tree of
`st` with `B` inserted. -/
theorem tree_update {st : Store P ACP} {B : NodeBlock P ACP} (hnew : st.blocks B.root = none) :
    ({ st with blocks := Function.update st.blocks B.root (some B) } : Store P ACP).tree =
      insert B st.tree := by
  ext Y
  change Function.update st.blocks B.root (some B) Y.root = some Y ↔
    Y = B ∨ st.blocks Y.root = some Y
  rw [Function.update_apply]
  split_ifs with hY
  · refine ⟨fun e => Or.inl (Option.some.inj e).symm, ?_⟩
    rintro (rfl | e)
    · rfl
    · rw [hY, hnew] at e
      cases e
  · refine ⟨Or.inr, ?_⟩
    rintro (rfl | e)
    · exact absurd rfl hY
    · exact e

/-- What `acceptT` writes for a block whose root is new to `Σ.T`: when the block extends `Σ.F`,
it enters the tree and `Σ.F` stays or moves to a descendant inside the new tree; otherwise the
FG part is unchanged. -/
theorem acceptT_spec {st : KStore P ACP} {B : NodeBlock P ACP} (hnew : st.blocks B.root = none) :
    (Goldilocks.Anc (insert B st.tree) st.F B ∧
        (acceptT st B).blocks = Function.update st.blocks B.root (some B) ∧
        (acceptT st B).tree = insert B st.tree ∧
        ((acceptT st B).F = st.F ∨ Goldilocks.Anc (insert B st.tree) st.F (acceptT st B).F)) ∨
      (¬ Goldilocks.Anc (insert B st.tree) st.F B ∧ (acceptT st B).toStore = st.toStore) := by
  by_cases hA : Goldilocks.Anc (insert B st.tree) st.F B
  · refine Or.inl ⟨hA, ?_⟩
    set st₁ : Store P ACP := { st.toStore with blocks := Function.update st.blocks B.root (some B) }
    have ht₁ : st₁.tree = insert B st.tree := tree_update hnew
    obtain ⟨atts, he⟩ := Store.addAtts_eq (Store.updateFinality st₁ (st.σ B.root)) B.fgPayload
    have hspec := Store.updateFinality_spec st₁ (st.σ B.root)
    have hacc : (acceptT st B).toStore = { Store.updateFinality st₁ (st.σ B.root) with atts } := by
      unfold acceptT
      simp only [hA, ↓reduceIte]
      exact he
    have htree : (acceptT st B).tree = insert B st.tree := by
      rw [hacc, ← ht₁]
      exact Store.tree_congr hspec.1
    refine ⟨?_, htree, ?_⟩
    · rw [hacc]
      exact hspec.1
    rw [hacc]
    rcases hspec.2.2.2.2.2 with hF | ⟨-, hF, -, -⟩
    · exact Or.inl hF
    · exact Or.inr (ht₁ ▸ hF)
  · refine Or.inr ⟨hA, ?_⟩
    unfold acceptT
    simp only [hA, ↓reduceIte]

/-- `acceptT` of a block extending `Σ.F`: today's tree write, `update_finality` with the block's
recorded state, and the pool. -/
theorem acceptT_of_anc {st : KStore P ACP} {B : NodeBlock P ACP}
    (hA : Goldilocks.Anc (insert B st.tree) st.F B) :
    (acceptT st B).toStore = (Store.updateFinality
      { st.toStore with blocks := Function.update st.blocks B.root (some B) }
        (st.σ B.root)).addAtts B.fgPayload := by
  unfold acceptT
  simp only [hA, ↓reduceIte]

/-- `acceptT` of a block not extending `Σ.F` changes nothing. -/
theorem acceptT_of_not_anc {st : KStore P ACP} {B : NodeBlock P ACP}
    (hA : ¬ Goldilocks.Anc (insert B st.tree) st.F B) : acceptT st B = st := by
  unfold acceptT
  simp only [hA, ↓reduceIte]

theorem onBlock_eq_some_iff {st st' : KStore P ACP} {B : NodeBlock P ACP} :
    onBlock δ gate st B = some st' ↔ ∃ st₁, keep δ gate st B = some st₁ ∧ st' = acceptT st₁ B := by
  unfold onBlock
  rw [Option.map_eq_some_iff]
  exact ⟨fun ⟨a, ha, he⟩ => ⟨a, ha, he.symm⟩, fun ⟨a, ha, he⟩ => ⟨a, ha, he.symm⟩⟩

theorem onAttestation_toStore (st : KStore P ACP) (a : FG.Att P.n) :
    (onAttestation st a).toStore = st.toStore.onAttestation a := by rfl

theorem onAttestation_kept (st : KStore P ACP) (a : FG.Att P.n) :
    (onAttestation st a).kept = st.kept := by rfl

end KStore

end Consensus.Goldilocks

end
