module
public import ConsensusLean.Spec.Shape.Active
public import ConsensusLean.Lemmas.Shape.Payload
public import ConsensusLean.Spec.Shape.ProgressFit
import ConsensusLean.Lemmas.Problem.Constant
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Coverage and the witness selections (L2)

* `coverage` (fixed selection): any environment point with `0 ≤ horizon`, with any PKI, any
  admissible selection and any GST `g`, is exactly the point, PKI and selection of a valid,
  collision-free compiled run whose log is eager from `g`.
* The extremal selection (`extremalSel`), the outage selection (`outageSel`) and the run PKIs that
  place the faulty and sleeping keys (`exists_witness_key`, `exists_stress_key`,
  `exists_outage_key`), with their committee margins.
* The bad-slot selection (`badSel`). -/

namespace Consensus.Shape

open Blocks
open Consensus.Model (Public Key SelSpec Obj Msg pubOf protoOf sysOf)

variable {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]

/-! ## Fixed-selection coverage -/

/-- Fixed-selection coverage. Inputs are fixed, outputs preserve them: the
point `p`, the PKI `key`, an admissible selection `sel`, and a GST `g`. Some
valid, collision-free compiled run has exactly that point,
PKI and selection, and its log is eager from `g`. -/
theorem coverage (F : ChainShapeFamily O Info) {V : Type} [Fintype V] [DecidableEq V]
    (p : EnvPoint V) (hp : 0 ≤ p.horizon) (key : Fin (Fintype.card V) ≃ V)
    (sel : (protoOf (compiled F) p.env).Role → Finset (Fin (Fintype.card V)))
    (hsel : (protoOf (compiled F) p.env).SelAdmits sel) (g : Time) :
    ∃ rho : Model.Run (compiled F) p.env, rho.point = p ∧ rho.key = key ∧ rho.sel = sel ∧
      rho.ExecutionValid ∧ ¬ rho.HashCollision ∧ CommLog.EagerFrom rho.point rho.log g := by
  obtain ⟨hash, hinj⟩ := Countable.exists_injective_nat (protoOf (compiled F) p.env).Item
  obtain ⟨relay, events, hv, he, -⟩ :=
    Model.canonical_run_from_causal O (compiled F) V p.env p.faultyAt p.faultyAt_mono
      p.horizon hp key sel hsel p.submit hash (Model.stdIssue _ _) (Model.stdVerify _ _ sel)
      (fun _ => Model.Run.voteVerification_std _ rfl rfl) g
  let rho := Model.Run.mk (F := compiled F) (E := p.env) p.faultyAt p.faultyAt_mono
      p.horizon events key sel p.submit relay hash (Model.stdIssue _ _) (Model.stdVerify _ _ sel)
  exact ⟨rho, rfl, rfl, rfl, hv,
    Model.Run.not_hashCollision_of_injective (Model.Run.injectiveHash_iff.mpr hinj), he⟩

/-! ## The extremal selection -/

/-- An admissible key set for each selection specification on `Fin N`:
the fixed set, or the keys `1, …, m` for `.sized m` with `m < N`
(everybody otherwise). Key `0` is selected only when a specification forces
it. -/
def extremalKeys {N : Nat} : SelSpec N → Finset (Fin N)
  | .fixed T => T
  | .sized m => if m < N then Finset.univ.filter fun k => 1 ≤ k.val ∧ k.val ≤ m else Finset.univ

theorem extremalKeys_fixed {N : Nat} (T : Finset (Fin N)) :
    extremalKeys (.fixed T) = T := by rfl

theorem extremalKeys_sized {N : Nat} (m : Nat) :
    extremalKeys (N := N) (.sized m) =
      if m < N then Finset.univ.filter (fun k : Fin N => 1 ≤ k.val ∧ k.val ≤ m)
      else Finset.univ := by rfl

theorem extremalKeys_admits {N : Nat} (s : SelSpec N) : s.Admits (extremalKeys s) := by
  cases s with
  | fixed T => rfl
  | sized m =>
    change (if m < N then Finset.univ.filter (fun k : Fin N => 1 ≤ k.val ∧ k.val ≤ m)
      else Finset.univ).card = min m N
    split_ifs with hm
    · rw [min_eq_left hm.le]
      have : (Finset.univ.filter fun k : Fin N => 1 ≤ k.val ∧ k.val ≤ m).map Fin.valEmbedding =
          Finset.Icc 1 m := by
        ext x
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.valEmbedding_apply, Finset.mem_Icc]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact hk
        · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
      rw [← Finset.card_map, this, Nat.card_Icc]; omega
    · rw [Finset.card_univ, Fintype.card_fin, min_eq_right (by omega)]

/-- The extremal selection: `extremalKeys` of every role's specification. -/
def extremalSel (F : ChainShapeFamily O Info) {V : Type} [Fintype V] (E : Env V) :
    (protoOf (compiled F) E).Role → Finset (Fin (Fintype.card V)) :=
  fun r => extremalKeys ((protoOf (compiled F) E).selSpec r)

theorem extremalSel_apply (F : ChainShapeFamily O Info) {V : Type} [Fintype V] (E : Env V)
    (r : (protoOf (compiled F) E).Role) :
    extremalSel F E r = extremalKeys ((protoOf (compiled F) E).selSpec r) := by rfl

theorem extremalSel_admits (F : ChainShapeFamily O Info) {V : Type} [Fintype V] (E : Env V) :
    (protoOf (compiled F) E).SelAdmits (extremalSel F E) :=
  fun _ => extremalKeys_admits _

/-- Fix one admitted committee for the participation kind at every slot.
All other roles, including the proposer, retain the extremal selection. -/
def outageSel (F : ChainShapeFamily O Info) {V : Type} [Fintype V] (E : Env V)
    (C : Finset (Fin (Fintype.card V))) :
    (protoOf (compiled F) E).Role → Finset (Fin (Fintype.card V)) :=
  fun r => match r with
    | .duty _ k => if (F (pubOf E)).skel.participationKind = some k then C else extremalSel F E r
    | _ => extremalSel F E r

theorem outageSel_admits (F : ChainShapeFamily O Info) {V : Type} [Fintype V] (E : Env V)
    (C : Finset (Fin (Fintype.card V)))
    (hC : ∀ k, (F (pubOf E)).skel.participationKind = some k →
      ((F (pubOf E)).skel.kindSel k).Admits C) :
    (protoOf (compiled F) E).SelAdmits (outageSel F E C) := by
  intro r
  cases r with
  | proposer s => exact extremalSel_admits F E (.proposer s)
  | poll => exact extremalSel_admits F E .poll
  | duty s k =>
    change ((F (pubOf E)).skel.kindSel k).Admits
      (if (F (pubOf E)).skel.participationKind = some k then C else extremalSel F E (.duty s k))
    split_ifs with hk
    · exact hC k hk
    · exact extremalSel_admits F E (.duty s k)

/-- The chosen participation set is constant; admitted selections in general
need not be constant for a sized specification. -/
theorem outageSel_selected (F : ChainShapeFamily O Info) {V : Type}
    [Fintype V] [DecidableEq V] (E : Env V) (key : Fin (Fintype.card V) ≃ V)
    (C : Finset (Fin (Fintype.card V))) (t : Time) :
    (shapeProgress F V).selected E (key, outageSel F E C) t =
      if (F (pubOf E)).skel.participationKind.isSome then C.map key.toEmbedding
      else Finset.univ := by
  cases hk : (F (pubOf E)).skel.participationKind with
  | none => simp [shapeProgress, Model.sysExternal, protoOf, compiled, compile, hk]
  | some k => simp [shapeProgress, Model.sysExternal, protoOf, compiled, compile,
      outageSel, hk]

/-- Put both exceptional identities outside a small committee, and the sleeper
outside a committee missing exactly one identity. -/
theorem exists_outage_pair {N : Nat} (hn : 3 ≤ N) (C : Finset (Fin N)) :
    ∃ f s : Fin N, f ≠ s ∧
      (f ∉ C ∧ s ∉ C ∨ N - 1 ≤ C.card ∧ (C.card < N → s ∉ C)) := by
  classical
  by_cases hc : N - 1 ≤ C.card
  · by_cases hfull : C.card < N
    · obtain ⟨s, hs⟩ : ∃ s, s ∉ C := by
        by_contra h
        push Not at h
        have he := Finset.eq_univ_of_forall h
        simp only [he, Finset.card_univ, Fintype.card_fin, lt_self_iff_false] at hfull
      obtain ⟨f, hf⟩ : ∃ f : Fin N, f ≠ s := by
        by_cases h0 : (⟨0, by omega⟩ : Fin N) = s
        · exact ⟨⟨1, by omega⟩, by rw [← h0]; simp⟩
        · exact ⟨⟨0, by omega⟩, h0⟩
      exact ⟨f, s, hf, Or.inr ⟨hc, fun _ => hs⟩⟩
    · exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by simp, Or.inr ⟨hc, fun h => (hfull h).elim⟩⟩
  · have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
    have htwo : 1 < (Finset.univ \ C).card := by
      simp only [Finset.card_univ, Fintype.card_fin] at hcard
      omega
    obtain ⟨f, hf, s, hs, hfs⟩ := Finset.one_lt_card.mp htwo
    exact ⟨f, s, hfs, Or.inl ⟨(Finset.mem_sdiff.mp hf).2, (Finset.mem_sdiff.mp hs).2⟩⟩

/-- Send two distinct indices to two distinct targets. -/
theorem exists_perm_pair {N : Nat} {a b : Fin N} (hab : a ≠ b) (f s : Fin N) (hfs : f ≠ s) :
    ∃ e : Equiv.Perm (Fin N), e a = f ∧ e b = s := by
  let e := Equiv.swap a f
  have hne : e b ≠ f := by
    rw [← Equiv.swap_apply_left a f]
    exact e.injective.ne hab.symm
  refine ⟨e.trans (Equiv.swap (e b) s), ?_, ?_⟩
  · change Equiv.swap (e b) s (e a) = f
    rw [show e a = f from Equiv.swap_apply_left a f]
    exact Equiv.swap_apply_of_ne_of_ne hne.symm hfs
  · exact Equiv.swap_apply_left (e b) s

/-- Reindex the PKI so a fixed committee avoids the witness's two exceptional
validators, unless its cardinality already supplies the required margin. -/
theorem exists_outage_key {V : Type} [Fintype V]
    (key : Fin (Fintype.card V) ≃ V) (hn : 3 ≤ Fintype.card V)
    (C : Finset (Fin (Fintype.card V))) :
    ∃ key' : Fin (Fintype.card V) ≃ V,
      (key ⟨0, by omega⟩ ∉ C.map key'.toEmbedding ∧
        key ⟨2, by omega⟩ ∉ C.map key'.toEmbedding) ∨
      Fintype.card V - 1 ≤ (C.map key'.toEmbedding).card ∧
        ((C.map key'.toEmbedding).card < Fintype.card V →
          key ⟨2, by omega⟩ ∉ C.map key'.toEmbedding) := by
  obtain ⟨f, s, hfs, hgood⟩ := exists_outage_pair hn C
  obtain ⟨e, he0, he2⟩ := exists_perm_pair (a := ⟨0, by omega⟩) (b := ⟨2, by omega⟩)
    (by simp) f s hfs
  refine ⟨e.symm.trans key, ?_⟩
  rcases hgood with ⟨hf, hs⟩ | hlarge
  · left
    constructor
    · intro hv
      obtain ⟨j, hj, he⟩ := Finset.mem_map.mp hv
      have hj0 : e.symm j = ⟨0, by omega⟩ := key.injective he
      have hjf : j = f := by simpa only [Equiv.apply_symm_apply, he0] using congrArg e hj0
      exact hf (hjf ▸ hj)
    · intro hv
      obtain ⟨j, hj, he⟩ := Finset.mem_map.mp hv
      have hj2 : e.symm j = ⟨2, by omega⟩ := key.injective he
      have hjs : j = s := by simpa only [Equiv.apply_symm_apply, he2] using congrArg e hj2
      exact hs (hjs ▸ hj)
  · refine Or.inr ⟨by simpa only [Finset.card_map] using hlarge.1, ?_⟩
    intro hc hv
    obtain ⟨j, hj, he⟩ := Finset.mem_map.mp hv
    have hj2 : e.symm j = ⟨2, by omega⟩ := key.injective he
    have hjs : j = s := by simpa only [Equiv.apply_symm_apply, he2] using congrArg e hj2
    exact hlarge.2 (by simpa only [Finset.card_map] using hc) (hjs ▸ hj)

/-- Choose one constant admitted participation set and a compatible PKI.
The environment and its exceptional validators remain unchanged. -/
theorem exists_outage_selection (F : ChainShapeFamily O Info) {V : Type}
    [Fintype V] [DecidableEq V] (E : Env V) (key : Fin (Fintype.card V) ≃ V)
    (hn : 3 ≤ Fintype.card V) :
    ∃ (key' : Fin (Fintype.card V) ≃ V)
      (sel : (protoOf (compiled F) E).Role → Finset (Fin (Fintype.card V))) (C : Finset V),
      (protoOf (compiled F) E).SelAdmits sel ∧
      (∀ t, (shapeProgress F V).selected E (key', sel) t = C) ∧
      ((key ⟨0, by omega⟩ ∉ C ∧ key ⟨2, by omega⟩ ∉ C) ∨
        Fintype.card V - 1 ≤ C.card ∧
          (C.card < Fintype.card V → key ⟨2, by omega⟩ ∉ C)) := by
  classical
  cases hk : (F (pubOf E)).skel.participationKind with
  | none =>
    refine ⟨key, outageSel F E Finset.univ, Finset.univ, ?_, ?_, Or.inr (by simp)⟩
    · exact outageSel_admits F E _ (by intro k h; simp [hk] at h)
    · intro t
      rw [outageSel_selected]
      simp only [hk, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  | some k =>
    let D := extremalKeys ((F (pubOf E)).skel.kindSel k)
    obtain ⟨key', hgood⟩ := exists_outage_key key hn D
    refine ⟨key', outageSel F E D, D.map key'.toEmbedding, ?_, ?_, hgood⟩
    · apply outageSel_admits
      intro k' hk'
      have he : k' = k := Option.some.inj (hk'.symm.trans hk)
      subst k'
      exact extremalKeys_admits _
    · intro t
      rw [outageSel_selected]
      simp only [hk, Option.isSome_some, ↓reduceIte]

/-- The refined placement supplies the weighted participation margin. -/
theorem outage_committee_margin {V : Type} [Fintype V] [DecidableEq V]
    {θ : ℚ} (hθ : 0 ≤ θ ∧ θ < 1)
    (hroom : θ * (Fintype.card V : ℚ) < (Fintype.card V : ℚ) - 2) (C : Finset V)
    (f s : V) (hC : C.Nonempty)
    (hgood : f ∉ C ∧ s ∉ C ∨ Fintype.card V - 1 ≤ C.card ∧
      (C.card < Fintype.card V → s ∉ C)) :
    θ * ((((C.erase f).erase s).card : ℚ) + ({f} ∩ C).card) <
      ((C.erase f).erase s).card := by
  classical
  have hsum : ((C.erase f).erase s).card + ({f} ∩ C).card ≤ C.card := by
    have he : (C.erase f).card + ({f} ∩ C).card = C.card := by
      by_cases hf : f ∈ C
      · have := Finset.card_pos.mpr ⟨f, hf⟩
        rw [Finset.card_erase_of_mem hf, Finset.singleton_inter_of_mem hf,
          Finset.card_singleton]; omega
      · rw [Finset.erase_eq_of_notMem hf, Finset.singleton_inter_of_notMem hf,
          Finset.card_empty, Nat.add_zero]
    exact (Nat.add_le_add_right (Finset.card_le_card (Finset.erase_subset _ _)) _).trans he.le
  rcases hgood with ⟨hf, hs⟩ | hlarge
  · simp only [Finset.erase_eq_of_notMem hf, Finset.erase_eq_of_notMem hs,
      Finset.singleton_inter_of_notMem hf, Finset.card_empty, Nat.cast_zero, add_zero]
    exact mul_lt_of_lt_one_left (by exact_mod_cast hC.card_pos) hθ.2
  · have hlow₁ : C.card ≤ (C.erase f).card + 1 := by
      by_cases hf : f ∈ C
      · rw [Finset.card_erase_of_mem hf]; omega
      · rw [Finset.erase_eq_of_notMem hf]; omega
    have hlow₂ : (C.erase f).card ≤ ((C.erase f).erase s).card + 1 := by
      by_cases hs : s ∈ C.erase f
      · rw [Finset.card_erase_of_mem hs]; omega
      · rw [Finset.erase_eq_of_notMem hs]; omega
    have hsupport : Fintype.card V ≤ ((C.erase f).erase s).card + 2 := by
      by_cases hc : C.card < Fintype.card V
      · have hs := hlarge.2 hc
        have hs' : s ∉ C.erase f := fun h => hs (Finset.mem_of_mem_erase h)
        rw [Finset.erase_eq_of_notMem hs']
        omega
      · omega
    have hbound : (((C.erase f).erase s).card : ℚ) + ({f} ∩ C).card ≤
        (Fintype.card V : ℚ) := by
      exact_mod_cast hsum.trans (Finset.card_le_univ C)
    have hs : (Fintype.card V : ℚ) ≤ ((C.erase f).erase s).card + 2 := by
      exact_mod_cast hsupport
    exact (mul_le_mul_of_nonneg_left hbound hθ.1).trans_lt (by linarith only [hroom, hs])

/-- The committee index set the extremal selection reads at every time: every key without a
participation kind, else the extremal keys of the participation kind's specification. -/
def extremalCommittee (F : ChainShapeFamily O Info) {V : Type} [Fintype V] (E : Env V) :
    Finset (Fin (Fintype.card V)) :=
  match (F (pubOf E)).skel.participationKind with
  | none => Finset.univ
  | some k => extremalKeys ((F (pubOf E)).skel.kindSel k)

/-- A selection that is extremal on every duty role selects the extremal committee at every
time. -/
theorem selected_of_duty (F : ChainShapeFamily O Info) {V : Type} [Fintype V] [DecidableEq V]
    (E : Env V) (key : Fin (Fintype.card V) ≃ V)
    (sel : (protoOf (compiled F) E).Role → Finset (Fin (Fintype.card V)))
    (hsel : ∀ s k, sel (ShapeRole.duty s k : ShapeRole (F (pubOf E)).skel.Kind) =
      extremalSel F E (ShapeRole.duty s k : ShapeRole (F (pubOf E)).skel.Kind)) (t : Time) :
    (shapeProgress F V).selected E (key, sel) t = (extremalCommittee F E).map key.toEmbedding := by
  unfold extremalCommittee
  cases hk : (F (pubOf E)).skel.participationKind with
  | none => simp [shapeProgress, Model.sysExternal, protoOf, compiled, compile, hk]
  | some k =>
    simp only [shapeProgress, Model.sysExternal, protoOf, compiled, compile, hk, Option.map_some]
    rw [hsel]
    rfl

/-- A run PKI that keeps key `1` and moves the faulty `key 0` out of the committee `D` (to index
`z`), unless `D` misses at most one key. Of the two indices outside a small `D`
(`exists_outage_pair`) one is not `1`. -/
theorem exists_witness_key {V : Type} [Fintype V]
    (key : Fin (Fintype.card V) ≃ V) (hn : 3 ≤ Fintype.card V)
    (D : Finset (Fin (Fintype.card V))) :
    ∃ (key' : Fin (Fintype.card V) ≃ V) (z : Fin (Fintype.card V)),
      key' z = key ⟨0, by omega⟩ ∧ key' ⟨1, by omega⟩ = key ⟨1, by omega⟩ ∧
      (key ⟨0, by omega⟩ ∉ D.map key'.toEmbedding ∨
        Fintype.card V - 1 ≤ (D.map key'.toEmbedding).card) := by
  obtain ⟨f, s, hfs, hgood⟩ := exists_outage_pair (by omega) D
  rcases hgood with ⟨hf, hs⟩ | hlarge
  · obtain ⟨j, hjD, hj1⟩ : ∃ j, j ∉ D ∧ j ≠ ⟨1, by omega⟩ := by
      by_cases h : f = ⟨1, by omega⟩
      · exact ⟨s, hs, fun hs1 => hfs (h.trans hs1.symm)⟩
      · exact ⟨f, hf, h⟩
    refine ⟨(Equiv.swap ⟨0, by omega⟩ j).trans key, j, ?_, ?_, Or.inl ?_⟩
    · simp only [Equiv.trans_apply, Equiv.swap_apply_right]
    · simp only [Equiv.trans_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (by simp) hj1.symm]
    · intro hm
      obtain ⟨x, hx, he⟩ := Finset.mem_map.mp hm
      have hx0 : Equiv.swap ⟨0, by omega⟩ j x = ⟨0, by omega⟩ := key.injective he
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at hx0
      exact hjD (hx0 ▸ hx)
  · exact ⟨key, ⟨0, by omega⟩, rfl, rfl,
      Or.inr (by simpa only [Finset.card_map] using hlarge.1)⟩

/-- A run PKI and an index `q ∈ D` of key `1` that move the faulty `key 0` out of a nonempty
committee `D` other than the whole population. -/
theorem exists_stress_key {V : Type} [Fintype V]
    (key : Fin (Fintype.card V) ≃ V) (hn : 3 ≤ Fintype.card V)
    (D : Finset (Fin (Fintype.card V))) :
    ∃ (key' : Fin (Fintype.card V) ≃ V) (q : Fin (Fintype.card V)),
      key' q = key ⟨1, by omega⟩ ∧ (D.Nonempty →
        D = Finset.univ ∨ key ⟨0, by omega⟩ ∉ D.map key'.toEmbedding ∧ q ∈ D) := by
  classical
  by_cases h : D.Nonempty ∧ D ≠ Finset.univ
  · obtain ⟨⟨i, hi⟩, hD⟩ := h
    obtain ⟨j, hj⟩ : ∃ j, j ∉ D := by
      by_contra hall
      push Not at hall
      exact hD (Finset.eq_univ_of_forall hall)
    obtain ⟨e, he0, he1⟩ := exists_perm_pair (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩)
      (by simp) j i (fun hji => hj (hji ▸ hi))
    refine ⟨e.symm.trans key, i, ?_, fun _ => Or.inr ⟨?_, hi⟩⟩
    · simp only [Equiv.trans_apply, ← he1, Equiv.symm_apply_apply]
    · intro hm
      obtain ⟨x, hx, hxe⟩ := Finset.mem_map.mp hm
      have hx0 : e.symm x = ⟨0, by omega⟩ := key.injective hxe
      rw [Equiv.symm_apply_eq, he0] at hx0
      exact hj (hx0 ▸ hx)
  · refine ⟨key, ⟨1, by omega⟩, rfl, fun hne => Or.inl ?_⟩
    by_contra hD
    exact h ⟨hne, hD⟩

/-- A constant awake profile with weighted selected support meets the committee clause, for
every look-back and catch-up. This applies to every retained view used by the witnesses. -/
theorem committee_of_constant_awake {V : Type} [Fintype V] [DecidableEq V]
    (p : EnvPoint V) (C : Finset V) (θ : ℚ) (η c W : Time)
    (hθ : 0 ≤ θ) (hc : 0 ≤ c)
    (haw : ∀ v t u, p.env.awake v t = p.env.awake v u)
    (hmargin : ∀ d, C.Nonempty →
      θ * (((p.retain d).awakeAt 0 ∩ C).card + (p.faultyAt d ∩ C).card : ℚ) <
        ((p.retain d).awakeAt 0 ∩ C).card) :
    p.CommitteeSleepyOn (fun _ => C) θ η c W 0 p.horizon := by
  classical
  have hready (d t : Time) (ht : 0 ≤ t) :
      (p.retain d).readyAt c t = (p.retain d).awakeAt 0 := by
    ext v
    constructor
    · intro hv
      obtain ⟨_, hh, hr⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hh⟩,
        (haw v 0 t).trans (hr t (max_le ht (by linarith)) le_rfl)⟩
    · intro hv
      obtain ⟨hh, hr⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hh).2,
        fun u _ _ => (haw v u 0).trans hr⟩
  intro t ht _ hC
  let d := p.lookAhead W t
  have hcount := hmargin d hC
  dsimp only
  split_ifs
  · rw [hready d t ht]
    exact_mod_cast hcount
  · have hsub : (p.retain d).awakeIn (max 0 (t - η)) t ⊆ (p.retain d).awakeAt 0 := by
      intro v hv
      obtain ⟨_, u, -, -, hh, hu⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hh⟩,
        (haw v 0 u).trans hu⟩
    rw [hready d t ht, Finset.union_eq_left.mpr hsub]
    have hn := Finset.card_union_le ((p.retain d).awakeAt 0 ∩ C) (p.faultyAt d ∩ C)
    rw [← Finset.union_inter_distrib_right] at hn
    have hnq : ((((p.retain d).awakeAt 0 ∪ p.faultyAt d) ∩ C).card : ℚ) ≤
        ((p.retain d).awakeAt 0 ∩ C).card + (p.faultyAt d ∩ C).card := by
      exact_mod_cast hn
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hnq hθ) hcount

/-- A committee holding at most the one faulty validator is healthy when either the fault is
outside it or one fault is below `βK` of it. -/
theorem committeeHealthy_of_fault_margin {V : Type} [DecidableEq V]
    (p : EnvPoint V) (C : Finset V) (f : V) {βK : ℚ} (hβK : 0 < βK)
    (a b : Time) (hf : p.faultyAt b ⊆ {f}) (hgood : f ∉ C ∨ 1 < βK * C.card) :
    p.CommitteeHealthyOn (fun _ => C) βK a b := by
  intro _ _ _ hC
  change ((p.faultyAt b ∩ C).card : ℚ) < βK * C.card
  have hle := Finset.card_le_card (Finset.inter_subset_inter hf (Finset.Subset.refl C))
  rcases hgood with hfC | hmargin
  · rw [Finset.singleton_inter_of_notMem hfC, Finset.card_empty] at hle
    rw [Nat.eq_zero_of_le_zero hle, Nat.cast_zero]
    exact mul_pos hβK (by exact_mod_cast hC.card_pos)
  · have h1 : ({f} ∩ C).card ≤ 1 := (Finset.card_le_card Finset.inter_subset_left).trans (by simp)
    have hF : ((p.faultyAt b ∩ C).card : ℚ) ≤ 1 := by exact_mod_cast hle.trans h1
    exact hF.trans_lt hmargin

/-- The room bound controls a selected committee with at most one fault. -/
theorem committeeHealthy_of_one_fault {V : Type} [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) (p : EnvPoint V) (C : Finset V) (f : V) {βK : ℚ}
    (hβK : 0 < βK) (hroom : 1 < βK * ((Fintype.card V : ℚ) - 1))
    (a b : Time) (hf : p.faultyAt b ⊆ {f})
    (hgood : f ∉ C ∨ Fintype.card V - 1 ≤ C.card) :
    p.CommitteeHealthyOn (fun _ => C) βK a b := by
  refine committeeHealthy_of_fault_margin p C f hβK a b hf (hgood.imp_right fun hlarge => ?_)
  have hn1 : Fintype.card V - 1 + 1 = Fintype.card V := by omega
  have hsize : (Fintype.card V : ℚ) - 1 ≤ C.card := by
    have hq : ((Fintype.card V - 1 : Nat) : ℚ) + 1 = Fintype.card V := by
      exact_mod_cast hn1
    have hq' : ((Fintype.card V - 1 : Nat) : ℚ) ≤ C.card := by exact_mod_cast hlarge
    linarith only [hq, hq']
  exact hroom.trans_le (mul_le_mul_of_nonneg_left hsize hβK.le)

/-! ## The bad-slot selection -/

/-- A proposer role at a periodic bad slot: slot `s` with `s % P = P − 1`. -/
def badSlotRole {Kind : Type} (P : Nat) : ShapeRole Kind → Bool
  | .proposer s => decide (s % P = P - 1)
  | _ => false

theorem badSlotRole_proposer {Kind : Type} (P : Nat) (s : Slot) :
    badSlotRole (Kind := Kind) P (.proposer s) = decide (s % P = P - 1) := by rfl

theorem badSlotRole_duty {Kind : Type} (P : Nat) (k : Kind) (s : Slot) :
    badSlotRole P (.duty s k) = false := by rfl

theorem badSlotRole_poll {Kind : Type} (P : Nat) :
    badSlotRole (Kind := Kind) P .poll = false := by rfl

/-- The bad-slot selection with period `P` and bad key `z` (faulty at the witness points):
key `z` proposes at every slot `s` with `s % P = P − 1` (at every slot when `P = 1`); every other
role is selected as by `extremalSel`. -/
def badSel (F : ChainShapeFamily O Info) {V : Type} [Fintype V] (E : Env V) (P : Nat)
    (z : Fin (Fintype.card V)) :
    (protoOf (compiled F) E).Role → Finset (Fin (Fintype.card V)) :=
  fun r => if badSlotRole (Kind := (F (pubOf E)).skel.Kind) P r then {z}
    else extremalSel F E r

theorem badSel_apply (F : ChainShapeFamily O Info) {V : Type} [Fintype V] (E : Env V) (P : Nat)
    (z : Fin (Fintype.card V)) (r : (protoOf (compiled F) E).Role) :
    badSel F E P z r =
      if badSlotRole (Kind := (F (pubOf E)).skel.Kind) P r then {z}
      else extremalSel F E r := by rfl

/-- With one proposer per slot, the bad-slot selection is admissible. -/
theorem badSel_admits (F : ChainShapeFamily O Info) {V : Type} [Fintype V] (E : Env V) (P : Nat)
    (z : Fin (Fintype.card V)) (hF : ∀ s, (F (pubOf E)).skel.proposerSel s = .sized 1) :
    (protoOf (compiled F) E).SelAdmits (badSel F E P z) := by
  intro r
  rw [badSel_apply]
  split_ifs with hb
  · change ShapeRole (F (pubOf E)).skel.Kind at r
    cases r with
    | proposer s =>
      change SelSpec.Admits ((F (pubOf E)).skel.proposerSel s) _
      rw [hF]
      change ({z} : Finset (Fin (Fintype.card V))).card = min 1 (Fintype.card V)
      have := z.pos
      rw [Finset.card_singleton]; omega
    | duty _ _ => simp [badSlotRole_duty] at hb
    | poll => simp [badSlotRole_poll] at hb
  · exact extremalSel_admits F E r

/-- Under the bad-slot selection, the proposer of a bad slot is exactly key `z`. -/
theorem badSel_bad (F : ChainShapeFamily O Info) {V : Type} [Fintype V] {E : Env V} {P : Nat}
    (z : Fin (Fintype.card V)) {s : Slot} (hs : s % P = P - 1) :
    badSel F E P z (ShapeRole.proposer s : ShapeRole (F (pubOf E)).skel.Kind) = {z} := by
  simp only [badSel_apply F E P z (.proposer s), badSlotRole_proposer, hs, decide_true, ↓reduceIte]

/-- The bad-slot selection is extremal on every duty role. -/
theorem badSel_duty (F : ChainShapeFamily O Info) {V : Type} [Fintype V] (E : Env V) (P : Nat)
    (z : Fin (Fintype.card V)) (s : Slot) (k : (F (pubOf E)).skel.Kind) :
    badSel F E P z (ShapeRole.duty s k : ShapeRole (F (pubOf E)).skel.Kind) =
      extremalSel F E (ShapeRole.duty s k : ShapeRole (F (pubOf E)).skel.Kind) := by
  simp only [badSel_apply F E P z (.duty s k), badSlotRole_duty, Bool.false_eq_true, ↓reduceIte]

end Consensus.Shape

end
