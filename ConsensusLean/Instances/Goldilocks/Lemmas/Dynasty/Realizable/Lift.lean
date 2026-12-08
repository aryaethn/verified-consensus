module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Realizable.LightBudgets
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Witness
public import ConsensusLean.Proofs.RegimesRealizable.Main
import ConsensusLean.Lemmas.Problem.Constant
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The witness rows from a witness fit

`WitnessFit S M`: at every public parameter set some transaction `x` and slot `z` keep `z` light
in every table captured on an `x`-only log (`LightWitnessTx`), and every fixed vote committee
avoids `z` or has at least three keys. Under it every row of `DynamicActive` has a witness
(`dynamicActive_of_fit`, `witness_rows_of_fit`): the stock witness kernels at transaction `x`,
with the fault at index `z` of the run PKI, the placed selection (`placeSel`) and its committee,
and the budgets of `light_budgets`. -/

namespace Consensus.Goldilocks.Dynasty.Realizable
open Consensus Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V]

/-- At every public parameter set, some transaction `x` and slot `z` keep `z` light in every
table captured on an `x`-only log, and every fixed vote committee avoids `z` or has at least
three keys. -/
def WitnessFit (S : Setup) (M : Valset.Policy (Valset.Slot V)) : Prop :=
  ∀ (pub : Model.Public) (h : pub.n = Fintype.card V), ∃ (x : Tx) (z : Valset.Slot V),
    LightWitnessTx M x z ∧ ∀ k T, S.vote.kindSel pub k = .fixed T →
      Fin.cast h.symm z ∉ T ∨ 3 ≤ T.card

omit [DecidableEq V] in
theorem witnessFit_iff (S : Setup) (M : Valset.Policy (Valset.Slot V)) :
    WitnessFit S M ↔ ∀ (pub : Model.Public) (h : pub.n = Fintype.card V),
      ∃ (x : Tx) (z : Valset.Slot V), LightWitnessTx M x z ∧ ∀ k T,
        S.vote.kindSel pub k = .fixed T → Fin.cast h.symm z ∉ T ∨ 3 ≤ T.card := Iff.rfl

section Points

variable {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]
  {F : ChainShapeFamily O Info} {E : Env V} {key key' : Fin (Fintype.card V) ≃ V}
  {hn : 3 ≤ Fintype.card V} {Δ ΔF H : Time} {hΔ : 0 < Δ} {hΔF : 0 < ΔF}
  {awake : V → Time → Bool} {x : Tx} {z : Fin (Fintype.card V)}

/-- A run at a witness point with transaction `x` and the fault at index `z` of its PKI submits
only `x` and has no fault but `z`'s validator. -/
private theorem txPoint_quiet (rho : Model.Run (compiled F) E)
    (hp : rho.point = txPoint key hn Δ hΔ ΔF hΔF awake H x) (hk : rho.key = key')
    (hz : key ⟨0, by omega⟩ = key' z) :
    (∀ w t y, y ∈ rho.submit w t → y = x) ∧ ∀ t, rho.faultyAt t ⊆ {rho.key z} := by
  have hs : rho.submit = _ := congrArg EnvPoint.submit hp
  have hf : rho.faultyAt = _ := congrArg EnvPoint.faultyAt hp
  refine ⟨fun w t y hy => ?_, fun t => ?_⟩
  · rw [hs, txPoint_eq] at hy
    dsimp only at hy
    split_ifs at hy
    · exact List.mem_singleton.mp hy
    · exact absurd hy List.not_mem_nil
  · rw [hf, hk, realPoint_faulty, kv_eq, hz]

/-- A run at a growth point with transaction `x` and the fault at index `z` of its PKI submits
only `x` and has no fault but `z`'s validator. -/
private theorem growthTxPoint_quiet {κ : Time} (rho : Model.Run (compiled F) E)
    (hp : rho.point = growthTxPoint key hn Δ hΔ ΔF hΔF awake H κ x) (hk : rho.key = key')
    (hz : key ⟨0, by omega⟩ = key' z) :
    (∀ w t y, y ∈ rho.submit w t → y = x) ∧ ∀ t, rho.faultyAt t ⊆ {rho.key z} := by
  have hs : rho.submit = _ := congrArg EnvPoint.submit hp
  have hf : rho.faultyAt = _ := congrArg EnvPoint.faultyAt hp
  refine ⟨fun w t y hy => ?_, fun t => ?_⟩
  · rw [hs, growthPoint_eq, txPoint_eq] at hy
    dsimp only at hy
    split_ifs at hy
    · exact List.mem_singleton.mp hy
    · exact absurd hy List.not_mem_nil
  · rw [hf, hk, growthPoint_faulty, kv_eq, hz]
    split_ifs
    · exact Finset.Subset.refl _
    · exact Finset.empty_subset _

/-- An always-awake honest key of a witness point is ready and honest throughout. -/
private theorem txPoint_ready (j : Nat) (hj : j < 3) (h0 : j ≠ 0)
    (haw : ∀ t, awake (key ⟨j, by omega⟩) t = true) (c t h : Time) :
    (txPoint key hn Δ hΔ ΔF hΔF awake H x).Ready c (key ⟨j, by omega⟩) t ∧
      (txPoint key hn Δ hΔ ΔF hΔF awake H x).HonestAt (key ⟨j, by omega⟩)
        ((txPoint key hn Δ hΔ ΔF hΔF awake H x).lookAhead h t) :=
  ⟨⟨realPoint_honest (tx := x) key hn hΔ hΔF awake H hj h0,
    fun u _ _ => by rw [realPoint_env]; exact haw u⟩,
    realPoint_honest (tx := x) key hn hΔ hΔF awake H hj h0⟩

/-- An always-awake key other than the source of a growth point is ready and honest
throughout. -/
private theorem growthTxPoint_ready {κ : Time} (j : Nat) (hj : j < 3) (h0 : j ≠ 0)
    (haw : ∀ t, awake (key ⟨j, by omega⟩) t = true) (c t h : Time) :
    (growthTxPoint key hn Δ hΔ ΔF hΔF awake H κ x).Ready c (key ⟨j, by omega⟩) t ∧
      (growthTxPoint key hn Δ hΔ ΔF hΔF awake H κ x).HonestAt (key ⟨j, by omega⟩)
        ((growthTxPoint key hn Δ hΔ ΔF hΔF awake H κ x).lookAhead h t) :=
  ⟨⟨growthPoint_honest (tx := x) key hn hΔ hΔF awake H κ hj h0 t,
    fun u _ _ => by rw [growthPoint_eq]; dsimp only; rw [realPoint_env]; exact haw u⟩,
    growthPoint_honest (tx := x) key hn hΔ hΔF awake H κ hj h0 _⟩

private theorem growth_env {κ : Time} :
    (growthTxPoint key hn Δ hΔ ΔF hΔF awake H κ x).env = ⟨Δ, hΔ, ΔF, hΔF, awake⟩ := by
  rw [growthPoint_eq]; exact realPoint_env (tx := x) key hn hΔ hΔF awake H

end Points

section Rows

variable (S : Setup) (A : ContractAssumptions S) (cfg : AsChainShape.AdapterConfig V)
  (C : Valset.Advertisement V) (K : DynamicContract S A) (M : Valset.Policy (Valset.Slot V))

/-- The light transaction, the fault index `z` and an honest proposer index `q` of the placed
committee at an environment. -/
private theorem placement (hn : 3 ≤ Fintype.card V) (hfit : WitnessFit S M) (E : Env V) :
    ∃ (x : Tx) (z q : Fin (Fintype.card V)), LightWitnessTx M x z ∧ q ≠ z ∧
      q ∈ placedCommittee (Shape.unweighted ((AsChainShape.dynamicAdapter S cfg C).shape M))
        E z ∧
      (z ∉ placedCommittee (Shape.unweighted ((AsChainShape.dynamicAdapter S cfg C).shape M))
          E z ∨
        3 ≤ (placedCommittee (Shape.unweighted ((AsChainShape.dynamicAdapter S cfg C).shape M))
          E z).card) := by
  obtain ⟨x, z, hz, hT⟩ := hfit (pubOf E) rfl
  have hpos := fun k => S.vote.committeeSize_pos (pubOf E) k
    (by change 0 < Fintype.card V; omega)
  obtain ⟨hne, hgood⟩ := placedCommittee_fit
    (Shape.unweighted ((AsChainShape.dynamicAdapter S cfg C).shape M)) E hn z
    (fun k T _ (hk : S.vote.kindSel (pubOf E) k = .fixed T) => by
      have h := hpos k
      rw [hk] at h
      exact ⟨h, by simpa only [Fin.cast_eq_self] using hT k T hk⟩)
    (fun k m _ (hk : S.vote.kindSel (pubOf E) k = .sized m) => by
      have h := hpos k
      rw [hk] at h
      exact h)
  obtain ⟨q, hq, hqz⟩ : ∃ q ∈ placedCommittee
      (Shape.unweighted ((AsChainShape.dynamicAdapter S cfg C).shape M)) E z, q ≠ z := by
    rcases hgood with hz' | h3
    · obtain ⟨q, hq⟩ := hne
      exact ⟨q, hq, fun h => hz' (h ▸ hq)⟩
    · obtain ⟨q, hq, hqz⟩ := Finset.exists_mem_ne (lt_of_lt_of_le (by decide) h3) z
      exact ⟨q, hq, hqz⟩
  exact ⟨x, z, q, hz, hqz, hq, hgood⟩

omit [DecidableEq V] in
private theorem admissible : K.toCapabilityContract.base.params.Admissible :=
  ⟨(contract_coefficients S A).catchUp.pos, by norm_num [Params.standard],
    by norm_num [Params.standard], by norm_num [Params.standard],
    by have := S.two_le_k; dsimp [Params.standard]; omega⟩

omit [DecidableEq V] in
private theorem five_le (hroom : K.toCapabilityContract.base.params.Room (Fintype.card V)) :
    5 ≤ Fintype.card V := by
  have h : (1 / 2 : ℚ) * Fintype.card V < Fintype.card V - 2 := hroom.1
  have : (4 : ℚ) < Fintype.card V := by linarith only [h]
  have : 4 < Fintype.card V := by exact_mod_cast this
  omega

omit [Fintype V] [DecidableEq V] in
/-- The PKI image of a committee avoids the image of `z` or has at least three keys when the
committee avoids `z` or has at least three keys. -/
private theorem map_fit {N : Nat} (e : Fin N ≃ V) {D : Finset (Fin N)} {z : Fin N}
    (h : z ∉ D ∨ 3 ≤ D.card) : e z ∉ D.map e.toEmbedding ∨ 3 ≤ (D.map e.toEmbedding).card := by
  refine h.imp (fun h hm => h ?_) (fun h => by rwa [Finset.card_map])
  obtain ⟨y, hy, he⟩ := Finset.mem_map.mp hm
  exact e.injective he ▸ hy

omit [Fintype V] [DecidableEq V] in
private theorem mem_map_iff {N : Nat} (e : Fin N ≃ V) (D : Finset (Fin N)) (i : Fin N) :
    e i ∈ D.map e.toEmbedding ↔ i ∈ D :=
  Finset.mem_map' e.toEmbedding

omit [Fintype V] [DecidableEq V] in
/-- A committee avoiding the fault or of at least three keys meets both committee margins. -/
private theorem fit_margins {f : V} {D : Finset V} (h : f ∉ D ∨ 3 ≤ D.card) :
    (f ∉ D ∨ K.toCapabilityContract.base.params.θ * (D.card : ℚ) < D.card - 1) ∧
      (f ∉ D ∨ 1 < K.toCapabilityContract.base.params.βK * (D.card : ℚ)) := by
  have h3 : f ∉ D ∨ (3 : ℚ) ≤ D.card := h.imp_right fun h => by exact_mod_cast h
  refine ⟨h3.imp_right fun h => ?_, h3.imp_right fun h => ?_⟩
  · change (1 / 2 : ℚ) * D.card < D.card - 1; linarith only [h]
  · change (1 : ℚ) < 1 / 2 * D.card; linarith only [h]

omit [DecidableEq V] in
/-- A run PKI placing three distinct indices at keys `0`, `1` and `2`. -/
private theorem exists_key (e : Fin (Fintype.card V) ≃ V) (hn : 3 ≤ Fintype.card V)
    {z q s : Fin (Fintype.card V)} (hqz : q ≠ z) (hsz : s ≠ z) (hsq : s ≠ q) :
    ∃ key : Fin (Fintype.card V) ≃ V, key ⟨0, by omega⟩ = e z ∧ key ⟨1, by omega⟩ = e q ∧
      key ⟨2, by omega⟩ = e s := by
  obtain ⟨σ, h0, h1, h2⟩ := exists_perm_triple hn hqz.symm hsz.symm hsq.symm
  exact ⟨σ.trans e, by simp only [Equiv.trans_apply, h0], by simp only [Equiv.trans_apply, h1],
    by simp only [Equiv.trans_apply, h2]⟩

/-- An index other than two given ones. -/
private theorem exists_other {N : Nat} (hN : 3 ≤ N) (z q : Fin N) : ∃ s, s ≠ z ∧ s ≠ q := by
  obtain ⟨s, hs1, hs⟩ := Finset.exists_mem_ne (s := Finset.univ.erase z)
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]
        omega) q
  exact ⟨s, Finset.ne_of_mem_erase hs1, hs⟩

omit [Fintype V] in
/-- The participation margin at `θ = 1/2` with at most one fault `f`: some ready honest member
`u`, and a second one `w` when `f` is a member. -/
private theorem half_margin {Aw Fl D : Finset V} {f u w : V} (hu : u ∈ Aw) (huD : u ∈ D)
    (hF : Fl ⊆ {f}) (hw : f ∈ D → w ∈ Aw ∧ w ∈ D ∧ w ≠ u) :
    K.toCapabilityContract.base.params.θ * ((Aw ∩ D).card + (Fl ∩ D).card : ℚ) <
      (Aw ∩ D).card := by
  change (1 / 2 : ℚ) * _ < _
  have h1 : 1 ≤ (Aw ∩ D).card := Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨hu, huD⟩⟩
  by_cases hf : f ∈ D
  · obtain ⟨hwA, hwD, hwu⟩ := hw hf
    have h2 : 2 ≤ (Aw ∩ D).card := by
      have : ({u, w} : Finset V) ⊆ Aw ∩ D := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Finset.mem_inter.mpr ⟨hu, huD⟩
        · rw [Finset.mem_singleton.mp hv]; exact Finset.mem_inter.mpr ⟨hwA, hwD⟩
      have := Finset.card_le_card this
      rwa [Finset.card_pair hwu.symm] at this
    have hFl : (Fl ∩ D).card ≤ 1 :=
      (Finset.card_le_card (Finset.inter_subset_left.trans hF)).trans
        (Finset.card_singleton f).le
    have h2' : (2 : ℚ) ≤ (Aw ∩ D).card := by exact_mod_cast h2
    have hFl' : ((Fl ∩ D).card : ℚ) ≤ 1 := by exact_mod_cast hFl
    linarith only [h2', hFl']
  · have h0 : Fl ∩ D = ∅ := by
      ext v
      simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hv hvD
      exact hf (Finset.mem_singleton.mp (hF hv) ▸ hvD)
    rw [h0, Finset.card_empty, Nat.cast_zero, add_zero]
    have h1' : (1 : ℚ) ≤ (Aw ∩ D).card := by exact_mod_cast h1
    linarith only [h1']

omit [DecidableEq V] in
/-- An index whose recurrence has room for a bad slot in every window. -/
private theorem exists_slack (cap : Capability) :
    ∃ (i : K.toCapabilityContract.base.Idx) (ρ : Blocks.Recurrence),
      K.toCapabilityContract.base.progress cap i = .recur ρ ∧ ρ.BadSlotSlack := by
  refine ⟨⟨⟨3 * A.finalSlots + 2, by omega⟩, A.deepAdmits_final⟩, _, rfl, ?_⟩
  change Blocks.Pattern.span (if cap = .final then finalWindow A else Blocks.Pattern.single) + 2 ≤
    3 * A.finalSlots + 2
  split_ifs
  · change [0, A.finalSlots, 2 * A.finalSlots, 3 * A.finalSlots].foldr max 0 + 2 ≤ _
    simp only [List.foldr_cons, List.foldr_nil]
    omega
  · change [0].foldr max 0 + 2 ≤ _
    simp only [List.foldr_cons, List.foldr_nil]
    omega

/-- The participation margin at a witness point, over a committee holding a ready honest
validator `u`, and a second one `w` when it holds the faulty key `0`. -/
private theorem txPoint_margin {key : Fin (Fintype.card V) ≃ V} {hn : 3 ≤ Fintype.card V}
    {Δ ΔF H : Time} {hΔ : 0 < Δ} {hΔF : 0 < ΔF} {awake : V → Time → Bool} {x : Tx}
    {D : Finset V} {u w : V} (hu0 : u ≠ key ⟨0, by omega⟩) (hua : awake u 0 = true)
    (huD : u ∈ D)
    (hw : key ⟨0, by omega⟩ ∈ D → w ≠ key ⟨0, by omega⟩ ∧ awake w 0 = true ∧ w ∈ D ∧ w ≠ u)
    (d : Time) :
    let p := txPoint key hn Δ hΔ ΔF hΔF awake H x
    K.toCapabilityContract.base.params.θ *
        (((p.retain d).awakeAt 0 ∩ D).card + (p.faultyAt d ∩ D).card : ℚ) <
      ((p.retain d).awakeAt 0 ∩ D).card := by
  intro p
  have hmem : ∀ v, v ≠ key ⟨0, by omega⟩ → awake v 0 = true → v ∈ (p.retain d).awakeAt 0 := by
    intro v hv haw
    rw [EnvPoint.retain_eq (realPoint_constant (tx := x) key hn hΔ hΔF awake H) d]
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [realPoint_faulty, kv_eq, Finset.mem_singleton]; exact hv
    · rw [realPoint_env]; exact haw
  refine half_margin S A K (hmem u hu0 hua) huD (f := key ⟨0, by omega⟩) (w := w)
    (subset_of_eq (by rw [realPoint_faulty, kv_eq])) fun hf => ?_
  obtain ⟨hw0, hwa, hwD, hwu⟩ := hw hf
  exact ⟨hmem w hw0 hwa, hwD, hwu⟩

omit [DecidableEq V] in
/-- The outage indices: a sleeper `s` other than the fault and the proposer, and, when the
committee holds the fault, a fourth member `w`. -/
private theorem outage_indices {D : Finset (Fin (Fintype.card V))}
    (hn5 : 5 ≤ Fintype.card V) {z q : Fin (Fintype.card V)} (hqD : q ∈ D)
    (hD : z ∉ D ∨ 3 ≤ D.card) :
    ∃ s w, s ≠ z ∧ s ≠ q ∧ (z ∈ D → w ∈ D ∧ w ≠ z ∧ w ≠ q ∧ w ≠ s) := by
  by_cases hzD : z ∈ D
  · have h3 := hD.resolve_left (not_not.mpr hzD)
    have h1 := Finset.pred_card_le_card_erase (s := D) (a := z)
    have h2 := Finset.pred_card_le_card_erase (s := D.erase z) (a := q)
    by_cases hex : ∃ s, s ∉ D ∧ s ≠ z
    · obtain ⟨s, hsD, hsz⟩ := hex
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < ((D.erase z).erase q).card)
      refine ⟨s, w, hsz, fun h => hsD (h ▸ hqD), fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
      · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
      · exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
      · exact Finset.ne_of_mem_erase hw
      · exact fun h => hsD (h ▸ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw))
    · push Not at hex
      have hu : D = Finset.univ := Finset.eq_univ_of_forall fun v => by
        by_cases hv : v = z
        · exact hv ▸ hzD
        · by_contra h; exact hv (hex v h)
      obtain ⟨s, hsz, hsq⟩ := exists_other (by omega) z q
      have hc : D.card = Fintype.card V := by rw [hu, Finset.card_univ, Fintype.card_fin]
      have h4 := Finset.pred_card_le_card_erase (s := (D.erase z).erase q) (a := s)
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (((D.erase z).erase q).erase s).card)
      exact ⟨s, w, hsz, hsq, fun _ => ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_erase hw)), Finset.ne_of_mem_erase (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_erase hw)), Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw),
        Finset.ne_of_mem_erase hw⟩⟩
  · obtain ⟨s, hsz, hsq⟩ := exists_other (by omega) z q
    exact ⟨s, q, hsz, hsq, fun h => absurd h hzD⟩

/-- The budgets on a clean causal eager run of the shape whose submissions are all `x` and whose
faults stay at index `z` of its PKI. -/
private theorem budgets (hP : DynamicPremises S A V cfg C K) (hM : M ∈ C.supports)
    (r : (WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision) (hc : r.2.Causal)
    (hrel : r.2.relay = Model.eagerRelay r.1 r.2.faultyAt r.2.submit)
    {x : Tx} (hsub : ∀ w t y, y ∈ r.2.submit w t → y = x)
    {z : Valset.Slot V} (hz : LightWitnessTx M x z) (hf : ∀ t, r.2.faultyAt t ⊆ {r.2.key z}) :
    Valset.FGObservationBudget _ ((AsChainShape.dynamicAdapter S cfg C).interface M) r ∧
      ∀ ahead, Valset.PairBudget _ ((AsChainShape.dynamicAdapter S cfg C).interface M)
        ahead r :=
  light_budgets S A cfg C K hP.advertisement M hM r hv hcol hc hrel hsub hz hf

/-- **Every row of `DynamicActive` has a witness under a witness fit.** -/
theorem dynamicActive_of_fit (hP : DynamicPremises S A V cfg C K)
    (hroom : K.toCapabilityContract.base.params.Room (Fintype.card V))
    (hM : M ∈ C.supports) (hfit : WitnessFit S M) :
    Valset.DynamicActive schema ((AsChainShape.dynamicAdapter S cfg C).shape M)
      ((AsChainShape.dynamicAdapter S cfg C).interface M) K.toCapabilityContract.base := by
  have hn5 := five_le S A K hroom
  have hn : 3 ≤ Fintype.card V := by omega
  have ha := admissible S A K
  let key' : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let F' := Shape.unweighted ((AsChainShape.dynamicAdapter S cfg C).shape M)
  have hF : ∀ (E : Env V) s, (F' (pubOf E)).skel.proposerSel s = .sized 1 := fun _ _ => rfl
  let K' := K.toCapabilityContract.base
  refine ⟨⟨fun cap i a b ha1 hb1 => ?_, fun cap i a b g ha1 hb1 hr hg => ?_,
    fun cap _ _ k hk hθk => ?_, fun a b k ha1 hb1 => ?_, fun cap i a b ha1 hb1 => ?_,
    fun cap i a b g ha1 hb1 hr hg => ?_, fun a b k ha1 hb1 => ?_⟩,
    fun cap _ a b g ha1 hb1 hr hg => ?_⟩
  · -- sleepy
    have hΔ : 0 < a := zero_lt_one.trans ha1
    have hΔF : 0 < b := zero_lt_one.trans hb1
    obtain ⟨x, z, q, hz, hqz, hqD, hD⟩ := placement S cfg C M hn hfit ⟨a, hΔ, b, hΔF, allAwake⟩
    obtain ⟨s, hsz, hsq⟩ := exists_other hn z q
    obtain ⟨key, hk0, hk1, -⟩ := exists_key key' hn hqz hsz hsq
    let H := a + (K'.params.latency cap i : Time) * a +
      progLen F' K' cap i (⟨a, hΔ, b, hΔF, allAwake⟩ : Env V)
    let p := txPoint key hn a hΔ b hΔF allAwake H x
    obtain ⟨rho, hp, hk, -, hrel, hc, hw, hsl, hpr, hpa, ht⟩ :=
      sleepy_witness_at (F := F') (tx := x) key hn hΔ hΔF H ha hroom ha1 hb1 cap i le_rfl key'
        (placeSel F' p.env (fun _ => false) z q) (placeSel_admits F' _ _ z q (hF _)) _
        (placeSel_selected F' p.env (fun _ => false) z q key')
        (by rw [kv_eq, hk0]; exact (fit_margins S A K (map_fit key' (by
          rw [realPoint_env]; exact hD))).1)
        (fun c s e => placeSel_holds F' p key' _ _ z q (Or.inl rfl)
          (hk1 ▸ txPoint_ready 1 (by decide) (by decide) fun t => allAwake_apply _ t) c s e)
    obtain ⟨hsub, hf⟩ := txPoint_quiet rho hp hk hk0
    have henv : ((WSys _ V).pt ⟨_, rho⟩).env = _ :=
      realPoint_env (tx := x) key hn hΔ hΔF allAwake H
    exact ⟨⟨_, rho⟩, ⟨hw, by rw [henv], by rw [henv]⟩, ⟨hsl, hpr, ht⟩,
      (budgets S A cfg C K M hP hM ⟨_, rho⟩ hw.1 hw.2.1 hc hrel hsub hz hf).2 _, hpa⟩
  · -- healthy
    have hΔ : 0 < a := zero_lt_one.trans ha1
    have hΔF : 0 < b := zero_lt_one.trans hb1
    obtain ⟨x, z, q, hz, hqz, hqD, hD⟩ := placement S cfg C M hn hfit ⟨a, hΔ, b, hΔF, allAwake⟩
    obtain ⟨s, hsz, hsq⟩ := exists_other hn z q
    obtain ⟨key, hk0, hk1, -⟩ := exists_key key' hn hqz hsz hsq
    have hL := progLen_nonneg F' K' cap i (⟨a, hΔ, b, hΔF, allAwake⟩ : Env V)
    have hlat : 0 ≤ (K'.params.latency cap i : Time) * a := mul_nonneg (by positivity) hΔ.le
    have hheal : 0 ≤ (max g 0 + (K'.params.heal cap i : Time) * a) :=
      add_nonneg (le_max_right _ _) (mul_nonneg (by positivity) hΔ.le)
    have hrdy : 0 ≤ (max g 0 + (K'.params.catchUp : Time) * a + 1) := by
      have hg := le_max_right g 0
      have : (0 : Time) ≤ (K'.params.catchUp : Time) * a := mul_nonneg (by positivity) hΔ.le
      linarith only [hg, this]
    let H := (max g 0 + (K'.params.heal cap i : Time) * a) +
      (max g 0 + (K'.params.catchUp : Time) * a + 1) + (K'.params.latency cap i : Time) * a +
      progLen F' K' cap i (⟨a, hΔ, b, hΔF, allAwake⟩ : Env V) + a + 2
    let p := txPoint key hn a hΔ b hΔF allAwake H x
    obtain ⟨rho, hp, hk, -, hrel, hc, hw, he, hh, hpr, hpa, ht, hsa⟩ :=
      healthy_witness_sel_at (F := F') (tx := x) key hn hΔ hΔF H ha hroom ha1 hb1 cap i g key'
        (placeSel F' p.env (fun _ => false) z q) (placeSel_admits F' _ _ z q (hF _)) _
        (placeSel_selected F' p.env (fun _ => false) z q key')
        (by rw [kv_eq, hk0]; exact (fit_margins S A K (map_fit key' (by
          rw [realPoint_env]; exact hD))).2)
        (fun c s e => placeSel_holds F' p key' _ _ z q (Or.inl rfl)
          (hk1 ▸ txPoint_ready 1 (by decide) (by decide) fun t => allAwake_apply _ t) c s e) hr
        (by linarith only [hheal, hrdy, hlat, hL, hΔ])
        (by linarith only [hheal, hrdy, hlat, hL, hΔ])
        (by linarith only [hheal, hrdy, hlat, hL, hΔ])
    obtain ⟨hsub, hf⟩ := txPoint_quiet rho hp hk hk0
    have henv : ((WSys _ V).pt ⟨_, rho⟩).env = _ :=
      realPoint_env (tx := x) key hn hΔ hΔF allAwake H
    exact ⟨⟨_, rho⟩, ⟨hw, by rw [henv], by rw [henv]⟩, ⟨he, hh, hpr, ht⟩,
      (budgets S A cfg C K M hP hM ⟨_, rho⟩ hw.1 hw.2.1 hc hrel hsub hz hf).1, hpa, hsa⟩
  · -- sleepy stress
    let m := min k (Fintype.card V - 1)
    have hm : 2 ≤ m := by dsimp [m]; omega
    have hmn : m < Fintype.card V := by dsimp [m]; omega
    have hmk : m ≤ k := min_le_left _ _
    have hmargin : K'.params.θ * ((m : ℚ) + 1) < m := by
      by_cases h : k ≤ Fintype.card V - 1
      · simpa only [m, min_eq_left h] using hθk
      · have he : m + 1 = Fintype.card V := by dsimp [m]; omega
        have heq : (m : ℚ) + 1 = Fintype.card V := by exact_mod_cast he
        rw [heq]
        linarith only [hroom.1, heq]
    let i : K'.Idx := ⟨1, A.deepAdmits_one⟩
    refine ⟨i, fun a b ha1 hb1 => ?_⟩
    have hΔ : 0 < a := zero_lt_one.trans ha1
    have hΔF : 0 < b := zero_lt_one.trans hb1
    obtain ⟨x, z, q, hz, hqz, hqD, hD⟩ :=
      placement S cfg C M hn hfit (⟨a, hΔ, b, hΔF, allAwake⟩ : Env V)
    obtain ⟨s, hsz, hsq, hsD⟩ : ∃ s, s ≠ z ∧ s ≠ q ∧
        (z ∈ placedCommittee F' (⟨a, hΔ, b, hΔF, allAwake⟩ : Env V) z →
          s ∈ placedCommittee F' (⟨a, hΔ, b, hΔF, allAwake⟩ : Env V) z) := by
      by_cases hzD : z ∈ placedCommittee F' (⟨a, hΔ, b, hΔF, allAwake⟩ : Env V) z
      · have h3 : 3 ≤ (placedCommittee F' (⟨a, hΔ, b, hΔF, allAwake⟩ : Env V) z).card :=
          hD.resolve_left (not_not.mpr hzD)
        have h1 := Finset.pred_card_le_card_erase
          (s := placedCommittee F' (⟨a, hΔ, b, hΔF, allAwake⟩ : Env V) z) (a := z)
        have h2 := Finset.pred_card_le_card_erase
          (s := (placedCommittee F' (⟨a, hΔ, b, hΔF, allAwake⟩ : Env V) z).erase z) (a := q)
        obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (((placedCommittee F'
          (⟨a, hΔ, b, hΔF, allAwake⟩ : Env V) z).erase z).erase q).card)
        exact ⟨s, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hs), Finset.ne_of_mem_erase hs,
          fun _ => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs)⟩
      · obtain ⟨s, h1, h2⟩ := exists_other hn z q
        exact ⟨s, h1, h2, fun h => absurd h hzD⟩
    obtain ⟨key, hk0, hk1, hk2⟩ := exists_key key' hn hqz hsz hsq
    let H := a + (K'.params.latency cap i : Time) * a +
      progLen F' K' cap i (⟨a, hΔ, b, hΔF, awakeUpTo key m⟩ : Env V)
    let p := txPoint key hn a hΔ b hΔF (awakeUpTo key m) H x
    have haw : ∀ j (hj : j < 3), j ≤ m → ∀ t, awakeUpTo key m (key ⟨j, by omega⟩) t = true :=
      fun j _ hjm t => by
        rw [awakeUpTo_apply, Equiv.symm_apply_apply]; exact decide_eq_true hjm
    have hDp : ∀ v, v ∈ placedCommittee F' p.env z ↔
        v ∈ placedCommittee F' (⟨a, hΔ, b, hΔF, allAwake⟩ : Env V) z := by
      intro v; rw [realPoint_env, placedCommittee_awake]
    have hne : ∀ {j j' : Nat} (hj : j < 3) (hj' : j' < 3), j ≠ j' →
        key ⟨j, by omega⟩ ≠ key ⟨j', by omega⟩ := fun _ _ h he =>
      h (congrArg Fin.val (key.injective he))
    obtain ⟨rho, hp, hk, -, hrel, hc, hw, hsl, hpr, hpa, ht, hb⟩ :=
      sleepyStress_witness_at (F := F') (tx := x) key hn hΔ hΔF H ha m hm hmn hmargin ha1 hb1
        cap i le_rfl key' (placeSel F' p.env (fun _ => false) z q)
        (placeSel_admits F' _ _ z q (hF _)) _
        (placeSel_selected F' p.env (fun _ => false) z q key')
        (fun d _ => txPoint_margin S A K (u := key ⟨1, by omega⟩) (w := key ⟨2, by omega⟩)
          (hne (by decide) (by decide) (by decide)) (haw 1 (by decide) (by omega) 0)
          (by rw [hk1]; exact (mem_map_iff key' _ q).mpr ((hDp q).mpr hqD))
          (fun h0 => ⟨hne (by decide) (by decide) (by decide), haw 2 (by decide) hm 0,
            by rw [hk2]; exact (mem_map_iff key' _ s).mpr ((hDp s).mpr (hsD ((hDp z).mp
              ((mem_map_iff key' _ z).mp (hk0 ▸ h0))))),
            hne (by decide) (by decide) (by decide)⟩) d)
        (fun c s e => placeSel_holds F' p key' _ _ z q (Or.inl rfl)
          (hk1 ▸ txPoint_ready 1 (by decide) (by decide) (haw 1 (by decide) (by omega))) c s e)
    obtain ⟨hsub, hf⟩ := txPoint_quiet rho hp hk hk0
    have henv : ((WSys _ V).pt ⟨_, rho⟩).env = _ :=
      realPoint_env (tx := x) key hn hΔ hΔF (awakeUpTo key m) H
    exact ⟨⟨_, rho⟩, ⟨hw, by rw [henv], by rw [henv]⟩, ⟨hsl, hpr, ht⟩,
      (budgets S A cfg C K M hP hM ⟨_, rho⟩ hw.1 hw.2.1 hc hrel hsub hz hf).2 _, hpa,
      fun t ht hH => (hb t ht hH).trans hmk⟩
  · -- outage
    have hΔ : 0 < a := zero_lt_one.trans ha1
    have hΔF : 0 < b := zero_lt_one.trans hb1
    obtain ⟨x, z, q, hz, hqz, hqD, hD⟩ :=
      placement S cfg C M hn hfit (⟨a, hΔ, b, hΔF, allAwake⟩ : Env V)
    obtain ⟨s, w, hsz, hsq, hwD⟩ := outage_indices hn5 hqD hD
    obtain ⟨key, hk0, hk1, hk2⟩ := exists_key key' hn hqz hsz hsq
    have hl : (0 : Time) ≤ (K'.params.lag : Time) * a := mul_nonneg (by positivity) hΔ.le
    have hkT : (0 : Time) ≤ (k : Time) * a := mul_nonneg (by positivity) hΔ.le
    have hbud : (1 : Time) ≤ (K'.params.budget : Time) := by exact_mod_cast ha.budget_pos
    have hT : OutageTimes K'.params a ((k : Time) * a)
        ((k : Time) * a + (K'.params.lag : Time) * a + a)
        ((k : Time) * a + (K'.params.lag : Time) * a + a + a) :=
      ⟨hkT, by linarith only [hΔ], by linarith only [hΔ],
        by linarith only [hkT, hl, hΔ, le_mul_of_one_le_left hΔ.le hbud]⟩
    let sl := asleepAlways (kv key hn 2 (by decide))
    let H := (k : Time) * a + (K'.params.lag : Time) * a + a + a +
      (K'.params.recovery : Time) * a
    let p := txPoint key hn a hΔ b hΔF sl H x
    have hDp : ∀ v, v ∈ placedCommittee F' p.env z ↔
        v ∈ placedCommittee F' (⟨a, hΔ, b, hΔF, allAwake⟩ : Env V) z := by
      intro v; rw [realPoint_env, placedCommittee_awake]
    have hawk : ∀ v, v ≠ key ⟨2, by omega⟩ → sl v 0 = true := fun v hv => by
      simp only [sl, asleepAlways_apply, kv_eq, hv, decide_false, Bool.not_false]
    have hne : ∀ {i j : Fin (Fintype.card V)}, i ≠ j → key' i ≠ key' j :=
      fun h he => h (key'.injective he)
    obtain ⟨rho, hp, hk, -, hrel, hc, hw, ho, hoa⟩ :=
      outage_witness_at (F := F') (tx := x) key hn hΔ hΔF H ha hroom ha1 hb1 hT
        (by linarith only [hl, hΔ]) le_rfl le_rfl key' (placeSel F' p.env (fun _ => false) z q)
        (placeSel_admits F' _ _ z q (hF _)) _
        (placeSel_selected F' p.env (fun _ => false) z q key')
        (fun d _ => txPoint_margin S A K (u := key' q) (w := key' w)
          (by rw [hk0]; exact hne hqz) (hawk _ (by rw [hk2]; exact hne hsq.symm))
          ((mem_map_iff key' _ q).mpr ((hDp q).mpr hqD))
          (fun h0 => by
            obtain ⟨hw1, hwz, hwq, hws⟩ := hwD ((hDp z).mp ((mem_map_iff key' _ z).mp (hk0 ▸ h0)))
            exact ⟨by rw [hk0]; exact hne hwz, hawk _ (by rw [hk2]; exact hne hws),
              (mem_map_iff key' _ w).mpr ((hDp w).mpr hw1), hne hwq⟩) d)
    obtain ⟨hsub, hf⟩ := txPoint_quiet rho hp hk hk0
    have henv : ((WSys _ V).pt ⟨_, rho⟩).env = _ :=
      realPoint_env (tx := x) key hn hΔ hΔF sl H
    exact ⟨⟨_, rho⟩, _, _, _, ⟨hw, by rw [henv], by rw [henv]⟩, ho,
      (budgets S A cfg C K M hP hM ⟨_, rho⟩ hw.1 hw.2.1 hc hrel hsub hz hf).2 _, hoa, le_rfl⟩
  · -- sleepy growth
    have hΔ : 0 < a := zero_lt_one.trans ha1
    have hΔF : 0 < b := zero_lt_one.trans hb1
    obtain ⟨x, z, q, hz, hqz, hqD, hD⟩ :=
      placement S cfg C M hn hfit (⟨a, hΔ, b, hΔF, allAwake⟩ : Env V)
    obtain ⟨s, hsz, hsq⟩ := exists_other hn z q
    obtain ⟨key, hk0, hk1, -⟩ := exists_key key' hn hqz hsz hsq
    have hL := progLen_nonneg F' K' cap i (⟨a, hΔ, b, hΔF, allAwake⟩ : Env V)
    have hlat : 0 ≤ (K'.params.latency cap i : Time) * a := mul_nonneg (by positivity) hΔ.le
    let H := a + (K'.params.latency cap i : Time) * a +
      progLen F' K' cap i (⟨a, hΔ, b, hΔF, allAwake⟩ : Env V) + 2
    let p := growthTxPoint key hn a hΔ b hΔF allAwake H 1 x
    have hfitC := fit_margins S A K (map_fit key' (D := placedCommittee F' p.env z) (by
      rw [growth_env]; exact hD))
    obtain ⟨rho, hp, hk, -, hrel, hc, hv, hnc, hAC, hFG, he, hs, hcs, -, -, hpr, hl, hgr, hpa⟩ :=
      growing_live_witness_at (tx := x) F' K' key hn ha hroom cap i a b 0 0 0 ha1 hb1 H
        (by dsimp only [H]; linarith only [hL, hlat, hΔ])
        (by simp only [max_self, zero_add]; dsimp only [H]; linarith only [hL])
        (by simp only [max_self, zero_add]; dsimp only [H]; linarith only [hlat, hΔ])
        key' (placeSel F' p.env (fun _ => false) z q) (placeSel_admits F' _ _ z q (hF _)) _
        (placeSel_selected F' p.env (fun _ => false) z q key')
        (by rw [kv_eq, hk0]; exact hfitC.1) (by rw [kv_eq, hk0]; exact hfitC.2)
        (fun c s e => placeSel_holds F' p key' _ _ z q (Or.inl rfl)
          (hk1 ▸ growthTxPoint_ready 1 (by decide) (by decide) fun t => allAwake_apply _ t)
          c s e)
    obtain ⟨hsub, hf⟩ := growthTxPoint_quiet rho hp hk hk0
    exact ⟨⟨_, rho⟩, hv, hnc, hAC, hFG,
      ⟨⟨he.psync le_rfl (by rwa [hAC]) (by rwa [hFG]), hs, hcs⟩, hpr, hl⟩,
      (budgets S A cfg C K M hP hM ⟨_, rho⟩ hv hnc hc hrel hsub hz hf).2 _, hpa, hgr⟩
  · -- healthy growth
    have hΔ : 0 < a := zero_lt_one.trans ha1
    have hΔF : 0 < b := zero_lt_one.trans hb1
    obtain ⟨x, z, q, hz, hqz, hqD, hD⟩ :=
      placement S cfg C M hn hfit (⟨a, hΔ, b, hΔF, allAwake⟩ : Env V)
    obtain ⟨s, hsz, hsq⟩ := exists_other hn z q
    obtain ⟨key, hk0, hk1, -⟩ := exists_key key' hn hqz hsz hsq
    let start := max g 0 + (K'.params.heal cap i : Time) * a
    let pstart := max g 0 + (K'.params.catchUp : Time) * a + 1
    have hL := progLen_nonneg F' K' cap i (⟨a, hΔ, b, hΔF, allAwake⟩ : Env V)
    have hlat : 0 ≤ (K'.params.latency cap i : Time) * a := mul_nonneg (by positivity) hΔ.le
    have h0 : 0 ≤ max 0 start := le_max_left _ _
    have hp0 : 0 ≤ max 0 pstart := le_max_left _ _
    let H := max 0 start + max 0 pstart + a + (K'.params.latency cap i : Time) * a +
      progLen F' K' cap i (⟨a, hΔ, b, hΔF, allAwake⟩ : Env V) + 2
    let p := growthTxPoint key hn a hΔ b hΔF allAwake H 1 x
    have hfitC := fit_margins S A K (map_fit key' (D := placedCommittee F' p.env z) (by
      rw [growth_env]; exact hD))
    obtain ⟨rho, hp, hk, -, hrel, hc, hv, hnc, hAC, hFG, he, -, -, hh, hch, hpr, hl, hgr, hpa⟩ :=
      growing_live_witness_at (tx := x) F' K' key hn ha hroom cap i a b g start pstart ha1 hb1 H
        (by dsimp only [H]; linarith only [hL, hlat, hΔ, h0, hp0])
        (by dsimp only [H]; linarith only [hL, hp0])
        (by dsimp only [H]; linarith only [h0, hp0, hlat, hΔ, hL])
        key' (placeSel F' p.env (fun _ => false) z q) (placeSel_admits F' _ _ z q (hF _)) _
        (placeSel_selected F' p.env (fun _ => false) z q key')
        (by rw [kv_eq, hk0]; exact hfitC.1) (by rw [kv_eq, hk0]; exact hfitC.2)
        (fun c s e => placeSel_holds F' p key' _ _ z q (Or.inl rfl)
          (hk1 ▸ growthTxPoint_ready 1 (by decide) (by decide) fun t => allAwake_apply _ t)
          c s e)
    obtain ⟨hsub, hf⟩ := growthTxPoint_quiet rho hp hk hk0
    let r : (WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).Run := ⟨_, rho⟩
    have hAC' : ((WSys _ V).pt r).env.ΔAC = a := hAC
    have hFG' : ((WSys _ V).pt r).env.ΔFG = b := hFG
    have e1 : (WSys _ V).ready K' g r = pstart := by
      change max g 0 + (K'.params.catchUp : Time) * ((WSys _ V).pt r).env.ΔAC + 1 = pstart
      rw [hAC']
    have e2 : (WSys _ V).heal K' cap i g r = start := by
      change max g 0 + (K'.params.heal cap i : Time) * ((WSys _ V).pt r).env.ΔAC = start
      rw [hAC']
    refine ⟨r, hv, hnc, hAC, hFG,
      ⟨he, ⟨he.psync le_rfl (by rwa [hAC]) (by rwa [hFG]), hh, by rw [hAC', hFG']; exact hr,
        hch⟩, by rw [e1]; exact hpr, by rw [e2]; exact hl⟩,
      (budgets S A cfg C K M hP hM r hv hnc hc hrel hsub hz hf).1,
      by rw [e1]; exact hpa, by rw [e2]; exact hgr⟩
  · -- outage growth
    have hΔ : 0 < a := zero_lt_one.trans ha1
    have hΔF : 0 < b := zero_lt_one.trans hb1
    obtain ⟨x, z, q, hz, hqz, hqD, hD⟩ :=
      placement S cfg C M hn hfit (⟨a, hΔ, b, hΔF, allAwake⟩ : Env V)
    obtain ⟨s, w, hsz, hsq, hwD⟩ := outage_indices hn5 hqD hD
    obtain ⟨key, hk0, hk1, hk2⟩ := exists_key key' hn hqz hsz hsq
    let sl := asleepAlways (kv key hn 2 (by decide))
    let E : Env V := ⟨a, hΔ, b, hΔF, sl⟩
    have hDp : ∀ v, v ∈ placedCommittee F' E z ↔
        v ∈ placedCommittee F' (⟨a, hΔ, b, hΔF, allAwake⟩ : Env V) z := by
      intro v; rw [placedCommittee_awake]
    have hawk : ∀ v, v ≠ key ⟨2, by omega⟩ → sl v 0 = true := fun v hv => by
      simp only [sl, asleepAlways_apply, kv_eq, hv, decide_false, Bool.not_false]
    have hne : ∀ {i j : Fin (Fintype.card V)}, i ≠ j → key' i ≠ key' j :=
      fun h he => h (key'.injective he)
    obtain ⟨r, T, b₀, b₁, u, κ, ⟨H', hp⟩, hk, hrel, hc, hv, hnc, hAC, hFG, ho, hoa, hkT, hu,
        hTκ, huκ, hrest⟩ :=
      growing_outage_witness_at (tx := x) F' K' key hn ha hroom a b k ha1 hb1 key'
        (placeSel F' E (fun _ => false) z q) (placeSel_admits F' _ _ z q (hF _)) _
        (placeSel_selected F' E (fun _ => false) z q key')
        (fun H d _ => txPoint_margin S A K (H := H) (u := key' q) (w := key' w)
          (by rw [hk0]; exact hne hqz) (hawk _ (by rw [hk2]; exact hne hsq.symm))
          ((mem_map_iff key' _ q).mpr ((hDp q).mpr hqD))
          (fun h0 => by
            obtain ⟨hw1, hwz, hwq, hws⟩ := hwD ((hDp z).mp ((mem_map_iff key' _ z).mp (hk0 ▸ h0)))
            exact ⟨by rw [hk0]; exact hne hwz, hawk _ (by rw [hk2]; exact hne hws),
              (mem_map_iff key' _ w).mpr ((hDp w).mpr hw1), hne hwq⟩) d)
    obtain ⟨hsub, hf⟩ := growthTxPoint_quiet r.2 hp hk hk0
    exact ⟨r, T, b₀, b₁, u, κ, hv, hnc, hAC, hFG, ho,
      (budgets S A cfg C K M hP hM r hv hnc hc hrel hsub hz hf).2 _, hoa, hkT, hu, hTκ, huκ,
      hrest⟩
  · -- bad proposer
    obtain ⟨i, ρ, hreq, hρ⟩ := exists_slack S A K cap
    let bad : Blocks.Slot → Bool :=
      fun s => decide (s % (ρ.pattern.span + 2) = ρ.pattern.span + 1)
    have hΔ : 0 < a := zero_lt_one.trans ha1
    have hΔF : 0 < b := zero_lt_one.trans hb1
    obtain ⟨x, z, q, hz, hqz, hqD, hD⟩ :=
      placement S cfg C M hn hfit (⟨a, hΔ, b, hΔF, allAwake⟩ : Env V)
    obtain ⟨s, hsz, hsq⟩ := exists_other hn z q
    obtain ⟨key, hk0, hk1, -⟩ := exists_key key' hn hqz hsz hsq
    have hL := progLen_nonneg F' K' cap i (⟨a, hΔ, b, hΔF, allAwake⟩ : Env V)
    have hlat : 0 ≤ (K'.params.latency cap i : Time) * a := mul_nonneg (by positivity) hΔ.le
    have hheal : 0 ≤ (max g 0 + (K'.params.heal cap i : Time) * a) :=
      add_nonneg (le_max_right _ _) (mul_nonneg (by positivity) hΔ.le)
    have hrdy : 0 ≤ (max g 0 + (K'.params.catchUp : Time) * a + 1) := by
      have hg := le_max_right g 0
      have : (0 : Time) ≤ (K'.params.catchUp : Time) * a := mul_nonneg (by positivity) hΔ.le
      linarith only [hg, this]
    let H := (max g 0 + (K'.params.heal cap i : Time) * a) +
      (max g 0 + (K'.params.catchUp : Time) * a + 1) + (K'.params.latency cap i : Time) * a +
      progLen F' K' cap i (⟨a, hΔ, b, hΔF, allAwake⟩ : Env V) + a + 2
    let p := txPoint key hn a hΔ b hΔF allAwake H x
    obtain ⟨rho, hp, hk, hs, hrel, hc, hw, he, hh, hpr, hpa, ht, -⟩ :=
      healthy_witness_sel_at (F := F') (tx := x) key hn hΔ hΔF H ha hroom ha1 hb1 cap i g key'
        (placeSel F' p.env bad z q) (placeSel_admits F' _ _ z q (hF _)) _
        (placeSel_selected F' p.env bad z q key')
        (by rw [kv_eq, hk0]; exact (fit_margins S A K (map_fit key' (by
          rw [realPoint_env]; exact hD))).2)
        (fun c s e => by
          rw [hreq]
          exact placeSel_holds F' p key' _ _ z q (Or.inr ⟨hρ, rfl⟩)
            (hk1 ▸ txPoint_ready 1 (by decide) (by decide) fun t => allAwake_apply _ t) c s e) hr
        (by linarith only [hheal, hrdy, hlat, hL, hΔ])
        (by linarith only [hheal, hrdy, hlat, hL, hΔ])
        (by linarith only [hheal, hrdy, hlat, hL, hΔ])
    obtain ⟨hsub, hf⟩ := txPoint_quiet rho hp hk hk0
    have hz0 : rho.key z ∈ rho.faultyAt 0 := by
      have h := congrArg EnvPoint.faultyAt hp
      change rho.faultyAt = _ at h
      rw [h, hk, realPoint_faulty, kv_eq, hk0]
      exact Finset.mem_singleton_self _
    have henv : ((WSys _ V).pt ⟨_, rho⟩).env = _ :=
      realPoint_env (tx := x) key hn hΔ hΔF allAwake H
    exact ⟨i, ⟨_, rho⟩, ⟨hw, by rw [henv], by rw [henv]⟩, ⟨he, hh, hpr, ht⟩,
      (budgets S A cfg C K M hP hM ⟨_, rho⟩ hw.1 hw.2.1 hc hrel hsub hz hf).1, hpa,
      placeSel_badProposerEvery F' K' cap i hreq hρ rho z q hs hz0⟩

/-- **The witness rows from a witness fit**: every supported policy of every premise set with
`Room` that fits `WitnessFit` makes `WitnessRowsAll` hold. -/
theorem witness_rows_of_fit
    (h : ∀ (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]
      (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V) (K : DynamicContract S A),
      DynamicPremises S A V cfg C K → K.toCapabilityContract.base.params.Room (Fintype.card V) →
      ∀ M ∈ C.supports, WitnessFit S M) :
    Dynasty.WitnessRowsAll := by
  intro S A V _ _ cfg C K hP hroom M hM
  exact dynamicActive_of_fit S A cfg C K M hP hroom hM (h S A V cfg C K hP hroom M hM)

end Rows

end Consensus.Goldilocks.Dynasty.Realizable

end
