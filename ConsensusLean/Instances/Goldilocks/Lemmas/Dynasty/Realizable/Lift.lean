module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Realizable.LightBudgets
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Witness
public import ConsensusLean.Proofs.RegimesRealizable.Main
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Rows
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Valset
import ConsensusLean.Lemmas.Problem.Constant
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The witness rows and the deposit run on the stock kernels

Every row of `DynamicActive` has a witness (`dynamicActive_witness`, `witness_rows_of`): the
stock witness kernels at the ownerless transaction `0`, with the fault at index `z` of the run
PKI, the placed selection (`placeSel`) and its committee. The fault index avoids every fixed
participation committee of at most two keys (`exists_fault_index`). No request reaches a log, so
every table is genesis membership, light at `z` (`run_budgets`).

The deposit run (`depositRealized_witness`, `deposit_run_of`) is the healthy kernel with a
deposit of `1` by the honest proposer's slot, submitted by it at time `0`, and a horizon past
the change deadline. The deposit keeps `z` light, so the run stays inside both budgets. Final
transaction liveness (`FinalTxLive`) finalizes it in the proposer's final log, through the read
and request bindings; final proposal liveness (`HealthyLive`) gives an honest ready reader at a
cut after the deadline, whose governing table applies it by change liveness.

The run facts consumed are the coverage of the observed tables (`RunCoverage`), the request
provenance of the shape (`RequestProvenance`), the bindings (`ValsetBindings`), `FinalTxLive`,
`HealthyLive` and `ChangeLivenessAt`. -/

namespace Consensus.Goldilocks.Dynasty.Realizable
open Consensus Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V]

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
  (K : DynamicContract S A)

/-- A fault index outside every fixed participation committee of at most two keys. -/
private theorem exists_fault_index (hn : 5 ≤ Fintype.card V) (E : Env V) :
    ∃ z : Fin (Fintype.card V), ∀ k T,
      (Shape.unweighted (AsChainShape.dynamicAdapter S cfg).shape (pubOf E)).skel.participationKind
          = some k →
        (Shape.unweighted (AsChainShape.dynamicAdapter S cfg).shape (pubOf E)).skel.kindSel k =
          .fixed T → z ∉ T ∨ 3 ≤ T.card := by
  classical
  by_cases hsmall : ∃ k T,
      (Shape.unweighted (AsChainShape.dynamicAdapter S cfg).shape (pubOf E)).skel.participationKind
          = some k ∧
        (Shape.unweighted (AsChainShape.dynamicAdapter S cfg).shape (pubOf E)).skel.kindSel k =
          .fixed T ∧ T.card < 3
  · obtain ⟨k, T, hk, hT, hc⟩ := hsmall
    obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := T) (t := (Finset.univ : Finset (Fin (Fintype.card V))))
      (by
        have he : (pubOf E).n = Fintype.card V := rfl
        rw [Finset.card_univ, Fintype.card_fin]; omega)
    refine ⟨z, fun k' T' hk' hT' => Or.inl ?_⟩
    obtain rfl : k' = k := Option.some.inj (hk'.symm.trans hk)
    obtain rfl : T' = T := Model.SelSpec.fixed.inj (hT'.symm.trans hT)
    exact hz
  · push Not at hsmall
    exact ⟨⟨0, by omega⟩, fun k T hk hT => Or.inr (hsmall k T hk hT)⟩

/-- The fault index `z` and an honest proposer index `q` of the placed committee at an
environment. -/
theorem placement (hn : 5 ≤ Fintype.card V) (E : Env V) :
    ∃ (z q : Fin (Fintype.card V)), q ≠ z ∧
      q ∈ placedCommittee (Shape.unweighted ((AsChainShape.dynamicAdapter S cfg).shape))
        E z ∧
      (z ∉ placedCommittee (Shape.unweighted ((AsChainShape.dynamicAdapter S cfg).shape))
          E z ∨
        3 ≤ (placedCommittee (Shape.unweighted ((AsChainShape.dynamicAdapter S cfg).shape))
          E z).card) := by
  obtain ⟨z, hT⟩ := exists_fault_index S cfg hn E
  have hpos := fun k => S.vote.committeeSize_pos (pubOf E) k
    (by change 0 < Fintype.card V; omega)
  obtain ⟨hne, hgood⟩ := placedCommittee_fit
    (Shape.unweighted ((AsChainShape.dynamicAdapter S cfg).shape)) E (by omega) z
    (fun k T hpk (hk : S.vote.kindSel (pubOf E) k = .fixed T) => by
      have h := hpos k
      rw [hk] at h
      exact ⟨h, hT k T hpk hk⟩)
    (fun k m _ (hk : S.vote.kindSel (pubOf E) k = .sized m) => by
      have h := hpos k
      rw [hk] at h
      exact h)
  obtain ⟨q, hq, hqz⟩ : ∃ q ∈ placedCommittee
      (Shape.unweighted ((AsChainShape.dynamicAdapter S cfg).shape)) E z, q ≠ z := by
    rcases hgood with hz' | h3
    · obtain ⟨q, hq⟩ := hne
      exact ⟨q, hq, fun h => hz' (h ▸ hq)⟩
    · obtain ⟨q, hq, hqz⟩ := Finset.exists_mem_ne (lt_of_lt_of_le (by decide) h3) z
      exact ⟨q, hq, hqz⟩
  exact ⟨z, q, hqz, hq, hgood⟩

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

/-- **Budgets on a light witness run** of the shape: a clean causal eager run whose submissions
are all `x`, a non-request or a deposit by an owner other than `z`, and whose faults stay at
index `z` of its PKI. -/
theorem run_budgets (hcov : RunCoverage) (hprov : RequestProvenance) (hn : 5 ≤ Fintype.card V)
    (r : (WSys ((AsChainShape.dynamicAdapter S cfg).shape) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision) (hc : r.2.Causal)
    (hrel : r.2.relay = Model.eagerRelay r.1 r.2.faultyAt r.2.submit)
    {x : Tx} (hsub : ∀ w t y, y ∈ r.2.submit w t → y = x) {z : Valset.Slot V}
    (hx : ∀ q, Valset.Request.decode (Fintype.card V) x = some q →
      q.owner ≠ z ∧ ∃ a, q.kind = .deposit a)
    (hf : ∀ t, r.2.faultyAt t ⊆ {r.2.key z}) :
    Valset.FGObservationBudget _ ((AsChainShape.dynamicAdapter S cfg).interface) r ∧
      ∀ ahead, Valset.PairBudget _ ((AsChainShape.dynamicAdapter S cfg).interface) ahead r := by
  obtain ⟨hauth, -⟩ := (requestProvenance_iff.mp hprov) S V cfg.epochOf r hv hcol hc hrel
  exact light_budgets (WSys ((AsChainShape.dynamicAdapter S cfg).shape) V)
    ((AsChainShape.dynamicAdapter S cfg).interface) r hn
    (fun v i hi hh => by
      obtain ⟨h1, h2, h3, -⟩ := hcov S V cfg r hv hcol v i hi hh
      exact ⟨h1, h2, h3⟩)
    (fun s ha => lightAt_of_tx (fun y t hm => by
        obtain ⟨w, τ, hy⟩ := hauth s ha y t hm
        exact hsub w τ y hy) hx) hf

/-- The budgets when every submission is the ownerless transaction. -/
private theorem budgets (hcov : RunCoverage) (hprov : RequestProvenance) (hn : 5 ≤ Fintype.card V)
    (r : (WSys ((AsChainShape.dynamicAdapter S cfg).shape) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision) (hc : r.2.Causal)
    (hrel : r.2.relay = Model.eagerRelay r.1 r.2.faultyAt r.2.submit)
    {x : Tx} (hsub : ∀ w t y, y ∈ r.2.submit w t → y = x) (hx : x = 0)
    {z : Valset.Slot V} (hf : ∀ t, r.2.faultyAt t ⊆ {r.2.key z}) :
    Valset.FGObservationBudget _ ((AsChainShape.dynamicAdapter S cfg).interface) r ∧
      ∀ ahead, Valset.PairBudget _ ((AsChainShape.dynamicAdapter S cfg).interface) ahead r := by
  subst hx
  have hnone : ∀ q, Valset.Request.decode (Fintype.card V) 0 ≠ some q := fun q h => by
    rw [decode_zero] at h; cases h
  exact run_budgets S cfg hcov hprov hn r hv hcol hc hrel hsub
    (fun q hq => absurd hq (hnone q)) hf

/-- **Every row of `DynamicActive` has a witness.** -/
theorem dynamicActive_witness (hcov : RunCoverage) (hprov : RequestProvenance)
    (hroom : K.toCapabilityContract.base.params.Room (Fintype.card V)) :
    Valset.DynamicActive schema ((AsChainShape.dynamicAdapter S cfg).shape)
      ((AsChainShape.dynamicAdapter S cfg).interface) K.toCapabilityContract.base := by
  have hn5 := five_le S A K hroom
  have hn : 3 ≤ Fintype.card V := by omega
  have ha := admissible S A K
  let key' : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let F' := Shape.unweighted ((AsChainShape.dynamicAdapter S cfg).shape)
  have hF : ∀ (E : Env V) s, (F' (pubOf E)).skel.proposerSel s = .sized 1 := fun _ _ => rfl
  let K' := K.toCapabilityContract.base
  refine ⟨⟨fun cap i a b ha1 hb1 => ?_, fun cap i a b g ha1 hb1 hr hg => ?_,
    fun cap _ _ k hk hθk => ?_, fun a b k ha1 hb1 => ?_, fun cap i a b ha1 hb1 => ?_,
    fun cap i a b g ha1 hb1 hr hg => ?_, fun a b k ha1 hb1 => ?_⟩,
    fun cap _ a b g ha1 hb1 hr hg => ?_⟩
  · -- sleepy
    have hΔ : 0 < a := zero_lt_one.trans ha1
    have hΔF : 0 < b := zero_lt_one.trans hb1
    obtain ⟨x, hx0⟩ : ∃ x : Tx, x = 0 := ⟨0, rfl⟩
    obtain ⟨z, q, hqz, hqD, hD⟩ := placement S cfg hn5 ⟨a, hΔ, b, hΔF, allAwake⟩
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
      (budgets S cfg hcov hprov hn5 ⟨_, rho⟩ hw.1 hw.2.1 hc hrel hsub hx0 hf).2 _, hpa⟩
  · -- healthy
    have hΔ : 0 < a := zero_lt_one.trans ha1
    have hΔF : 0 < b := zero_lt_one.trans hb1
    obtain ⟨x, hx0⟩ : ∃ x : Tx, x = 0 := ⟨0, rfl⟩
    obtain ⟨z, q, hqz, hqD, hD⟩ := placement S cfg hn5 ⟨a, hΔ, b, hΔF, allAwake⟩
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
      (budgets S cfg hcov hprov hn5 ⟨_, rho⟩ hw.1 hw.2.1 hc hrel hsub hx0 hf).1, hpa, hsa⟩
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
    obtain ⟨x, hx0⟩ : ∃ x : Tx, x = 0 := ⟨0, rfl⟩
    obtain ⟨z, q, hqz, hqD, hD⟩ :=
      placement S cfg hn5 (⟨a, hΔ, b, hΔF, allAwake⟩ : Env V)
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
      (budgets S cfg hcov hprov hn5 ⟨_, rho⟩ hw.1 hw.2.1 hc hrel hsub hx0 hf).2 _, hpa,
      fun t ht hH => (hb t ht hH).trans hmk⟩
  · -- outage
    have hΔ : 0 < a := zero_lt_one.trans ha1
    have hΔF : 0 < b := zero_lt_one.trans hb1
    obtain ⟨x, hx0⟩ : ∃ x : Tx, x = 0 := ⟨0, rfl⟩
    obtain ⟨z, q, hqz, hqD, hD⟩ :=
      placement S cfg hn5 (⟨a, hΔ, b, hΔF, allAwake⟩ : Env V)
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
      (budgets S cfg hcov hprov hn5 ⟨_, rho⟩ hw.1 hw.2.1 hc hrel hsub hx0 hf).2 _, hoa, le_rfl⟩
  · -- sleepy growth
    have hΔ : 0 < a := zero_lt_one.trans ha1
    have hΔF : 0 < b := zero_lt_one.trans hb1
    obtain ⟨x, hx0⟩ : ∃ x : Tx, x = 0 := ⟨0, rfl⟩
    obtain ⟨z, q, hqz, hqD, hD⟩ :=
      placement S cfg hn5 (⟨a, hΔ, b, hΔF, allAwake⟩ : Env V)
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
      (budgets S cfg hcov hprov hn5 ⟨_, rho⟩ hv hnc hc hrel hsub hx0 hf).2 _, hpa, hgr⟩
  · -- healthy growth
    have hΔ : 0 < a := zero_lt_one.trans ha1
    have hΔF : 0 < b := zero_lt_one.trans hb1
    obtain ⟨x, hx0⟩ : ∃ x : Tx, x = 0 := ⟨0, rfl⟩
    obtain ⟨z, q, hqz, hqD, hD⟩ :=
      placement S cfg hn5 (⟨a, hΔ, b, hΔF, allAwake⟩ : Env V)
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
    let r : (WSys ((AsChainShape.dynamicAdapter S cfg).shape) V).Run := ⟨_, rho⟩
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
      (budgets S cfg hcov hprov hn5 r hv hnc hc hrel hsub hx0 hf).1,
      by rw [e1]; exact hpa, by rw [e2]; exact hgr⟩
  · -- outage growth
    have hΔ : 0 < a := zero_lt_one.trans ha1
    have hΔF : 0 < b := zero_lt_one.trans hb1
    obtain ⟨x, hx0⟩ : ∃ x : Tx, x = 0 := ⟨0, rfl⟩
    obtain ⟨z, q, hqz, hqD, hD⟩ :=
      placement S cfg hn5 (⟨a, hΔ, b, hΔF, allAwake⟩ : Env V)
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
      (budgets S cfg hcov hprov hn5 r hv hnc hc hrel hsub hx0 hf).2 _, hoa, hkT, hu, hTκ, huκ,
      hrest⟩
  · -- bad proposer
    obtain ⟨i, ρ, hreq, hρ⟩ := exists_slack S A K cap
    let bad : Blocks.Slot → Bool :=
      fun s => decide (s % (ρ.pattern.span + 2) = ρ.pattern.span + 1)
    have hΔ : 0 < a := zero_lt_one.trans ha1
    have hΔF : 0 < b := zero_lt_one.trans hb1
    obtain ⟨x, hx0⟩ : ∃ x : Tx, x = 0 := ⟨0, rfl⟩
    obtain ⟨z, q, hqz, hqD, hD⟩ :=
      placement S cfg hn5 (⟨a, hΔ, b, hΔF, allAwake⟩ : Env V)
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
      (budgets S cfg hcov hprov hn5 ⟨_, rho⟩ hw.1 hw.2.1 hc hrel hsub hx0 hf).1, hpa,
      placeSel_badProposerEvery F' K' cap i hreq hρ rho z q hs hz0⟩

/-- **The witness rows**: from the coverage of the observed tables and the request provenance
of the shape, every premise set with `Room` meets `WitnessRowsAll`. -/
theorem witness_rows_of (hcov : RunCoverage) (hprov : RequestProvenance) :
    Dynasty.WitnessRowsAll := by
  intro S A V _ _ cfg K _ hroom
  exact dynamicActive_witness S A cfg K hcov hprov hroom

/-- Final transaction liveness of the shape from the heal point, on healthy, FG-budgeted
runs with final progress: the final row of the dynamic `healthyLive` claim. -/
def FinalTxLive : Prop :=
  ∀ (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]
    (cfg : AsChainShape.AdapterConfig V) (K : DynamicContract S A),
    DynamicPremises S A V cfg K → ∀ idx gst,
    (WSys (AsChainShape.dynamicAdapter S cfg).shape V).Holds
      (fun r => (WSys (AsChainShape.dynamicAdapter S cfg).shape V).Healthy
          (shapeProgress (Shape.unweighted (AsChainShape.dynamicAdapter S cfg).shape) V).toExternal
          K.toCapabilityContract.base gst r ∧
        Valset.FGObservationBudget _ (AsChainShape.dynamicAdapter S cfg).interface r ∧
        (WSys (AsChainShape.dynamicAdapter S cfg).shape V).prog
          (shapeProgress (Shape.unweighted (AsChainShape.dynamicAdapter S cfg).shape) V)
          K.toCapabilityContract.base .final idx
          ((WSys (AsChainShape.dynamicAdapter S cfg).shape V).ready K.toCapabilityContract.base
            gst r)
          ((WSys (AsChainShape.dynamicAdapter S cfg).shape V).pt r).horizon r)
      (fun r => ((WSys (AsChainShape.dynamicAdapter S cfg).shape V).trace r).TxLive
        ((WSys (AsChainShape.dynamicAdapter S cfg).shape V).cDur K.toCapabilityContract.base r)
        .finalized
        ((WSys (AsChainShape.dynamicAdapter S cfg).shape V).heal K.toCapabilityContract.base
          .final idx gst r)
        ((WSys (AsChainShape.dynamicAdapter S cfg).shape V).lat K.toCapabilityContract.base
          .final idx r))

theorem finalTxLive_iff : FinalTxLive ↔
    ∀ (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]
      (cfg : AsChainShape.AdapterConfig V) (K : DynamicContract S A),
      DynamicPremises S A V cfg K → ∀ idx gst,
      (WSys (AsChainShape.dynamicAdapter S cfg).shape V).Holds
        (fun r => (WSys (AsChainShape.dynamicAdapter S cfg).shape V).Healthy
            (shapeProgress (Shape.unweighted (AsChainShape.dynamicAdapter S cfg).shape)
              V).toExternal K.toCapabilityContract.base gst r ∧
          Valset.FGObservationBudget _ (AsChainShape.dynamicAdapter S cfg).interface r ∧
            (WSys (AsChainShape.dynamicAdapter S cfg).shape V).prog
            (shapeProgress (Shape.unweighted (AsChainShape.dynamicAdapter S cfg).shape) V)
            K.toCapabilityContract.base .final idx
            ((WSys (AsChainShape.dynamicAdapter S cfg).shape V).ready K.toCapabilityContract.base
              gst r)
            ((WSys (AsChainShape.dynamicAdapter S cfg).shape V).pt r).horizon r)
        (fun r => ((WSys (AsChainShape.dynamicAdapter S cfg).shape V).trace r).TxLive
          ((WSys (AsChainShape.dynamicAdapter S cfg).shape V).cDur K.toCapabilityContract.base r)
          .finalized
          ((WSys (AsChainShape.dynamicAdapter S cfg).shape V).heal K.toCapabilityContract.base
            .final idx gst r)
          ((WSys (AsChainShape.dynamicAdapter S cfg).shape V).lat K.toCapabilityContract.base
            .final idx r)) := Iff.rfl

/-- **The deposit run.** At `ΔAC = ΔFG = 2`, the healthy witness kernel at index `1` of final
progress, from GST `0`, with the deposit `depositTx q` submitted at time `0` by its owner's
validator (the honest proposer key), its horizon past the change deadline of the request's
finalized inclusion. Transaction liveness finalizes the deposit at its source; the read and
request bindings place it in the source's final log; final proposal liveness after the deadline
gives an honest ready reader at a later cut; change liveness applies the deposit in that
reader's governing table. The first occurrence of the deposit is fresh: every request of the
log was submitted, so it is the deposit itself. -/
theorem depositRealized_witness (hcov : RunCoverage) (hprov : RequestProvenance)
    (hP : DynamicPremises S A V cfg K)
    (hbind : ∃ B : Valset.ExecutionBinding (WSys (AsChainShape.dynamicAdapter S cfg).shape V)
        (AsChainShape.dynamicAdapter S cfg).interface,
          B.toExecutionData = (AsChainShape.dynamicAdapter S cfg).execution)
    (hBind : (WSys (AsChainShape.dynamicAdapter S cfg).shape V).Holds (fun _ => True)
      (Valset.Bind _ (AsChainShape.dynamicAdapter S cfg).interface))
    (hread : (WSys (AsChainShape.dynamicAdapter S cfg).shape V).Holds (fun _ => True)
      (Valset.ReadBinding _ (AsChainShape.dynamicAdapter S cfg).interface))
    (hlive : HealthyLive S A V cfg K) (htxl : FinalTxLive) (hcl : ChangeLivenessAt)
    (hroom : K.toCapabilityContract.base.params.Room (Fintype.card V)) :
    ∃ r, (WSys (AsChainShape.dynamicAdapter S cfg).shape V).Valid r ∧
      ¬ (WSys (AsChainShape.dynamicAdapter S cfg).shape V).Excuse r ∧
      Valset.DepositRealized _ (AsChainShape.dynamicAdapter S cfg).interface
        (shapeProgress (Shape.unweighted (AsChainShape.dynamicAdapter S cfg).shape) V)
        K.toCapabilityContract.base K.service r := by
  classical
  have hn5 := five_le S A K hroom
  have hn : 3 ≤ Fintype.card V := by omega
  have ha := admissible S A K
  let key' : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let F' := Shape.unweighted ((AsChainShape.dynamicAdapter S cfg).shape)
  have hF : ∀ (E : Env V) s, (F' (pubOf E)).skel.proposerSel s = .sized 1 := fun _ _ => rfl
  let K' := K.toCapabilityContract.base
  let a : Time := 2
  have hΔ : 0 < a := by norm_num
  have ha1 : 1 < a := by norm_num
  have hr : a ≤ (K'.params.fgDelay : Time) * a :=
    le_mul_of_one_le_left hΔ.le (by exact_mod_cast K'.params.fgDelay.pos)
  let i : K'.Idx := ⟨1, A.deepAdmits_one⟩
  obtain ⟨z, q, hqz, hqD, hD⟩ := placement S cfg hn5 ⟨a, hΔ, a, hΔ, allAwake⟩
  obtain ⟨s, hsz, hsq⟩ := exists_other hn z q
  obtain ⟨key, hk0, hk1, -⟩ := exists_key key' hn hqz hsz hsq
  let x : Tx := depositTx q
  have hL := progLen_nonneg F' K' .final i (⟨a, hΔ, a, hΔ, allAwake⟩ : Env V)
  -- The heal point, the liveness latency, the catch-up and the change latency.
  let hl : Time := (K'.params.heal .final i : Time) * a
  let lt : Time := (K'.params.latency .final i : Time) * a
  let cu : Time := (K'.params.catchUp : Time) * a
  let cl : Time := (K.service.changeLatency i : Time) * a
  have hhl : 0 ≤ hl := mul_nonneg (by positivity) hΔ.le
  have hlt : 0 ≤ lt := mul_nonneg (by positivity) hΔ.le
  have hcu : 0 ≤ cu := mul_nonneg (by positivity) hΔ.le
  have hcl0 : 0 ≤ cl := mul_nonneg (by positivity) hΔ.le
  -- The inclusion deadline `t₁` and the change deadline `t₂`.
  let t₁ : Time := hl + a + lt
  let t₂ : Time := t₁ + cl + cu
  let H : Time := t₂ + lt + cu + 1 + progLen F' K' .final i (⟨a, hΔ, a, hΔ, allAwake⟩ : Env V)
  let p := txPoint key hn a hΔ a hΔ allAwake H x
  obtain ⟨rho, hp, hk, -, hrel, hc, hw, -, hh, hpr, -, -, -⟩ :=
    healthy_witness_sel_at (F := F') (tx := x) key hn hΔ hΔ H ha hroom ha1 ha1 .final i 0 key'
      (placeSel F' p.env (fun _ => false) z q) (placeSel_admits F' _ _ z q (hF _)) _
      (placeSel_selected F' p.env (fun _ => false) z q key')
      (by rw [kv_eq, hk0]; exact (fit_margins S A K (map_fit key' (by
        rw [realPoint_env]; exact hD))).2)
      (fun c s e => placeSel_holds F' p key' _ _ z q (Or.inl rfl)
        (hk1 ▸ txPoint_ready 1 (by decide) (by decide) fun t => allAwake_apply _ t) c s e) hr
      (by simp only [max_self, zero_add]; linarith only [hhl, hlt, hcu, hcl0, hL, hΔ])
      (by simp only [max_self, zero_add]; linarith only [hhl, hlt, hcu, hcl0, hL, hΔ])
      (by simp only [max_self, zero_add]; linarith only [hhl, hlt, hcu, hcl0, hL, hΔ])
  let sys := WSys ((AsChainShape.dynamicAdapter S cfg).shape) V
  let I := (AsChainShape.dynamicAdapter S cfg).interface
  let r : sys.Run := ⟨_, rho⟩
  have hv : sys.Valid r := hw.1
  have hnc : ¬ sys.Excuse r := hw.2.1
  obtain ⟨hsub, hf⟩ := txPoint_quiet rho hp hk hk0
  have hpt : rho.point = p := hp
  have henv : (sys.pt r).env = ⟨a, hΔ, a, hΔ, allAwake⟩ :=
    realPoint_env (tx := x) key hn hΔ hΔ allAwake H
  have hhor : rho.horizon = H := by
    have h : (txPoint key hn a hΔ a hΔ allAwake H x).horizon = H := by rw [txPoint_eq]
    exact (congrArg EnvPoint.horizon hpt).trans h
  -- The source: the honest proposer key, owner of the deposit.
  let u : V := key ⟨1, by omega⟩
  have hu : ∀ c t, rho.point.Ready c u t ∧ rho.point.HonestAt u t := fun c t => by
    rw [hpt]
    exact ⟨(txPoint_ready (x := x) (key := key) (hn := hn) (Δ := a) (hΔ := hΔ) (ΔF := a)
      (hΔF := hΔ) (awake := allAwake) (H := H) 1 (by decide) (by decide)
      (fun t => allAwake_apply _ t) c t 0).1,
      realPoint_honest (tx := x) key hn hΔ hΔ allAwake H (j := 1) (by decide) (by decide)⟩
  have hsub0 : x ∈ rho.point.submit u 0 := by
    have h : (txPoint key hn a hΔ a hΔ allAwake H x).submit u 0 = [x] := by
      rw [txPoint_eq]
      simp only [u, and_self, ↓reduceIte]
    rw [hpt]
    exact h ▸ List.mem_singleton_self x
  have hdec : Valset.Request.decode (Fintype.card V) x = some ⟨q, .deposit 1, 0⟩ :=
    decode_depositTx q
  obtain ⟨hFG, -⟩ := run_budgets S cfg hcov hprov hn5 r hv hnc hc hrel hsub
    (fun q' hq' => by
      rw [hdec] at hq'
      cases hq'
      exact ⟨hqz, 1, rfl⟩) hf
  -- Final proposal liveness from the heal point.
  have hheal : sys.heal K' .final i 0 r = hl := by
    change max 0 0 + (K'.params.heal .final i : Time) * (sys.pt r).env.ΔAC = hl
    rw [henv]; simp only [max_self, zero_add]; rfl
  have hcdur : sys.cDur K' r = cu := by
    change (K'.params.catchUp : Time) * (sys.pt r).env.ΔAC = cu
    rw [henv]
  have hpl : ProposalLiveReady rho (((K'.params.catchUp : Nat) : Time) * p.env.ΔAC) .finalized
      (sys.heal K' .final i 0 r) (K'.params.latency .final i) :=
    (hlive hP .final .finalized rfl i 0 r hv ⟨hh, hFG, hpr⟩).resolve_right hnc
  -- Transaction liveness: the deposit is in the source's final read at the end of `t₁`.
  have htx := ((finalTxLive_iff.mp htxl) S A V cfg K hP i 0 r hv
    ⟨hh, hFG, hpr⟩).resolve_right hnc
  have hpenv : p.env = ⟨a, hΔ, a, hΔ, allAwake⟩ := realPoint_env (tx := x) key hn hΔ hΔ allAwake H
  have hΔr : rho.point.env.ΔAC = a := by rw [hpt, hpenv]
  have hread₁ : x ∈ (sys.trace r).readAt .finalized u t₁ := by
    have haw : rho.point.env.awake u 0 = true := by
      rw [hpt, hpenv]; exact allAwake_apply _ _
    refine htx x 0 t₁ ⟨u, 0, le_rfl, le_rfl, (hu 0 0).2, haw, hsub0⟩ ?_ ?_ u (hu _ _).1
    · change max 0 (sys.heal K' .final i 0 r) + rho.point.env.ΔAC +
        (K'.params.latency .final i : Time) * rho.point.env.ΔAC ≤ t₁
      rw [hheal, hΔr, max_eq_right hhl]
    · change t₁ ≤ rho.horizon
      rw [hhor]; linarith only [hlt, hcu, hcl0, hL, hΔ]
  let k := (sys.trace r).endCut t₁
  have hk₁ : k ≤ (sys.trace r).cuts := Nat.findGreatest_le _
  have hkt : (sys.trace r).cutTime k ≤ t₁ :=
    Nat.findGreatest_spec (P := fun i => (sys.trace r).cutTime i ≤ t₁) (Nat.zero_le _)
      (by
        have h0 : (sys.trace r).cutTime 0 = 0 := rfl
        rw [h0]; linarith only [hhl, hlt, hΔ])
  -- The read and request bindings put the deposit in the source's final log.
  obtain ⟨B, -⟩ := hbind
  have hrb := ((hread r hv trivial).resolve_right hnc) .finalized u k hk₁
  have hmem : ∃ (j : Nat) (t : Nat),
      (I.finalLog r .finalized u k)[j]? = some (Valset.Entry.request x t) := by
    have hx : x ∈ I.transactions r (I.readChain r .finalized u k) := by
      have h := hread₁
      change x ∈ (sys.trace r).read .finalized u k at h
      rw [hrb.2] at h
      exact List.mem_eraseDups.mp h
    rw [← B.requestProjection, ← hrb.1] at hx
    obtain ⟨e, he, hex⟩ := List.mem_filterMap.mp hx
    cases e with
    | request y t =>
      cases hex
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
      exact ⟨j, t, hj⟩
    | handoff _ _ => cases hex
  let j := Nat.find hmem
  obtain ⟨t, hj⟩ := Nat.find_spec hmem
  obtain ⟨-, hfin⟩ := (requestProvenance_iff.mp hprov) S V cfg.epochOf r hv hnc hc hrel
  -- A ready honest reader at a cut after the change deadline.
  obtain ⟨τ, kk, h, hτ, hready, hprop, -⟩ := hpl t₂
    (by rw [hheal]; linarith only [hlt, hcu, hcl0, hΔ])
    (by
      rw [hhor, realPoint_env]
      change t₂ + lt ≤ H
      linarith only [hcu, hL])
    ⟨u, (hu _ _).1⟩
  obtain ⟨-, -, -, -, e, he, -⟩ := hprop
  obtain ⟨ev, hev, hevt⟩ : ∃ ev, rho.events[e]? = some ev ∧ ev.time = τ := by
    rcases he with he | ⟨_, he⟩
    · exact ⟨_, he, rfl⟩
    · exact ⟨_, he, rfl⟩
  have he₁ : e + 1 ≤ (sys.trace r).cuts :=
    (List.getElem?_eq_some_iff.mp hev).1
  have hct : (sys.trace r).cutTime (e + 1) = τ := by
    change rho.cutTime (e + 1) = τ
    simp only [Model.Run.cutTime, hev, hevt]
  obtain ⟨hne, -⟩ := (hBind r hv trivial).resolve_right hnc (rho.key kk) (e + 1) he₁
    (by rw [hct]; exact hready.1)
  obtain ⟨src, hsrc⟩ := hne
  have hdl : Valset.deadline sys K' K.service i r
      (max ((sys.trace r).cutTime k) (sys.heal K' .final i 0 r)) ≤
        (sys.trace r).cutTime (e + 1) := by
    rw [hct, hheal]
    change max ((sys.trace r).cutTime k) hl + (K.service.changeLatency i : Time) *
      (sys.pt r).env.ΔAC + sys.cDur K' r ≤ τ
    rw [henv, hcdur]
    have hm : max ((sys.trace r).cutTime k) hl ≤ t₁ :=
      max_le hkt (by linarith only [hlt, hΔ])
    change max ((sys.trace r).cutTime k) hl + cl + cu ≤ τ
    linarith only [hm, hτ]
  have hreq : Valset.IsRequestAt (Fintype.card V) (I.finalLog r .finalized u k) j := by
    unfold Valset.IsRequestAt Valset.ownerAt
    rw [hj]
    change ((Valset.Request.decode (Fintype.card V) x).map (·.owner)).isSome = true
    rw [hdec]
    rfl
  obtain ⟨hpre, happ⟩ := ((hcl S A V cfg K hP .finalized rfl i 0 r hv
    ⟨hh, hFG, hpr⟩).resolve_right hnc) u k j hk₁ (hu 0 _).2 hreq (rho.key kk) (e + 1) he₁
    (by rw [hct]; exact hready) hdl src hsrc
  refine ⟨r, hv, hnc, .finalized, i, 0, u, k, j, x, t, ⟨q, .deposit 1, 0⟩, rho.key kk, e + 1, src,
    rfl, hh, hFG, hpr, hk₁, (hu 0 _).2, hj, hdec, ⟨1, Nat.one_pos, rfl⟩, ?_, he₁,
    (by rw [hct]; exact hready), hdl, hsrc, hpre, happ⟩
  intro j' hj' x' t' q' hx' hq' heq
  obtain ⟨w, τ', hw'⟩ := hfin .finalized u k x' t' hk₁ (hu 0 _).2
    (List.mem_of_getElem? hx')
  obtain rfl := hsub w τ' x' hw'
  exact Nat.find_min hmem hj' ⟨t', hx'⟩

end Rows

/-- **The deposit run**, from the coverage of the observed tables, the request provenance of the
shape, the bindings, final transaction liveness and change liveness. -/
theorem deposit_run_of (hcov : RunCoverage) (hprov : RequestProvenance) (hbind : ValsetBindings)
    (hlive : ∀ (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]
      (cfg : AsChainShape.AdapterConfig V) (K : DynamicContract S A), HealthyLive S A V cfg K)
    (htxl : FinalTxLive) (hcl : ChangeLivenessAt) : DepositRun := by
  intro S A V _ _ cfg K hP hroom
  obtain ⟨-, hB, hBind, -, hread, -, -⟩ := hbind S A V cfg K hP
  exact depositRealized_witness S A cfg K hcov hprov hP hB hBind hread (hlive S A V cfg K) htxl
    hcl hroom

end Consensus.Goldilocks.Dynasty.Realizable

end
