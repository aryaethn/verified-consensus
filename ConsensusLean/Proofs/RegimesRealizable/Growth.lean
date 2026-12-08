module
public import ConsensusLean.Proofs.RegimesRealizable.Basic
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Growing-fault realizability witnesses

The transaction source is initially honest and is compromised strictly after
its submission and protected read. The selected proposer and the later reader
are different validators and stay honest throughout.
-/

namespace Consensus.Shape
open Blocks
open Consensus.Model (pubOf protoOf)

variable {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]
variable {V : Type} [Fintype V] [DecidableEq V]

/-- A single compromise at `κ`, with the only transaction submitted to its source at zero. -/
def growthTxPoint (key : Fin (Fintype.card V) ≃ V) (hn : 3 ≤ Fintype.card V)
    (Δ : Time) (hΔ : 0 < Δ) (ΔF : Time) (hΔF : 0 < ΔF)
    (awake : V → Time → Bool) (H κ : Time) (tx : Tx) : EnvPoint V :=
  ⟨⟨Δ, hΔ, ΔF, hΔF, awake⟩, fun t => if κ ≤ t then {key ⟨0, by omega⟩} else ∅,
    by
      intro a b hab
      dsimp only
      split_ifs with ha hb
      · exact Finset.Subset.refl _
      · exact False.elim (hb (ha.trans hab))
      · exact Finset.empty_subset _
      · exact Finset.Subset.refl _,
    H, fun v t => if v = key ⟨0, by omega⟩ ∧ t = 0 then [tx] else []⟩

/-- The growth point at transaction `42`. -/
def growthPoint (key : Fin (Fintype.card V) ≃ V) (hn : 3 ≤ Fintype.card V)
    (Δ : Time) (hΔ : 0 < Δ) (ΔF : Time) (hΔF : 0 < ΔF)
    (awake : V → Time → Bool) (H κ : Time) : EnvPoint V :=
  growthTxPoint key hn Δ hΔ ΔF hΔF awake H κ 42

theorem growthPoint_eq (key : Fin (Fintype.card V) ≃ V) (hn : 3 ≤ Fintype.card V)
    (Δ : Time) (hΔ : 0 < Δ) (ΔF : Time) (hΔF : 0 < ΔF)
    (awake : V → Time → Bool) (H κ : Time) (tx : Tx) :
    growthTxPoint key hn Δ hΔ ΔF hΔF awake H κ tx =
      { (txPoint key hn Δ hΔ ΔF hΔF awake H tx) with
        faultyAt := fun t => if κ ≤ t then {key ⟨0, by omega⟩} else ∅
        faultyAt_mono := by
          intro a b hab
          dsimp only
          split_ifs with ha hb
          · exact Finset.Subset.refl _
          · exact False.elim (hb (ha.trans hab))
          · exact Finset.empty_subset _
          · exact Finset.Subset.refl _
        submit := fun v t => if v = key ⟨0, by omega⟩ ∧ t = 0 then [tx] else [] } := by
  rw [txPoint_eq]
  rfl

section Point
variable (key : Fin (Fintype.card V) ≃ V) (hn : 3 ≤ Fintype.card V)
  {Δ : Time} (hΔ : 0 < Δ) {ΔF : Time} (hΔF : 0 < ΔF)
  (awake : V → Time → Bool) (H κ : Time) {tx : Tx}

theorem growthPoint_faulty (t : Time) :
    (growthTxPoint key hn Δ hΔ ΔF hΔF awake H κ tx).faultyAt t =
      if κ ≤ t then {kv key hn 0 (by decide)} else ∅ := by rfl

/-- The nondecreasing profile has an actual strict increase inside the execution. -/
theorem growthPoint_strict_growth (hκ : 0 < κ) (hH : κ ≤ H) :
    ∃ t₁ t₂ : Time, 0 ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ H ∧
      (growthTxPoint key hn Δ hΔ ΔF hΔF awake H κ tx).faultyAt t₁ ⊂
        (growthTxPoint key hn Δ hΔ ΔF hΔF awake H κ tx).faultyAt t₂ := by
  refine ⟨0, κ, le_rfl, hκ, hH, ?_⟩
  simp only [growthPoint_faulty, not_le.mpr hκ, le_rfl, ↓reduceIte]
  exact Finset.empty_ssubset_singleton

theorem growthPoint_honest {j : Nat} (hj : j < 3) (h0 : j ≠ 0) (t : Time) :
    (growthTxPoint key hn Δ hΔ ΔF hΔF awake H κ tx).HonestAt (kv key hn j hj) t := by
  simp only [EnvPoint.HonestAt, growthPoint_faulty]
  split_ifs
  · simpa only [Finset.mem_singleton] using (kv_ne key hn (hj' := by decide) h0)
  · exact Finset.notMem_empty _

/-- Every validator ready in the fully charged static view is ready in every retained view. -/
theorem growthPoint_ready_subset (c t d : Time) :
    (txPoint key hn Δ hΔ ΔF hΔF awake H tx).readyAt c t ⊆
      ((growthTxPoint key hn Δ hΔ ΔF hΔF awake H κ tx).retain d).readyAt c t := by
  intro v hv
  simp only [EnvPoint.readyAt, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  rw [txPoint_eq] at hv
  refine ⟨?_, hv.2⟩
  change v ∉ (if κ ≤ d then {kv key hn 0 (by decide)} else ∅)
  split_ifs
  · exact hv.1
  · exact Finset.notMem_empty _

theorem growthPoint_eta {θ : ℚ} (hθ : 0 ≤ θ)
    (hroom : θ * (Fintype.card V : ℚ) < (Fintype.card V : ℚ) - 2)
    (hready : ∀ c t, Fintype.card V ≤
      ((txPoint key hn Δ hΔ ΔF hΔF awake H tx).readyAt c t).card + 2)
    (η c W a b : Time) :
    (growthTxPoint key hn Δ hΔ ΔF hΔF awake H κ tx).EtaSleepyOn θ η c W a b := by
  intro t _ _
  apply etaReadyAbove_of_card hθ hroom
  exact (hready c t).trans (Nat.add_le_add_right
    (Finset.card_le_card (growthPoint_ready_subset (tx := tx) key hn hΔ hΔF awake H κ c t _)) 2)

end Point

section Activity
variable (key : Fin (Fintype.card V) ≃ V) (hn : 3 ≤ Fintype.card V)
  {Δ : Time} (hΔ : 0 < Δ) {ΔF : Time} (hΔF : 0 < ΔF) (H κ : Time) {tx : Tx}

/-- The permanently honest selected proposer satisfies every fitting recurrence, including hold,
under any run PKI `key'` keeping key `1`. -/
theorem growthPoint_holds (F : ChainShapeFamily O Info) (K : Contract ProgressReq)
    (key' : Fin (Fintype.card V) ≃ V) (hk1 : key' ⟨1, by omega⟩ = key ⟨1, by omega⟩)
    (hf : ProgressFits K F) (cap : Capability) (i : K.Idx) (c s e : Time) :
    shapeHolds F (K.progress cap i) c s e
      (growthTxPoint key hn Δ hΔ ΔF hΔF allAwake H κ tx)
      (key', extremalSel F (growthTxPoint key hn Δ hΔ ΔF hΔF allAwake H κ tx).env) := by
  have hfit := hf cap i (pubOf (growthTxPoint key hn Δ hΔ ΔF hΔF allAwake H κ tx).env)
  cases hreq : K.progress cap i with
  | recur ρ =>
    rw [hreq] at hfit
    change ∀ s, (F _).skel.proposerSel s = .sized 1 at hfit
    apply patternRecurrence_of_all
    intro sl j _
    have hmem := extremalSel_proposer_mem F hfit (by omega) (sl + j)
    refine ⟨⟨⟨1, by omega⟩, (hmem _).mpr rfl⟩, fun k hk => ?_⟩
    have hk1' : k = ⟨1, by omega⟩ := Fin.ext ((hmem k).mp hk)
    subst hk1'
    change (growthTxPoint key hn Δ hΔ ΔF hΔF allAwake H κ tx).Ready _ (key' ⟨1, by omega⟩) _ ∧
      (growthTxPoint key hn Δ hΔ ΔF hΔF allAwake H κ tx).HonestAt (key' ⟨1, by omega⟩) _
    rw [hk1]
    exact ⟨⟨growthPoint_honest (tx := tx) key hn hΔ hΔF allAwake H κ (by decide) (by decide) _,
      fun _ _ _ => allAwake_apply _ _⟩,
      growthPoint_honest (tx := tx) key hn hΔ hΔF allAwake H κ (by decide) (by decide) _⟩
  | notReadyAtMost m =>
    intro t _ _ _
    have hr := growthPoint_ready_subset (tx := tx) key hn hΔ hΔF allAwake H κ c t t
    have hc := Finset.card_le_card hr
    have he : ((growthTxPoint key hn Δ hΔ ΔF hΔF allAwake H κ tx).retain t).readyAt c t =
        (growthTxPoint key hn Δ hΔ ΔF hΔF allAwake H κ tx).readyAt c t := by rfl
    rw [he] at hc
    have hm := m.pos
    exact (allAwake_readyAt (tx := tx) key hn hΔ hΔF H c t).trans
      (by omega)

/-- The source's pre-compromise read and its sole submission remain active at a later reader. -/
theorem growthPoint_active (c start D : Time) (hκ : 0 < κ) (hκΔ : κ < Δ) (hκH : κ ≤ H)
    (hH : max 0 start + Δ + D ≤ H) :
    GrowthActive c start D (growthTxPoint key hn Δ hΔ ΔF hΔF allAwake H κ tx) := by
  refine ⟨kv key hn 0 (by decide), kv key hn 1 (by decide), tx, 0, 0, κ, H,
    kv_ne key hn (by decide), le_rfl, le_rfl, hκ,
    by simpa only [growthPoint_eq, txPoint_eq, zero_add] using hκΔ, hκH, le_rfl, hH,
    ⟨?_, fun _ _ _ => allAwake_apply _ _⟩, allAwake_apply _ _, ?_, ?_, ?_, ?_,
    ⟨growthPoint_honest (tx := tx) key hn hΔ hΔF allAwake H κ (by decide) (by decide) _,
      fun _ _ _ => allAwake_apply _ _⟩,
    ⟨growthPoint_honest (tx := tx) key hn hΔ hΔF allAwake H κ (by decide) (by decide) _,
      fun _ _ _ => allAwake_apply _ _⟩⟩
  · simp only [EnvPoint.HonestAt, growthPoint_faulty, not_le.mpr hκ, ↓reduceIte,
      Finset.notMem_empty, not_false_eq_true]
  · simp only [growthPoint_eq, and_self, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
  · intro v t hx
    simp only [growthPoint_eq] at hx
    split_ifs at hx with h
    · exact h.1
    · exact False.elim (List.not_mem_nil hx)
  · simp only [growthPoint_faulty, not_le.mpr hκ, ↓reduceIte, Finset.notMem_empty,
      not_false_eq_true]
  · simp only [growthPoint_faulty, le_rfl, ↓reduceIte, Finset.mem_singleton]

/-- The same sole submission is an active liveness query. -/
theorem growthPoint_txLiveActive (c start D : Time) (hκ : 0 < κ)
    (hH : max 0 start + Δ + D ≤ H) :
    (growthTxPoint key hn Δ hΔ ΔF hΔF allAwake H κ tx).TxLiveActive c start D := by
  refine ⟨tx, 0, H, kv key hn 0 (by decide), kv key hn 1 (by decide), le_rfl,
    ?_, allAwake_apply _ _, ?_, kv_ne key hn (by decide), ?_, hH, le_rfl,
    growthPoint_honest (tx := tx) key hn hΔ hΔF allAwake H κ (by decide) (by decide) _,
    fun _ _ _ => allAwake_apply _ _⟩
  · simp only [EnvPoint.HonestAt, growthPoint_faulty, not_le.mpr hκ, ↓reduceIte,
      Finset.notMem_empty, not_false_eq_true]
  · simp only [growthPoint_eq, and_self, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
  · intro t
    have hne : kv key hn 1 (by decide) ≠ key ⟨0, by omega⟩ :=
      kv_ne key hn (hj' := by decide) (by decide)
    simp only [growthPoint_eq, hne, false_and,
      ↓reduceIte, List.not_mem_nil, not_false_eq_true]

end Activity

/-- Before the sole compromise selected support only increases; afterwards it
is the static witness's support. The bound holds at every retention time. -/
theorem growthPoint_committee_margin {tx : Tx} (key : Fin (Fintype.card V) ≃ V)
    (hn : 3 ≤ Fintype.card V) {Δ : Time} (hΔ : 0 < Δ) {ΔF : Time} (hΔF : 0 < ΔF)
    (awake : V → Time → Bool) (H κ : Time) (C : Finset V) (d : Time)
    {θ : ℚ} (hθ : 0 ≤ θ ∧ θ < 1)
    (h : θ * ((((txPoint key hn Δ hΔ ΔF hΔF awake H tx).retain d).awakeAt 0 ∩ C).card +
      ((txPoint key hn Δ hΔ ΔF hΔF awake H tx).faultyAt d ∩ C).card : ℚ) <
        (((txPoint key hn Δ hΔ ΔF hΔF awake H tx).retain d).awakeAt 0 ∩ C).card) :
    let p := growthTxPoint key hn Δ hΔ ΔF hΔF awake H κ tx
    θ * (((p.retain d).awakeAt 0 ∩ C).card + (p.faultyAt d ∩ C).card : ℚ) <
      ((p.retain d).awakeAt 0 ∩ C).card := by
  classical
  let p := growthTxPoint key hn Δ hΔ ΔF hΔF awake H κ tx
  let q := txPoint key hn Δ hΔ ΔF hΔF awake H tx
  have hf : p.faultyAt d ⊆ q.faultyAt d := by
    intro v hv
    change v ∈ (if κ ≤ d then {kv key hn 0 (by decide)} else ∅) at hv
    split_ifs at hv
    · simpa only [q, realPoint_faulty] using hv
    · exact False.elim (Finset.notMem_empty v hv)
  have ha : (q.retain d).awakeAt 0 ⊆ (p.retain d).awakeAt 0 := by
    intro v hv
    obtain ⟨hh, hw⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, fun hv => (Finset.mem_sdiff.mp hh).2 (hf hv)⟩, by
        simpa only [q, p, EnvPoint.retain, realPoint_env, growthTxPoint] using hw⟩
  have hfq : ((p.faultyAt d ∩ C).card : ℚ) ≤ (q.faultyAt d ∩ C).card := by
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter hf (Finset.Subset.refl _))
  have haq : (((q.retain d).awakeAt 0 ∩ C).card : ℚ) ≤
      ((p.retain d).awakeAt 0 ∩ C).card := by
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter ha (Finset.Subset.refl _))
  have hfm := mul_le_mul_of_nonneg_left hfq hθ.1
  have hrm := mul_nonneg (sub_nonneg.mpr hθ.2.le) (sub_nonneg.mpr haq)
  change θ * (((q.retain d).awakeAt 0 ∩ C).card + (q.faultyAt d ∩ C).card : ℚ) <
    ((q.retain d).awakeAt 0 ∩ C).card at h
  linarith only [h, hfm, hrm]

/-- A canonical growing run with transaction `tx`, at a run PKI `key'` and an admissible selection
`sel` at which the progress requirement holds and every selected committee is `C`, with active
progress and a later reader after the source compromise; the one fault is outside `C` or within
its sleepy and healthy margins. The run has the eager relay. -/
theorem growing_live_witness_at {tx : Tx} (F : ChainShapeFamily O Info) (K : Contract ProgressReq)
    (key : Fin (Fintype.card V) ≃ V) (hn : 3 ≤ Fintype.card V)
    (ha : K.params.Admissible) (hroom : K.params.Room (Fintype.card V))
    (cap : Capability) (i : K.Idx)
    (Δ ΔF g start progressStart : Time) (hΔ1 : 1 < Δ) (hΔF1 : 1 < ΔF)
    (H : Time) (hH : 1 ≤ H)
    (hHlive : max 0 start + Δ + (K.params.latency cap i : Time) * Δ ≤ H)
    (hHprog : max 0 progressStart +
      progLen F K cap i (⟨Δ, zero_lt_one.trans hΔ1, ΔF, zero_lt_one.trans hΔF1, allAwake⟩ : Env V)
        ≤ H)
    (key' : Fin (Fintype.card V) ≃ V)
    (sel : (protoOf (compiled F)
      (growthTxPoint key hn Δ (zero_lt_one.trans hΔ1) ΔF (zero_lt_one.trans hΔF1)
        allAwake H 1 tx).env).Role →
      Finset (Fin (Fintype.card V)))
    (hsel : (protoOf (compiled F)
      (growthTxPoint key hn Δ (zero_lt_one.trans hΔ1) ΔF (zero_lt_one.trans hΔF1)
        allAwake H 1 tx).env).SelAdmits sel)
    (C : Finset V) (hC : ∀ t, (shapeProgress F V).selected
      (growthTxPoint key hn Δ (zero_lt_one.trans hΔ1) ΔF (zero_lt_one.trans hΔF1)
        allAwake H 1 tx).env (key', sel) t = C)
    (hθC : kv key hn 0 (by decide) ∉ C ∨ K.params.θ * (C.card : ℚ) < C.card - 1)
    (hβC : kv key hn 0 (by decide) ∉ C ∨ 1 < K.params.βK * (C.card : ℚ))
    (hprog : ∀ c s e, shapeHolds F (K.progress cap i) c s e
      (growthTxPoint key hn Δ (zero_lt_one.trans hΔ1) ΔF (zero_lt_one.trans hΔF1)
        allAwake H 1 tx) (key', sel)) :
    ∃ rho : Model.Run (compiled F)
      (growthTxPoint key hn Δ (zero_lt_one.trans hΔ1) ΔF (zero_lt_one.trans hΔF1)
        allAwake H 1 tx).env,
      let r : (Sys F V).Run := ⟨_, rho⟩;
      rho.point = (growthTxPoint key hn Δ (zero_lt_one.trans hΔ1) ΔF (zero_lt_one.trans hΔF1)
        allAwake H 1 tx) ∧
      rho.key = key' ∧ rho.sel = sel ∧
      rho.relay = Model.eagerRelay rho.point.env rho.point.faultyAt rho.point.submit ∧ rho.Causal ∧
      (Sys F V).Valid r ∧ ¬ (Sys F V).Excuse r ∧
      ((Sys F V).pt r).env.ΔAC = Δ ∧ ((Sys F V).pt r).env.ΔFG = ΔF ∧
      CommLog.EagerFrom ((Sys F V).pt r) ((Sys F V).log r) g ∧
      ((Sys F V).pt r).SleepyOn K.params.θ ((Sys F V).cDur K r)
        ((Sys F V).aheadDur K r) 0 ((Sys F V).pt r).horizon ∧
      ((Sys F V).pt r).CommitteeSleepyOn ((shapeProgress F V).selected ((Sys F V).pt r).env
        ((shapeProgress F V).ext r)) K.params.θ 0 ((Sys F V).cDur K r)
        ((Sys F V).committeeAheadDur K r) 0 ((Sys F V).pt r).horizon ∧
      ((Sys F V).pt r).HealthyOn K.params.β g ((Sys F V).pt r).horizon ∧
      ((Sys F V).pt r).CommitteeHealthyOn ((shapeProgress F V).selected ((Sys F V).pt r).env
        ((shapeProgress F V).ext r)) K.params.βK (max g 0) ((Sys F V).pt r).horizon ∧
      (Sys F V).prog (shapeProgress F V) K cap i progressStart ((Sys F V).pt r).horizon r ∧
      ((Sys F V).pt r).TxLiveActive ((Sys F V).cDur K r) start ((Sys F V).lat K cap i r) ∧
      GrowthActive ((Sys F V).cDur K r) start ((Sys F V).lat K cap i r) ((Sys F V).pt r) ∧
      ProgressActive F K cap i progressStart r.2 := by
  have hΔ := zero_lt_one.trans hΔ1
  have hΔF := zero_lt_one.trans hΔF1
  let E : Env V := ⟨Δ, hΔ, ΔF, hΔF, allAwake⟩
  have hL := progLen_nonneg F K cap i E
  have hlat : 0 ≤ (K.params.latency cap i : Time) * Δ := mul_nonneg (by positivity) hΔ.le
  have h0 : 0 ≤ max 0 start := le_max_left _ _
  have hp0 : 0 ≤ max 0 progressStart := le_max_left _ _
  let p := growthTxPoint key hn Δ hΔ ΔF hΔF allAwake H 1 tx
  obtain ⟨hash, events, hv, hnc, he, hcau⟩ := real_run_eager key' F p
    (show 0 ≤ H from le_trans (by decide : (0 : Time) ≤ 1) hH) g sel hsel
  let rho := Model.Run.mk (F := compiled F) (E := p.env) p.faultyAt p.faultyAt_mono H
    events key' sel p.submit (Model.eagerRelay p.env p.faultyAt p.submit) hash
    (Model.stdIssue _ _) (Model.stdVerify _ _ sel)
  have hselEq : (shapeProgress F V).selected p.env (key', sel) = fun _ => C := funext hC
  refine ⟨rho, rfl, rfl, rfl, rfl, hcau, hv, hnc, rfl, rfl, Model.sysOf_eagerFrom rho he,
    ?_, ?_, ?_, ?_, hprog _ _ _,
    growthPoint_txLiveActive (tx := tx) key hn hΔ hΔF H 1 _ _ _ (by decide) ?_,
    growthPoint_active (tx := tx) key hn hΔ hΔF H 1 _ _ _ (by decide) hΔ1 hH ?_, ?_⟩
  · have hη := growthPoint_eta (tx := tx) key hn hΔ hΔF allAwake H 1 ha.θ_range.1 hroom.1
      (fun c t => (allAwake_readyAt (tx := tx) key hn hΔ hΔF H c t).trans (Nat.le_succ _))
      0 ((Sys F V).cDur K ⟨p.env, rho⟩) ((Sys F V).aheadDur K ⟨p.env, rho⟩) 0 H
    intro t ht hb
    exact (hη t ht hb).readyAbove ha.θ_range.1
  · change p.CommitteeSleepyOn ((shapeProgress F V).selected p.env (key', sel))
      K.params.θ 0 ((Sys F V).cDur K ⟨p.env, rho⟩) ((Sys F V).committeeAheadDur K ⟨p.env, rho⟩)
      0 H
    rw [hselEq]
    exact committee_of_constant_awake p _ K.params.θ 0 ((Sys F V).cDur K ⟨p.env, rho⟩)
      ((Sys F V).committeeAheadDur K ⟨p.env, rho⟩) ha.θ_range.1
      (mul_nonneg (by positivity) hΔ.le)
      (fun v t u => (allAwake_apply v t).trans (allAwake_apply v u).symm) fun d hC =>
        growthPoint_committee_margin (tx := tx) key hn hΔ hΔF allAwake H 1 _ d ha.θ_range
          (allAwake_committee_margin_of (tx := tx) key hn hΔ hΔF H ha.θ_range C hθC d hC)
  · refine ⟨?_, fun v t _ _ _ => allAwake_apply v t⟩
    change ((p.faultyAt H).card : ℚ) < K.params.β * Fintype.card V
    rw [growthPoint_faulty, ite_eq_left hH, Finset.card_singleton]
    exact one_lt_beta_mul_card ha.β_range.1 hroom.2.1
  · change p.CommitteeHealthyOn ((shapeProgress F V).selected p.env (key', sel))
      K.params.βK (max g 0) H
    rw [hselEq]
    exact committeeHealthy_of_fault_margin p _ _ ha.β_range.2 _ _
      (subset_of_eq (by rw [growthPoint_faulty, ite_eq_left hH])) hβC
  · exact hHlive
  · exact hHlive
  · change max progressStart 0 + progLen F K cap i E ≤ H
    rw [max_comm progressStart 0]
    exact hHprog

/-- A canonical growing run, with active progress and a later reader after the source compromise;
the run PKI keeps key `1` and moves the faulty key `0` out of the extremal committee unless that
committee misses at most one key (`exists_witness_key`), so the selected committees are sleepy
and healthy too. -/
theorem growing_live_witness (F : ChainShapeFamily O Info) (K : Contract ProgressReq)
    (key : Fin (Fintype.card V) ≃ V) (hn : 3 ≤ Fintype.card V)
    (ha : K.params.Admissible) (hroom : K.params.Room (Fintype.card V))
    (hf : ProgressFits K F) (cap : Capability) (i : K.Idx)
    (Δ ΔF g start progressStart : Time) (hΔ1 : 1 < Δ) (hΔF1 : 1 < ΔF) :
    ∃ r : (Sys F V).Run, (Sys F V).Valid r ∧ ¬ (Sys F V).Excuse r ∧
      ((Sys F V).pt r).env.ΔAC = Δ ∧ ((Sys F V).pt r).env.ΔFG = ΔF ∧
      CommLog.EagerFrom ((Sys F V).pt r) ((Sys F V).log r) g ∧
      ((Sys F V).pt r).SleepyOn K.params.θ ((Sys F V).cDur K r)
        ((Sys F V).aheadDur K r) 0 ((Sys F V).pt r).horizon ∧
      ((Sys F V).pt r).CommitteeSleepyOn ((shapeProgress F V).selected ((Sys F V).pt r).env
        ((shapeProgress F V).ext r)) K.params.θ 0 ((Sys F V).cDur K r)
        ((Sys F V).committeeAheadDur K r) 0 ((Sys F V).pt r).horizon ∧
      ((Sys F V).pt r).HealthyOn K.params.β g ((Sys F V).pt r).horizon ∧
      ((Sys F V).pt r).CommitteeHealthyOn ((shapeProgress F V).selected ((Sys F V).pt r).env
        ((shapeProgress F V).ext r)) K.params.βK (max g 0) ((Sys F V).pt r).horizon ∧
      (Sys F V).prog (shapeProgress F V) K cap i progressStart ((Sys F V).pt r).horizon r ∧
      ((Sys F V).pt r).TxLiveActive ((Sys F V).cDur K r) start ((Sys F V).lat K cap i r) ∧
      GrowthActive ((Sys F V).cDur K r) start ((Sys F V).lat K cap i r) ((Sys F V).pt r) ∧
      ProgressActive F K cap i progressStart r.2 := by
  have hΔ := zero_lt_one.trans hΔ1
  have hΔF := zero_lt_one.trans hΔF1
  let E : Env V := ⟨Δ, hΔ, ΔF, hΔF, allAwake⟩
  let H := max 0 start + max 0 progressStart + Δ + (K.params.latency cap i : Time) * Δ +
    progLen F K cap i E + 2
  have hL := progLen_nonneg F K cap i E
  have hlat : 0 ≤ (K.params.latency cap i : Time) * Δ := mul_nonneg (by positivity) hΔ.le
  have h0 : 0 ≤ max 0 start := le_max_left _ _
  have hp0 : 0 ≤ max 0 progressStart := le_max_left _ _
  obtain ⟨key', _, -, hk1, hgood⟩ := exists_witness_key key hn (extremalCommittee F E)
  obtain ⟨rho, -, -, -, -, -, h⟩ := growing_live_witness_at (tx := 42) F K key hn ha hroom cap i
    Δ ΔF g start progressStart hΔ1 hΔF1 H (by dsimp [H]; linarith) (by dsimp [H]; linarith)
    (by dsimp [H]; linarith) key' _ (extremalSel_admits F _) _
    (selected_of_duty F _ key' _ fun _ _ => rfl)
    (hgood.imp_right (theta_margin_of_large ha.θ_range.1 hroom.1 _))
    (hgood.imp_right (beta_margin_of_large ha.β_range.2 hroom.2.2 _))
    (growthPoint_holds (tx := 42) key hn _ _ H 1 F K key' hk1 hf cap i)
  exact ⟨_, h⟩

/-- An outage with transaction `tx`, a protected source compromised after arming and a surviving
reader, at a run PKI `key'` and an admissible selection `sel` whose every selected committee is
`C`, with a `θ` margin over the fault and the sleeper. The run has the eager relay. -/
theorem growing_outage_witness_at {tx : Tx} (F : ChainShapeFamily O Info) (K : Contract ProgressReq)
    (key : Fin (Fintype.card V) ≃ V) (hn : 3 ≤ Fintype.card V)
    (ha : K.params.Admissible) (hroom : K.params.Room (Fintype.card V))
    (Δ ΔF : Time) (k : Nat)
    (hΔ1 : 1 < Δ) (hΔF1 : 1 < ΔF)
    (key' : Fin (Fintype.card V) ≃ V)
    (sel : (protoOf (compiled F) (⟨Δ, zero_lt_one.trans hΔ1, ΔF, zero_lt_one.trans hΔF1,
      asleepAlways (kv key hn 2 (by decide))⟩ : Env V)).Role → Finset (Fin (Fintype.card V)))
    (hsel : (protoOf (compiled F) (⟨Δ, zero_lt_one.trans hΔ1, ΔF, zero_lt_one.trans hΔF1,
      asleepAlways (kv key hn 2 (by decide))⟩ : Env V)).SelAdmits sel)
    (C : Finset V)
    (hselected : ∀ t, (shapeProgress F V).selected (⟨Δ, zero_lt_one.trans hΔ1, ΔF,
      zero_lt_one.trans hΔF1, asleepAlways (kv key hn 2 (by decide))⟩ : Env V) (key', sel) t = C)
    (hmarg : ∀ H d, C.Nonempty →
      let p := (txPoint key hn Δ (zero_lt_one.trans hΔ1) ΔF (zero_lt_one.trans hΔF1)
        (asleepAlways (kv key hn 2 (by decide))) H tx)
      K.params.θ * (((p.retain d).awakeAt 0 ∩ C).card + (p.faultyAt d ∩ C).card : ℚ) <
        ((p.retain d).awakeAt 0 ∩ C).card) :
    ∃ r T b₀ b₁ u κ, (∃ H, r.2.point =
      growthTxPoint key hn Δ (zero_lt_one.trans hΔ1) ΔF (zero_lt_one.trans hΔF1)
        (asleepAlways (kv key hn 2 (by decide))) H κ tx) ∧
      r.2.key = key' ∧
      r.2.relay = Model.eagerRelay r.2.point.env r.2.point.faultyAt r.2.point.submit ∧ r.2.Causal ∧
      (Sys F V).Valid r ∧ ¬ (Sys F V).Excuse r ∧
      ((Sys F V).pt r).env.ΔAC = Δ ∧ ((Sys F V).pt r).env.ΔFG = ΔF ∧
      (Sys F V).Outage (shapeProgress F V).toExternal K T b₀ b₁ r ∧
      OutageActive ((Sys F V).cDur K r) ((K.params.recovery : Time) * Δ) T b₀ b₁
        ((Sys F V).pt r) ∧ (k : Time) * Δ ≤ T ∧
      ((Sys F V).pt r).Ready ((Sys F V).cDur K r) u T ∧ T < κ ∧
      u ∈ ((Sys F V).pt r).faultyAt κ ∧ ∃ w t, (Sys F V).recoveryAt K b₁ r ≤ t ∧
        t ≤ ((Sys F V).pt r).horizon ∧ κ ≤ t ∧
        ((Sys F V).pt r).Ready ((Sys F V).cDur K r) w t := by
  have hΔ := zero_lt_one.trans hΔ1
  have hΔF := zero_lt_one.trans hΔF1
  let T := (k : Time) * Δ
  let κ := T + 1
  let b₀ := T + (K.params.lag : Time) * Δ + Δ
  let b₁ := b₀ + Δ
  let H := b₁ + (K.params.recovery : Time) * Δ
  have hT : 0 ≤ T := mul_nonneg (by positivity) hΔ.le
  have hl : (0 : Time) ≤ (K.params.lag : Time) * Δ := mul_nonneg (by positivity) hΔ.le
  have hr : (0 : Time) ≤ (K.params.recovery : Time) * Δ := mul_nonneg (by positivity) hΔ.le
  have hκH : κ ≤ H := by dsimp [H]; linarith
  have hH0 : 0 ≤ H := by dsimp [H, b₁, b₀]; linarith
  let awake := asleepAlways (kv key hn 2 (by decide))
  let p := growthTxPoint key hn Δ hΔ ΔF hΔF awake H κ tx
  obtain ⟨hash, events, hv, hnc, he, hcau⟩ := real_run_eager key' F p hH0 0 sel hsel
  let rho := Model.Run.mk (F := compiled F) (E := p.env) p.faultyAt p.faultyAt_mono H
    events key' sel p.submit (Model.eagerRelay p.env p.faultyAt p.submit) hash
    (Model.stdIssue _ _) (Model.stdVerify _ _ sel)
  let r : (Sys F V).Run := ⟨p.env, rho⟩
  have haw (j : Nat) (hj : j < 3) (hj2 : j ≠ 2) (t : Time) :
      awake (kv key hn j hj) t = true := by
    simp only [awake, asleepAlways_apply, Bool.not_eq_true', decide_eq_false_iff_not]
    exact kv_ne key hn hj2
  have hready1 (t : Time) : p.Ready ((Sys F V).cDur K r) (kv key hn 1 (by decide)) t :=
    ⟨growthPoint_honest (tx := tx) key hn hΔ hΔF awake H κ (by decide) (by decide) t,
      fun u _ _ => haw 1 (by decide) (by decide) u⟩
  have hready0 : p.Ready ((Sys F V).cDur K r) (kv key hn 0 (by decide)) T := by
    refine ⟨?_, fun u _ _ => haw 0 (by decide) (by decide) u⟩
    change kv key hn 0 (by decide) ∉ (growthTxPoint key hn Δ hΔ ΔF hΔF awake H κ tx).faultyAt T
    rw [growthPoint_faulty, ite_eq_right (show ¬ κ ≤ T by change ¬ T + 1 ≤ T; linarith)]
    exact Finset.notMem_empty _
  have hcomm := committee_of_constant_awake p C K.params.θ
    ((K.params.η : Time) * Δ) (max ((Sys F V).cDur K r) ((K.params.η : Time) * Δ - 1))
    ((Sys F V).committeeAheadDur K r)
    ha.θ_range.1 (le_max_of_le_left (mul_nonneg (by positivity) hΔ.le))
    (by intro v t u; simp only [p, growthTxPoint, awake, asleepAlways_apply])
    (fun d hC => growthPoint_committee_margin (tx := tx) key hn hΔ hΔF awake H κ C d ha.θ_range
      (hmarg H d hC))
  have hselEq : (shapeProgress F V).selected p.env (key', sel) = fun _ => C := funext hselected
  have hse := Model.sysOf_eagerFrom (O := O) rho he
  refine ⟨r, T, b₀, b₁, kv key hn 0 (by decide), κ, ⟨H, rfl⟩, rfl, rfl, hcau, hv, hnc, rfl, rfl,
    ⟨⟨hT, ?_, ?_, ?_⟩, ⟨?_, hse.psync (by dsimp [b₁, b₀]; linarith) hΔ1 hΔF1⟩,
      growthPoint_eta (tx := tx) key hn hΔ hΔF awake H κ ha.θ_range.1 hroom.1
        (asleepAlways_readyAt (tx := tx) key hn hΔ hΔF H) _ _ _ _ _, fun δ _ _ => ?_⟩,
    ⟨hT, ?_, le_rfl, ⟨_, hready0⟩,
      ⟨kv key hn 2 (by decide), b₀, le_rfl, by dsimp [b₁]; linarith,
        growthPoint_honest (tx := tx) key hn hΔ hΔF awake H κ (j := 2) (by decide) (by decide) _,
        ?_⟩,
      ⟨_, H, le_rfl, le_rfl, hready1 H⟩⟩,
    le_rfl, hready0, by change T < T + 1; linarith, ?_, _, H, le_rfl, le_rfl, hκH, hready1 H⟩
  · change T + (K.params.lag : Time) * Δ ≤ b₀
    dsimp [b₀]; linarith
  · dsimp [b₁]; linarith
  · have hb : (1 : Time) ≤ (K.params.budget : Time) := by exact_mod_cast ha.budget_pos
    change b₁ ≤ b₀ + (K.params.budget : Time) * Δ
    dsimp [b₁]; linarith [mul_le_mul_of_nonneg_right hb hΔ.le]
  · exact (Model.sysOf_delivers_iff (O := O) rho _ _ _).mpr
      (he.syncUntil (Model.Run.log_sendsFromZero rho hv) le_rfl hΔ1 hΔF1 b₀)
  · change p.CommitteeSleepyOn
      (fun t => (shapeProgress F V).selected p.env (key', sel) (max 0 (t - δ))) K.params.θ
      ((K.params.η : Time) * Δ) (max ((Sys F V).cDur K r) ((K.params.η : Time) * Δ - 1))
      ((Sys F V).committeeAheadDur K r) 0 H
    rw [hselEq]
    exact hcomm
  · dsimp [b₀]; linarith
  · change asleepAlways (kv key hn 2 (by decide)) (kv key hn 2 (by decide)) b₀ = false
    simp only [asleepAlways_apply, decide_true, Bool.not_true]
  · change kv key hn 0 (by decide) ∈ (growthTxPoint key hn Δ hΔ ΔF hΔF awake H κ tx).faultyAt κ
    simp only [growthPoint_faulty, le_rfl, ↓reduceIte, Finset.mem_singleton]

/-- An outage with a protected source compromised after arming and a surviving reader. -/
theorem growing_outage_witness (F : ChainShapeFamily O Info) (K : Contract ProgressReq)
    (key : Fin (Fintype.card V) ≃ V) (hn : 3 ≤ Fintype.card V)
    (ha : K.params.Admissible) (hroom : K.params.Room (Fintype.card V))
    (Δ ΔF : Time) (k : Nat)
    (hΔ1 : 1 < Δ) (hΔF1 : 1 < ΔF) :
    ∃ r T b₀ b₁ u κ, (Sys F V).Valid r ∧ ¬ (Sys F V).Excuse r ∧
      ((Sys F V).pt r).env.ΔAC = Δ ∧ ((Sys F V).pt r).env.ΔFG = ΔF ∧
      (Sys F V).Outage (shapeProgress F V).toExternal K T b₀ b₁ r ∧
      OutageActive ((Sys F V).cDur K r) ((K.params.recovery : Time) * Δ) T b₀ b₁
        ((Sys F V).pt r) ∧ (k : Time) * Δ ≤ T ∧
      ((Sys F V).pt r).Ready ((Sys F V).cDur K r) u T ∧ T < κ ∧
      u ∈ ((Sys F V).pt r).faultyAt κ ∧ ∃ w t, (Sys F V).recoveryAt K b₁ r ≤ t ∧
        t ≤ ((Sys F V).pt r).horizon ∧ κ ≤ t ∧
        ((Sys F V).pt r).Ready ((Sys F V).cDur K r) w t := by
  obtain ⟨key', sel, C, hsel, hselected, hgood⟩ := exists_outage_selection F
    (⟨Δ, zero_lt_one.trans hΔ1, ΔF, zero_lt_one.trans hΔF1,
      asleepAlways (kv key hn 2 (by decide))⟩ : Env V) key hn
  obtain ⟨r, T, b₀, b₁, u, κ, -, -, -, -, h⟩ := growing_outage_witness_at (tx := 42) F K key hn ha
    hroom Δ ΔF k hΔ1 hΔF1 key' sel hsel C hselected
    (fun H => asleepAlways_committee_margin key hn _ _ H ha.θ_range hroom.1 C hgood)
  exact ⟨r, T, b₀, b₁, u, κ, h⟩

end Consensus.Shape
end
