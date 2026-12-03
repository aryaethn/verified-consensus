module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Correct
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Adequate
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.Lemmas.Model.Adequate
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Lemmas.Problem.Facts.Network
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.EpbsGoldilocks.Correct

open Blocks Model

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

theorem recurrence_of_ready (p : EnvPoint V)
    (key : Fin (Fintype.card V) ≃ V) (sel : Role → Finset (Fin (Fintype.card V)))
    (k : Fin (Fintype.card V)) (hs : ∀ s, sel (.proposer s) = {k})
    (honest : ∀ t, p.HonestAt (key k) t) (awake : ∀ t, p.env.awake (key k) t = true)
    (cap : Capability) (i : (epbsContract ep).Idx) (c a z : Time) :
    (epbsProgress ep V).holds ((epbsContract ep).progress cap i) c a z p (key, sel) := by
  change PatternRecurrence p key (fun s => sel (.proposer s))
    ⟨4 * p.env.ΔAC, Int.mul_pos (by decide) p.env.ΔAC_pos⟩
    {gap := i, hold := 1, pattern := if cap = .final then
      ⟨[0, ep.fgSlots, 2 * ep.fgSlots, 3 * ep.fgSlots], List.cons_ne_nil _ _⟩
      else Pattern.single} c a z
  apply patternRecurrence_of_all
  intro s j _
  unfold HonestReadyIn
  simp only [hs]
  refine ⟨Finset.singleton_nonempty _, fun l hl => ?_⟩
  obtain rfl := Finset.mem_singleton.mp hl
  exact ⟨⟨honest _, fun u _ _ => awake u⟩, honest _⟩

/-- Choose the same committee at every C1 observation and a permanently ready proposer.
Outside C1 observations the model measures the full roster, not the C1 seats. -/
theorem witness_selection (E : Env V) (C : Finset (Fin (Fintype.card V)))
    (hC : C.card = min ep.headSeats (Fintype.card V)) (k : Fin (Fintype.card V)) :
    ∃ sel : Role → Finset (Fin (Fintype.card V)),
      (protoOf (epbsFamily ep) E).SelAdmits sel ∧
      (∀ s, sel (.proposer s) = {k}) ∧ ∀ (key : Fin (Fintype.card V) ≃ V) t,
        (epbsProgress ep V).selected E (key, sel) t =
          if t % (4 * E.ΔAC) = E.ΔAC then C.map key.toEmbedding else Finset.univ := by
  obtain ⟨T, hT⟩ := SelSpec.admits_exists (.sized ep.ptcSeats : SelSpec (Fintype.card V))
  let sel : Role → Finset (Fin (Fintype.card V))
    | .c1 _ => C
    | .ptc _ => T
    | .proposer _ => {k}
    | _ => Finset.univ
  refine ⟨sel, ?_, fun _ => rfl, ?_⟩
  · intro r
    change (selection ep _ r).Admits (sel r)
    cases r
    · exact hC
    · exact hT
    · change ({k} : Finset _).card = min 1 (Fintype.card V)
      rw [Finset.card_singleton, min_eq_left (by have := k.isLt; omega)]
    all_goals rfl
  · intro key t
    change (sysExternal epbsSchema (epbsFamily ep) V).selected E (key, sel) t = _
    simp only [sysExternal]
    have hrole : (protoOf (epbsFamily ep) E).participationRole t =
        if t % (4 * E.ΔAC) = E.ΔAC then some (Role.c1 (t / (4 * E.ΔAC)).toNat) else none := by
      rfl
    rw [hrole]
    split_ifs <;> rfl

omit [DecidableEq V] in
/-- Put as many of the always-awake, never-faulty validators in C1 as possible:
small committees are entirely good; large ones contain every good validator. -/
theorem exists_preferred_committee (G : Finset V) (m : Nat) (hm : m ≤ Fintype.card V) :
    ∃ C : Finset V, C.card = m ∧ (C ⊆ G ∨ G ⊆ C) := by
  classical
  by_cases h : m ≤ G.card
  · obtain ⟨C, hCG, hc⟩ := Finset.exists_subset_card_eq h
    exact ⟨C, hc, Or.inl hCG⟩
  · have hsize : m - G.card ≤ (Finset.univ \ G).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ G), Finset.card_univ]
      omega
    obtain ⟨D, hD, hc⟩ := Finset.exists_subset_card_eq hsize
    refine ⟨G ∪ D, ?_, Or.inr Finset.subset_union_left⟩
    have hd : Disjoint G D := Finset.disjoint_left.mpr fun x hx hxD =>
      (Finset.mem_sdiff.mp (hD hxD)).2 hx
    rw [Finset.card_union_of_disjoint hd, hc]
    omega

omit [Fintype V] [DecidableEq V] in
private theorem willing_ready {p : EnvPoint V} {v : V} {c t : Time}
    (hh : p.HonestAt v t) (ha : ∀ u, p.env.awake v u = true) : p.Ready c v t :=
  ⟨hh, fun u _ _ => ha u⟩

/-- For a time-independent awake profile, the η look-back introduces no
additional honest opponent beyond the validators already ready. -/
theorem constant_awakePoint_committee (p : EnvPoint V) (K : Time → Finset V) {η c W a b : Time}
    (ha : ∀ v t t', p.env.awake v t = p.env.awake v t')
    (h : ∀ t d, (K t).Nonempty →
      ((p.faultyAt d ∩ K t).card : ℚ) < ((p.retain d).readyAt c t ∩ K t).card) :
    p.CommitteeSleepyOn K (1 / 2) η c W a b := by
  classical
  intro t _ _ hK
  let d := p.lookAhead W t
  let q := p.retain d
  have hr : ((q.faultyAt t ∩ K t).card : ℚ) < ((q.readyAt c t ∩ K t).card : ℚ) := h t d hK
  have hcover : q.awakeIn (max 0 (t - η)) t ⊆ q.readyAt c t := by
    intro v hv
    simp only [EnvPoint.awakeIn, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨u, _, _, hh, hw⟩ := hv
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, willing_ready hh fun x => (ha v x u).trans hw⟩
  have hd : Disjoint (q.readyAt c t) (q.faultyAt t) := Finset.disjoint_left.mpr (by
    intro v hv hf
    exact (Finset.mem_filter.mp hv).2.1 hf)
  have he : ((q.readyAt c t ∪ q.awakeIn (max 0 (t - η)) t ∪ q.faultyAt t) ∩ K t).card =
        (q.readyAt c t ∩ K t).card + (q.faultyAt t ∩ K t).card := by
    rw [Finset.union_eq_left.mpr hcover, Finset.union_inter_distrib_right,
      Finset.card_union_of_disjoint (hd.mono Finset.inter_subset_left Finset.inter_subset_left)]
  change (if η ≤ 0 then
    (1 / 2 : ℚ) * (((q.readyAt c t ∩ K t).card + (q.faultyAt t ∩ K t).card : Nat) : ℚ) <
      ((q.readyAt c t ∩ K t).card : ℚ)
    else (1 / 2 : ℚ) *
      (((q.readyAt c t ∪ q.awakeIn (max 0 (t - η)) t ∪ q.faultyAt t) ∩ K t).card : ℚ) <
      ((q.readyAt c t ∩ K t).card : ℚ))
  split_ifs
  · push_cast
    linarith only [hr]
  · rw [he]
    push_cast
    linarith only [hr]

/-- Positive stable support beats at most one possible fault, for both the
preferred C1 committee and the full roster (take `C = univ`). -/
theorem preferred_committee_margin (p : EnvPoint V) (G C : Finset V)
    {d : Time} (hg : 2 ≤ G.card) (hc : C ⊆ G ∨ G ⊆ C) (hne : C.Nonempty)
    (hready : ∀ v ∈ G, p.HonestAt v d ∧ ∀ u, p.env.awake v u = true)
    (hf : (p.faultyAt d).card ≤ 1) (c t : Time) :
    ((p.faultyAt d ∩ C).card : ℚ) < ((p.retain d).readyAt c t ∩ C).card := by
  classical
  have hr : G ⊆ (p.retain d).readyAt c t := by
    intro v hv
    obtain ⟨hh, ha⟩ := hready v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, willing_ready hh ha⟩
  have hm : (p.faultyAt d ∩ C).card < ((p.retain d).readyAt c t ∩ C).card := by
    rcases hc with hCG | hGC
    · have hft : p.faultyAt d ∩ C = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨hf, hcv⟩ := Finset.mem_inter.mp hv
        exact (hready v (hCG hcv)).1 hf
      rw [hft, Finset.card_empty]
      obtain ⟨v, hv⟩ := hne
      exact Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hr (hCG hv), hv⟩⟩
    · have h₁ := Finset.card_le_card (Finset.inter_subset_left (s₁ := p.faultyAt d) (s₂ := C))
      have h₂ := Finset.card_le_card (s := G) (t := (p.retain d).readyAt c t ∩ C)
        (fun _ hx => Finset.mem_inter.mpr ⟨hr hx, hGC hx⟩)
      omega
  exact_mod_cast hm

private theorem select_for_ready (p : EnvPoint V) (G : Finset V) {w : V}
    (hw : w ∈ G) (hg : 2 ≤ G.card)
    (hready : ∀ v ∈ G, (∀ t, p.HonestAt v t) ∧ ∀ t, p.env.awake v t = true)
    (hf : ∀ d, (p.faultyAt d).card ≤ 1) :
    ∃ x : (epbsProgress ep V).Ext p.env, (epbsProgress ep V).Admits p.env x ∧
      (∀ cap i c a z, (epbsProgress ep V).holds ((epbsContract ep).progress cap i) c a z p x) ∧
      ∀ t d c atTime, let C := (epbsProgress ep V).selected p.env x atTime
        C.Nonempty → ((p.faultyAt d ∩ C).card : ℚ) < ((p.retain d).readyAt c t ∩ C).card := by
  classical
  let key : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  obtain ⟨C, hC, hGC⟩ := exists_preferred_committee G (min ep.headSeats (Fintype.card V))
    (min_le_right ..)
  let D := C.map key.symm.toEmbedding
  have hD : D.card = min ep.headSeats (Fintype.card V) := by simpa [D] using hC
  have hmap : D.map key.toEmbedding = C := by
    ext v
    simp [D]
  obtain ⟨sel, hs, hprop, hsel⟩ := witness_selection (ep := ep) p.env D hD (key.symm w)
  obtain ⟨hh, ha⟩ := hready w hw
  have hhk : ∀ t, p.HonestAt (key (key.symm w)) t := by simpa only [Equiv.apply_symm_apply] using hh
  have hak : ∀ t, p.env.awake (key (key.symm w)) t = true := by
    simpa only [Equiv.apply_symm_apply] using ha
  refine ⟨(key, sel), hs,
    fun cap i c a z => recurrence_of_ready p key sel _ hprop hhk hak cap i c a z, ?_⟩
  intro t d c atTime
  dsimp only
  rw [hsel, hmap]
  split
  · intro hn
    exact preferred_committee_margin p G C hg hGC hn
      (fun v hv => ⟨(hready v hv).1 d, (hready v hv).2⟩) (hf d) c t
  · intro hn
    exact preferred_committee_margin p G Finset.univ hg (Or.inr (Finset.subset_univ _)) hn
      (fun v hv => ⟨(hready v hv).1 d, (hready v hv).2⟩) (hf d) c t

omit [DecidableEq V] in
private theorem ready_above_of_margin (p : EnvPoint V) {d c t : Time}
    (h : ((p.faultyAt d).card : ℚ) < ((p.retain d).readyAt c t).card) :
    (p.retain d).ReadyAbove (1 / 2) c t := by
  change (1 / 2 : ℚ) * (((p.retain d).readyAt c t).card + (p.faultyAt d).card) <
    ((p.retain d).readyAt c t).card
  linarith only [h]

private theorem cover_sleepy (hA : Adequate ep V) (p : EnvPoint V) (h0 : 0 ≤ p.horizon)
    (G : Finset V) {w : V} (hw : w ∈ G) (hg : 2 ≤ G.card)
    (hready : ∀ v ∈ G, (∀ t, p.HonestAt v t) ∧ ∀ t, p.env.awake v t = true)
    (hf : ∀ d, (p.faultyAt d).card ≤ 1)
    (ha : ∀ v t t', p.env.awake v t = p.env.awake v t')
    (hΔ : 1 < p.env.ΔAC) (hΔF : 1 < p.env.ΔFG)
    (cap : Capability) (i : (epbsContract ep).Idx)
    (hl : p.TxLiveActive ((epbsContract ep).params.catchUp * p.env.ΔAC) 0
      ((epbsContract ep).params.latency cap i * p.env.ΔAC)) :
    ∃ r : (system ep V).Run, (system ep V).Valid r ∧ ¬ (system ep V).Excuse r ∧
      (system ep V).pt r = p ∧
      (system ep V).SleepyLive (progress ep V) (epbsContract ep) cap i r := by
  classical
  obtain ⟨x, hx, hp, hm⟩ := select_for_ready (ep := ep) p G hw hg hready hf
  obtain ⟨r, hv, hn, ht, he, hprog, hsel⟩ :=
    (show (system ep V).Adequate (progress ep V) from hA).covers p h0 x hx 0
  refine ⟨r, hv, hn, ht, ?_⟩
  have hsync := he.psync le_rfl (by rwa [ht]) (by rwa [ht])
  constructor
  · refine ⟨hsync, ?_, ?_⟩
    · rw [System.cDur, System.aheadDur, ht]
      intro t _ _
      apply ready_above_of_margin
      rw [← Finset.inter_univ (p.faultyAt _), ← Finset.inter_univ ((p.retain _).readyAt _ _)]
      exact preferred_committee_margin p G Finset.univ hg (Or.inr (Finset.subset_univ _))
        ⟨w, Finset.mem_univ _⟩ (fun v hv => ⟨(hready v hv).1 _, (hready v hv).2⟩) (hf _) _ t
    · rw [System.cDur, System.committeeAheadDur, funext hsel, ht]
      exact constant_awakePoint_committee p _ ha (fun t d hn => hm t d _ t hn)
  · refine ⟨?_, ?_⟩
    · unfold System.prog
      apply hprog
      exact hp cap i _ _ _
    · rwa [System.cDur, System.lat, ht]

private def witnessPoint (E : Env V) (f src : V) (κ : Option Time) (H : Time) : EnvPoint V :=
  ⟨E, (match κ with | none => fun _ => {f} | some a => fun t => if a ≤ t then {f} else ∅), by
    cases κ with
    | none => exact monotone_const
    | some a =>
      intro t u htu
      by_cases h : a ≤ t
      · simp [h, h.trans htu]
      · simp [h], H, fun v t => if v = src ∧ t = 0 then [42] else []⟩

omit [Fintype V] in
private theorem point_fault_card (E : Env V) (f src : V) (κ : Option Time) (H d : Time) :
    ((witnessPoint E f src κ H).faultyAt d).card ≤ 1 := by
  cases κ <;> simp only [witnessPoint, Finset.card_singleton, le_refl]
  split <;> simp

omit [Fintype V] in
private theorem point_honest (E : Env V) {f v : V} (src : V) (κ : Option Time) (H t : Time)
    (h : v ≠ f) :
    (witnessPoint E f src κ H).HonestAt v t := by
  cases κ <;>
    simp only [EnvPoint.HonestAt, witnessPoint, Finset.mem_singleton, h, not_false_eq_true]
  split <;> simp [h]

omit [Fintype V] in
private theorem point_txLive (E : Env V) (f src w : V) (κ : Option Time) (H c start D : Time)
    (hsrc : (witnessPoint E f src κ H).HonestAt src 0) (hsrcA : E.awake src 0 = true)
    (hw : w ≠ src) (hr : (witnessPoint E f src κ H).Ready c w H)
    (hH : max 0 start + E.ΔAC + D ≤ H) :
    (witnessPoint E f src κ H).TxLiveActive c start D := by
  refine ⟨42, 0, H, src, w, le_rfl, hsrc, hsrcA, ?_, hw, ?_, hH, le_rfl, hr⟩
  · simp [witnessPoint]
  · intro t
    simp [witnessPoint, hw]

omit [DecidableEq V] in
private theorem room_population (hr : (epbsContract ep).params.Room (Fintype.card V)) :
    5 ≤ Fintype.card V := by
  have h : (1 / 2 : ℚ) * Fintype.card V < (Fintype.card V : ℚ) - 2 := hr.1
  have h' : (4 : ℚ) < Fintype.card V := by linarith only [h]
  exact_mod_cast h'

private theorem static_witness (E : Env V) (f src : V) {H : Time}
    (hsrc : src ≠ f) (r : (system ep V).Run) (hp : (system ep V).pt r = witnessPoint E f src none H)
    (hv : (system ep V).Valid r) (hn : ¬ (system ep V).Excuse r) :
    (system ep V).WitnessAt E.ΔAC E.ΔFG r := by
  refine ⟨⟨hv, hn, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hp]; exact fun _ => rfl
  · rw [hp]; exact Finset.singleton_nonempty f
  · rw [hp]; exact ⟨src, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa [witnessPoint]⟩⟩
  · rw [hp]; rfl
  · rw [hp]; rfl

private theorem sleepy_static (hA : Adequate ep V) (f u w : V) (huf : u ≠ f) (hwf : w ≠ f)
    (huw : u ≠ w) (cap : Capability) (i : (epbsContract ep).Idx) (Δ ΔF : Time)
    (hΔ : 1 < Δ) (hΔF : 1 < ΔF) :
    ∃ r, (system ep V).WitnessAt Δ ΔF r ∧
      (system ep V).SleepyLive (progress ep V) (epbsContract ep) cap i r ∧
      ((system ep V).pt r).AwakeAtMost 2 := by
  let G : Finset V := {u, w}
  have hΔ0 := zero_lt_one.trans hΔ
  let E : Env V := ⟨Δ, hΔ0, ΔF, zero_lt_one.trans hΔF, fun v _ => decide (v ∈ G)⟩
  let D : Time := (epbsContract ep).params.latency cap i * Δ
  let H := Δ + D
  let p := witnessPoint E f u none H
  have hu : u ∈ G := Finset.mem_insert_self ..
  have hw : w ∈ G := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hcard : G.card = 2 := by simp [G, huw]
  have hgood : ∀ v ∈ G, (∀ t, p.HonestAt v t) ∧ ∀ t, p.env.awake v t = true := by
    intro v hv
    refine ⟨fun t => point_honest E u none H t ?_, fun _ => decide_eq_true hv⟩
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact huf
    · obtain rfl := Finset.mem_singleton.mp hv
      exact hwf
  have hD : 0 ≤ D := mul_nonneg (by positivity) hΔ0.le
  have hL : p.TxLiveActive ((epbsContract ep).params.catchUp * Δ) 0 D :=
    point_txLive E f u w none H _ 0 D ((hgood u hu).1 0) ((hgood u hu).2 0) huw.symm
      (willing_ready ((hgood w hw).1 H) (hgood w hw).2) (by simp [H, E])
  obtain ⟨r, hv, hn, hp, hl⟩ := cover_sleepy hA p (add_nonneg hΔ0.le hD)
    G hw hcard.ge hgood (point_fault_card E f u none H) (fun _ _ _ => rfl) hΔ hΔF cap i hL
  refine ⟨r, static_witness E f u huf r hp hv hn, hl, ?_⟩
  rw [hp]
  intro t _ _
  rw [← hcard]
  apply Finset.card_le_card
  intro v hv
  exact of_decide_eq_true (Finset.mem_filter.mp hv).2

private theorem cover_healthy (hA : Adequate ep V) (p : EnvPoint V) (h0 : 0 ≤ p.horizon)
    (G : Finset V) {w : V} (hw : w ∈ G) (hg : 2 ≤ G.card)
    (hready : ∀ v ∈ G, (∀ t, p.HonestAt v t) ∧ ∀ t, p.env.awake v t = true)
    (hf : ∀ d, (p.faultyAt d).card ≤ 1) (ha : ∀ v t, p.env.awake v t = true)
    (hN : 5 ≤ Fintype.card V) (hΔ : 1 < p.env.ΔAC) (hΔF : 1 < p.env.ΔFG)
    (cap : Capability) (i : (epbsContract ep).Idx) (g : Time)
    (hF : p.env.ΔFG ≤ (epbsContract ep).params.fgDelay * p.env.ΔAC)
    (hl : p.TxLiveActive ((epbsContract ep).params.catchUp * p.env.ΔAC)
      (max g 0 + (epbsContract ep).params.heal cap i * p.env.ΔAC)
      ((epbsContract ep).params.latency cap i * p.env.ΔAC)) :
    ∃ r : (system ep V).Run, (system ep V).Valid r ∧ ¬ (system ep V).Excuse r ∧
      (system ep V).pt r = p ∧
      (system ep V).HealthyLive (progress ep V) (epbsContract ep) cap i g r := by
  classical
  obtain ⟨x, hx, hp, hm⟩ := select_for_ready (ep := ep) p G hw hg hready hf
  obtain ⟨r, hv, hn, ht, he, hprog, hsel⟩ :=
    (show (system ep V).Adequate (progress ep V) from hA).covers p h0 x hx g
  refine ⟨r, hv, hn, ht, he, ⟨he.psync le_rfl (by rwa [ht]) (by rwa [ht]), ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [ht]
    have hf' : ((p.faultyAt p.horizon).card : ℚ) ≤ 1 := by exact_mod_cast hf p.horizon
    have hN' : (5 : ℚ) ≤ Fintype.card V := by exact_mod_cast hN
    refine ⟨?_, fun v t _ _ _ => ha v t⟩
    change ((p.faultyAt p.horizon).card : ℚ) < (1 / 3) * Fintype.card V
    linarith only [hf', hN']
  · rwa [ht]
  · rw [funext hsel, ht]
    intro t _ _ hne
    let C := (epbsProgress ep V).selected p.env x t
    let F := p.faultyAt p.horizon
    let R := (p.retain p.horizon).readyAt 0 t
    have hmr : ((F ∩ C).card : ℚ) < (R ∩ C).card := hm t p.horizon 0 t hne
    have hd : Disjoint (F ∩ C) (R ∩ C) := Finset.disjoint_left.mpr fun v hf hv =>
      (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2.1 (Finset.mem_inter.mp hf).1
    have hsub : (F ∩ C) ∪ (R ∩ C) ⊆ C :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd] at hcard
    have hcard' : ((F ∩ C).card : ℚ) + (R ∩ C).card ≤ C.card := by exact_mod_cast hcard
    change ((F ∩ C).card : ℚ) < (1 / 2) * C.card
    linarith only [hmr, hcard']
  · exact hprog _ _ _ _ (hp cap i _ _ _)
  · rwa [System.cDur, System.heal, System.lat, ht]

omit [Fintype V] in
private theorem pair_ready (E : Env V) (f src u w : V) (κ : Option Time) (H : Time)
    (huf : u ≠ f) (hwf : w ≠ f) (hua : ∀ t, E.awake u t = true)
    (hwa : ∀ t, E.awake w t = true) :
    ∀ v ∈ ({u, w} : Finset V), (∀ t, (witnessPoint E f src κ H).HonestAt v t) ∧
      ∀ t, E.awake v t = true := by
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact ⟨fun t => point_honest E src κ H t huf, hua⟩
  · obtain rfl := Finset.mem_singleton.mp hv
    exact ⟨fun t => point_honest E src κ H t hwf, hwa⟩

private theorem healthy_static (hA : Adequate ep V) (f u w : V) (huf : u ≠ f) (hwf : w ≠ f)
    (huw : u ≠ w) (hN : 5 ≤ Fintype.card V) (cap : Capability) (i : (epbsContract ep).Idx)
    (Δ ΔF g : Time) (hΔ : 1 < Δ) (hΔF : 1 < ΔF)
    (hF : ΔF ≤ (epbsContract ep).params.fgDelay * Δ) :
    ∃ r, (system ep V).WitnessAt Δ ΔF r ∧
      (system ep V).HealthyLive (progress ep V) (epbsContract ep) cap i g r ∧
      SafeActive ((system ep V).cDur (epbsContract ep) r)
        ((system ep V).heal (epbsContract ep) cap i g r) ((system ep V).pt r) := by
  have hΔ0 := zero_lt_one.trans hΔ
  let E : Env V := ⟨Δ, hΔ0, ΔF, zero_lt_one.trans hΔF, fun _ _ => true⟩
  let C : Time := (epbsContract ep).params.catchUp * Δ
  let D : Time := (epbsContract ep).params.latency cap i * Δ
  let a : Time := max g 0 + (epbsContract ep).params.heal cap i * Δ
  let H := a + Δ + D + 2
  let p := witnessPoint E f u none H
  have ha : 0 ≤ a := add_nonneg (le_max_right ..) (mul_nonneg (by positivity) hΔ0.le)
  have hd : 0 ≤ D := mul_nonneg (by positivity) hΔ0.le
  have hH : 0 ≤ H := by change 0 ≤ a + Δ + D + 2; linarith only [ha, hd, hΔ0]
  have hu : ∀ t, p.Ready C u t := fun t =>
    willing_ready (point_honest E u none H t huf) fun _ => rfl
  have hw : ∀ t, p.Ready C w t := fun t =>
    willing_ready (point_honest E u none H t hwf) fun _ => rfl
  have hL : p.TxLiveActive C a D := point_txLive E f u w none H C a D (hu 0).1 rfl huw.symm
    (hw H) (by change max 0 a + Δ + D ≤ H; rw [max_eq_right ha]; dsimp [H]; linarith)
  obtain ⟨r, hv, hn, hp, hl⟩ := cover_healthy hA p hH {u,w}
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)) (by simp [huw])
    (pair_ready E f u u w none H huf hwf (fun _ => rfl) (fun _ => rfl))
    (point_fault_card E f u none H) (fun _ _ => rfl) hN hΔ hΔF cap i g hF hL
  refine ⟨r, static_witness E f u huf r hp hv hn, hl, ?_⟩
  rw [System.cDur, System.heal, hp]
  change SafeActive C a p
  exact ⟨u, w, a + 1, a + 2, huw, by linarith, by linarith,
    by change a + 2 ≤ a + Δ + D + 2; linarith, hu _, hw _, hu _⟩

omit [Fintype V] in
private theorem live_growth_point (E : Env V) (f w : V) (hwf : w ≠ f) (c a D H : Time)
    (hΔ : 1 < E.ΔAC) (hfa : ∀ t, E.awake f t = true) (hwa : ∀ t, E.awake w t = true)
    (hH : max 0 a + E.ΔAC + D ≤ H) (hH₁ : 1 ≤ H) :
    let p := witnessPoint E f f (some 1) H
    p.TxLiveActive c a D ∧ GrowthActive c a D p := by
  let p := witnessPoint E f f (some 1) H
  have hh : p.HonestAt f 0 := by simp [p, witnessPoint, EnvPoint.HonestAt]
  have hrw : ∀ t, p.Ready c w t := fun t =>
    willing_ready (point_honest E f (some 1) H t hwf) hwa
  refine ⟨point_txLive E f f w (some 1) H c a D hh (hfa 0) hwf (hrw H) hH, ?_⟩
  refine ⟨f, w, 42, 0, 0, 1, H, hwf.symm, le_rfl, le_rfl, zero_lt_one,
    by change 1 < 0 + E.ΔAC; rwa [zero_add], hH₁, le_rfl, hH, willing_ready hh hfa,
    hfa 0, by simp [witnessPoint], ?_, hh, by simp [witnessPoint], hrw 0, hrw H⟩
  intro v t ht
  by_contra hv
  simp [witnessPoint, hv] at ht

private theorem live_growth (hA : Adequate ep V) (f u w : V) (huf : u ≠ f) (hwf : w ≠ f)
    (huw : u ≠ w) (hN : 5 ≤ Fintype.card V) (cap : Capability) (i : (epbsContract ep).Idx)
    (Δ ΔF : Time) (hΔ : 1 < Δ) (hΔF : 1 < ΔF) (gst : Option Time)
    (hF : gst.isSome → ΔF ≤ (epbsContract ep).params.fgDelay * Δ) :
    ∃ r, (system ep V).Valid r ∧ ¬ (system ep V).Excuse r ∧
      ((system ep V).pt r).env.ΔAC = Δ ∧ ((system ep V).pt r).env.ΔFG = ΔF ∧
      (match gst with
      | none => (system ep V).SleepyLive (progress ep V) (epbsContract ep) cap i r
      | some g => (system ep V).HealthyLive (progress ep V) (epbsContract ep) cap i g r) ∧
      GrowthActive ((system ep V).cDur (epbsContract ep) r)
        (match gst with | none => 0 | some g => (system ep V).heal (epbsContract ep) cap i g r)
        ((system ep V).lat (epbsContract ep) cap i r) ((system ep V).pt r) := by
  have hΔ0 := zero_lt_one.trans hΔ
  let E : Env V := ⟨Δ, hΔ0, ΔF, zero_lt_one.trans hΔF, fun _ _ => true⟩
  let D : Time := (epbsContract ep).params.latency cap i * Δ
  let a : Time := match gst with
    | none => 0
    | some g => max g 0 + (epbsContract ep).params.heal cap i * Δ
  let H := max 0 a + Δ + D
  let p := witnessPoint E f f (some 1) H
  have hd : 0 ≤ D := mul_nonneg (by positivity) hΔ0.le
  have hH₁ : 1 ≤ H := by change 1 ≤ max 0 a + Δ + D; linarith only [le_max_left 0 a, hΔ, hd]
  have hH := zero_le_one.trans hH₁
  obtain ⟨hl, hgrow⟩ := live_growth_point E f w hwf
    ((epbsContract ep).params.catchUp * Δ) a D H hΔ (fun _ => rfl) (fun _ => rfl) le_rfl hH₁
  let G : Finset V := {u,w}
  have hw : w ∈ G := Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
  have hg : 2 ≤ G.card := by simp [G, huw]
  have hp := pair_ready E f f u w (some 1) H huf hwf (fun _ => rfl) (fun _ => rfl)
  have hf := point_fault_card E f f (some 1) H
  cases gst with
  | none =>
    obtain ⟨r, hv, hn, ht, hL⟩ :=
      cover_sleepy hA p hH G hw hg hp hf (fun _ _ _ => rfl) hΔ hΔF cap i hl
    exact ⟨r, hv, hn, by rw [ht]; rfl, by rw [ht]; rfl, hL,
      by rwa [System.cDur, System.lat, ht]⟩
  | some g =>
    obtain ⟨r, hv, hn, ht, hL⟩ := cover_healthy hA p hH G hw hg hp hf (fun _ _ => rfl)
      hN hΔ hΔF cap i g (hF rfl) hl
    refine ⟨r, hv, hn, by rw [ht]; rfl, by rw [ht]; rfl, hL, ?_⟩
    dsimp only
    rwa [System.cDur, System.heal, System.lat, ht]

private theorem outage_run (hA : Adequate ep V) (f u w s : V)
    (huf : u ≠ f) (hwf : w ≠ f) (huw : u ≠ w) (hus : u ≠ s) (hws : w ≠ s) (hsf : s ≠ f)
    (Δ ΔF : Time) (k : Nat) (hΔ : 1 < Δ) (hΔF : 1 < ΔF) (grow : Bool) :
    let K := epbsContract ep
    let S := system ep V
    let T : Time := (k : Time) * Δ
    let κ := T + 1
    let b₀ := T + (K.params.lag : Time) * Δ + Δ
    let b₁ := b₀ + Δ
    let H := b₁ + (K.params.recovery : Time) * Δ
    let E : Env V := ⟨Δ, zero_lt_one.trans hΔ, ΔF, zero_lt_one.trans hΔF,
      fun v _ => decide (v ≠ s)⟩
    ∃ r : S.Run, S.Valid r ∧ ¬ S.Excuse r ∧
      S.pt r = witnessPoint E f u (if grow then some κ else none) H ∧
      S.Outage (progress ep V).toExternal K T b₀ b₁ r ∧
      OutageActive (S.cDur K r) ((K.params.recovery : Time) * Δ) T b₀ b₁ (S.pt r) := by
  classical
  dsimp only
  let K := epbsContract ep
  let T : Time := (k : Time) * Δ
  let κ := T + 1
  let L : Time := (K.params.lag : Time) * Δ
  let b₀ := T + L + Δ
  let b₁ := b₀ + Δ
  let R : Time := (K.params.recovery : Time) * Δ
  let H := b₁ + R
  let E : Env V := ⟨Δ, zero_lt_one.trans hΔ, ΔF, zero_lt_one.trans hΔF,
    fun v _ => decide (v ≠ s)⟩
  let onset := if grow then some κ else none
  let p := witnessPoint E f u onset H
  let G : Finset V := {u,w}
  have hT : 0 ≤ T := mul_nonneg (by positivity) E.ΔAC_pos.le
  have hL : 0 ≤ L := mul_nonneg (by positivity) E.ΔAC_pos.le
  have hR : 0 ≤ R := mul_nonneg (by positivity) E.ΔAC_pos.le
  have hTb : T < b₀ := by change T < T + L + Δ; linarith
  have hbb : b₀ < b₁ := lt_add_of_pos_right _ E.ΔAC_pos
  have hb₁ : 0 ≤ b₁ := hT.trans (hTb.trans hbb).le
  have hH := add_nonneg hb₁ hR
  have hbud : (1 : Time) ≤ K.params.budget := by
    have hn := ep.two_le_k
    change (1 : Int) ≤ ↑(4 * ep.k - 5)
    omega
  have hu : ∀ t, E.awake u t = true := fun _ => decide_eq_true hus
  have hw : ∀ t, E.awake w t = true := fun _ => decide_eq_true hws
  have hg : 2 ≤ G.card := by simp [G, huw]
  have hr := pair_ready E f u u w onset H huf hwf hu hw
  have hf := point_fault_card E f u onset H
  obtain ⟨x, hx, _, hm⟩ := select_for_ready (ep := ep) p G
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)) hg hr hf
  obtain ⟨r, hv, hn, hp, he, _, hsel⟩ :=
    (show (system ep V).Adequate (progress ep V) from hA).covers p hH x hx 0
  have hsent : ((system ep V).log r).SendsFromZero ((system ep V).pt r) := by
    rw [CommLog.sendsFromZero_iff]
    rintro v m t ⟨o, rfl, hs⟩ hh
    exact CommLog.sendsFromZero_iff.mp (r.2.log_sendsFromZero hv.1) v o t hs hh
  refine ⟨r, hv, hn, hp, ?_, ?_⟩
  · refine ⟨?_, ⟨he.syncUntil hsent le_rfl (by rwa [hp]) (by rwa [hp]) b₀,
      he.psync hb₁ (by rwa [hp]) (by rwa [hp])⟩, ?_, ?_⟩
    · rw [hp]
      refine ⟨hT, ?_, hbb.le, ?_⟩
      · change T + L ≤ T + L + Δ
        linarith
      · change b₀ + Δ ≤ b₀ + (K.params.budget : Time) * Δ
        exact add_le_add_right (le_mul_of_one_le_left E.ΔAC_pos.le hbud) _
    · rw [System.cDur, System.aheadDur, hp]
      intro t ht hb
      let η : Time := K.params.η * Δ
      let c : Time := max (K.params.catchUp * Δ) (η - 1)
      let W : Time := K.params.ahead * Δ
      change (p.retain (p.lookAhead W t)).EtaReadyAbove (1 / 2) η c t
      have h := constant_awakePoint_committee p (fun _ => Finset.univ) (fun _ _ _ => rfl)
        (η := η) (c := c) (W := W)
        (fun t d hn => preferred_committee_margin p G Finset.univ hg
          (Or.inr (Finset.subset_univ _)) hn (fun v hv => ⟨(hr v hv).1 d, (hr v hv).2⟩)
          (hf d) _ t) t ht hb ⟨w, Finset.mem_univ _⟩
      simpa only [EnvPoint.EtaReadyAbove, EnvPoint.ReadyAbove, EnvPoint.faultCount,
        Finset.inter_univ, Nat.cast_add] using h
    · intro δ _ _
      rw [System.cDur, System.committeeAheadDur, funext hsel, hp]
      apply constant_awakePoint_committee p _ (fun _ _ _ => rfl)
      intro t d hn
      exact hm t d _ (max 0 (t - δ)) hn
  · rw [System.cDur, hp]
    refine ⟨hT, hTb, le_rfl, ⟨u, willing_ready (point_honest E u onset H T huf) hu⟩,
      ⟨s, b₀, le_rfl, hbb, point_honest E u onset H b₀ hsf, by simp [p, witnessPoint, E]⟩,
      ⟨w, H, le_rfl, le_rfl, willing_ready (point_honest E u onset H H hwf) hw⟩⟩

/-- Restricted coverage supplies valid runs for all seven regime witnesses. The
environment constructions use one static or eventual fault, and keep a ready
proposer for every anchor of the ePBS recurrence. -/
theorem realizable_of_adequate (hA : Adequate ep V) : Realizable ep V := by
  intro _ _ room
  have hN := room_population room
  let key : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let f := key ⟨0, by omega⟩
  let u := key ⟨1, by omega⟩
  let w := key ⟨2, by omega⟩
  let s := key ⟨3, by omega⟩
  have hne {i j : Nat} {hi : i < Fintype.card V} {hj : j < Fintype.card V} (h : i ≠ j) :
      key ⟨i, hi⟩ ≠ key ⟨j, hj⟩ := fun eq => h (congrArg Fin.val (key.injective eq))
  have huf : u ≠ f := hne (by decide)
  have hwf : w ≠ f := hne (by decide)
  have huw : u ≠ w := hne (by decide)
  have hus : u ≠ s := hne (by decide)
  have hws : w ≠ s := hne (by decide)
  have hsf : s ≠ f := hne (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro cap i Δ ΔF hΔ hΔF
    obtain ⟨r, hw, hl, _⟩ := sleepy_static hA f u w huf hwf huw cap i Δ ΔF hΔ hΔF
    exact ⟨r, hw, hl⟩
  · intro cap i Δ ΔF g hΔ hΔF hF _
    exact healthy_static hA f u w huf hwf huw hN cap i Δ ΔF g hΔ hΔF hF
  · intro cap _ _ k hk _
    let i : (epbsContract ep).Idx := ⟨1, by decide⟩
    refine ⟨i, fun Δ ΔF hΔ hΔF => ?_⟩
    obtain ⟨r, hw, hl, ha⟩ := sleepy_static hA f u w huf hwf huw cap i Δ ΔF hΔ hΔF
    exact ⟨r, hw, hl, fun t h₀ hH => (ha t h₀ hH).trans hk⟩
  · intro Δ ΔF k hΔ hΔF
    obtain ⟨r, hv, hn, hp, ho, ha⟩ :=
      outage_run hA f u w s huf hwf huw hus hws hsf Δ ΔF k hΔ hΔF false
    exact ⟨r, _, _, _, static_witness _ f u huf r hp hv hn, ho, ha, le_rfl⟩
  · intro cap i Δ ΔF hΔ hΔF
    exact live_growth hA f u w huf hwf huw hN cap i Δ ΔF hΔ hΔF none (by simp)
  · intro cap i Δ ΔF g hΔ hΔF hF _
    exact live_growth hA f u w huf hwf huw hN cap i Δ ΔF hΔ hΔF (some g) (fun _ => hF)
  · intro Δ ΔF k hΔ hΔF
    obtain ⟨r, hv, hn, hp, ho, ha⟩ :=
      outage_run hA f u w s huf hwf huw hus hws hsf Δ ΔF k hΔ hΔF true
    let T : Time := (k : Time) * Δ
    let b₀ := T + ((epbsContract ep).params.lag : Time) * Δ + Δ
    let b₁ := b₀ + Δ
    let H := b₁ + ((epbsContract ep).params.recovery : Time) * Δ
    refine ⟨r, T, b₀, b₁, f, T + 1, hv, hn, by rw [hp]; rfl, by rw [hp]; rfl,
      ho, ha, le_rfl, ?_, by linarith, ?_, w, H, ?_, by rw [hp]; exact le_rfl, ?_, ?_⟩
    · rw [hp]
      apply willing_ready
      · simp only [EnvPoint.HonestAt, witnessPoint, ↓reduceIte]
        rw [ite_eq_right (show ¬T + 1 ≤ T by linarith)]
        exact Finset.notMem_empty _
      · exact fun _ => decide_eq_true hsf.symm
    · rw [hp]
      simp [witnessPoint, T]
    · rw [System.recoveryAt, hp]
      exact le_rfl
    · have hΔ0 := zero_lt_one.trans hΔ
      have hL : 0 ≤ ((epbsContract ep).params.lag : Time) * Δ :=
        mul_nonneg (by positivity) hΔ0.le
      have hR : 0 ≤ ((epbsContract ep).params.recovery : Time) * Δ :=
        mul_nonneg (by positivity) hΔ0.le
      dsimp only [H, b₁, b₀]
      linarith
    · rw [hp]
      exact willing_ready (point_honest _ u (some (T + 1)) H H hwf)
        (fun _ => decide_eq_true hws)

/-- All seven shape witnesses exist in the admissible ePBS system. -/
theorem realizable : Realizable ep V := realizable_of_adequate adequate

end Consensus.EpbsGoldilocks.Correct

end
