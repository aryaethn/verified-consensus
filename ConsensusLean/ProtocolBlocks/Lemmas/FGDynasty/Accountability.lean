module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Certificates

public section
namespace Consensus.Goldilocks.Dynasty

/-- Accountability evidence at one height with the exact two counting candidates. -/
def BadAt (gp : FGParams) (c d : List (FGBlock gp.n)) (j : Nat) : Prop :=
  ∃ a b pa pb qa qb E candidateC candidateD,
    CountedAt gp c j a qa candidateC ∧ CountedAt gp d j b qb candidateD ∧
    ¬ candidateC.IsPrefix d ∧ ¬ candidateD.IsPrefix c ∧ Uses a pa ∧ Uses b pb ∧
    Captured gp c pa ∧ Captured gp d pb ∧ pa = pb ∧ 0 < total pa.weights ∧
    E ⊆ qa ∩ qb ∧ (∀ x ∈ E, EvidenceAt c d j x) ∧
    2 * ((2 * total pa.weights + 2) / 3) - total pa.weights ≤ mass pa.weights E

theorem badAt_iff (gp : FGParams) (c d : List (FGBlock gp.n)) (j : Nat) :
    BadAt gp c d j ↔
      ∃ a b pa pb qa qb E candidateC candidateD,
        CountedAt gp c j a qa candidateC ∧ CountedAt gp d j b qb candidateD ∧
        ¬ candidateC.IsPrefix d ∧ ¬ candidateD.IsPrefix c ∧ Uses a pa ∧ Uses b pb ∧
        Captured gp c pa ∧ Captured gp d pb ∧ pa = pb ∧ 0 < total pa.weights ∧
        E ⊆ qa ∩ qb ∧ (∀ x ∈ E, EvidenceAt c d j x) ∧
        2 * ((2 * total pa.weights + 2) / 3) - total pa.weights ≤ mass pa.weights E := by rfl

theorem badAt_symm (gp : FGParams) {c d : List (FGBlock gp.n)} {j : Nat}
    (h : BadAt gp c d j) : BadAt gp d c j := by
  obtain ⟨a, b, pa, pb, qa, qb, E, cc, cd, hc, hd, nc, nd, ua, ub,
    pc, pd, rfl, pos, sub, ev, bound⟩ := h
  exact ⟨b, a, pa, pa, qb, qa, E, cd, cc, hd, hc, nd, nc, ub, ua, pd, pc,
    rfl, pos, by simpa only [Finset.inter_comm] using sub,
    fun x hx => evidenceAt_symm (ev x hx), bound⟩

/-- Finality is compared only to a crossing of a history missing its target. -/
def SafetyAt (gp : FGParams) (j : Nat) : Prop :=
  ∀ c d sc td root, replay gp c = some sc → replay gp d = some td →
    OuterAuthenticated gp c d → Finality gp c j root →
    (∃ B ∈ c, B.root = root) → (∀ B ∈ d, B.root ≠ root) → j < td.h →
    ∃ i, 1 ≤ i ∧ i ≤ j ∧ BadAt gp c d i

theorem safetyAt_iff (gp : FGParams) (j : Nat) : SafetyAt gp j ↔
    ∀ c d sc td root, replay gp c = some sc → replay gp d = some td →
      OuterAuthenticated gp c d → Finality gp c j root →
      (∃ B ∈ c, B.root = root) → (∀ B ∈ d, B.root ≠ root) → j < td.h →
      ∃ i, 1 ≤ i ∧ i ≤ j ∧ BadAt gp c d i := by rfl

theorem outerAuthenticated_symm (gp : FGParams) {c d : List (FGBlock gp.n)}
    (ha : OuterAuthenticated gp c d) : OuterAuthenticated gp d c := by
  exact ⟨ha.2.1, ha.1, by simpa only [List.mem_append, or_comm] using ha.2.2.1,
    by simpa only [List.mem_append, or_comm] using ha.2.2.2⟩

theorem badAt_of_shared_snapshot (gp : FGParams) {c d : List (FGBlock gp.n)}
    {j x y : Nat} {a b : Cfg gp.n gp.registry.App} {qa qb : Finset (Fin gp.n)}
    {cc cd : List (FGBlock gp.n)} {p : Snapshot (Fin gp.n)}
    (hc : CountedAt gp c j a qa cc) (hd : CountedAt gp d j b qb cd)
    (nc : ¬ cc.IsPrefix d) (nd : ¬ cd.IsPrefix c)
    (ua : Uses a p) (ub : Uses b p) (pc : Captured gp c p) (pd : Captured gp d p)
    (ne : y ≠ x)
    (sf : ∀ v ∈ qa, ∃ att ∈ c.flatMap (·.atts), att.val = v ∧ att.fin = some (j, x))
    (sp : ∀ v ∈ qb, ∃ att ∈ d.flatMap (·.atts), att.val = v ∧ att.h = j ∧ att.T = y) :
    BadAt gp c d j := by
  have hqa := dualQuorum_uses (countedAt_snapshots gp hc).2.2.2.2 ua
  have hqb := dualQuorum_uses (countedAt_snapshots gp hd).2.2.2.2 ub
  refine ⟨a, b, p, p, qa, qb, qa ∩ qb, cc, cd, hc, hd, nc, nd, ua, ub, pc, pd,
    rfl, hqa.1, Finset.Subset.refl _, ?_, quorum_intersection p qa qb hqa hqb⟩
  intro v hv
  obtain ⟨att, hat, hav, haf⟩ := sf v (Finset.mem_inter.mp hv).1
  obtain ⟨bt, hbt, hbv, hbh, hbT⟩ := sp v (Finset.mem_inter.mp hv).2
  exact evidenceAt_of_finality_crossing hat hbt hav hbv haf hbh hbT ne

private theorem shared_trigger (gp : FGParams) (j : Nat)
    (lower : ∀ i, i < j → SafetyAt gp i)
    {c d pre suf : List (FGBlock gp.n)}
    {sc td s : ChainState gp.n gp.registry.App}
    (hc : replay gp c = some sc) (hd : replay gp d = some td)
    (ha : OuterAuthenticated gp c d) (he : c = pre ++ suf) (hp : replay gp pre = some s)
    (hj : s.hF < j) (htip : j < td.h)
    (no : ¬ ∃ i, 1 ≤ i ∧ i < j ∧ BadAt gp c d i) (pos : 0 < s.cfg.dynasty) :
    ∃ h u, 1 ≤ h ∧ h < j ∧ entryState gp c h = some u ∧
      entryState gp d h = some u ∧ u.cfg.dynasty + 1 = s.cfg.dynasty := by
  have hap := outerAuthenticated_prefix gp ha ⟨suf, he.symm⟩ (List.prefix_refl d)
  obtain ⟨h, root, u, hh, hf, hfin, hu, hr, hshift⟩ := rotation_trigger gp hp hap pos
  have huc : entryState gp c h = some u := by rw [he]; exact entryState_append gp hu suf
  have hfinC : Finality gp c h root := by rw [he]; exact finality_append gp hfin suf
  have shared : entryState gp d h = some u := by
    by_cases h1 : h = 1
    · have heq : u = initial gp := Option.some.inj (huc.symm.trans (h1 ▸ entryState_one gp c))
      subst h; subst u; exact entryState_one gp d
    · have hroot := origin_mem gp ((origin_iff gp c h root).mpr ⟨u, huc, hr⟩) (by omega : 2 ≤ h)
      have hmem : ∃ B ∈ d, B.root = root := by
        by_contra hn
        have hmissing : ∀ B ∈ d, B.root ≠ root := by
          intro B hB hrB; exact hn ⟨B, hB, hrB⟩
        obtain ⟨i, hi, hih, bad⟩ := lower h (by omega) c d sc td root
          hc hd ha hfinC hroot hmissing (by omega)
        exact no ⟨i, hi, by omega, bad⟩
      exact shared_entryState gp hc hd ha huc (by simpa only [hr] using hmem)
  exact ⟨h, u, hh, by omega, huc, shared, hshift⟩

private theorem common_snapshot_le (gp : FGParams) (j : Nat)
    (lower : ∀ i, i < j → SafetyAt gp i)
    {c d pre suf other tail : List (FGBlock gp.n)}
    {sc td s t : ChainState gp.n gp.registry.App}
    (hc : replay gp c = some sc) (hd : replay gp d = some td)
    (ha : OuterAuthenticated gp c d)
    (he : c = pre ++ suf) (hp : replay gp pre = some s)
    (he' : d = other ++ tail) (hp' : replay gp other = some t)
    (hj : s.hF < j) (htip : j < td.h) (hjt : j ≤ t.h)
    (no : ¬ ∃ i, 1 ≤ i ∧ i < j ∧ BadAt gp c d i)
    (hle : t.cfg.dynasty ≤ s.cfg.dynasty) :
    ∃ p, Uses s.cfg p ∧ Uses t.cfg p ∧ Captured gp c p ∧ Captured gp d p := by
  have cs := replay_captured gp hp
  have ct := replay_captured gp hp'
  have cs' : Captured gp c s.cfg.previous ∧ Captured gp c s.cfg.current := by
    rw [he]; exact ⟨captured_append gp cs.1 suf, captured_append gp cs.2.1 suf⟩
  have ct' : Captured gp d t.cfg.current := by
    rw [he']; exact captured_append gp ct.2.1 tail
  have is := cfg_indices gp hp
  have it := cfg_indices gp hp'
  by_cases hz : s.cfg.dynasty = 0
  · have hz' : t.cfg.dynasty = 0 := by omega
    have eqs := captured_index_unique gp cs'.2 (Or.inl (Or.inl rfl))
      (by rw [is.2.1, hz]; rfl)
    have eqt := captured_index_unique gp ct' (Or.inl (Or.inl rfl))
      (by rw [it.2.1, hz']; rfl)
    exact ⟨_, Or.inr eqs.symm, Or.inr eqt.symm, Or.inl (Or.inl rfl), Or.inl (Or.inl rfl)⟩
  · obtain ⟨h, u, hh, hlt, hu, hv, shift⟩ :=
      shared_trigger gp j lower hc hd ha he hp hj htip no (by omega)
    obtain ⟨v, hv', _, vd, _, _⟩ := (replay_origins gp hp').1
    have hvfull : entryState gp d t.h = some v := by
      rw [he']; exact entryState_append gp hv' tail
    have bound := entryState_dynasty_mono gp hv hvfull (by omega)
    rw [vd] at bound
    obtain ⟨upre, usf, _, hup, _⟩ := entryState_prefix gp hu
    have iu := cfg_indices gp hup
    obtain ⟨uc, ud, unc, und⟩ := shared_snapshots gp hu hv
    by_cases eq : s.cfg.dynasty = t.cfg.dynasty
    · have eqs := captured_index_unique gp cs'.2 unc (by omega)
      have eqt := captured_index_unique gp ct' und (by omega)
      exact ⟨_, Or.inr eqs.symm, Or.inr eqt.symm, unc, und⟩
    · have eqs := captured_index_unique gp cs'.1 uc (by omega)
      have eqt := captured_index_unique gp ct' ud (by omega)
      exact ⟨_, Or.inl eqs.symm, Or.inr eqt.symm, uc, ud⟩

theorem safetyAt (gp : FGParams) : ∀ j, SafetyAt gp j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j lower =>
    intro c d sc td x hc hd ha hf hx missing htip
    by_cases earlier : ∃ i, 1 ≤ i ∧ i < j ∧ BadAt gp c d i
    · obtain ⟨i, hi, hij, bad⟩ := earlier
      exact ⟨i, hi, hij.le, bad⟩
    obtain ⟨s, qa, cc, event⟩ := finality_event gp hf
    obtain ⟨countC, hF, hs, ox, sf, pre, suf, he, hp⟩ := finalityEvent_facts gp event
    have hj : 1 ≤ j := by
      obtain ⟨_, _, _, _, _, hj, _⟩ := (finality_iff gp c j x).mp hf
      exact hj
    obtain ⟨t, qb, cd, other, tail, he', hp', ht, countD, oy, sp⟩ :=
      crossing_event gp hd hj htip
    have oc := origin_prefix gp ox (countedAt_candidate gp countC).1
    have od := origin_prefix gp oy (countedAt_candidate gp countD).1
    obtain ⟨u, hu, ux⟩ := (origin_iff gp c j x).mp oc
    have hj2 : 2 ≤ j := by
      by_contra hn
      have hj1 : j = 1 := by omega
      have eu : u = initial gp := Option.some.inj (hu.symm.trans (hj1 ▸ entryState_one gp c))
      have xg : x = gp.genesis := by rw [eu] at ux; exact ux.symm
      obtain ⟨B, hB, hBx⟩ := hx
      exact ha.2.2.1 B (List.mem_append_left d hB) (hBx.trans xg)
    have ne : t.Th ≠ x := by
      intro eq
      obtain ⟨B, hB, hBr⟩ := origin_mem gp od hj2
      exact missing B hB (hBr.trans eq)
    have nc : ¬ cc.IsPrefix d := by
      intro hprefix
      obtain ⟨B, hB, hBr⟩ := origin_mem gp ox hj2
      exact missing B (hprefix.subset hB) hBr
    have nd : ¬ cd.IsPrefix c := by
      intro hprefix
      obtain ⟨v, hv, vy⟩ := (origin_iff gp d j t.Th).mp od
      obtain ⟨B, hB, hBr⟩ := origin_mem gp oy hj2
      have shared := shared_entryState gp hd hc (outerAuthenticated_symm gp ha) hv
        ⟨B, hprefix.subset hB, hBr.trans vy.symm⟩
      have eq : u = v := Option.some.inj (hu.symm.trans shared)
      exact ne (vy.symm.trans (eq ▸ ux))
    have common : ∃ p, Uses s.cfg p ∧ Uses t.cfg p ∧ Captured gp c p ∧ Captured gp d p := by
      by_cases hle : t.cfg.dynasty ≤ s.cfg.dynasty
      · exact common_snapshot_le gp j lower hc hd ha he hp he' hp' hF htip
          (by omega) earlier hle
      · have swapped : ¬ ∃ i, 1 ≤ i ∧ i < j ∧ BadAt gp d c i := by
          rintro ⟨i, hi, hij, bad⟩; exact earlier ⟨i, hi, hij, badAt_symm gp bad⟩
        have hsc := (history_le_tip gp hc s (by
          rw [he]; exact (history_mono gp pre suf).subset (history_tip gp hp))).1
        have ho := replay_ordered gp hp'
        have htf := ho.hF_le_hj
        have hth := ho.hj_lt_h
        obtain ⟨p, ut, us, pd, pc⟩ := common_snapshot_le gp j lower hd hc
          (outerAuthenticated_symm gp ha) he' hp' he hp
          (by omega) (by omega) hs.le swapped (by omega)
        exact ⟨p, us, ut, pc, pd⟩
    obtain ⟨p, us, ut, pc, pd⟩ := common
    exact ⟨j, hj, le_rfl,
      badAt_of_shared_snapshot gp countC countD nc nd us ut pc pd ne sf sp⟩

/-- Any two counted arms share a captured counting snapshot when the second
configuration is no later and no lower accountability evidence exists. -/
theorem common_snapshot_of_countedAt (gp : FGParams) {j : Nat}
    {c d : List (FGBlock gp.n)} {sc td : ChainState gp.n gp.registry.App}
    {a b : Cfg gp.n gp.registry.App} {qa qb : Finset (Fin gp.n)} {cc cd}
    (hc : replay gp c = some sc) (hd : replay gp d = some td)
    (ha : OuterAuthenticated gp c d)
    (countC : CountedAt gp c j a qa cc) (countD : CountedAt gp d j b qb cd)
    (htip : j < td.h)
    (no : ¬ ∃ i, 1 ≤ i ∧ i < j ∧ BadAt gp c d i)
    (hle : b.dynasty ≤ a.dynasty) :
    ∃ p, Uses a p ∧ Uses b p ∧ Captured gp c p ∧ Captured gp d p := by
  obtain ⟨pre, B, suf, s, u, he, _, hp, _, rfl, _, arm⟩ := countC
  obtain ⟨other, C, tail, t, v, he', _, hp', _, rfl, _, arm'⟩ := countD
  have hs : s.hF < j ∧ j ≤ s.h := by
    rcases arm with ⟨p, hb, hj, _⟩ | ⟨rfl, _⟩
    · have hm := (bestFinal_mem s.cfg (countingState s B) hb).1
      rw [(countingState_fields s B).2.2.2.2] at hm
      have ho := replay_ordered gp hp
      have hb := ho.pending p hm
      exact ⟨hj ▸ hb.1, hj ▸ hb.2.trans ho.hj_lt_h.le⟩
    · have ho := replay_ordered gp hp
      exact ⟨ho.hF_le_hj.trans_lt ho.hj_lt_h, le_rfl⟩
  have ht : t.hF < j ∧ j ≤ t.h := by
    rcases arm' with ⟨p, hb, hj, _⟩ | ⟨rfl, _⟩
    · have hm := (bestFinal_mem t.cfg (countingState t C) hb).1
      rw [(countingState_fields t C).2.2.2.2] at hm
      have ho := replay_ordered gp hp'
      have hb := ho.pending p hm
      exact ⟨hj ▸ hb.1, hj ▸ hb.2.trans ho.hj_lt_h.le⟩
    · have ho := replay_ordered gp hp'
      exact ⟨ho.hF_le_hj.trans_lt ho.hj_lt_h, le_rfl⟩
  exact common_snapshot_le gp j (fun i _ => safetyAt gp i) hc hd ha
    he hp he' hp' hs.1 htip ht.2 no hle

theorem chainAccountability (gp : FGParams) : ChainAccountability gp := by
  intro c d s t hc hd ha conflict
  have hs := replay_ordered gp hc
  have ht := replay_ordered gp hd
  have ps : 1 ≤ s.hF := by
    by_contra hn
    have hg := hs.final_zero (by omega)
    obtain ⟨B, hB, hr⟩ := conflict.1
    exact ha.2.2.1 B (List.mem_append_left d hB) (hr.trans hg)
  have pt : 1 ≤ t.hF := by
    by_contra hn
    have hg := ht.final_zero (by omega)
    obtain ⟨B, hB, hr⟩ := conflict.2.1
    exact ha.2.2.1 B (List.mem_append_right c hB) (hr.trans hg)
  have finalC : Finality gp c s.hF s.F :=
    (finality_iff gp _ _ _).mpr ⟨c, [], s, by simp, hc, ps, rfl, rfl⟩
  have finalD : Finality gp d t.hF t.F :=
    (finality_iff gp _ _ _).mpr ⟨d, [], t, by simp, hd, pt, rfl, rfl⟩
  have boundS := hs.hF_le_hj
  have boundT := ht.hF_le_hj
  have heightS := hs.hj_lt_h
  have heightT := ht.hj_lt_h
  have evidence : ∃ j, 1 ≤ j ∧ j ≤ min s.hF t.hF ∧ BadAt gp c d j := by
    by_cases hle : s.hF ≤ t.hF
    · obtain ⟨j, hj, hjf, bad⟩ := safetyAt gp s.hF c d s t s.F hc hd ha
        finalC conflict.1 conflict.2.2.1 (by omega)
      exact ⟨j, hj, by omega, bad⟩
    · obtain ⟨j, hj, hjf, bad⟩ := safetyAt gp t.hF d c t s t.F hd hc
        (outerAuthenticated_symm gp ha) finalD conflict.2.1 conflict.2.2.2 (by omega)
      exact ⟨j, hj, by omega, badAt_symm gp bad⟩
  obtain ⟨j, hj, hjf, a, b, pa, pb, qa, qb, E, cc, cd, rest⟩ := evidence
  exact ⟨j, a, b, pa, pb, qa, qb, E, cc, cd, hj, hjf, rest⟩

end Consensus.Goldilocks.Dynasty
end
