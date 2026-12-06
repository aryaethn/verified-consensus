module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Targets

public section
namespace Consensus.Goldilocks.Dynasty

/-- A selected finality event retains a successful candidate replay whose
final checkpoint and height are exactly the pair authenticated by the event. -/
theorem finalityEvent_candidate (gp : FGParams)
    {chain candidate : List (FGBlock gp.n)} {j root : Nat}
    {s : ChainState gp.n gp.registry.App} {votes : Finset (Fin gp.n)}
    (hf : FinalityEvent gp chain j root s votes candidate) :
    ∃ t, replay gp candidate = some t ∧ t.hF = j ∧ t.F = root := by
  obtain ⟨pre, B, suf, t, _, rfl, hp, ht, hb, _⟩ :=
    (finalityEvent_iff gp chain j root s votes candidate).mp hf
  refine ⟨t, by rw [replay_append, hp]; exact ht, ?_⟩
  obtain ⟨_, rfl⟩ := (stateTransition_eq_some gp).mp ht
  unfold heightEvents
  dsimp only
  split_ifs <;> simp only [FG.ChainState.advance, finalizedCountingState, hb] <;>
    exact ⟨True.intro, True.intro⟩

/-- A successful prefix containing the opening root reaches its height. This
lets an accepted checkpoint prefix bound the conflict height independently of
the later certifying candidate's tip height. -/
theorem origin_prefix_height (gp : FGParams)
    {chain pre other : List (FGBlock gp.n)}
    {s t : ChainState gp.n gp.registry.App} {j root : Nat}
    (hc : replay gp chain = some s) (hp : replay gp pre = some t)
    (ha : OuterAuthenticated gp chain other) (hpre : pre.IsPrefix chain)
    (ho : Origin gp chain j root) (hm : ∃ B ∈ pre, B.root = root) : j ≤ t.h := by
  obtain ⟨u, hu, hur⟩ := (origin_iff gp chain j root).mp ho
  have self : OuterAuthenticated gp chain chain := by
    refine ⟨ha.1, ha.1, ?_, ?_⟩
    · intro B hB
      exact ha.2.2.1 B (List.mem_append_left _ ((List.mem_append.mp hB).elim id id))
    · intro B hB C hC eq
      exact ha.2.2.2 B (List.mem_append_left _ ((List.mem_append.mp hB).elim id id))
        C (List.mem_append_left _ ((List.mem_append.mp hC).elim id id)) eq
  have entry := shared_entryState gp hc hp
    (outerAuthenticated_prefix gp self List.prefix_rfl hpre) hu (by simpa [hur] using hm)
  have bound := (history_le_tip gp hp u (entryState_mem gp entry).1).1
  exact (entryState_mem gp entry).2.symm.trans_le bound

/-- A root occurring on an authenticated history identifies its entire replayed
prefix. This prevents a final read's tip from occurring beyond the opposite read
without making the reads compatible. -/
theorem replay_prefix_of_tip_mem (gp : FGParams)
    {c d : List (FGBlock gp.n)} {s t : ChainState gp.n gp.registry.App}
    (hc : replay gp c = some s) (hd : replay gp d = some t)
    (ha : OuterAuthenticated gp c d) (hm : ∃ B ∈ d, B.root = s.L) : c.IsPrefix d := by
  obtain ⟨B, hb, hr⟩ := hm
  obtain ⟨pre, suf, he⟩ := List.mem_iff_append.mp hb
  have hp : (pre ++ [B]).IsPrefix d := ⟨suf, by simp [he, List.append_assoc]⟩
  obtain ⟨u, hu⟩ := replay_prefix_success gp hd hp
  have last : u.L = B.root := by
    rw [replay_append, Option.bind_eq_some_iff] at hu
    obtain ⟨v, _, ht⟩ := hu
    exact (stateTransition_latest gp ht).1
  obtain ⟨eq, _⟩ := replay_same_tip gp hc hu
    (outerAuthenticated_prefix gp ha List.prefix_rfl hp) (hr.symm.trans last.symm)
  exact eq ▸ hp

/-- Incompatible read prefixes have tips absent from the opposite certifying
history, not merely absent from the opposite read. -/
theorem read_prefix_conflict (gp : FGParams)
    {c d left right : List (FGBlock gp.n)} {s t : ChainState gp.n gp.registry.App}
    {l r : ChainState gp.n gp.registry.App}
    (hc : replay gp c = some s) (hd : replay gp d = some t)
    (hl : replay gp left = some l) (hr : replay gp right = some r)
    (ha : OuterAuthenticated gp c d) (pl : left.IsPrefix c) (pr : right.IsPrefix d)
    (fl : s.F = l.L) (fr : t.F = r.L)
    (ml : ∃ B ∈ left, B.root = l.L) (mr : ∃ B ∈ right, B.root = r.L)
    (incompatible : ¬ Compatible left right) : Conflict c d s.F t.F := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨B, hb, he⟩ := ml
    exact ⟨B, pl.subset hb, he.trans fl.symm⟩
  · obtain ⟨B, hb, he⟩ := mr
    exact ⟨B, pr.subset hb, he.trans fr.symm⟩
  · intro B hb he
    have lp := replay_prefix_of_tip_mem gp hl hd
      (outerAuthenticated_prefix gp ha pl List.prefix_rfl) ⟨B, hb, he.trans fl⟩
    exact incompatible (List.prefix_or_prefix_of_prefix lp pr)
  · intro B hb he
    have rp := replay_prefix_of_tip_mem gp hr hc
      (outerAuthenticated_prefix gp (outerAuthenticated_symm gp ha) pr List.prefix_rfl)
      ⟨B, hb, he.trans fr⟩
    exact incompatible ((List.prefix_or_prefix_of_prefix pl rp).imp id id)

/-- The block opening a non-genesis height carries a passing crossing test at
the previous height, and its counting snapshots are that height's frozen pair. -/
theorem opening_counted (gp : FGParams) {c : List (FGBlock gp.n)}
    {tip e : ChainState gp.n gp.registry.App} {j : Nat}
    (hc : replay gp c = some tip) (hj : 2 ≤ j) (he : entryState gp c j = some e) :
    ∃ pre B suf s votes,
      c = pre ++ B :: suf ∧ replay gp pre = some s ∧
      stateTransition gp s B = some e ∧ s.h = j - 1 ∧ e.L = B.root ∧
      CountedAt gp c (j - 1) s.cfg votes (pre ++ [B]) ∧
      ∃ f, entryState gp c (j - 1) = some f ∧
        f.cfg.previous = s.cfg.previous ∧ f.cfg.current = s.cfg.current := by
  have hentry := (entryState_mem gp he).2
  have hbound := (history_le_tip gp hc e (entryState_mem gp he).1).1
  obtain ⟨pre, B, suf, s, t, hcEq, hp, ht, hheight, hstep⟩ :=
    replay_crossing_event gp hc (j - 1) (by omega) (by omega)
  have htHeight : t.h = j := by
    rcases stateTransition_height gp ht with h | h <;> omega
  have het : e = t := by
    have hnew := entryState_append gp (entryState_new gp hp ht hstep) suf
    rw [htHeight] at hnew
    have hcEq' : c = (pre ++ [B]) ++ suf := by
      rw [List.append_assoc]; exact hcEq
    rw [← hcEq', he] at hnew
    exact Option.some.inj hnew
  subst t
  obtain ⟨votes, hcount, _⟩ := stateTransition_crossing_certificate gp hp ht hstep
  obtain ⟨f, hf, _, _, hprev, hcur⟩ := (replay_origins gp hp).1
  refine ⟨pre, B, suf, s, votes, hcEq, hp, ht, hheight,
    (stateTransition_latest gp ht).1, ?_, f, ?_, hprev, hcur⟩
  · rw [hcEq, ← hheight]
    simpa only [List.append_assoc, List.singleton_append] using countedAt_append gp hcount suf
  · rw [hcEq, ← hheight]
    exact entryState_append gp hf (B :: suf)

/-- Before finalizing height j, a counting dynasty is at most one beyond the
entry of j-1. Thus the extremal dynasty forces that entry and j's entry to agree. -/
theorem counting_dynasty_path_bound (gp : FGParams)
    {c d pre suf : List (FGBlock gp.n)} {s e f : ChainState gp.n gp.registry.App}
    {j : Nat} (hp : replay gp pre = some s) (ha : OuterAuthenticated gp c d)
    (he : c = pre ++ suf) (hf : s.hF < j)
    (hj : entryState gp c j = some e) (hj' : entryState gp c (j - 1) = some f) :
    s.cfg.dynasty ≤ e.cfg.dynasty + 1 ∧
      (s.cfg.dynasty = e.cfg.dynasty + 1 → f.cfg.dynasty = e.cfg.dynasty) := by
  have hfe := entryState_dynasty_mono gp hj' hj (Nat.sub_le _ _)
  have hsf : s.cfg.dynasty ≤ f.cfg.dynasty + 1 := by
    by_cases hz : s.cfg.dynasty = 0
    · omega
    · have hap := outerAuthenticated_prefix gp ha ⟨suf, he.symm⟩ (List.prefix_refl d)
      obtain ⟨h, root, u, _, hh, _, hu, _, hd⟩ :=
        rotation_trigger gp hp hap (by omega)
      have huc : entryState gp c h = some u := by
        rw [he]; exact entryState_append gp hu suf
      have huf := entryState_dynasty_mono gp huc hj' (by omega)
      omega
  exact ⟨by omega, by omega⟩

private theorem uses_of_captured_index (gp : FGParams)
    {c pre suf : List (FGBlock gp.n)} {s : ChainState gp.n gp.registry.App}
    {p : Snapshot (Fin gp.n)} (he : c = pre ++ suf)
    (hs : replay gp pre = some s) (hp : Captured gp c p)
    (hi : p.index = s.cfg.dynasty - 1 ∨ p.index = s.cfg.dynasty) : Uses s.cfg p := by
  have hc := replay_captured gp hs
  have hprev : Captured gp c s.cfg.previous := by
    rw [he]; exact captured_append gp hc.1 suf
  have hcur : Captured gp c s.cfg.current := by
    rw [he]; exact captured_append gp hc.2.1 suf
  have indices := cfg_indices gp hs
  rcases hi with hi | hi
  · exact Or.inl (captured_index_unique gp hp hprev (hi.trans indices.1.symm))
  · exact Or.inr (captured_index_unique gp hp hcur (hi.trans indices.2.1.symm))

/-- A shared trigger of the larger counting dynasty supplies one snapshot in
both counting pairs and both predecessor-height path pairs. -/
theorem common_snapshot_path_le (gp : FGParams)
    {c d pre suf other tail : List (FGBlock gp.n)}
    {s t f g : ChainState gp.n gp.registry.App} {j : Nat}
    (he : c = pre ++ suf) (hs : replay gp pre = some s)
    (he' : d = other ++ tail) (ht : replay gp other = some t)
    (hf : entryState gp c (j - 1) = some f)
    (hg : entryState gp d (j - 1) = some g)
    (hjs : j ≤ s.h) (hjt : j ≤ t.h) (hle : t.cfg.dynasty ≤ s.cfg.dynasty)
    (shared : 0 < s.cfg.dynasty → ∃ h u,
      h < j ∧ entryState gp c h = some u ∧ entryState gp d h = some u ∧
        u.cfg.dynasty + 1 = s.cfg.dynasty) :
    ∃ p, Uses s.cfg p ∧ Uses t.cfg p ∧ Uses f.cfg p ∧ Uses g.cfg p ∧
      Captured gp c p ∧ Captured gp d p := by
  obtain ⟨ss, hss, _, hds, _, _⟩ := (replay_origins gp hs).1
  obtain ⟨tt, htt, _, hdt, _, _⟩ := (replay_origins gp ht).1
  have hss' : entryState gp c s.h = some ss := by rw [he]; exact entryState_append gp hss suf
  have htt' : entryState gp d t.h = some tt := by rw [he']; exact entryState_append gp htt tail
  have hfs := entryState_dynasty_mono gp hf hss' (by omega)
  have hgt := entryState_dynasty_mono gp hg htt' (by omega)
  rw [hds] at hfs
  rw [hdt] at hgt
  obtain ⟨fp, fs, hef, hfp, _⟩ := entryState_prefix gp hf
  obtain ⟨gp', gs, heg, hgp, _⟩ := entryState_prefix gp hg
  have use (p : Snapshot (Fin gp.n)) (pc : Captured gp c p) (pd : Captured gp d p)
      (is : p.index = s.cfg.dynasty - 1 ∨ p.index = s.cfg.dynasty)
      (it : p.index = t.cfg.dynasty - 1 ∨ p.index = t.cfg.dynasty)
      (if' : p.index = f.cfg.dynasty - 1 ∨ p.index = f.cfg.dynasty)
      (ig : p.index = g.cfg.dynasty - 1 ∨ p.index = g.cfg.dynasty) :
      Uses s.cfg p ∧ Uses t.cfg p ∧ Uses f.cfg p ∧ Uses g.cfg p ∧
        Captured gp c p ∧ Captured gp d p :=
    ⟨uses_of_captured_index gp he hs pc is, uses_of_captured_index gp he' ht pd it,
      uses_of_captured_index gp hef hfp pc if', uses_of_captured_index gp heg hgp pd ig,
      pc, pd⟩
  by_cases hz : s.cfg.dynasty = 0
  · refine ⟨(initial gp).cfg.current, use _ (Or.inl (Or.inl rfl))
      (Or.inl (Or.inl rfl)) ?_ ?_ ?_ ?_⟩
    all_goals change 0 = _ - 1 ∨ 0 = _; omega
  · obtain ⟨h, u, hh, hu, hv, shift⟩ := shared (by omega)
    have huf := entryState_dynasty_mono gp hu hf (by omega)
    have hug := entryState_dynasty_mono gp hv hg (by omega)
    obtain ⟨up, us, _, hup, _⟩ := entryState_prefix gp hu
    have index := (cfg_indices gp hup).2.1
    obtain ⟨pc, pd, _, _⟩ := shared_snapshots gp hu hv
    refine ⟨u.cfg.current, use _ pc pd ?_ ?_ ?_ ?_⟩
    all_goals omega

/-- Accountability evidence retaining the common source on both opening paths. -/
def PathBadAt (gp : FGParams) (c d : List (FGBlock gp.n)) (j : Nat) : Prop :=
  ∃ a b qa qb E cc cd p f g x y,
    CountedAt gp c j a qa cc ∧ CountedAt gp d j b qb cd ∧
    entryState gp c (j - 1) = some f ∧ entryState gp d (j - 1) = some g ∧
    Uses a p ∧ Uses b p ∧ Uses f.cfg p ∧ Uses g.cfg p ∧
    Captured gp c p ∧ Captured gp d p ∧ 0 < total p.weights ∧
    Origin gp c j x ∧ Origin gp d j y ∧
    (∀ B ∈ d, B.root ≠ x) ∧ (∀ B ∈ c, B.root ≠ y) ∧
    E ⊆ qa ∩ qb ∧ (∀ v ∈ E, EvidenceAt c d j v) ∧
    2 * ((2 * total p.weights + 2) / 3) - total p.weights ≤ mass p.weights E

theorem pathBadAt_iff (gp : FGParams) (c d : List (FGBlock gp.n)) (j : Nat) :
    PathBadAt gp c d j ↔
    ∃ a b qa qb E cc cd p f g x y,
      CountedAt gp c j a qa cc ∧ CountedAt gp d j b qb cd ∧
      entryState gp c (j - 1) = some f ∧ entryState gp d (j - 1) = some g ∧
      Uses a p ∧ Uses b p ∧ Uses f.cfg p ∧ Uses g.cfg p ∧
      Captured gp c p ∧ Captured gp d p ∧ 0 < total p.weights ∧
      Origin gp c j x ∧ Origin gp d j y ∧
      (∀ B ∈ d, B.root ≠ x) ∧ (∀ B ∈ c, B.root ≠ y) ∧
      E ⊆ qa ∩ qb ∧ (∀ v ∈ E, EvidenceAt c d j v) ∧
      2 * ((2 * total p.weights + 2) / 3) - total p.weights ≤ mass p.weights E := by
  rfl

private theorem pathBadAt_symm (gp : FGParams) {c d : List (FGBlock gp.n)} {j : Nat}
    (h : PathBadAt gp c d j) : PathBadAt gp d c j := by
  obtain ⟨a, b, qa, qb, E, cc, cd, p, f, g, x, y, hc, hd, hf, hg,
    ua, ub, uf, ug, pc, pd, pos, ox, oy, nx, ny, sub, ev, bound⟩ := h
  exact ⟨b, a, qb, qa, E, cd, cc, p, g, f, y, x, hd, hc, hg, hf,
    ub, ua, ug, uf, pd, pc, pos, oy, ox, ny, nx,
    by simpa only [Finset.inter_comm] using sub,
    fun v hv => evidenceAt_symm (ev v hv), bound⟩

private def PathSafetyAt (gp : FGParams) (j : Nat) : Prop :=
  ∀ c d sc td root, replay gp c = some sc → replay gp d = some td →
    OuterAuthenticated gp c d → Finality gp c j root →
    (∃ B ∈ c, B.root = root) → (∀ B ∈ d, B.root ≠ root) → j < td.h →
    ∃ i, 2 ≤ i ∧ i ≤ j ∧ PathBadAt gp c d i

private theorem path_shared_trigger (gp : FGParams) (j : Nat)
    (lower : ∀ i, i < j → PathSafetyAt gp i)
    {c d pre suf : List (FGBlock gp.n)} {sc td s : ChainState gp.n gp.registry.App}
    (hc : replay gp c = some sc) (hd : replay gp d = some td)
    (ha : OuterAuthenticated gp c d) (he : c = pre ++ suf) (hp : replay gp pre = some s)
    (hj : s.hF < j) (htip : j < td.h)
    (no : ¬ ∃ i, 2 ≤ i ∧ i < j ∧ PathBadAt gp c d i) (pos : 0 < s.cfg.dynasty) :
    ∃ h u, h < j ∧ entryState gp c h = some u ∧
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
  exact ⟨h, u, by omega, huc, shared, hshift⟩

private theorem pathSafetyAt (gp : FGParams) : ∀ j, PathSafetyAt gp j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j lower =>
    intro c d sc td x hc hd ha hf hx missing htip
    by_cases earlier : ∃ i, 2 ≤ i ∧ i < j ∧ PathBadAt gp c d i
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
    have otherMissing : ∀ B ∈ c, B.root ≠ t.Th := by
      intro B hB hroot
      obtain ⟨v, hv, vy⟩ := (origin_iff gp d j t.Th).mp od
      have shared := shared_entryState gp hd hc (outerAuthenticated_symm gp ha) hv
        ⟨B, hB, hroot.trans vy.symm⟩
      have eq : u = v := Option.some.inj (hu.symm.trans shared)
      exact ne (vy.symm.trans (eq ▸ ux))
    obtain ⟨f, hfc⟩ := entryState_exists gp hc (j - 1) (by omega)
      (by have hb := (history_le_tip gp hc u (entryState_mem gp hu).1).1
          have hh := (entryState_mem gp hu).2; omega)
    obtain ⟨g, hgd⟩ := entryState_exists gp hd (j - 1) (by omega) (by omega)
    have common : ∃ p, Uses s.cfg p ∧ Uses t.cfg p ∧ Uses f.cfg p ∧ Uses g.cfg p ∧
        Captured gp c p ∧ Captured gp d p := by
      by_cases hle : t.cfg.dynasty ≤ s.cfg.dynasty
      · exact common_snapshot_path_le gp he hp he' hp' hfc hgd hs.le (by omega) hle
          (path_shared_trigger gp j lower hc hd ha he hp hF htip earlier)
      · have swapped : ¬ ∃ i, 2 ≤ i ∧ i < j ∧ PathBadAt gp d c i := by
          rintro ⟨i, hi, hij, bad⟩; exact earlier ⟨i, hi, hij, pathBadAt_symm gp bad⟩
        have hsc := (history_le_tip gp hc s (by
          rw [he]; exact (history_mono gp pre suf).subset (history_tip gp hp))).1
        have ho := replay_ordered gp hp'
        obtain ⟨p, ut, us, ug, uf, pd, pc⟩ := common_snapshot_path_le gp he' hp' he hp
          hgd hfc (by omega) hs.le (by omega)
          (path_shared_trigger gp j lower hd hc (outerAuthenticated_symm gp ha) he' hp'
            (by have := ho.hF_le_hj; have := ho.hj_lt_h; omega) (by omega) swapped)
        exact ⟨p, us, ut, uf, ug, pc, pd⟩
    obtain ⟨p, us, ut, uf, ug, pc, pd⟩ := common
    have hqa := dualQuorum_uses (countedAt_snapshots gp countC).2.2.2.2 us
    have hqb := dualQuorum_uses (countedAt_snapshots gp countD).2.2.2.2 ut
    refine ⟨j, hj2, le_rfl, s.cfg, t.cfg, qa, qb, qa ∩ qb, cc, cd, p,
      f, g, x, t.Th, countC, countD, hfc, hgd, us, ut, uf, ug, pc, pd,
      hqa.1, oc, od, missing, otherMissing, Finset.Subset.refl _, ?_,
      quorum_intersection p qa qb hqa hqb⟩
    intro v hv
    obtain ⟨att, hat, hav, haf⟩ := sf v (Finset.mem_inter.mp hv).1
    obtain ⟨bt, hbt, hbv, hbh, hbT⟩ := sp v (Finset.mem_inter.mp hv).2
    exact evidenceAt_of_finality_crossing hat hbt hav hbv haf hbh hbT ne

/-- Conflicting final checkpoints yield evidence whose common snapshot is also
used by the passed tests opening both conflicting read paths. -/
theorem chainPathAccountability (gp : FGParams)
    {c d : List (FGBlock gp.n)} {s t : ChainState gp.n gp.registry.App}
    (hc : replay gp c = some s) (hd : replay gp d = some t)
    (ha : OuterAuthenticated gp c d) (conflict : Conflict c d s.F t.F) :
    ∃ j, 2 ≤ j ∧ j ≤ min s.hF t.hF ∧ PathBadAt gp c d j := by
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
  by_cases hle : s.hF ≤ t.hF
  · obtain ⟨j, hj, hjf, bad⟩ := pathSafetyAt gp s.hF c d s t s.F hc hd ha
      finalC conflict.1 conflict.2.2.1 (by have := ht.hF_le_hj; have := ht.hj_lt_h; omega)
    exact ⟨j, hj, by omega, bad⟩
  · obtain ⟨j, hj, hjf, bad⟩ := pathSafetyAt gp t.hF d c t s t.F hd hc
      (outerAuthenticated_symm gp ha) finalD conflict.2.1 conflict.2.2.2
      (by have := hs.hF_le_hj; have := hs.hj_lt_h; omega)
    exact ⟨j, hj, by omega, pathBadAt_symm gp bad⟩

end Consensus.Goldilocks.Dynasty
end
