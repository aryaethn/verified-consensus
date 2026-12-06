module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Invariants

public section
namespace Consensus.Goldilocks.Dynasty

/-- Includes the implicit genesis state, followed by every successful prefix replay. -/
def history (gp : FGParams) (c : List (FGBlock gp.n)) :
    List (ChainState gp.n gp.registry.App) :=
  ((List.range (c.length + 1)).map (fun i => replay gp (c.take i))).filterMap id

theorem history_nil (gp : FGParams) : history gp [] = [initial gp] := by
  simp [history, replay]

theorem history_append (gp : FGParams) (c : List (FGBlock gp.n)) (B : FGBlock gp.n) :
    history gp (c ++ [B]) = history gp c ++ (replay gp (c ++ [B])).toList := by
  unfold history
  simp only [List.length_append, List.length_singleton]
  rw [List.range_succ]
  simp only [List.map_append,
    List.map_singleton, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  have he : (List.range (c.length + 1)).map (fun i => replay gp ((c ++ [B]).take i)) =
      (List.range (c.length + 1)).map (fun i => replay gp (c.take i)) := by
    apply List.map_congr_left
    intro i hi
    rw [List.take_append_of_le_length (by have := List.mem_range.mp hi; omega)]
  rw [he]
  have ht : (c ++ [B]).take (c.length + 1) = c ++ [B] := by simp
  rw [ht]
  cases replay gp (c ++ [B]) <;> rfl

theorem history_mono (gp : FGParams) (c d : List (FGBlock gp.n)) :
    history gp c <+: history gp (c ++ d) := by
  induction d using List.reverseRecOn with
  | nil => simp
  | append_singleton d B ih =>
    rw [← List.append_assoc, history_append]
    exact ih.trans (List.prefix_append _ _)

theorem history_tip (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (h : replay gp c = some s) : s ∈ history gp c := by
  unfold history
  apply List.mem_filterMap.mpr
  refine ⟨some s, ?_, rfl⟩
  apply List.mem_map.mpr
  exact ⟨c.length, List.mem_range.mpr (by omega), by simpa using h⟩

theorem history_le_tip (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hc : replay gp c = some s) :
    ∀ u ∈ history gp c, u.h ≤ s.h ∧ u.cfg.dynasty ≤ s.cfg.dynasty ∧ u.hF ≤ s.hF := by
  apply replay_induction gp (P := fun c s => ∀ u ∈ history gp c,
    u.h ≤ s.h ∧ u.cfg.dynasty ≤ s.cfg.dynasty ∧ u.hF ≤ s.hF) ?_ ?_ hc
  · intro u hu
    rw [history_nil, List.mem_singleton] at hu
    subst u
    exact ⟨le_rfl, le_rfl, le_rfl⟩
  · intro c s B t hc ih ht u hu
    rw [history_append, replay_append, hc] at hu
    simp only [Option.bind_some, ht, Option.toList_some, List.mem_append,
      List.mem_singleton] at hu
    rcases hu with hu | rfl
    · obtain ⟨hh, hd, hf⟩ := ih u hu
      have hs := stateTransition_height gp ht
      have he := stateTransition_dynasty gp ht
      have hm := stateTransition_finalized_mono gp hc ht
      rcases hs with hs | hs <;> rcases he with he | he <;> exact ⟨by omega, by omega, by omega⟩
    · exact ⟨le_rfl, le_rfl, le_rfl⟩

/-- First state of a height, including the shared implicit height-one genesis entry. -/
def entryState (gp : FGParams) (c : List (FGBlock gp.n)) (j : Nat) :
    Option (ChainState gp.n gp.registry.App) :=
  (history gp c).find? (fun s => s.h == j)

theorem entryState_append (gp : FGParams) {c : List (FGBlock gp.n)} {j : Nat}
    {s : ChainState gp.n gp.registry.App} (h : entryState gp c j = some s)
    (d : List (FGBlock gp.n)) : entryState gp (c ++ d) j = some s := by
  obtain ⟨tail, he⟩ := history_mono gp c d
  unfold entryState at *
  rw [← he, List.find?_append]
  simp [h]

theorem entryState_one (gp : FGParams) (c : List (FGBlock gp.n)) :
    entryState gp c 1 = some (initial gp) := by
  have hi : entryState gp [] 1 = some (initial gp) := by
    simp [entryState, history_nil, initial, FG.ChainState.init]
  exact entryState_append gp hi c

theorem entryState_new (gp : FGParams) {c : List (FGBlock gp.n)}
    {s t : ChainState gp.n gp.registry.App} {B : FGBlock gp.n}
    (hc : replay gp c = some s) (ht : stateTransition gp s B = some t) (hh : s.h < t.h) :
    entryState gp (c ++ [B]) t.h = some t := by
  have hn : (history gp c).find? (fun u => u.h == t.h) = none := by
    apply List.find?_eq_none.mpr
    intro u hu he
    have hb := (history_le_tip gp hc u hu).1
    have hhe : u.h = t.h := by simpa using he
    omega
  simp [entryState, history_append, List.find?_append, hn, replay_append, hc, ht]

theorem entryState_exists (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hc : replay gp c = some s) :
    ∀ j, 1 ≤ j → j ≤ s.h → ∃ u, entryState gp c j = some u := by
  apply replay_induction gp (P := fun c s => ∀ j, 1 ≤ j → j ≤ s.h →
    ∃ u, entryState gp c j = some u) ?_ ?_ hc
  · intro j hj hh
    have he : j = 1 := by change j ≤ 1 at hh; omega
    subst j
    exact ⟨initial gp, by simp [entryState, history_nil, initial, FG.ChainState.init]⟩
  · intro c s B t hc ih ht j hj hh
    by_cases hold : j ≤ s.h
    · obtain ⟨u, hu⟩ := ih j hj hold
      exact ⟨u, entryState_append gp hu [B]⟩
    · have hstep := stateTransition_height gp ht
      have he : j = t.h := by rcases hstep with hstep | hstep <;> omega
      subst j
      exact ⟨t, entryState_new gp hc ht (by omega)⟩

theorem stateTransition_entry (gp : FGParams)
    {s t : ChainState gp.n gp.registry.App} {B : FGBlock gp.n}
    (ht : stateTransition gp s B = some t) :
    (t.h = s.h ∧ t.Th = s.Th ∧ t.cfg.dynasty = s.cfg.dynasty ∧
      t.cfg.previous = s.cfg.previous ∧ t.cfg.current = s.cfg.current) ∨
    (t.h = s.h + 1 ∧ t.Th = B.root) := by
  obtain ⟨_, rfl⟩ := (stateTransition_eq_some gp).mp ht
  have hm := countingState_fields s B
  have hp := finalizedCountingState_fields s.cfg (countingState s B)
  have hl : (finalizedCountingState s.cfg (countingState s B)).L = B.root := by
    unfold finalizedCountingState
    cases bestFinal s.cfg (countingState s B) <;> rfl
  rcases heightEvents_cases gp.toFGParams s.cfg (countingState s B) with
    ⟨_, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, he⟩
  · right
    simp only [he, FG.ChainState.advance]
    exact ⟨congrArg (· + 1) (hp.1.trans hm.1), hl⟩
  · right
    simp only [he, FG.ChainState.advance]
    exact ⟨congrArg (· + 1) (hp.1.trans hm.1), hl⟩
  · left
    have hh := hp.1.trans hm.1
    simp only [he]
    refine ⟨hh, hp.2.1.trans hm.2.1, ?_⟩
    simp [rotate, hh]

/-- Pending entries remember their opening state, not the snapshot at later counting. -/
def Origin (gp : FGParams) (c : List (FGBlock gp.n)) (j root : Nat) : Prop :=
  ∃ u, entryState gp c j = some u ∧ u.Th = root

theorem origin_iff (gp : FGParams) (c : List (FGBlock gp.n)) (j root : Nat) :
    Origin gp c j root ↔ ∃ u, entryState gp c j = some u ∧ u.Th = root := by rfl

theorem origin_append (gp : FGParams) {c : List (FGBlock gp.n)} {j root : Nat}
    (ho : Origin gp c j root) (d : List (FGBlock gp.n)) : Origin gp (c ++ d) j root := by
  obtain ⟨u, hu, hr⟩ := (origin_iff gp c j root).mp ho
  exact (origin_iff gp (c ++ d) j root).mpr ⟨u, entryState_append gp hu d, hr⟩

theorem replay_origins (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hc : replay gp c = some s) :
    (∃ u, entryState gp c s.h = some u ∧ u.Th = s.Th ∧
      u.cfg.dynasty = s.cfg.dynasty ∧ u.cfg.previous = s.cfg.previous ∧
      u.cfg.current = s.cfg.current) ∧
    (∀ p ∈ s.pending, Origin gp c p.1 p.2) := by
  apply replay_induction gp (P := fun c s =>
    (∃ u, entryState gp c s.h = some u ∧ u.Th = s.Th ∧
      u.cfg.dynasty = s.cfg.dynasty ∧ u.cfg.previous = s.cfg.previous ∧
      u.cfg.current = s.cfg.current) ∧
    (∀ p ∈ s.pending, Origin gp c p.1 p.2)) ?_ ?_ hc
  · exact ⟨⟨initial gp, by simp [entryState, history_nil, initial, FG.ChainState.init],
      rfl, rfl, rfl, rfl⟩, by simp [initial, FG.ChainState.init]⟩
  · intro c s B t hc ih ht
    have current : ∃ u, entryState gp (c ++ [B]) t.h = some u ∧ u.Th = t.Th ∧
        u.cfg.dynasty = t.cfg.dynasty ∧ u.cfg.previous = t.cfg.previous ∧
        u.cfg.current = t.cfg.current := by
      rcases stateTransition_entry gp ht with ⟨hh, he, hd, hp, hq⟩ | ⟨hh, _⟩
      · obtain ⟨u, hu, heq, hdu, hpu, hqu⟩ := ih.1
        exact ⟨u, hh ▸ entryState_append gp hu [B], heq.trans he.symm,
          hdu.trans hd.symm, hpu.trans hp.symm, hqu.trans hq.symm⟩
      · exact ⟨t, entryState_new gp hc ht (by omega), rfl, rfl, rfl, rfl⟩
    refine ⟨current, ?_⟩
    have old : ∀ p ∈ s.pending, Origin gp (c ++ [B]) p.1 p.2 := by
      intro p hp
      obtain ⟨u, hu, he⟩ := ih.2 p hp
      exact ⟨u, entryState_append gp hu [B], he⟩
    have own : Origin gp (c ++ [B]) s.h s.Th := by
      obtain ⟨u, hu, he, _⟩ := ih.1
      exact ⟨u, entryState_append gp hu [B], he⟩
    obtain ⟨_, rfl⟩ := (stateTransition_eq_some gp).mp ht
    intro p hp
    rcases heightEvents_cases gp.toFGParams s.cfg (countingState s B) with
      ⟨_, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, he⟩
    · simp only [he, FG.ChainState.advance, List.mem_singleton] at hp
      subst p
      have hm := countingState_fields s B
      have hf := finalizedCountingState_fields s.cfg (countingState s B)
      simpa only [hf.1, hf.2.1, hm.1, hm.2.1] using own
    · simp only [he, FG.ChainState.advance] at hp
      obtain ⟨F, hF, hf, _⟩ := finalizedCountingState_eq s.cfg (countingState s B)
      rw [hf] at hp
      exact old p ((countingState_fields s B).2.2.2.2 ▸ List.mem_of_mem_filter hp)
    · simp only [he] at hp
      obtain ⟨F, hF, hf, _⟩ := finalizedCountingState_eq s.cfg (countingState s B)
      rw [hf] at hp
      exact old p ((countingState_fields s B).2.2.2.2 ▸ List.mem_of_mem_filter hp)

theorem replay_finalized_origin (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hc : replay gp c = some s) :
    0 < s.hF → Origin gp c s.hF s.F := by
  apply replay_induction gp (P := fun c s => 0 < s.hF → Origin gp c s.hF s.F) ?_ ?_ hc
  · intro hn
    change 0 < 0 at hn
    omega
  · intro c s B t hc ih ht hj
    rcases stateTransition_finality gp ht with ⟨hh, he⟩ | hb
    · obtain ⟨u, hu, heq⟩ := ih (hh ▸ hj)
      exact ⟨u, hh ▸ entryState_append gp hu [B], heq.trans he.symm⟩
    · have hp := (bestFinal_mem s.cfg (countingState s B) hb).1
      rw [(countingState_fields s B).2.2.2.2] at hp
      obtain ⟨u, hu, heq⟩ := (replay_origins gp hc).2 _ hp
      exact ⟨u, entryState_append gp hu [B], heq⟩

theorem entryState_mem (gp : FGParams) {c : List (FGBlock gp.n)} {j : Nat}
    {u : ChainState gp.n gp.registry.App} (hu : entryState gp c j = some u) :
    u ∈ history gp c ∧ u.h = j := by
  exact ⟨List.mem_of_find?_eq_some hu, by simpa using List.find?_some hu⟩

theorem history_prefix (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hs : s ∈ history gp c) :
    ∃ i, i ≤ c.length ∧ replay gp (c.take i) = some s := by
  simp only [history, List.mem_filterMap, List.mem_map, List.mem_range] at hs
  obtain ⟨_, ⟨i, hi, rfl⟩, hp⟩ := hs
  exact ⟨i, by omega, hp⟩

theorem entryState_prefix (gp : FGParams) {c : List (FGBlock gp.n)} {j : Nat}
    {u : ChainState gp.n gp.registry.App} (hu : entryState gp c j = some u) :
    ∃ pre suf, c = pre ++ suf ∧ replay gp pre = some u ∧ entryState gp pre j = some u := by
  obtain ⟨hm, hj⟩ := entryState_mem gp hu
  obtain ⟨i, hi, hp⟩ := history_prefix gp hm
  obtain ⟨v, hv, _, _, _, _⟩ := (replay_origins gp hp).1
  have hvfull := entryState_append gp hv (c.drop i)
  rw [List.take_append_drop, hj, hu] at hvfull
  have he : u = v := Option.some.inj hvfull
  subst v
  exact ⟨c.take i, c.drop i, (List.take_append_drop _ _).symm, hp, hj ▸ hv⟩

theorem entryState_dynasty_mono (gp : FGParams) {c : List (FGBlock gp.n)}
    {i j : Nat} {u v : ChainState gp.n gp.registry.App}
    (hu : entryState gp c i = some u) (hv : entryState gp c j = some v) (hij : i ≤ j) :
    u.cfg.dynasty ≤ v.cfg.dynasty := by
  obtain ⟨pre, suf, rfl, hp, _⟩ := entryState_prefix gp hv
  have hi := (entryState_mem gp hu).2
  have hj := (entryState_mem gp hv).2
  obtain ⟨uPre, _, _, hup, _⟩ := entryState_prefix gp hu
  have hpos := (replay_ordered gp hup).one_le_h
  obtain ⟨w, hw⟩ := entryState_exists gp hp i (hi ▸ hpos) (by omega)
  have hwfull := entryState_append gp hw suf
  have he : w = u := Option.some.inj (hwfull.symm.trans hu)
  subst w
  exact (history_le_tip gp hp u (entryState_mem gp hw).1).2.1

theorem stateTransition_latest (gp : FGParams)
    {s t : ChainState gp.n gp.registry.App} {B : FGBlock gp.n}
    (ht : stateTransition gp s B = some t) : t.L = B.root ∧ t.s = B.slot := by
  obtain ⟨_, rfl⟩ := (stateTransition_eq_some gp).mp ht
  have hl : (finalizedCountingState s.cfg (countingState s B)).L = B.root ∧
      (finalizedCountingState s.cfg (countingState s B)).s = B.slot := by
    have hs : ∀ (as : List (FG.Att gp.n)) (u : FG.ChainState gp.n),
        (as.foldl FG.ChainState.processAtt u).s = u.s := by
      intro as
      induction as with
      | nil => intro u; rfl
      | cons a as ih =>
        intro u
        rw [List.foldl_cons, ih]
        unfold FG.ChainState.processAtt
        cases a.fin <;> simp only <;> split_ifs <;> rfl
    unfold finalizedCountingState
    cases bestFinal s.cfg (countingState s B) <;> exact ⟨rfl, hs B.atts _⟩
  rcases heightEvents_cases gp.toFGParams s.cfg (countingState s B) with
    ⟨_, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, he⟩ <;> simpa only [he, FG.ChainState.advance] using hl

theorem replay_latest (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hc : replay gp c = some s) :
    (c = [] ∧ s = initial gp) ∨ ∃ pre B, c = pre ++ [B] ∧ s.L = B.root ∧ s.s = B.slot := by
  induction c using List.reverseRecOn generalizing s with
  | nil => cases hc; exact Or.inl ⟨rfl, rfl⟩
  | append_singleton c B ih =>
    rw [replay_append, Option.bind_eq_some_iff] at hc
    obtain ⟨t, _, ht⟩ := hc
    exact Or.inr ⟨c, B, rfl, stateTransition_latest gp ht⟩

/-- A non-genesis height entry is an actual block of the authenticated outer history. -/
theorem replay_entry_mem (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hc : replay gp c = some s) :
    s.Th = gp.genesis ∨ ∃ B ∈ c, B.root = s.Th := by
  apply replay_induction gp (P := fun c s => s.Th = gp.genesis ∨ ∃ B ∈ c, B.root = s.Th)
    (Or.inl rfl) ?_ hc
  intro c s B t _ ih ht
  rcases stateTransition_entry gp ht with ⟨_, he, _⟩ | ⟨_, he⟩
  · rw [he]
    rcases ih with ih | ⟨b, hb, heq⟩
    · exact Or.inl ih
    · exact Or.inr ⟨b, List.mem_append_left _ hb, heq⟩
  · exact Or.inr ⟨B, by simp, he.symm⟩

theorem entryState_latest (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hc : replay gp c = some s) :
    ∀ j u, entryState gp c j = some u → u.L = u.Th := by
  apply replay_induction gp (P := fun c _ =>
    ∀ j u, entryState gp c j = some u → u.L = u.Th) ?_ ?_ hc
  · intro j u hu
    simp only [entryState, history_nil, List.find?_cons, List.find?_nil] at hu
    split at hu
    · cases hu; rfl
    · cases hu
  · intro c s B t hc ih ht j u hu
    change ((history gp (c ++ [B])).find? (fun s => s.h == j)) = some u at hu
    rw [history_append, List.find?_append] at hu
    change (entryState gp c j).or _ = some u at hu
    cases hf : entryState gp c j with
    | some v =>
      simp only [hf] at hu
      have he : v = u := Option.some.inj hu
      subst u
      exact ih j v hf
    | none =>
      simp only [hf, replay_append, hc, Option.bind_some, ht,
        Option.toList_some, List.find?_cons, List.find?_nil] at hu
      split at hu
      · rename_i hj
        have hju : t.h = j := by simpa using hj
        cases hu
        rcases stateTransition_entry gp ht with ⟨hh, _⟩ | ⟨_, he⟩
        · obtain ⟨v, hv, _⟩ := (replay_origins gp hc).1
          rw [← hh, hju, hf] at hv
          cases hv
        · exact (stateTransition_latest gp ht).1.trans he.symm
      · cases hu

theorem replay_current_origin (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hc : replay gp c = some s) :
    Origin gp c s.h s.Th := by
  obtain ⟨u, hu, hr, _⟩ := (replay_origins gp hc).1
  exact (origin_iff gp c s.h s.Th).mpr ⟨u, hu, hr⟩

theorem origin_prefix (gp : FGParams) {c d : List (FGBlock gp.n)} {j root : Nat}
    (ho : Origin gp c j root) (hp : c.IsPrefix d) : Origin gp d j root := by
  obtain ⟨suf, rfl⟩ := hp
  exact origin_append gp ho suf

end Consensus.Goldilocks.Dynasty
end
