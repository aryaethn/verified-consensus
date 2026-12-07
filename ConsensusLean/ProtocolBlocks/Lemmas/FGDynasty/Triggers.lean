module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Authentication
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Signers

public section
namespace Consensus.Goldilocks.Dynasty

theorem stateTransition_slot_entry (gp : FGParams)
    {s t : ChainState gp.n gp.registry.App} {B : FGBlock gp.n}
    (ht : stateTransition gp s B = some t) :
    (t.h = s.h ∧ t.ThSlot = s.ThSlot) ∨ (t.h = s.h + 1 ∧ t.ThSlot = B.slot) := by
  obtain ⟨_, rfl⟩ := (stateTransition_eq_some gp).mp ht
  have hm : (countingState s B).ThSlot = s.ThSlot ∧
      (countingState s B).s = B.slot := by
    have fields : ∀ (as : List (FG.Att gp.n)) (u : FG.ChainState gp.n),
        (as.foldl FG.ChainState.processAtt u).ThSlot = u.ThSlot ∧
        (as.foldl FG.ChainState.processAtt u).s = u.s := by
      intro as
      induction as with
      | nil => intro u; exact ⟨rfl, rfl⟩
      | cons a as ih =>
        intro u
        rw [List.foldl_cons, (ih _).1, (ih _).2]
        unfold FG.ChainState.processAtt
        cases a.fin <;> simp only <;> split_ifs <;> exact ⟨rfl, rfl⟩
    exact fields B.atts { s.toChainState with s := B.slot }
  obtain ⟨F, hF, hf, _⟩ := finalizedCountingState_eq s.cfg (countingState s B)
  have hh := (countingState_fields s B).1
  rcases heightEvents_cases gp.toFGParams s.cfg (countingState s B) with
    ⟨_, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, he⟩
  · right; simp only [he, FG.ChainState.advance, hf]; exact ⟨by omega, hm.2⟩
  · right; simp only [he, FG.ChainState.advance, hf]; exact ⟨by omega, hm.2⟩
  · left; simp only [he, hf]; exact ⟨(countingState_fields s B).1, hm.1⟩

theorem replay_entry_slot_bound (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hc : replay gp c = some s) :
    s.ThSlot ≤ s.s ∧ ∀ u ∈ history gp c, u.ThSlot ≤ s.s := by
  apply replay_induction gp (P := fun c s =>
    s.ThSlot ≤ s.s ∧ ∀ u ∈ history gp c, u.ThSlot ≤ s.s) ?_ ?_ hc
  · exact ⟨le_rfl, by simp only [history_nil, List.mem_singleton]; intro u h; subst u; rfl⟩
  · intro c s B t hc ih ht
    have hslot := ((stateTransition_eq_some gp).mp ht).1.1
    have latest := (stateTransition_latest gp ht).2
    have entry : t.ThSlot ≤ t.s := by
      rcases stateTransition_slot_entry gp ht with ⟨_, he⟩ | ⟨_, he⟩ <;>
        rw [he, latest]
      omega
    refine ⟨entry, ?_⟩
    intro u hu
    rw [history_append, replay_append, hc] at hu
    simp only [Option.bind_some, ht, Option.toList_some, List.mem_append,
      List.mem_singleton] at hu
    rcases hu with hu | rfl
    · have := ih.2 u hu; omega
    · exact entry

/-- A rotation starts strictly after every prior entry slot. -/
theorem replay_entry_floor (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hc : replay gp c = some s) :
    ∀ u ∈ history gp c, s.cfg.startSlot ≤ u.ThSlot → s.cfg.dynasty ≤ u.cfg.dynasty := by
  apply replay_induction gp (P := fun c s => ∀ u ∈ history gp c,
    s.cfg.startSlot ≤ u.ThSlot → s.cfg.dynasty ≤ u.cfg.dynasty) ?_ ?_ hc
  · intro u hu _
    rw [history_nil, List.mem_singleton] at hu
    subst u; exact le_rfl
  · intro c s B t hc ih ht u hu hs
    rw [history_append, replay_append, hc] at hu
    simp only [Option.bind_some, ht, Option.toList_some, List.mem_append,
      List.mem_singleton] at hu
    rcases hu with hu | rfl
    · have bound := (replay_entry_slot_bound gp hc).2 u hu
      have hslot := ((stateTransition_eq_some gp).mp ht).1.1
      obtain ⟨_, rfl⟩ := (stateTransition_eq_some gp).mp ht
      simp only at hs ⊢
      unfold rotate at hs ⊢
      split_ifs at hs ⊢ with hr
      · dsimp only at hs; omega
      · exact ih u hu hs
    · exact le_rfl

theorem replay_slots (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hc : replay gp c = some s) :
    (∀ B ∈ c, B.slot ≤ s.s) ∧
      ((∀ B ∈ c, ∀ C ∈ c, B.root = C.root → B = C) →
        ∀ B ∈ c, s.slots B.root = B.slot) := by
  apply replay_induction gp (P := fun c s => (∀ B ∈ c, B.slot ≤ s.s) ∧
    ((∀ B ∈ c, ∀ C ∈ c, B.root = C.root → B = C) →
      ∀ B ∈ c, s.slots B.root = B.slot)) ?_ ?_ hc
  · simp
  · intro c s B t hc ih ht
    have hslot := ((stateTransition_eq_some gp).mp ht).1.1
    have latest := (stateTransition_latest gp ht).2
    have table : t.slots = Function.update s.slots B.root B.slot :=
      congrArg ChainState.slots ((stateTransition_eq_some gp).mp ht).2.symm
    refine ⟨?_, ?_⟩
    · intro C hC
      rcases List.mem_append.mp hC with hC | hC
      · have := ih.1 C hC; omega
      · have he := List.mem_singleton.mp hC; subst C; omega
    · intro auth C hC
      rw [table]
      rcases List.mem_append.mp hC with hC | hC
      · by_cases he : C.root = B.root
        · rw [he, Function.update_self]
          exact congrArg (·.slot) (auth B (by simp) C (by simp [hC]) he.symm)
        · rw [Function.update_of_ne he]
          exact ih.2 (fun X hX Y hY h => auth X (by simp [hX]) Y (by simp [hY]) h) C hC
      · have he := List.mem_singleton.mp hC; subst C; simp

theorem replay_entry_stamp (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hc : replay gp c = some s) :
    (s.Th = gp.genesis ∧ s.ThSlot = 0) ∨ ∃ B ∈ c, B.root = s.Th ∧ B.slot = s.ThSlot := by
  apply replay_induction gp (P := fun c s =>
    (s.Th = gp.genesis ∧ s.ThSlot = 0) ∨ ∃ B ∈ c, B.root = s.Th ∧ B.slot = s.ThSlot)
    (Or.inl ⟨rfl, rfl⟩) ?_ hc
  intro c s B t _ ih ht
  rcases stateTransition_entry gp ht with ⟨hh, hr, _⟩ | ⟨hh, hr⟩ <;>
    rcases stateTransition_slot_entry gp ht with ⟨hh', hs⟩ | ⟨hh', hs⟩
  · rw [hr, hs]
    exact ih.imp_right (fun ⟨C, hC, he⟩ => ⟨C, List.mem_append_left _ hC, he⟩)
  · omega
  · omega
  · exact Or.inr ⟨B, by simp, hr.symm, hs.symm⟩

theorem entryState_slot_latest (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hc : replay gp c = some s) :
    ∀ j u, entryState gp c j = some u → u.ThSlot = u.s := by
  apply replay_induction gp (P := fun c _ =>
    ∀ j u, entryState gp c j = some u → u.ThSlot = u.s) ?_ ?_ hc
  · intro j u hu
    have ⟨hm, _⟩ := entryState_mem gp hu
    rw [history_nil, List.mem_singleton] at hm
    subst u; rfl
  · intro c s B t hc ih ht j u hu
    have mem := (entryState_mem gp hu).1
    rw [history_append, replay_append, hc] at mem
    simp only [Option.bind_some, ht, Option.toList_some, List.mem_append,
      List.mem_singleton] at mem
    rcases mem with mem | rfl
    · obtain ⟨i, hi, hp⟩ := history_prefix gp mem
      have huj := (entryState_mem gp hu).2
      obtain ⟨w, hw, _, _, _, _⟩ := (replay_origins gp hp).1
      have hwc := entryState_append gp hw (c.drop i)
      rw [List.take_append_drop, huj] at hwc
      have hwfull := entryState_append gp hwc [B]
      have hwu : w = u := Option.some.inj (hwfull.symm.trans hu)
      subst w
      exact ih j u hwc
    · rcases stateTransition_slot_entry gp ht with ⟨hh, _⟩ | ⟨_, hs⟩
      · obtain ⟨w, hw, _⟩ := (replay_origins gp hc).1
        have hju := (entryState_mem gp hu).2
        have hwfull := entryState_append gp hw [B]
        rw [← hh, hju, hu] at hwfull
        have hwt : u = w := Option.some.inj hwfull
        have hslot := ((stateTransition_eq_some gp).mp ht).1.1
        have hsbound := (replay_entry_slot_bound gp hc).2 w (entryState_mem gp hw).1
        have hl := (stateTransition_latest gp ht).2
        have he := ih s.h w hw
        rw [he, ← hwt] at hsbound
        omega
      · exact hs.trans (stateTransition_latest gp ht).2.symm

theorem replay_slots_genesis (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hc : replay gp c = some s)
    (hn : ∀ B ∈ c, B.root ≠ gp.genesis) : s.slots gp.genesis = 0 := by
  suffices (∀ B ∈ c, B.root ≠ gp.genesis) → s.slots gp.genesis = 0 from this hn
  apply replay_induction gp (P := fun c s =>
    (∀ B ∈ c, B.root ≠ gp.genesis) → s.slots gp.genesis = 0) ?_ ?_ hc
  · intro _; rfl
  · intro c s B t _ ih ht hn
    have he : t.slots = Function.update s.slots B.root B.slot :=
      congrArg ChainState.slots ((stateTransition_eq_some gp).mp ht).2.symm
    rw [he, Function.update_of_ne (hn B (by simp)).symm]
    exact ih (fun C hC => hn C (by simp [hC]))

theorem entryState_slots (gp : FGParams) {c d : List (FGBlock gp.n)}
    {s u : ChainState gp.n gp.registry.App} {j : Nat}
    (hc : replay gp c = some s) (ha : OuterAuthenticated gp c d)
    (hu : entryState gp c j = some u) : s.slots u.Th = u.ThSlot := by
  obtain ⟨pre, suf, he, hp, _⟩ := entryState_prefix gp hu
  rcases replay_entry_stamp gp hp with ⟨hr, hs⟩ | ⟨B, hb, hr, hs⟩
  · rw [hr, hs]
    exact replay_slots_genesis gp hc (fun B hB => ha.2.2.1 B (List.mem_append_left _ hB))
  · rw [← hr, ← hs]
    apply (replay_slots gp hc).2
      (fun B hB C hC h => ha.2.2.2 B (List.mem_append_left _ hB)
        C (List.mem_append_left _ hC) h) B
    rw [he]
    exact List.mem_append_left _ hb

theorem stateTransition_rotation (gp : FGParams)
    {s t : ChainState gp.n gp.registry.App} {B : FGBlock gp.n}
    (ht : stateTransition gp s B = some t) (hd : s.cfg.dynasty < t.cfg.dynasty) :
    s.h < t.h ∧ 0 < t.hF ∧ s.cfg.startSlot ≤ t.slots t.F ∧
      t.cfg.dynasty = s.cfg.dynasty + 1 := by
  obtain ⟨_, rfl⟩ := (stateTransition_eq_some gp).mp ht
  dsimp only at hd ⊢
  unfold rotate at hd ⊢
  split_ifs at hd ⊢ with hr
  · exact ⟨hr.1, hr.2.1, hr.2.2, rfl⟩
  · exact (Nat.lt_irrefl _ hd).elim

theorem rotation_trigger_origin (gp : FGParams)
    {c d : List (FGBlock gp.n)} {s t : ChainState gp.n gp.registry.App} {B : FGBlock gp.n}
    (hc : replay gp c = some s) (ht : stateTransition gp s B = some t)
    (ha : OuterAuthenticated gp (c ++ [B]) d) (hd : s.cfg.dynasty < t.cfg.dynasty) :
    ∃ u, entryState gp (c ++ [B]) t.hF = some u ∧ u.Th = t.F ∧
      u.cfg.dynasty = s.cfg.dynasty ∧ 1 ≤ t.hF ∧ t.hF < t.h ∧
      t.cfg.dynasty = s.cfg.dynasty + 1 := by
  have hr := stateTransition_rotation gp ht hd
  have hfull : replay gp (c ++ [B]) = some t := by rw [replay_append, hc]; exact ht
  have ho : Origin gp c t.hF t.F := by
    rcases stateTransition_finality gp ht with ⟨hh, he⟩ | hb
    · rw [hh, he]; exact replay_finalized_origin gp hc (hh ▸ hr.2.1)
    · apply (replay_origins gp hc).2 (t.hF, t.F)
      rw [← (countingState_fields s B).2.2.2.2]
      exact (bestFinal_mem s.cfg (countingState s B) hb).1
  obtain ⟨u, hu, he⟩ := (origin_iff gp c t.hF t.F).mp ho
  have hufull := entryState_append gp hu [B]
  have hslot := entryState_slots gp hfull ha hufull
  have hfloor := replay_entry_floor gp hc u (entryState_mem gp hu).1
    (by rw [he] at hslot; omega)
  have hupper := (history_le_tip gp hc u (entryState_mem gp hu).1).2.1
  have horder := replay_ordered gp hfull
  exact ⟨u, hufull, he, by omega, by omega,
    lt_of_le_of_lt horder.hF_le_hj horder.hj_lt_h, hr.2.2.2⟩

/-- Positive finality at a successful prefix, not necessarily the terminal finalization. -/
def Finality (gp : FGParams) (c : List (FGBlock gp.n)) (j root : Nat) : Prop :=
  ∃ pre suf s, c = pre ++ suf ∧ replay gp pre = some s ∧ 1 ≤ j ∧ s.hF = j ∧ s.F = root

theorem finality_iff (gp : FGParams) (c : List (FGBlock gp.n)) (j root : Nat) :
    Finality gp c j root ↔ ∃ pre suf s, c = pre ++ suf ∧
      replay gp pre = some s ∧ 1 ≤ j ∧ s.hF = j ∧ s.F = root := by rfl

theorem finality_append (gp : FGParams) {c : List (FGBlock gp.n)} {j root : Nat}
    (hf : Finality gp c j root) (d : List (FGBlock gp.n)) : Finality gp (c ++ d) j root := by
  obtain ⟨pre, suf, s, he, hs, hj, hh, hr⟩ := (finality_iff gp c j root).mp hf
  exact (finality_iff gp (c ++ d) j root).mpr
    ⟨pre, suf ++ d, s, by simp only [he, List.append_assoc], hs, hj, hh, hr⟩

/-- Every positive counting dynasty has a finalized trigger from its predecessor. -/
theorem rotation_trigger (gp : FGParams) {c d : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hc : replay gp c = some s)
    (ha : OuterAuthenticated gp c d) (hpos : 0 < s.cfg.dynasty) :
    ∃ j root u, 1 ≤ j ∧ j ≤ s.hF ∧ Finality gp c j root ∧
      entryState gp c j = some u ∧ u.Th = root ∧ u.cfg.dynasty + 1 = s.cfg.dynasty := by
  suffices OuterAuthenticated gp c d → 0 < s.cfg.dynasty →
      ∃ j root u, 1 ≤ j ∧ j ≤ s.hF ∧ Finality gp c j root ∧
        entryState gp c j = some u ∧ u.Th = root ∧ u.cfg.dynasty + 1 = s.cfg.dynasty
    from this ha hpos
  apply replay_induction gp (P := fun c s => OuterAuthenticated gp c d →
    0 < s.cfg.dynasty → ∃ j root u, 1 ≤ j ∧ j ≤ s.hF ∧ Finality gp c j root ∧
      entryState gp c j = some u ∧ u.Th = root ∧ u.cfg.dynasty + 1 = s.cfg.dynasty) ?_ ?_ hc
  · intro _ hn; change 0 < 0 at hn; omega
  · intro c s B t hc ih ht ha hn
    by_cases hr : s.cfg.dynasty < t.cfg.dynasty
    · obtain ⟨u, hu, he, hd, hj, _, hshift⟩ := rotation_trigger_origin gp hc ht ha hr
      have hfull : replay gp (c ++ [B]) = some t := by rw [replay_append, hc]; exact ht
      exact ⟨t.hF, t.F, u, hj, le_rfl,
        (finality_iff gp (c ++ [B]) t.hF t.F).mpr
          ⟨c ++ [B], [], t, by simp, hfull, hj, rfl, rfl⟩,
        hu, he, by omega⟩
    · have heq : t.cfg.dynasty = s.cfg.dynasty := by
        rcases stateTransition_dynasty gp ht with h | h <;> omega
      have hap := outerAuthenticated_prefix gp ha (List.prefix_append c [B]) (List.prefix_refl d)
      obtain ⟨j, root, u, hj, hf, hfin, hu, he, hshift⟩ := ih hap (by omega)
      have hmono := stateTransition_finalized_mono gp hc ht
      exact ⟨j, root, u, hj, by omega, finality_append gp hfin [B],
        entryState_append gp hu [B], he, by omega⟩

end Consensus.Goldilocks.Dynasty
end
