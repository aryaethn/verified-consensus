module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.History

public section
namespace Consensus.Goldilocks.Dynasty

theorem parentLinked_append {n : Nat} (root : Nat) (c d : List (FGBlock n)) :
    ParentLinked root (c ++ d) ↔
      ParentLinked root c ∧ ParentLinked (c.getLast?.map (·.root) |>.getD root) d := by
  induction c generalizing root with
  | nil => simp [ParentLinked]
  | cons B c ih =>
    cases c with
    | nil => simp [ParentLinked]
    | cons C c =>
      simp only [List.cons_append, ParentLinked] at ih ⊢
      obtain ⟨last, he⟩ := Option.ne_none_iff_exists'.mp
        (show (C :: c).getLast? ≠ none by simp)
      simpa only [List.getLast?_cons_cons, he, Option.map_some, Option.getD_some,
        and_assoc] using and_congr_right (fun _ => ih B.root)

theorem replay_parent (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} {B : FGBlock gp.n}
    (hc : replay gp c = some s) (hl : ParentLinked gp.genesis (c ++ [B])) :
    ParentLinked gp.genesis c ∧ B.parent = s.L := by
  obtain ⟨hp, ht⟩ := (parentLinked_append gp.genesis c [B]).mp hl
  refine ⟨hp, ?_⟩
  rcases replay_latest gp hc with ⟨rfl, rfl⟩ | ⟨pre, C, rfl, he, _⟩
  · simpa [ParentLinked, initial, FG.ChainState.init] using ht
  · simpa [ParentLinked, he] using ht

/-- Full authenticated parent linkage reconstructs a unique prefix from its last root. -/
theorem replay_same_tip (gp : FGParams) {c d : List (FGBlock gp.n)}
    {s t : ChainState gp.n gp.registry.App}
    (hc : replay gp c = some s) (hd : replay gp d = some t)
    (auth : OuterAuthenticated gp c d) (he : s.L = t.L) : c = d ∧ s = t := by
  suffices ∀ d t, replay gp d = some t → OuterAuthenticated gp c d →
      s.L = t.L → c = d ∧ s = t from this d t hd auth he
  apply replay_induction gp (P := fun c s => ∀ d t, replay gp d = some t →
    OuterAuthenticated gp c d → s.L = t.L → c = d ∧ s = t) ?_ ?_ hc
  · intro d t hd ha he
    rcases replay_latest gp hd with ⟨rfl, rfl⟩ | ⟨pre, B, rfl, hb, _⟩
    · exact ⟨rfl, rfl⟩
    · have hng := ha.2.2.1 B (by simp)
      have hg : (initial gp).L = gp.genesis := rfl
      exact (hng (hb.symm.trans (he.symm.trans hg))).elim
  · intro c s B out hc ih ht d t hd ha he
    have hb := (stateTransition_latest gp ht).1
    rcases replay_latest gp hd with ⟨rfl, rfl⟩ | ⟨pre, C, hdEq, hC, _⟩
    · have hng := ha.2.2.1 B (by simp)
      exact (hng (hb.symm.trans he)).elim
    · subst d
      have hBC : B = C := ha.2.2.2 B (by simp) C (by simp) (hb.symm.trans (he.trans hC))
      subst C
      have hp := replay_parent gp hc ha.1
      have hpre : ∃ u, replay gp pre = some u ∧ stateTransition gp u B = some t := by
        rw [replay_append, Option.bind_eq_some_iff] at hd
        exact hd
      obtain ⟨u, hu, hut⟩ := hpre
      have hq := replay_parent gp hu ha.2.1
      have lift : ∀ X ∈ c ++ pre, X ∈ (c ++ [B]) ++ (pre ++ [B]) := by
        intro X hx
        rcases List.mem_append.mp hx with hx | hx
        · exact List.mem_append_left _ (List.mem_append_left _ hx)
        · exact List.mem_append_right _ (List.mem_append_left _ hx)
      have ha' : OuterAuthenticated gp c pre :=
        ⟨hp.1, hq.1, fun X hx => ha.2.2.1 X (lift X hx),
          fun X hx Y hy hr => ha.2.2.2 X (lift X hx) Y (lift Y hy) hr⟩
      obtain ⟨rfl, rfl⟩ := ih pre u hu ha' (hp.2.symm.trans hq.2)
      exact ⟨rfl, Option.some.inj (ht.symm.trans hut)⟩

theorem outerAuthenticated_prefix (gp : FGParams) {c d pre suf : List (FGBlock gp.n)}
    (ha : OuterAuthenticated gp c d) (hc : pre.IsPrefix c) (hd : suf.IsPrefix d) :
    OuterAuthenticated gp pre suf := by
  obtain ⟨cs, rfl⟩ := hc
  obtain ⟨ds, rfl⟩ := hd
  have lift : ∀ X ∈ pre ++ suf, X ∈ (pre ++ cs) ++ (suf ++ ds) := by
    intro X hx
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ (List.mem_append_left _ hx)
    · exact List.mem_append_right _ (List.mem_append_left _ hx)
  exact ⟨((parentLinked_append _ _ _).mp ha.1).1,
    ((parentLinked_append _ _ _).mp ha.2.1).1,
    fun X hx => ha.2.2.1 X (lift X hx),
    fun X hx Y hy hr => ha.2.2.2 X (lift X hx) Y (lift Y hy) hr⟩

/-- Equal opening roots authenticate the entire entry state, including frozen snapshots. -/
theorem entryState_eq_of_root (gp : FGParams) {c d : List (FGBlock gp.n)}
    {i j : Nat} {u v : ChainState gp.n gp.registry.App}
    {s t : ChainState gp.n gp.registry.App}
    (hc : replay gp c = some s) (hd : replay gp d = some t)
    (ha : OuterAuthenticated gp c d)
    (hu : entryState gp c i = some u) (hv : entryState gp d j = some v)
    (hr : u.Th = v.Th) : i = j ∧ u = v := by
  obtain ⟨pre, cs, hec, hp, _⟩ := entryState_prefix gp hu
  obtain ⟨suf, ds, hed, hq, _⟩ := entryState_prefix gp hv
  have hau := outerAuthenticated_prefix gp ha ⟨cs, hec.symm⟩ ⟨ds, hed.symm⟩
  have he := (entryState_latest gp hc i u hu).trans
    (hr.trans (entryState_latest gp hd j v hv).symm)
  have huv := (replay_same_tip gp hp hq hau he).2
  exact ⟨(entryState_mem gp hu).2.symm.trans
    ((congrArg (·.h) huv).trans (entryState_mem gp hv).2), huv⟩

theorem replay_prefix_success (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hc : replay gp c = some s)
    {pre : List (FGBlock gp.n)} (hp : pre.IsPrefix c) : ∃ u, replay gp pre = some u := by
  obtain ⟨suf, rfl⟩ := hp
  induction suf using List.reverseRecOn generalizing s with
  | nil => exact ⟨s, by simpa only [List.append_nil] using hc⟩
  | append_singleton suf B ih =>
    rw [← List.append_assoc, replay_append, Option.bind_eq_some_iff] at hc
    obtain ⟨t, ht, _⟩ := hc
    exact ih ht

/-- A shared opening block reconstructs the same entry state on the other history. -/
theorem shared_entryState (gp : FGParams) {c d : List (FGBlock gp.n)}
    {s t u : ChainState gp.n gp.registry.App} {j : Nat}
    (hc : replay gp c = some s) (hd : replay gp d = some t)
    (ha : OuterAuthenticated gp c d) (hu : entryState gp c j = some u)
    (hm : ∃ B ∈ d, B.root = u.Th) : entryState gp d j = some u := by
  obtain ⟨B, hb, hr⟩ := hm
  obtain ⟨pre, suf, he⟩ := List.mem_iff_append.mp hb
  obtain ⟨v, hv⟩ := replay_prefix_success gp hd
    (show (pre ++ [B]).IsPrefix d from ⟨suf, by simp [he, List.append_assoc]⟩)
  obtain ⟨cp, cs, hec, hp, hue⟩ := entryState_prefix gp hu
  have hau : OuterAuthenticated gp cp (pre ++ [B]) :=
    outerAuthenticated_prefix gp ha ⟨cs, hec.symm⟩
    ⟨suf, by simp [he, List.append_assoc]⟩
  have hl : v.L = B.root := by
    rw [replay_append, Option.bind_eq_some_iff] at hv
    obtain ⟨w, _, hw⟩ := hv
    exact (stateTransition_latest gp hw).1
  have huv := replay_same_tip gp hp hv hau
    ((entryState_latest gp hc j u hu).trans (hr.symm.trans hl.symm))
  have hentry : entryState gp (pre ++ [B]) j = some u := huv.1 ▸ hue
  simpa only [List.append_assoc, List.singleton_append, ← he] using
    entryState_append gp hentry suf

theorem replay_opening_block (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hc : replay gp c = some s) :
    (s.h = 1 ∧ s.Th = gp.genesis) ∨ ∃ B ∈ c, B.root = s.Th := by
  apply replay_induction gp (P := fun c s =>
    (s.h = 1 ∧ s.Th = gp.genesis) ∨ ∃ B ∈ c, B.root = s.Th) (Or.inl ⟨rfl, rfl⟩) ?_ hc
  intro c s B t _ ih ht
  rcases stateTransition_entry gp ht with ⟨hh, he, _⟩ | ⟨_, he⟩
  · rw [hh, he]
    exact ih.imp_right (fun ⟨C, hC, hr⟩ => ⟨C, List.mem_append_left _ hC, hr⟩)
  · exact Or.inr ⟨B, by simp, he.symm⟩

theorem origin_mem (gp : FGParams) {c : List (FGBlock gp.n)} {j root : Nat}
    (ho : Origin gp c j root) (hj : 2 ≤ j) : ∃ B ∈ c, B.root = root := by
  obtain ⟨u, hu, hr⟩ := (origin_iff gp c j root).mp ho
  obtain ⟨pre, suf, he, hp, _⟩ := entryState_prefix gp hu
  rcases replay_opening_block gp hp with ⟨hh, _⟩ | ⟨B, hb, heq⟩
  · have := (entryState_mem gp hu).2; omega
  · exact ⟨B, he ▸ List.mem_append_left suf hb, heq.trans hr⟩

theorem countedAt_candidate (gp : FGParams) {c : List (FGBlock gp.n)} {j : Nat}
    {cfg : Cfg gp.n gp.registry.App} {votes : Finset (Fin gp.n)} {candidate}
    (hc : CountedAt gp c j cfg votes candidate) :
    candidate.IsPrefix c ∧ ∃ t, replay gp candidate = some t := by
  obtain ⟨pre, B, suf, s, t, rfl, rfl, hp, ht, _⟩ := hc
  exact ⟨⟨suf, by simp only [List.append_assoc, List.singleton_append]⟩,
    t, by rw [replay_append, hp]; exact ht⟩

end Consensus.Goldilocks.Dynasty
end
