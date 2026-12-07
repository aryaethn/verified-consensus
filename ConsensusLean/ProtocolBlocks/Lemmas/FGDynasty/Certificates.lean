module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Snapshots

public section
namespace Consensus.Goldilocks.Dynasty

/-- A finality event with its original pre-state, rather than a later replay tip. -/
def FinalityEvent (gp : FGParams) (c : List (FGBlock gp.n)) (j root : Nat)
    (s : ChainState gp.n gp.registry.App) (votes : Finset (Fin gp.n))
    (candidate : List (FGBlock gp.n)) : Prop :=
  ∃ pre B suf t, c = pre ++ B :: suf ∧ candidate = pre ++ [B] ∧
    replay gp pre = some s ∧ stateTransition gp s B = some t ∧
    bestFinal s.cfg (countingState s B) = some (j, root) ∧
    votes = (countingState s B).fin j

theorem finalityEvent_iff (gp : FGParams) (c : List (FGBlock gp.n)) (j root : Nat)
    (s : ChainState gp.n gp.registry.App) (votes : Finset (Fin gp.n))
    (candidate : List (FGBlock gp.n)) : FinalityEvent gp c j root s votes candidate ↔
    ∃ pre B suf t, c = pre ++ B :: suf ∧ candidate = pre ++ [B] ∧
      replay gp pre = some s ∧ stateTransition gp s B = some t ∧
      bestFinal s.cfg (countingState s B) = some (j, root) ∧
      votes = (countingState s B).fin j := by rfl

theorem finalityEvent_append (gp : FGParams) {c : List (FGBlock gp.n)} {j root : Nat}
    {s : ChainState gp.n gp.registry.App} {votes : Finset (Fin gp.n)} {candidate}
    (hf : FinalityEvent gp c j root s votes candidate) (d : List (FGBlock gp.n)) :
    FinalityEvent gp (c ++ d) j root s votes candidate := by
  obtain ⟨pre, B, suf, t, rfl, rest⟩ :=
    (finalityEvent_iff gp c j root s votes candidate).mp hf
  exact (finalityEvent_iff gp _ j root s votes candidate).mpr
    ⟨pre, B, suf ++ d, t, by simp only [List.append_assoc, List.cons_append], rest⟩

theorem replay_finality_event (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hc : replay gp c = some s) :
    1 ≤ s.hF → ∃ u votes candidate, FinalityEvent gp c s.hF s.F u votes candidate := by
  apply replay_induction gp (P := fun c s => 1 ≤ s.hF →
    ∃ u votes candidate, FinalityEvent gp c s.hF s.F u votes candidate) ?_ ?_ hc
  · intro hn; change 1 ≤ 0 at hn; omega
  · intro c s B t hc ih ht hj
    rcases stateTransition_finality gp ht with ⟨hh, he⟩ | hb
    · obtain ⟨u, votes, candidate, hf⟩ := ih (hh ▸ hj)
      exact ⟨u, votes, candidate, by rw [hh, he]; exact finalityEvent_append gp hf [B]⟩
    · exact ⟨s, (countingState s B).fin t.hF, c ++ [B],
        (finalityEvent_iff gp _ _ _ _ _ _).mpr
          ⟨c, B, [], t, by simp, rfl, hc, ht, hb, rfl⟩⟩

theorem finality_event (gp : FGParams) {c : List (FGBlock gp.n)} {j root : Nat}
    (hf : Finality gp c j root) : ∃ s votes candidate,
      FinalityEvent gp c j root s votes candidate := by
  obtain ⟨pre, suf, t, rfl, ht, hj, hh, hr⟩ := (finality_iff gp c j root).mp hf
  obtain ⟨s, votes, candidate, he⟩ := replay_finality_event gp ht (hh ▸ hj)
  exact ⟨s, votes, candidate, by rw [← hh, ← hr]; exact finalityEvent_append gp he suf⟩

theorem finalityEvent_facts (gp : FGParams) {c : List (FGBlock gp.n)} {j root : Nat}
    {s : ChainState gp.n gp.registry.App} {votes : Finset (Fin gp.n)} {candidate}
    (hf : FinalityEvent gp c j root s votes candidate) :
    CountedAt gp c j s.cfg votes candidate ∧ s.hF < j ∧ j < s.h ∧
      Origin gp candidate j root ∧
      (∀ v ∈ votes, ∃ a ∈ c.flatMap (·.atts), a.val = v ∧ a.fin = some (j, root)) ∧
      ∃ pre suf, c = pre ++ suf ∧ replay gp pre = some s := by
  obtain ⟨pre, B, suf, t, rfl, rfl, hc, ht, hb, rfl⟩ :=
    (finalityEvent_iff gp c j root s votes candidate).mp hf
  have hp : (j, root) ∈ s.pending := by
    rw [← (countingState_fields s B).2.2.2.2]
    exact (bestFinal_mem s.cfg (countingState s B) hb).1
  have ho := replay_ordered gp hc
  refine ⟨⟨pre, B, suf, s, t, rfl, rfl, hc, ht, rfl,
    (bestFinal_mem s.cfg (countingState s B) hb).2,
    Or.inl ⟨(j, root), hb, rfl, rfl⟩⟩,
    (ho.pending _ hp).1, lt_of_le_of_lt (ho.pending _ hp).2 ho.hj_lt_h,
    origin_append gp ((replay_origins gp hc).2 _ hp) [B], ?_, ⟨pre, B :: suf, rfl, hc⟩⟩
  intro v hv
  obtain ⟨a, ha, he⟩ := counting_named_finality gp hc B hp v hv
  exact ⟨a, by simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc] using
    List.mem_append_left (suf.flatMap (·.atts)) ha, he⟩

theorem replay_crossing_event (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hc : replay gp c = some s) :
    ∀ j, 1 ≤ j → j < s.h → ∃ pre B suf u t,
      c = pre ++ B :: suf ∧ replay gp pre = some u ∧ stateTransition gp u B = some t ∧
        u.h = j ∧ u.h < t.h := by
  apply replay_induction gp (P := fun c s => ∀ j, 1 ≤ j → j < s.h →
    ∃ pre B suf u t, c = pre ++ B :: suf ∧ replay gp pre = some u ∧
      stateTransition gp u B = some t ∧ u.h = j ∧ u.h < t.h) ?_ ?_ hc
  · intro j hj hh; change j < 1 at hh; omega
  · intro c s B t hc ih ht j hj hh
    by_cases hold : j < s.h
    · obtain ⟨pre, C, suf, u, v, rfl, hp, hC, hu, hv⟩ := ih j hj hold
      exact ⟨pre, C, suf ++ [B], u, v, by simp only [List.append_assoc, List.cons_append],
        hp, hC, hu, hv⟩
    · have hstep := stateTransition_height gp ht
      have he : s.h = j := by rcases hstep with hstep | hstep <;> omega
      exact ⟨c, B, [], s, t, by simp, hc, ht, he, by omega⟩

theorem crossing_event (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hc : replay gp c = some s)
    {j : Nat} (hj : 1 ≤ j) (hh : j < s.h) :
    ∃ u votes candidate pre suf,
      c = pre ++ suf ∧ replay gp pre = some u ∧ u.h = j ∧
      CountedAt gp c j u.cfg votes candidate ∧ Origin gp candidate j u.Th ∧
      ∀ v ∈ votes, ∃ a ∈ c.flatMap (·.atts), a.val = v ∧ a.h = j ∧ a.T = u.Th := by
  obtain ⟨pre, B, suf, u, t, rfl, hp, ht, rfl, hu⟩ := replay_crossing_event gp hc j hj hh
  obtain ⟨votes, hcount, hs⟩ := stateTransition_crossing_certificate gp hp ht hu
  refine ⟨u, votes, pre ++ [B], pre, B :: suf, rfl, hp, rfl, ?_,
    origin_append gp (replay_current_origin gp hp) [B], ?_⟩
  · simpa only [List.append_assoc, List.singleton_append] using countedAt_append gp hcount suf
  · intro v hv
    obtain ⟨a, ha, he⟩ := hs v hv
    exact ⟨a, by simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc] using
      List.mem_append_left (suf.flatMap (·.atts)) ha, he⟩

end Consensus.Goldilocks.Dynasty
end
