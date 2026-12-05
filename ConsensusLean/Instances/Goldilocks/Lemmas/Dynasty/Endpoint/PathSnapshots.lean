module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Targets

public section
namespace Consensus.Goldilocks.Dynasty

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

end Consensus.Goldilocks.Dynasty
end
