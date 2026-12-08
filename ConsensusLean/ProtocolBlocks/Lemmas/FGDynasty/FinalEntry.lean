module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Markers

/-! # Finalized blocks are height entries

Every block that enters a height is the chain's `Th` from then on, and a non-genesis `Th`
is the block of the transition that entered its height (`replay_entry_block`). The
replay's finalized block is the entry of its finalized height, so it is a height-advancing
block of the chain (`replay_finalized_entry`), and never the block just appended
(`replay_finalized_ne_last`). A height advance either justifies the
current height, setting `hj` to the old height, or times out and keeps `hj`
(`stateTransition_advance_cases`). Under the loose-BJ guard, a justifying advance whose
previous height was justified finalizes that previous height first, so the new state's
finalized height is two below its height (`stateTransition_clean_final`). -/

public section

namespace Consensus.Goldilocks.Dynasty

/-- A non-genesis `Th` of a replay is the block of a height-advancing transition. -/
theorem replay_entry_block (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hc : replay gp c = some s)
    (hg : s.Th ≠ gp.genesis) :
    ∃ pre B suf u w, c = pre ++ [B] ++ suf ∧ replay gp pre = some u ∧
      stateTransition gp u B = some w ∧ u.h < w.h ∧ B.root = s.Th := by
  induction c using List.reverseRecOn generalizing s with
  | nil =>
    simp only [replay_nil, Option.some.injEq] at hc
    subst hc
    exact absurd rfl hg
  | append_singleton c B ih =>
    rw [replay_append, Option.bind_eq_some_iff] at hc
    obtain ⟨u, hu, ht⟩ := hc
    rcases stateTransition_entry gp ht with ⟨_, hTh, _⟩ | ⟨hh, hTh⟩
    · obtain ⟨pre, X, suf, a, b, rfl, ha, hb, hab, hX⟩ := ih hu (hTh ▸ hg)
      exact ⟨pre, X, suf ++ [B], a, b, by simp, ha, hb, hab, hX.trans hTh.symm⟩
    · exact ⟨c, B, [], u, s, by simp, hu, ht, by omega, hTh.symm⟩

/-- **The finalized block is a height entry.** A non-genesis finalized block of a replay is
the block of a height-advancing transition of the chain. -/
theorem replay_finalized_entry (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hc : replay gp c = some s)
    (hg : s.F ≠ gp.genesis) :
    ∃ pre B suf u w, c = pre ++ [B] ++ suf ∧ replay gp pre = some u ∧
      stateTransition gp u B = some w ∧ u.h < w.h ∧ B.root = s.F := by
  have hpos : 0 < s.hF := by
    by_contra h0
    exact hg ((replay_ordered gp hc).final_zero (by omega))
  obtain ⟨e, he, hTh⟩ := (origin_iff gp c s.hF s.F).mp (replay_finalized_origin gp hc hpos)
  obtain ⟨pre', suf', rfl, hp, -⟩ := entryState_prefix gp he
  obtain ⟨pre, B, suf, u, w, rfl, hu, hw, huw, hB⟩ := replay_entry_block gp hp (hTh ▸ hg)
  exact ⟨pre, B, suf ++ suf', u, w, by simp, hu, hw, huw, hB.trans hTh⟩

/-- The replay's finalized block after a block is never that block itself: it is the entry of
a height below the chain's height, opened by an earlier block or genesis. -/
theorem replay_finalized_ne_last (gp : FGParams) {pre : List (FGBlock gp.n)}
    {B : FGBlock gp.n} {w : ChainState gp.n gp.registry.App}
    (hw : replay gp (pre ++ [B]) = some w) (hf : FreshRoots gp (pre ++ [B])) :
    w.F ≠ B.root := by
  intro hF
  obtain ⟨hnd, hng⟩ := (freshRoots_iff gp _).mp hf
  have hBg : B.root ≠ gp.genesis := hng B (by simp)
  have ho := replay_ordered gp hw
  by_cases h0 : w.hF = 0
  · exact hBg (hF ▸ ho.final_zero h0)
  obtain ⟨e, he, hTh⟩ :=
    (origin_iff gp _ w.hF w.F).mp (replay_finalized_origin gp hw (by omega))
  obtain ⟨hm, heh⟩ := entryState_mem gp he
  rw [history_append, hw, Option.toList_some, List.mem_append, List.mem_singleton] at hm
  rcases hm with hm | rfl
  · obtain ⟨j, -, hj⟩ := history_prefix gp hm
    rcases replay_entry_mem gp hj with hg | ⟨X, hX, hXr⟩
    · exact hBg (hF ▸ hTh ▸ hg)
    · have hn : (pre.map (·.root) ++ [B.root]).Nodup := by
        simpa only [List.map_append, List.map_cons, List.map_nil] using hnd
      exact (List.nodup_append.mp hn).2.2 _ (List.mem_map_of_mem (List.mem_of_mem_take hX))
        _ (List.mem_singleton_self _) (hXr.trans (hTh.trans hF))
  · have := ho.hF_le_hj
    have := ho.hj_lt_h
    omega

/-- **The two kinds of height advance.** A justifying advance sets the justified height to
the old height and, when the previous height was justified, keeps the finalized height at
it; a timeout advance keeps the justified height. -/
theorem stateTransition_advance_cases (gp : FGParams)
    {s t : ChainState gp.n gp.registry.App} {B : FGBlock gp.n}
    (ht : stateTransition gp s B = some t) (hadv : s.h < t.h) :
    (t.hj = s.h ∧ (s.previousHeightJustified → t.hF = s.hj)) ∨ t.hj = s.hj := by
  obtain ⟨_, rfl⟩ := (stateTransition_eq_some gp).mp ht
  obtain ⟨hh, -, hj, -⟩ := countingState_fields s B
  obtain ⟨fh, -, fj⟩ := finalizedCountingState_fields s.cfg (countingState s B)
  rcases heightEvents_cases gp.toFGParams s.cfg (countingState s B) with
    ⟨hg, he⟩ | ⟨-, -, -, he⟩ | ⟨-, -, he⟩
  · left
    simp only [he, FG.ChainState.advance]
    refine ⟨fh.trans hh, fun hp => ?_⟩
    rcases hg.2 with hn | hF
    · exact absurd ⟨by rw [fj, hj]; exact hp.1, by rw [fj, hj, fh, hh]; exact hp.2⟩ hn
    · exact hF.trans (fj.trans hj)
  · right
    simp only [he, FG.ChainState.advance]
    exact fj.trans hj
  · simp only [he] at hadv
    omega

/-- **A clean entry lags finality by two heights.** A justifying advance from a state whose
previous height was justified ends with its finalized height two below its height, and its
own previous height justified. -/
theorem stateTransition_clean_final (gp : FGParams)
    {s t : ChainState gp.n gp.registry.App} {B : FGBlock gp.n}
    (ht : stateTransition gp s B = some t) (hadv : s.h < t.h) (hjt : t.hj = s.h)
    (hp : s.previousHeightJustified) :
    t.hF + 2 = t.h ∧ t.previousHeightJustified := by
  have hstep := stateTransition_height gp ht
  rcases stateTransition_advance_cases gp ht hadv with ⟨-, hF⟩ | hj
  · have := hF hp
    have := hp.2
    refine ⟨by omega, by have := hp.1; omega, by omega⟩
  · have := hp.2
    omega

end Consensus.Goldilocks.Dynasty

end
