module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Replay

public section
namespace Consensus.Goldilocks.Dynasty

/-- A selected finality certificate is pending and passed both installed snapshots. -/
theorem bestFinal_mem {n : Nat} {App : Type} (c : Cfg n App)
    (s : FG.ChainState n) {p : Nat × Nat} (h : bestFinal c s = some p) :
    p ∈ s.pending ∧ dualQuorum c (s.fin p.1) := by
  have fold : ∀ (ps : List (Nat × Nat)) (acc : Option (Nat × Nat)),
      (∀ r, acc = some r → r ∈ s.pending ∧ dualQuorum c (s.fin r.1)) →
      (∀ r ∈ ps, r ∈ s.pending) →
      ∀ r, ps.foldl (fun acc p =>
        if dualQuorum c (s.fin p.1) then
          match acc with
          | none => some p
          | some r => if r.1 < p.1 then some p else some r
        else acc) acc = some r → r ∈ s.pending ∧ dualQuorum c (s.fin r.1) := by
    intro ps
    induction ps with
    | nil => intro acc ha _ r hr; exact ha r hr
    | cons p ps ih =>
      intro acc ha hp r hr
      apply ih _ ?_ (fun r h => hp r (List.mem_cons_of_mem _ h)) r hr
      intro r he
      dsimp only at he
      split_ifs at he with hq
      · cases acc with
        | none => cases he; exact ⟨hp p List.mem_cons_self, hq⟩
        | some q =>
          dsimp only at he
          split_ifs at he
          · cases he; exact ⟨hp p List.mem_cons_self, hq⟩
          · exact ha r he
      · exact ha r he
  exact fold s.pending none (fun _ h => nomatch h) (fun _ h => h) p h

/-- Finalize-and-prune changes only finality and the pending list. -/
theorem finalizedCountingState_eq {n : Nat} {App : Type}
    (c : Cfg n App) (s : FG.ChainState n) :
    ∃ F hF, finalizedCountingState c s =
      { s with F := F, hF := hF, pending := s.pending.filter (fun p => hF < p.1) } ∧
      ((F = s.F ∧ hF = s.hF) ∨
        ((hF, F) ∈ s.pending ∧ dualQuorum c (s.fin hF))) := by
  unfold finalizedCountingState
  cases hb : bestFinal c s with
  | none => exact ⟨s.F, s.hF, rfl, Or.inl ⟨rfl, rfl⟩⟩
  | some p => exact ⟨p.2, p.1, rfl, Or.inr (bestFinal_mem c s hb)⟩

/-- The native height events retain the complete loose-BJ guard in each branch. -/
theorem heightEvents_cases {n : Nat} {App : Type} (gp : FG.FGParams)
    (c : Cfg n App) (s : FG.ChainState n) :
    let t := finalizedCountingState c s
    (JustificationGuard c t ∧ heightEvents gp c s = FG.ChainState.advance
      { t with J := t.Th, hj := t.h, pending := [(t.h, t.Th)],
               fin := Function.update t.fin t.h ∅ }) ∨
    (¬ JustificationGuard c t ∧ dualQuorum c t.prog ∧ t.ThSlot + gp.δt ≤ t.s ∧
      heightEvents gp c s = FG.ChainState.advance t) ∨
    (¬ JustificationGuard c t ∧ ¬ (dualQuorum c t.prog ∧ t.ThSlot + gp.δt ≤ t.s) ∧
      heightEvents gp c s = t) := by
  dsimp only
  unfold heightEvents
  dsimp only
  split_ifs with hj ht
  · exact Or.inl ⟨hj, by simp [FG.FGParams.KW]⟩
  · exact Or.inr (Or.inl ⟨hj, ht.1, ht.2, rfl⟩)
  · exact Or.inr (Or.inr ⟨hj, ht, rfl⟩)

/-- The order facts used to locate pending and finalized targets. -/
structure Ordered {n : Nat} (gp : FG.FGParams) (s : FG.ChainState n) : Prop where
  one_le_h : 1 ≤ s.h
  hF_le_hj : s.hF ≤ s.hj
  hj_lt_h : s.hj < s.h
  final_zero : s.hF = 0 → s.F = gp.genesis
  pending : ∀ p ∈ s.pending, s.hF < p.1 ∧ p.1 ≤ s.hj
  unique : ∀ p ∈ s.pending, ∀ q ∈ s.pending, p.1 = q.1 → p = q

theorem ordered_finalize {n : Nat} {App : Type} (gp : FG.FGParams)
    (c : Cfg n App) (s : FG.ChainState n) (h : Ordered gp s) :
    s.hF ≤ (finalizedCountingState c s).hF ∧ Ordered gp (finalizedCountingState c s) := by
  obtain ⟨F, hF, he, hc⟩ := finalizedCountingState_eq c s
  rw [he]
  have hb : s.hF ≤ hF ∧ hF ≤ s.hj ∧ (hF = 0 → F = gp.genesis) := by
    rcases hc with ⟨rfl, rfl⟩ | ⟨hm, _⟩
    · exact ⟨le_rfl, h.hF_le_hj, h.final_zero⟩
    · have hp := h.pending _ hm
      exact ⟨hp.1.le, hp.2, by omega⟩
  refine ⟨hb.1, h.one_le_h, hb.2.1, h.hj_lt_h, hb.2.2, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_filter, decide_eq_true_eq] at hp
    exact ⟨hp.2, (h.pending p hp.1).2⟩
  · intro p hp q hq heq
    exact h.unique p (List.mem_of_mem_filter hp) q (List.mem_of_mem_filter hq) heq

theorem ordered_heightEvents {n : Nat} {App : Type} (gp : FG.FGParams)
    (c : Cfg n App) (s : FG.ChainState n) (h : Ordered gp s) :
    s.hF ≤ (heightEvents gp c s).hF ∧ Ordered gp (heightEvents gp c s) := by
  obtain ⟨hm, ho⟩ := ordered_finalize gp c s h
  rcases heightEvents_cases gp c s with ⟨_, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, he⟩
  · rw [he]
    refine ⟨hm, ?_⟩
    refine ⟨by have := ho.one_le_h; simp only [FG.ChainState.advance]; omega,
      by have := ho.hF_le_hj; have := ho.hj_lt_h; simp only [FG.ChainState.advance]; omega,
      by simp [FG.ChainState.advance], ho.final_zero, ?_, ?_⟩
    · intro p hp
      simp only [FG.ChainState.advance, List.mem_singleton] at hp
      subst p
      exact ⟨lt_of_le_of_lt ho.hF_le_hj ho.hj_lt_h, le_rfl⟩
    · intro p hp q hq _
      simp only [FG.ChainState.advance, List.mem_singleton] at hp hq
      exact hp.trans hq.symm
  · rw [he]
    exact ⟨hm, by
      refine ⟨by have := ho.one_le_h; simp only [FG.ChainState.advance]; omega,
        ho.hF_le_hj, ?_, ho.final_zero, ho.pending, ho.unique⟩
      have := ho.hj_lt_h
      simp only [FG.ChainState.advance]
      omega⟩
  · rw [he]; exact ⟨hm, ho⟩

theorem replay_ordered (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (h : replay gp c = some s) :
    Ordered gp.toFGParams s.toChainState := by
  apply replay_induction gp (P := fun _ s => Ordered gp.toFGParams s.toChainState) ?_ ?_ h
  · exact ⟨le_rfl, le_rfl, Nat.one_pos, fun _ => rfl, by simp [initial, FG.ChainState.init],
      by simp [initial, FG.ChainState.init]⟩
  · intro c s B t _ ih ht
    obtain ⟨_, rfl⟩ := (stateTransition_eq_some gp).mp ht
    apply (ordered_heightEvents gp.toFGParams s.cfg (countingState s B) ?_).2
    obtain ⟨hh, _, hj, hf, hp⟩ := countingState_fields s B
    refine ⟨hh ▸ ih.one_le_h, by rw [hf, hj]; exact ih.hF_le_hj,
      by rw [hj, hh]; exact ih.hj_lt_h, ?_, ?_, ?_⟩
    · intro hz
      have hF : (countingState s B).F = s.F := by
        unfold countingState
        have : ∀ (as : List (FG.Att gp.n)) (u : FG.ChainState gp.n),
            (as.foldl FG.ChainState.processAtt u).F = u.F := by
          intro as
          induction as with
          | nil => intro u; rfl
          | cons a as ih =>
            intro u
            rw [List.foldl_cons, ih]
            unfold FG.ChainState.processAtt
            cases a.fin <;> simp only <;> split_ifs <;> rfl
        exact this B.atts _
      rw [hF]
      exact ih.final_zero (hf ▸ hz)
    · intro p hm
      rw [hp] at hm
      rw [hf, hj]
      exact ih.pending p hm
    · intro p hm q hn he
      exact ih.unique p (hp ▸ hm) q (hp ▸ hn) he

theorem stateTransition_finalized_mono (gp : FGParams)
    {c : List (FGBlock gp.n)} {s t : ChainState gp.n gp.registry.App} {B : FGBlock gp.n}
    (hc : replay gp c = some s) (ht : stateTransition gp s B = some t) : s.hF ≤ t.hF := by
  have ho := replay_ordered gp hc
  obtain ⟨_, rfl⟩ := (stateTransition_eq_some gp).mp ht
  have fields := countingState_fields s B
  have hf : (countingState s B).hF ≤ (heightEvents gp.toFGParams s.cfg (countingState s B)).hF := by
    have hpost := (ordered_finalize gp.toFGParams s.cfg (countingState s B))
    have hpending : ∀ p ∈ (countingState s B).pending,
        (countingState s B).hF < p.1 := by
      intro p hp
      rw [fields.2.2.2.2] at hp
      rw [fields.2.2.2.1]
      exact (ho.pending p hp).1
    obtain ⟨F, hF, he, hsel⟩ := finalizedCountingState_eq s.cfg (countingState s B)
    have hb : (countingState s B).hF ≤ hF := by
      rcases hsel with ⟨_, rfl⟩ | ⟨hm, _⟩
      · exact le_rfl
      · exact (hpending _ hm).le
    rcases heightEvents_cases gp.toFGParams s.cfg (countingState s B) with
      ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;>
      rw [h] <;> simpa only [FG.ChainState.advance, he] using hb
  simpa only [fields.2.2.2.1] using hf

theorem stateTransition_finality (gp : FGParams)
    {s t : ChainState gp.n gp.registry.App} {B : FGBlock gp.n}
    (ht : stateTransition gp s B = some t) :
    (t.hF = s.hF ∧ t.F = s.F) ∨
      (bestFinal s.cfg (countingState s B) = some (t.hF, t.F)) := by
  obtain ⟨_, rfl⟩ := (stateTransition_eq_some gp).mp ht
  have hF : (countingState s B).F = s.F := by
    have fields : ∀ (as : List (FG.Att gp.n)) (u : FG.ChainState gp.n),
        (as.foldl FG.ChainState.processAtt u).F = u.F := by
      intro as
      induction as with
      | nil => intro u; rfl
      | cons a as ih =>
        intro u
        rw [List.foldl_cons, ih]
        unfold FG.ChainState.processAtt
        cases a.fin <;> simp only <;> split_ifs <;> rfl
    exact fields B.atts _
  have hf := (countingState_fields s B).2.2.2.1
  cases hb : bestFinal s.cfg (countingState s B) with
  | none =>
    left
    unfold heightEvents
    dsimp only
    split_ifs <;> simp only [FG.ChainState.advance, finalizedCountingState, hb] <;>
      exact ⟨hf, hF⟩
  | some p =>
    right
    unfold heightEvents
    dsimp only
    split_ifs <;> simp only [FG.ChainState.advance, finalizedCountingState, hb]

/-- Positive tip finality has an actual counting candidate on this chain. -/
theorem replay_finality_counted (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (h : replay gp c = some s) (hj : 1 ≤ s.hF) :
    ∃ cfg votes candidate, CountedAt gp c s.hF cfg votes candidate := by
  apply replay_induction gp (P := fun c s => 1 ≤ s.hF →
    ∃ cfg votes candidate, CountedAt gp c s.hF cfg votes candidate) ?_ ?_ h hj
  · intro hn
    change 1 ≤ 0 at hn
    omega
  · intro c s B t hc ih ht hj
    rcases stateTransition_finality gp ht with ⟨hh, _⟩ | hb
    · obtain ⟨cfg, votes, candidate, hcount⟩ := ih (hh ▸ hj)
      exact ⟨cfg, votes, candidate, hh ▸ countedAt_append gp hcount [B]⟩
    · exact ⟨s.cfg, (countingState s B).fin t.hF, c ++ [B],
        c, B, [], s, t, by simp, rfl, hc, ht, rfl,
        (bestFinal_mem s.cfg (countingState s B) hb).2,
        Or.inl ⟨(t.hF, t.F), hb, rfl, rfl⟩⟩

/-- Crossing is certified by target or progress, with the full post-finalize guard. -/
theorem stateTransition_crossing_counted (gp : FGParams)
    {c : List (FGBlock gp.n)} {s t : ChainState gp.n gp.registry.App} {B : FGBlock gp.n}
    (hc : replay gp c = some s) (ht : stateTransition gp s B = some t) (hh : s.h < t.h) :
    ∃ votes, CountedAt gp (c ++ [B]) s.h s.cfg votes (c ++ [B]) := by
  let mid := countingState s B
  let post := finalizedCountingState s.cfg mid
  have hp := finalizedCountingState_fields s.cfg mid
  have hm := countingState_fields s B
  have hheight : (heightEvents gp.toFGParams s.cfg mid).h = t.h := by
    exact congrArg (fun u : ChainState gp.n gp.registry.App => u.h)
      ((stateTransition_eq_some gp).mp ht).2
  rcases heightEvents_cases gp.toFGParams s.cfg mid with ⟨hj, _⟩ | ⟨hj, hq, hd, _⟩ | ⟨_, _, he⟩
  · exact ⟨post.target, c, B, [], s, t, by simp, rfl, hc, ht, rfl, hj.1,
      Or.inr ⟨rfl, hh, Or.inl ⟨hj, rfl⟩⟩⟩
  · exact ⟨post.prog, c, B, [], s, t, by simp, rfl, hc, ht, rfl, hq,
      Or.inr ⟨rfl, hh, Or.inr ⟨hj, hd, rfl⟩⟩⟩
  · have heq : t.h = s.h := by rw [he] at hheight; exact hheight.symm.trans (hp.1.trans hm.1)
    omega

/-- Every height already left has a crossing candidate, never a finality-only witness. -/
theorem replay_crossing_counted (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (h : replay gp c = some s) :
    ∀ j, 1 ≤ j → j < s.h → ∃ cfg votes candidate, CountedAt gp c j cfg votes candidate := by
  apply replay_induction gp (P := fun c s => ∀ j, 1 ≤ j → j < s.h →
    ∃ cfg votes candidate, CountedAt gp c j cfg votes candidate) ?_ ?_ h
  · intro j hj hh
    change j < 1 at hh
    omega
  · intro c s B t hc ih ht j hj hh
    by_cases hold : j < s.h
    · obtain ⟨cfg, votes, candidate, hcount⟩ := ih j hj hold
      exact ⟨cfg, votes, candidate, countedAt_append gp hcount [B]⟩
    · have hstep := stateTransition_height gp ht
      have he : j = s.h := by rcases hstep with hstep | hstep <;> omega
      subst j
      obtain ⟨votes, hcount⟩ := stateTransition_crossing_counted gp hc ht (by omega)
      exact ⟨s.cfg, votes, c ++ [B], hcount⟩

end Consensus.Goldilocks.Dynasty
end
