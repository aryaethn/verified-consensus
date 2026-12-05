module
public import ConsensusLean.ProtocolBlocks.Milestones.Statements.FGDynasty
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section
namespace Consensus.Goldilocks.Dynasty

theorem replay_nil (gp : FGParams) : replay gp [] = some (initial gp) := by rfl

theorem replay_append (gp : FGParams) (c : List (FGBlock gp.n)) (B : FGBlock gp.n) :
    replay gp (c ++ [B]) = (replay gp c).bind (fun s => stateTransition gp s B) := by
  simp only [replay, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Induction over accepted histories keeps the full outer blocks, including the candidate. -/
theorem replay_induction (gp : FGParams)
    {P : List (FGBlock gp.n) → ChainState gp.n gp.registry.App → Prop}
    (init : P [] (initial gp))
    (step : ∀ c s B t, replay gp c = some s → P c s → stateTransition gp s B = some t →
      P (c ++ [B]) t)
    {c : List (FGBlock gp.n)} {s : ChainState gp.n gp.registry.App}
    (h : replay gp c = some s) : P c s := by
  induction c using List.reverseRecOn generalizing s with
  | nil => cases h; exact init
  | append_singleton c B ih =>
    rw [replay_append, Option.bind_eq_some_iff] at h
    obtain ⟨s₀, hc, hB⟩ := h
    exact step c s₀ B s hc (ih hc) hB

theorem stateTransition_eq_some (gp : FGParams)
    {s t : ChainState gp.n gp.registry.App} {B : FGBlock gp.n} :
    stateTransition gp s B = some t ↔
      (s.s < B.slot ∧ ∀ a ∈ B.atts, a.WellFormed ∧ s.toChainState.validAtt a) ∧
      (let next := heightEvents gp.toFGParams s.cfg (countingState s B)
       let slots := Function.update s.slots B.root B.slot
       { next with cfg := rotate gp.registry s next B slots, slots := slots } = t) := by
  unfold stateTransition
  split_ifs with h
  · exact ⟨fun e => ⟨h, Option.some.inj e⟩, fun ⟨_, e⟩ => congrArg some e⟩
  · exact ⟨fun e => (nomatch e), fun ⟨h', _⟩ => absurd h' h⟩

private theorem countingState_fields {n : Nat} {App : Type}
    (s : ChainState n App) (B : FGBlock n) :
    (countingState s B).h = s.h ∧ (countingState s B).Th = s.Th ∧
      (countingState s B).hj = s.hj ∧ (countingState s B).hF = s.hF ∧
      (countingState s B).pending = s.pending := by
  have fields : ∀ (atts : List (FG.Att n)) (u : FG.ChainState n),
      (atts.foldl FG.ChainState.processAtt u).h = u.h ∧
      (atts.foldl FG.ChainState.processAtt u).Th = u.Th ∧
      (atts.foldl FG.ChainState.processAtt u).hj = u.hj ∧
      (atts.foldl FG.ChainState.processAtt u).hF = u.hF ∧
      (atts.foldl FG.ChainState.processAtt u).pending = u.pending := by
    intro atts
    induction atts with
    | nil => intro u; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | cons a atts ih =>
      intro u
      have h := ih (u.processAtt a)
      simp only [List.foldl_cons]
      rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]
      unfold FG.ChainState.processAtt
      dsimp only
      cases a.fin <;> simp only <;> split_ifs <;> simp
  exact fields B.atts { s.toChainState with s := B.slot }

private theorem finalizedCountingState_fields {n : Nat} {App : Type}
    (c : Cfg n App) (s : FG.ChainState n) :
    (finalizedCountingState c s).h = s.h ∧
      (finalizedCountingState c s).Th = s.Th ∧
      (finalizedCountingState c s).hj = s.hj := by
  unfold finalizedCountingState
  cases bestFinal c s <;> exact ⟨rfl, rfl, rfl⟩

theorem stateTransition_height (gp : FGParams)
    {s t : ChainState gp.n gp.registry.App} {B : FGBlock gp.n}
    (h : stateTransition gp s B = some t) : t.h = s.h ∨ t.h = s.h + 1 := by
  obtain ⟨_, rfl⟩ := (stateTransition_eq_some gp).mp h
  have hh := (countingState_fields s B).1
  have hf := (finalizedCountingState_fields s.cfg (countingState s B)).1
  dsimp only
  unfold heightEvents
  dsimp only
  split_ifs <;> first | exact Or.inl (hf.trans hh) | exact Or.inr (congrArg (· + 1) (hf.trans hh))

theorem stateTransition_dynasty (gp : FGParams)
    {s t : ChainState gp.n gp.registry.App} {B : FGBlock gp.n}
    (h : stateTransition gp s B = some t) :
    t.cfg.dynasty = s.cfg.dynasty ∨ t.cfg.dynasty = s.cfg.dynasty + 1 := by
  obtain ⟨_, rfl⟩ := (stateTransition_eq_some gp).mp h
  dsimp only
  unfold rotate
  split_ifs <;> simp

theorem quorum_intersection {n : Nat} (p : Snapshot (Fin n))
    (A B : Finset (Fin n)) (ha : quorum p A) (hb : quorum p B) :
    2 * ((2 * total p.weights + 2) / 3) - total p.weights ≤ mass p.weights (A ∩ B) := by
  have hu : mass p.weights (A ∪ B) ≤ total p.weights :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hi : mass p.weights (A ∪ B) + mass p.weights (A ∩ B) =
      mass p.weights A + mass p.weights B := Finset.sum_union_inter
  have hqa := ha.2
  have hqb := hb.2
  have hA : (2 * total p.weights + 2) / 3 ≤ mass p.weights A := by omega
  have hB : (2 * total p.weights + 2) / 3 ≤ mass p.weights B := by omega
  clear hqa hqb ha hb
  omega

theorem dualQuorum_uses {n : Nat} {App : Type} {c : Cfg n App}
    {p : Snapshot (Fin n)} {A : Finset (Fin n)} (h : dualQuorum c A) (hp : Uses c p) :
    quorum p A := by
  rcases hp with rfl | rfl
  · exact h.1
  · exact h.2

theorem captured_append (gp : FGParams) {c : List (FGBlock gp.n)}
    {p : Snapshot (Fin gp.n)} (h : Captured gp c p) (d : List (FGBlock gp.n)) :
    Captured gp (c ++ d) p := by
  rcases h with h | ⟨pre, B, suf, s, t, rfl, hs, ht, hd, hp⟩
  · exact Or.inl h
  · exact Or.inr ⟨pre, B, suf ++ d, s, t, by simp only [List.append_assoc,
      List.cons_append], hs, ht, hd, hp⟩

theorem countedAt_append (gp : FGParams) {c : List (FGBlock gp.n)}
    {j : Nat} {cfg : Cfg gp.n gp.registry.App} {A : Finset (Fin gp.n)}
    {candidate : List (FGBlock gp.n)} (h : CountedAt gp c j cfg A candidate)
    (d : List (FGBlock gp.n)) : CountedAt gp (c ++ d) j cfg A candidate := by
  obtain ⟨pre, B, suf, s, t, rfl, hrest⟩ := h
  exact ⟨pre, B, suf ++ d, s, t, by simp only [List.append_assoc, List.cons_append], hrest⟩

/-- Installed snapshots are captures of this very outer history, not merely equal weights. -/
theorem replay_captured (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (h : replay gp c = some s) :
    Captured gp c s.cfg.previous ∧ Captured gp c s.cfg.current ∧ Captured gp c s.cfg.next := by
  apply replay_induction gp (P := fun c s =>
    Captured gp c s.cfg.previous ∧ Captured gp c s.cfg.current ∧ Captured gp c s.cfg.next)
    ?_ ?_ h
  · exact ⟨Or.inl (Or.inl rfl), Or.inl (Or.inl rfl), Or.inl (Or.inr rfl)⟩
  · intro c s B t hc ih ht
    have ht' := (stateTransition_eq_some gp).mp ht
    let mid := heightEvents gp.toFGParams s.cfg (countingState s B)
    let slots := Function.update s.slots B.root B.slot
    have he : t.cfg = rotate gp.registry s mid B slots :=
      congrArg ChainState.cfg ht'.2.symm
    by_cases hr : s.h < mid.h ∧ 0 < mid.hF ∧ s.cfg.startSlot ≤ slots mid.F
    · have hp : t.cfg.previous = s.cfg.current := by simp [he, rotate, mid, slots, hr]
      have hq : t.cfg.current = s.cfg.next := by simp [he, rotate, mid, slots, hr]
      have hd : s.cfg.dynasty < t.cfg.dynasty := by simp [he, rotate, mid, slots, hr]
      refine ⟨hp ▸ captured_append gp ih.2.1 [B],
        hq ▸ captured_append gp ih.2.2 [B], ?_⟩
      exact Or.inr ⟨c, B, [], s, t, by simp, hc, ht, hd, rfl⟩
    · have hp : t.cfg.previous = s.cfg.previous := by simp [he, rotate, mid, slots, hr]
      have hq : t.cfg.current = s.cfg.current := by simp [he, rotate, mid, slots, hr]
      have hn : t.cfg.next = s.cfg.next := by simp [he, rotate, mid, slots, hr]
      exact ⟨hp ▸ captured_append gp ih.1 [B], hq ▸ captured_append gp ih.2.1 [B],
        hn ▸ captured_append gp ih.2.2 [B]⟩

/-- The first disjunct of stock E1 suffices even for a timeout crossing. -/
theorem evidenceAt_of_finality_crossing {n : Nat} {c d : List (FGBlock n)}
    {j x y : Nat} {v : Fin n} {a b : FG.Att n}
    (ha : a ∈ c.flatMap (fun B => B.atts)) (hb : b ∈ d.flatMap (fun B => B.atts))
    (hav : a.val = v) (hbv : b.val = v) (hf : a.fin = some (j, x))
    (hh : b.h = j) (ht : b.T = y) (hne : y ≠ x) : EvidenceAt c d j v := by
  have he : FG.e1 a b := ⟨(j, x), by simp [hf], hh, ht ▸ hne⟩
  exact ⟨a, ha, b, hb, hav, hbv, ⟨hav.trans hbv.symm, Or.inl he⟩,
    Or.inl ⟨he, hh⟩⟩

theorem evidenceAt_symm {n : Nat} {c d : List (FGBlock n)} {j : Nat} {v : Fin n}
    (h : EvidenceAt c d j v) : EvidenceAt d c j v := by
  obtain ⟨a, ha, b, hb, hav, hbv, hs, he⟩ := h
  have swap : FG.slashable b a := by
    obtain ⟨hv, h₁ | h₂ | h₃⟩ := hs
    · exact ⟨hv.symm, Or.inr (Or.inl h₁)⟩
    · exact ⟨hv.symm, Or.inl h₂⟩
    · exact ⟨hv.symm, Or.inr (Or.inr ⟨h₃.1.symm, h₃.2.2.1, h₃.2.1,
        h₃.2.2.2.symm⟩)⟩
  refine ⟨b, hb, a, ha, hbv, hav, swap, ?_⟩
  rcases he with he | he | ⟨he, hh⟩
  · exact Or.inr (Or.inl he)
  · exact Or.inl he
  · exact Or.inr (Or.inr ⟨⟨he.1.symm, he.2.2.1, he.2.1, he.2.2.2.symm⟩,
      he.1.symm.trans hh⟩)

end Consensus.Goldilocks.Dynasty
end
