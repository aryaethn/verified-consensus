module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Triggers

/-! # Justified height advances in a short window of a replayed chain

A height advance either justifies the old height or times out `δt` slots after
the height's entry. On a replayed chain with four blocks of strictly increasing
heights, each of the last two at most `δt` slots after the one two before it,
the entry of the second block's height and the next two advances after it are
consecutive advances, and the last two justify exactly the height before them. -/

public section
namespace Consensus.Goldilocks.Dynasty

theorem countingState_entry {n : Nat} {App : Type} (s : ChainState n App) (B : FGBlock n) :
    (countingState s B).ThSlot = s.ThSlot ∧ (countingState s B).s = B.slot := by
  have fields : ∀ (as : List (FG.Att n)) (u : FG.ChainState n),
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

/-- A height advance justifies the old height, or it is a timeout `δt` slots after
the old height's entry. -/
theorem stateTransition_advance_justified (gp : FGParams)
    {s t : ChainState gp.n gp.registry.App} {B : FGBlock gp.n}
    (ht : stateTransition gp s B = some t) (hadv : t.h = s.h + 1) :
    t.hj = s.h ∨ s.ThSlot + gp.δt ≤ B.slot := by
  obtain ⟨_, rfl⟩ := (stateTransition_eq_some gp).mp ht
  have hm := countingState_entry s B
  obtain ⟨F, hF, hf, _⟩ := finalizedCountingState_eq s.cfg (countingState s B)
  have hh := (countingState_fields s B).1
  rcases heightEvents_cases gp.toFGParams s.cfg (countingState s B) with
    ⟨_, he⟩ | ⟨_, _, hto, _⟩ | ⟨_, _, he⟩
  · left
    simp only [he, FG.ChainState.advance, hf]
    exact hh
  · right
    rw [hf] at hto
    rw [← hm.1, ← hm.2]
    exact hto
  · exfalso
    simp only [he, hf] at hadv
    omega

/-- Along a replayed segment, every block's slot is above the start's latest slot
and at most the end's, and the height does not decrease. -/
theorem replay_segment_mono (gp : FGParams) {q m : List (FGBlock gp.n)}
    {u v : ChainState gp.n gp.registry.App}
    (hu : replay gp q = some u) (hv : replay gp (q ++ m) = some v) :
    (∀ b ∈ m, u.s < b.slot ∧ b.slot ≤ v.s) ∧ u.s ≤ v.s ∧ u.h ≤ v.h := by
  induction m using List.reverseRecOn generalizing v with
  | nil =>
    rw [List.append_nil, hu] at hv
    cases hv
    exact ⟨by simp, le_rfl, le_rfl⟩
  | append_singleton m b ih =>
    rw [← List.append_assoc, replay_append, Option.bind_eq_some_iff] at hv
    obtain ⟨v', hv', hb⟩ := hv
    obtain ⟨hm, hs, hh⟩ := ih hv'
    have hlt := ((stateTransition_eq_some gp).mp hb).1.1
    have hl := (stateTransition_latest gp hb).2
    have hht := stateTransition_height gp hb
    refine ⟨fun x hx => ?_, by omega, by omega⟩
    rcases List.mem_append.mp hx with hx | hx
    · have := hm x hx; omega
    · rw [List.mem_singleton.mp hx]; omega

/-- The first height advance of a segment whose blocks are all within `δt` slots
of the start's height entry justifies the start's height. -/
theorem replay_first_advance (gp : FGParams) {q m : List (FGBlock gp.n)}
    {u v : ChainState gp.n gp.registry.App}
    (hu : replay gp q = some u) (hv : replay gp (q ++ m) = some v) (hlt : u.h < v.h)
    (hb : ∀ b ∈ m, b.slot < u.ThSlot + gp.δt) :
    ∃ m₁ a m₂ u' w, m = m₁ ++ [a] ++ m₂ ∧ replay gp (q ++ m₁) = some u' ∧
      stateTransition gp u' a = some w ∧ u'.h = u.h ∧ u'.h < w.h ∧ w.hj = u'.h ∧
      w.ThSlot = a.slot := by
  induction m generalizing q u with
  | nil =>
    rw [List.append_nil, hu] at hv
    cases hv
    omega
  | cons b m ih =>
    obtain ⟨u1, hu1⟩ := replay_prefix_success gp hv (pre := q ++ [b])
      ⟨m, by simp only [List.append_assoc, List.singleton_append]⟩
    have hstep : stateTransition gp u b = some u1 := by
      rw [replay_append, hu] at hu1
      exact hu1
    have hv' : replay gp ((q ++ [b]) ++ m) = some v := by
      simpa only [List.append_assoc, List.singleton_append] using hv
    rcases stateTransition_slot_entry gp hstep with ⟨heq, hT⟩ | ⟨hadv, hT⟩
    · obtain ⟨m₁, a, m₂, u', w, hm, h1, h2, h3, h4, h5, h6⟩ := ih hu1 hv' (by omega)
        (fun x hx => by rw [hT]; exact hb x (List.mem_cons_of_mem _ hx))
      refine ⟨b :: m₁, a, m₂, u', w, by rw [hm]; rfl, ?_, h2, by omega, h4, h5, h6⟩
      simpa only [List.append_assoc, List.singleton_append] using h1
    · refine ⟨[], b, m, u, u1, rfl, by rwa [List.append_nil], hstep, rfl, by omega, ?_, hT⟩
      rcases stateTransition_advance_justified gp hstep hadv with h | h
      · exact h
      · exact absurd (hb b List.mem_cons_self) (not_lt.mpr h)

/-- The last height advance of a segment that raises the height brings the end
into its height. -/
theorem replay_last_advance (gp : FGParams) {q m : List (FGBlock gp.n)}
    {u v : ChainState gp.n gp.registry.App}
    (hu : replay gp q = some u) (hv : replay gp (q ++ m) = some v) (hlt : u.h < v.h) :
    ∃ m₁ a m₂ u' w, m = m₁ ++ [a] ++ m₂ ∧ replay gp (q ++ m₁) = some u' ∧
      stateTransition gp u' a = some w ∧ u'.h < w.h ∧ w.h = v.h ∧ v.ThSlot = a.slot := by
  induction m using List.reverseRecOn generalizing v with
  | nil =>
    rw [List.append_nil, hu] at hv
    cases hv
    omega
  | append_singleton m b ih =>
    rw [← List.append_assoc, replay_append, Option.bind_eq_some_iff] at hv
    obtain ⟨v', hv', hb⟩ := hv
    rcases stateTransition_slot_entry gp hb with ⟨heq, hT⟩ | ⟨hadv, hT⟩
    · obtain ⟨m₁, a, m₂, u', w, hm, h1, h2, h3, h4, h5⟩ := ih hv' (by omega)
      exact ⟨m₁, a, m₂ ++ [b], u', w, by rw [hm]; simp only [List.append_assoc], h1, h2, h3,
        by omega, by rw [hT, h5]⟩
    · exact ⟨m, b, [], v', v, by simp only [List.append_nil], hv', hb, by omega, rfl, hT⟩

/-- **A justified window on a replayed chain.** Four blocks `B₀, B₁, B₂, B₃` of a
replayed chain with strictly increasing heights after each, `B₂` at most `δt`
slots after `B₀` and `B₃` at most `δt` slots after `B₁`: the block `a₁` that
brought `B₁` into its height, after `B₀`, and the next two height advances
`a₂` (after `B₁`, at or before `B₂`) and `a₃` (at or before `B₃`) are
consecutive advances, and `a₂` and `a₃` each justify exactly the height before
them. -/
theorem replay_justified_window (gp : FGParams)
    {l₀ l₁ l₂ l₃ : List (FGBlock gp.n)} {B₀ B₁ B₂ B₃ : FGBlock gp.n}
    {s₀ s₁ s₂ s₃ : ChainState gp.n gp.registry.App}
    (h₀ : replay gp (l₀ ++ [B₀]) = some s₀)
    (h₁ : replay gp (l₀ ++ [B₀] ++ l₁ ++ [B₁]) = some s₁)
    (h₂ : replay gp (l₀ ++ [B₀] ++ l₁ ++ [B₁] ++ l₂ ++ [B₂]) = some s₂)
    (h₃ : replay gp (l₀ ++ [B₀] ++ l₁ ++ [B₁] ++ l₂ ++ [B₂] ++ l₃ ++ [B₃]) = some s₃)
    (h01 : s₀.h < s₁.h) (h12 : s₁.h < s₂.h) (h23 : s₂.h < s₃.h)
    (hδ₂ : B₂.slot ≤ B₀.slot + gp.δt) (hδ₃ : B₃.slot ≤ B₁.slot + gp.δt) :
    ∃ q₁ m₁ m₂ m₃ a₁ a₂ a₃ u₁ w₁ u₂ w₂ u₃ w₃,
      l₀ ++ [B₀] ++ l₁ ++ [B₁] ++ l₂ ++ [B₂] ++ l₃ ++ [B₃] =
        q₁ ++ [a₁] ++ m₁ ++ [a₂] ++ m₂ ++ [a₃] ++ m₃ ∧
      replay gp q₁ = some u₁ ∧ stateTransition gp u₁ a₁ = some w₁ ∧ u₁.h < w₁.h ∧
      replay gp (q₁ ++ [a₁] ++ m₁) = some u₂ ∧ stateTransition gp u₂ a₂ = some w₂ ∧
        u₂.h = w₁.h ∧ u₂.h < w₂.h ∧ w₂.hj = u₂.h ∧
      replay gp (q₁ ++ [a₁] ++ m₁ ++ [a₂] ++ m₂) = some u₃ ∧
        stateTransition gp u₃ a₃ = some w₃ ∧
        u₃.h = w₂.h ∧ u₃.h < w₃.h ∧ w₃.hj = u₃.h ∧
      B₀.slot < a₁.slot ∧ a₁.slot ≤ B₁.slot ∧ B₁.slot < a₂.slot ∧ a₂.slot ≤ B₂.slot ∧
      a₃.slot ≤ B₃.slot := by
  have L₀ : replay gp (l₀ ++ [B₀]) = some s₀ := h₀
  have e₀ : s₀.s = B₀.slot := by
    rw [replay_append, Option.bind_eq_some_iff] at L₀
    obtain ⟨_, _, hb⟩ := L₀
    exact (stateTransition_latest gp hb).2
  have e₁ : s₁.s = B₁.slot := by
    have h := h₁
    rw [replay_append, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, hb⟩ := h
    exact (stateTransition_latest gp hb).2
  have e₂ : s₂.s = B₂.slot := by
    have h := h₂
    rw [replay_append, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, hb⟩ := h
    exact (stateTransition_latest gp hb).2
  have e₃ : s₃.s = B₃.slot := by
    have h := h₃
    rw [replay_append, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, hb⟩ := h
    exact (stateTransition_latest gp hb).2
  -- the entry `a₁` of `B₁`'s height
  have h₁' : replay gp ((l₀ ++ [B₀]) ++ (l₁ ++ [B₁])) = some s₁ := by
    simpa only [List.append_assoc] using h₁
  obtain ⟨n₁, a₁, n₂, u₁, w₁, hn, r₁, t₁, lt₁, hw₁, hT₁⟩ := replay_last_advance gp h₀ h₁' h01
  have ma₁ := (replay_segment_mono gp h₀ h₁').1 a₁ (by rw [hn]; simp)
  -- the first advance `a₂` after `B₁`
  have h₂' : replay gp ((l₀ ++ [B₀] ++ l₁ ++ [B₁]) ++ (l₂ ++ [B₂])) = some s₂ := by
    simpa only [List.append_assoc] using h₂
  have mono₂ := replay_segment_mono gp h₁ h₂'
  obtain ⟨k₁, a₂, k₂, u₂, w₂, hk, r₂, t₂, eq₂, lt₂, hj₂, hT₂⟩ :=
    replay_first_advance gp h₁ h₂' h12 (fun b hb => by
      have := (mono₂.1 b hb).2
      omega)
  have ma₂ := mono₂.1 a₂ (by rw [hk]; simp)
  -- the next advance `a₃`
  have hw₂ : replay gp ((l₀ ++ [B₀] ++ l₁ ++ [B₁]) ++ k₁ ++ [a₂]) = some w₂ := by
    rw [replay_append, r₂]
    exact t₂
  have h₃' : replay gp (((l₀ ++ [B₀] ++ l₁ ++ [B₁]) ++ k₁ ++ [a₂]) ++
      (k₂ ++ l₃ ++ [B₃])) = some s₃ := by
    have : l₂ ++ [B₂] = k₁ ++ [a₂] ++ k₂ := hk
    have e : l₀ ++ [B₀] ++ l₁ ++ [B₁] ++ l₂ ++ [B₂] ++ l₃ ++ [B₃] =
        ((l₀ ++ [B₀] ++ l₁ ++ [B₁]) ++ k₁ ++ [a₂]) ++ (k₂ ++ l₃ ++ [B₃]) := by
      have : l₀ ++ [B₀] ++ l₁ ++ [B₁] ++ l₂ ++ [B₂] =
          (l₀ ++ [B₀] ++ l₁ ++ [B₁]) ++ (l₂ ++ [B₂]) := by simp only [List.append_assoc]
      rw [this, hk]
      simp only [List.append_assoc]
    rw [← e]
    exact h₃
  have h₂'' : replay gp (((l₀ ++ [B₀] ++ l₁ ++ [B₁]) ++ k₁ ++ [a₂]) ++ k₂) = some s₂ := by
    have e : ((l₀ ++ [B₀] ++ l₁ ++ [B₁]) ++ k₁ ++ [a₂]) ++ k₂ =
        (l₀ ++ [B₀] ++ l₁ ++ [B₁]) ++ (l₂ ++ [B₂]) := by
      rw [hk]
      simp only [List.append_assoc]
    rw [e]
    exact h₂'
  have hw₂s := (replay_segment_mono gp hw₂ h₂'').2.2
  have mono₃ := replay_segment_mono gp hw₂ h₃'
  obtain ⟨j₁, a₃, j₂, u₃, w₃, hj, r₃, t₃, eq₃, lt₃, hj₃, -⟩ :=
    replay_first_advance gp hw₂ h₃' (by omega) (fun b hb => by
      have := (mono₃.1 b hb).2
      have hl := (stateTransition_latest gp t₂).2
      omega)
  have ma₃ := mono₃.1 a₃ (by rw [hj]; simp)
  refine ⟨l₀ ++ [B₀] ++ n₁, n₂ ++ k₁, j₁, j₂, a₁, a₂, a₃, u₁, w₁, u₂, w₂, u₃, w₃, ?_,
    by simpa only [List.append_assoc] using r₁, t₁, lt₁, ?_, t₂, by omega, lt₂, hj₂, ?_, t₃,
    by omega, lt₃, hj₃, by omega, by omega, by omega, by omega, by omega⟩
  · have e1 : l₁ ++ [B₁] = n₁ ++ [a₁] ++ n₂ := hn
    have e2 : l₂ ++ [B₂] = k₁ ++ [a₂] ++ k₂ := hk
    have e3 : k₂ ++ l₃ ++ [B₃] = j₁ ++ [a₃] ++ j₂ := hj
    calc l₀ ++ [B₀] ++ l₁ ++ [B₁] ++ l₂ ++ [B₂] ++ l₃ ++ [B₃]
        = l₀ ++ [B₀] ++ (l₁ ++ [B₁]) ++ (l₂ ++ [B₂]) ++ l₃ ++ [B₃] := by
          simp only [List.append_assoc]
      _ = l₀ ++ [B₀] ++ (n₁ ++ [a₁] ++ n₂) ++ (k₁ ++ [a₂] ++ k₂) ++ l₃ ++ [B₃] := by
          rw [e1, e2]
      _ = l₀ ++ [B₀] ++ n₁ ++ [a₁] ++ (n₂ ++ k₁) ++ [a₂] ++ (k₂ ++ l₃ ++ [B₃]) := by
          simp only [List.append_assoc]
      _ = l₀ ++ [B₀] ++ n₁ ++ [a₁] ++ (n₂ ++ k₁) ++ [a₂] ++ j₁ ++ [a₃] ++ j₂ := by
          rw [e3]; simp only [List.append_assoc]
  · have e : l₀ ++ [B₀] ++ n₁ ++ [a₁] ++ (n₂ ++ k₁) =
        (l₀ ++ [B₀] ++ l₁ ++ [B₁]) ++ k₁ := by
      have e1 : l₁ ++ [B₁] = n₁ ++ [a₁] ++ n₂ := hn
      calc l₀ ++ [B₀] ++ n₁ ++ [a₁] ++ (n₂ ++ k₁)
          = l₀ ++ [B₀] ++ (n₁ ++ [a₁] ++ n₂) ++ k₁ := by simp only [List.append_assoc]
        _ = (l₀ ++ [B₀] ++ l₁ ++ [B₁]) ++ k₁ := by rw [← e1]; simp only [List.append_assoc]
    rw [e]
    exact r₂
  · have e : l₀ ++ [B₀] ++ n₁ ++ [a₁] ++ (n₂ ++ k₁) ++ [a₂] ++ j₁ =
        ((l₀ ++ [B₀] ++ l₁ ++ [B₁]) ++ k₁ ++ [a₂]) ++ j₁ := by
      have e1 : l₁ ++ [B₁] = n₁ ++ [a₁] ++ n₂ := hn
      calc l₀ ++ [B₀] ++ n₁ ++ [a₁] ++ (n₂ ++ k₁) ++ [a₂] ++ j₁
          = l₀ ++ [B₀] ++ (n₁ ++ [a₁] ++ n₂) ++ k₁ ++ [a₂] ++ j₁ := by
            simp only [List.append_assoc]
        _ = ((l₀ ++ [B₀] ++ l₁ ++ [B₁]) ++ k₁ ++ [a₂]) ++ j₁ := by
            rw [← e1]; simp only [List.append_assoc]
    rw [e]
    exact r₃

end Consensus.Goldilocks.Dynasty
end
