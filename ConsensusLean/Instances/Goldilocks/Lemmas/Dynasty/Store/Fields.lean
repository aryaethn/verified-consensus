module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Replay

public section
namespace Consensus.Goldilocks.Dynasty.Store

private theorem bestFinal_mem {n : Nat} {App : Type} (c : Cfg n App)
    (s : FG.ChainState n) {p : Nat × Nat} (h : bestFinal c s = some p) : p ∈ s.pending := by
  suffices ∀ (ps : List (Nat × Nat)) (acc : Option (Nat × Nat)),
      (∀ q ∈ acc, q ∈ s.pending) → (∀ q ∈ ps, q ∈ s.pending) →
      ∀ q ∈ ps.foldl (fun acc p =>
        if dualQuorum c (s.fin p.1) then
          match acc with
          | none => some p
          | some r => if r.1 < p.1 then some p else some r
        else acc) acc, q ∈ s.pending by
    exact this s.pending none (by simp) (fun _ h => h) p (by change p ∈ bestFinal c s; rw [h]; rfl)
  intro ps
  induction ps with
  | nil => intro acc ha _; exact ha
  | cons x xs ih =>
      intro acc ha hp
      apply ih
      · intro q hq
        have hx := hp x (by simp)
        dsimp only at hq
        split_ifs at hq <;> (try split at hq) <;> (try split_ifs at hq) <;>
          simp_all only [Option.mem_def, Option.some.injEq, List.mem_cons]
      · exact fun q hq => hp q (List.mem_cons_of_mem _ hq)

/-- Height events select checkpoint roots only from the pre-step checkpoint roots,
pending roots and latest block; a new height uses the latest block as entry. -/
theorem heightEvents_fields {n : Nat} {App : Type} (gp : FG.FGParams)
    (c : Cfg n App) (s : FG.ChainState n) :
    (((heightEvents gp c s).h = s.h ∧ (heightEvents gp c s).Th = s.Th) ∨
      (heightEvents gp c s).Th = s.L) ∧
    ∀ A : Nat → Prop, A s.Th → A s.J → A s.F → A s.L →
      (∀ p ∈ s.pending, A p.2) →
      A (heightEvents gp c s).Th ∧ A (heightEvents gp c s).J ∧
      A (heightEvents gp c s).F ∧ ∀ p ∈ (heightEvents gp c s).pending, A p.2 := by
  have hf : ∀ A : Nat → Prop, A s.F → (∀ p ∈ s.pending, A p.2) →
      A (finalizedCountingState c s).F := by
    intro A hF hp
    unfold finalizedCountingState
    cases h : bestFinal c s with
    | none => exact hF
    | some p => exact hp p (bestFinal_mem c s h)
  have hfields :
      (finalizedCountingState c s).h = s.h ∧
      (finalizedCountingState c s).Th = s.Th ∧
      (finalizedCountingState c s).J = s.J ∧
      (finalizedCountingState c s).L = s.L ∧
      ∀ p ∈ (finalizedCountingState c s).pending, p ∈ s.pending := by
    unfold finalizedCountingState
    cases bestFinal c s <;>
      exact ⟨rfl, rfl, rfl, rfl, fun _ h => List.mem_of_mem_filter h⟩
  obtain ⟨hh, ht, hj, hl, hp⟩ := hfields
  unfold heightEvents
  dsimp only
  split_ifs <;> (try dsimp only [FG.ChainState.advance])
  · refine ⟨Or.inr hl, fun A hT hJ hF hL hps => ⟨hl ▸ hL, ht ▸ hT, hf A hF hps, ?_⟩⟩
    intro p h
    rcases List.mem_append.mp (List.mem_of_mem_drop h) with h | h
    · exact hps p (hp p h)
    · have he := List.mem_singleton.mp h
      exact he ▸ (ht ▸ hT)
  · exact ⟨Or.inr hl, fun A hT hJ hF hL hps =>
      ⟨hl ▸ hL, hj ▸ hJ, hf A hF hps, fun p h => hps p (hp p h)⟩⟩
  · exact ⟨Or.inl ⟨hh, ht⟩, fun A hT hJ hF _ hps =>
      ⟨ht ▸ hT, hj ▸ hJ, hf A hF hps, fun p h => hps p (hp p h)⟩⟩

/-- Admission counts attestations without changing checkpoint fields before the
height event. The registry rotation changes no FG core field. -/
theorem stateTransition_fields {gp : FGParams}
    {s t : ChainState gp.n gp.registry.App} {B : FGBlock gp.n}
    (h : stateTransition gp s B = some t) :
    ∃ mid : FG.ChainState gp.n, mid.L = B.root ∧ mid.h = s.h ∧ mid.Th = s.Th ∧
      mid.J = s.J ∧ mid.F = s.F ∧ mid.pending = s.pending ∧
      heightEvents gp.toFGParams s.cfg mid = t.toChainState := by
  unfold stateTransition at h
  split at h
  · cases Option.some.inj h
    obtain ⟨f, p, q, he⟩ := FG.ChainState.foldl_processAtt_eq
      { s.toChainState with s := B.slot } B.atts
    refine ⟨countingState s B, rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
      simp only [countingState, he]
  · cases h

/-- Every checkpoint and pending root of replay is genesis or a block on that
same chain. No positive-weight premise is needed for root provenance. -/
theorem replay_roots {gp : FGParams} {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (h : replay gp c = some s) :
    let roots := gp.genesis :: c.map (fun b => b.root)
    s.Th ∈ roots ∧ s.J ∈ roots ∧ s.F ∈ roots ∧ ∀ p ∈ s.pending, p.2 ∈ roots := by
  induction c using List.reverseRecOn generalizing s with
  | nil =>
      cases Option.some.inj h
      simp [initial, FG.ChainState.init]
  | append_singleton c B ih =>
      have he : replay gp (c ++ [B]) =
          (replay gp c).bind (fun t => stateTransition gp t B) := by
        simp only [replay, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [he] at h
      cases hc : replay gp c with
      | none => simp [hc] at h
      | some t =>
          rw [hc, Option.bind_some] at h
          obtain ⟨hT, hJ, hF, hp⟩ := ih hc
          obtain ⟨mid, hL, _, hmT, hmJ, hmF, hmp, hevent⟩ := stateTransition_fields h
          have lift : ∀ r ∈ gp.genesis :: c.map (fun b => b.root),
              r ∈ gp.genesis :: (c ++ [B]).map (fun b => b.root) := by
            intro r hr
            simp only [List.mem_cons, List.map_append, List.map_singleton,
              List.mem_append] at hr ⊢
            tauto
          have hB : B.root ∈ gp.genesis :: (c ++ [B]).map (fun b => b.root) := by simp
          have hout := (heightEvents_fields gp.toFGParams t.cfg mid).2
            (fun r => r ∈ gp.genesis :: (c ++ [B]).map (fun b => b.root))
            (hmT ▸ lift _ hT) (hmJ ▸ lift _ hJ) (hmF ▸ lift _ hF) (hL ▸ hB)
            (fun p h => lift _ (hp p (hmp ▸ h)))
          rw [hevent] at hout
          exact hout

end Consensus.Goldilocks.Dynasty.Store
end
