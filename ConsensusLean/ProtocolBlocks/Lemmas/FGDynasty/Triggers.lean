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

end Consensus.Goldilocks.Dynasty
end
