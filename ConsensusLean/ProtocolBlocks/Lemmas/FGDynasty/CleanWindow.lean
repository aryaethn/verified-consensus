module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.FinalEntry
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Markers

/-! # A clean justification window finalizes its first block

Three blocks `a₁ < a₂ < a₃` of a replayed chain form a clean window when `a₁` enters a height,
`a₂` justifies exactly that height and `a₃` justifies exactly `a₂`'s height. The justified
height only moves with the height (`stateTransition_hj_of_h`), so `a₃` advances from a state
whose previous height is justified, finalizes `a₁`'s height and makes `a₁` the finalized block.
Since the finalized slot never decreases, every later replay state on a chain with fresh roots
has finalized slot at least `a₁`'s slot (`clean_window_finalized_slot`). -/

public section

namespace Consensus.Goldilocks.Dynasty

/-- A transition that keeps the height keeps the justified height. -/
theorem stateTransition_hj_of_h (gp : FGParams)
    {s t : ChainState gp.n gp.registry.App} {B : FGBlock gp.n}
    (ht : stateTransition gp s B = some t) (hh : t.h = s.h) : t.hj = s.hj := by
  obtain ⟨_, rfl⟩ := (stateTransition_eq_some gp).mp ht
  obtain ⟨ch, -, cj, -⟩ := countingState_fields s B
  obtain ⟨fh, -, fj⟩ := finalizedCountingState_fields s.cfg (countingState s B)
  rcases heightEvents_cases gp.toFGParams s.cfg (countingState s B) with
    ⟨-, he⟩ | ⟨-, -, -, he⟩ | ⟨-, -, he⟩
  · simp only [he, FG.ChainState.advance] at hh ⊢
    have := fh.trans ch
    change _ + 1 = s.h at hh
    omega
  · simp only [he, FG.ChainState.advance] at hh ⊢
    have := fh.trans ch
    change _ + 1 = s.h at hh
    omega
  · simp only [he]
    exact fj.trans cj

/-- Along an extension that ends at the same height, the justified height is unchanged. -/
theorem replay_hj_of_h (gp : FGParams) {c d : List (FGBlock gp.n)}
    {s t : ChainState gp.n gp.registry.App} (hc : replay gp c = some s)
    (hd : replay gp (c ++ d) = some t) (hh : t.h = s.h) : t.hj = s.hj := by
  have key : ∀ t, replay gp (c ++ d) = some t → s.h ≤ t.h ∧ (t.h = s.h → t.hj = s.hj) := by
    clear hd hh t
    induction d   using List.reverseRecOn with
    | nil =>
      intro t ht
      simp only [List.append_nil, hc, Option.some.injEq] at ht
      subst ht
      exact ⟨le_rfl, fun _ => rfl⟩
    | append_singleton d B ih =>
      intro t ht
      rw [← List.append_assoc, replay_append, Option.bind_eq_some_iff] at ht
      obtain ⟨x, hx, hxt⟩ := ht
      obtain ⟨hle, hj⟩ := ih x hx
      have hstep := stateTransition_height gp hxt
      refine ⟨by omega, fun he => ?_⟩
      have hxh : t.h = x.h := by omega
      rw [stateTransition_hj_of_h gp hxt hxh]
      exact hj (by omega)
  exact (key t hd).2 hh

/-- **A clean window finalizes its first block.** On a chain with fresh roots, if `a₁`
enters a height, `a₂` justifies exactly that height and `a₃` justifies exactly `a₂`'s
height, then every replay state of the chain after `a₃` has finalized slot at least the
slot of `a₁`. -/
theorem clean_window_finalized_slot (gp : FGParams)
    {q₁ m₁ m₂ m₃ : List (FGBlock gp.n)} {a₁ a₂ a₃ : FGBlock gp.n}
    {u₁ w₁ u₂ w₂ u₃ w₃ w : ChainState gp.n gp.registry.App}
    (h₁ : replay gp q₁ = some u₁) (t₁ : stateTransition gp u₁ a₁ = some w₁)
    (adv₁ : u₁.h < w₁.h)
    (h₂ : replay gp (q₁ ++ [a₁] ++ m₁) = some u₂) (t₂ : stateTransition gp u₂ a₂ = some w₂)
    (e₂ : u₂.h = w₁.h) (adv₂ : u₂.h < w₂.h) (j₂ : w₂.hj = u₂.h)
    (h₃ : replay gp (q₁ ++ [a₁] ++ m₁ ++ [a₂] ++ m₂) = some u₃)
    (t₃ : stateTransition gp u₃ a₃ = some w₃)
    (e₃ : u₃.h = w₂.h) (adv₃ : u₃.h < w₃.h) (j₃ : w₃.hj = u₃.h)
    (hw : replay gp (q₁ ++ [a₁] ++ m₁ ++ [a₂] ++ m₂ ++ [a₃] ++ m₃) = some w)
    (hf : FreshRoots gp (q₁ ++ [a₁] ++ m₁ ++ [a₂] ++ m₂ ++ [a₃] ++ m₃)) :
    a₁.slot ≤ w.slots w.F := by
  have r₁ : replay gp (q₁ ++ [a₁]) = some w₁ := by rw [replay_append, h₁]; exact t₁
  have r₂ : replay gp (q₁ ++ [a₁] ++ m₁ ++ [a₂]) = some w₂ := by rw [replay_append, h₂]; exact t₂
  have r₃ : replay gp (q₁ ++ [a₁] ++ m₁ ++ [a₂] ++ m₂ ++ [a₃]) = some w₃ := by
    rw [replay_append, h₃]; exact t₃
  -- `a₃` advances from a state whose previous height is justified
  have hj₃ : u₃.hj = w₂.hj := replay_hj_of_h gp r₂ h₃ e₃
  have s₂ := stateTransition_height gp t₂
  have s₃ := stateTransition_height gp t₃
  have pos := (replay_ordered gp h₂).one_le_h
  have hp : u₃.previousHeightJustified := ⟨by omega, by omega⟩
  obtain ⟨hF, -⟩ := stateTransition_clean_final gp t₃ adv₃ j₃ hp
  have hFh : w₃.hF = w₁.h := by omega
  -- the finalized block of `a₃` is `a₁`, the entry of `a₁`'s height
  obtain ⟨x, hx, hxF⟩ := (origin_iff gp _ _ _).mp
    (replay_finalized_origin gp r₃ (by have := (replay_ordered gp h₁).one_le_h; omega))
  have he₁ := entryState_new gp h₁ t₁ adv₁
  have he₁' := entryState_append gp he₁ (m₁ ++ [a₂] ++ m₂ ++ [a₃])
  simp only [List.append_assoc] at he₁' hx
  rw [hFh, he₁'] at hx
  obtain rfl := Option.some.inj hx
  have hTh : w₁.Th = a₁.root := by
    rcases stateTransition_entry gp t₁ with ⟨hh, -⟩ | ⟨-, hTh⟩
    · omega
    · exact hTh
  have hfr : FreshRoots gp (q₁ ++ [a₁] ++ m₁ ++ [a₂] ++ m₂ ++ [a₃]) :=
    (freshRoots_iff _ _).mpr ⟨(List.nodup_append.mp (by
      simpa only [List.map_append] using ((freshRoots_iff _ _).mp hf).1)).1,
      fun B hB => ((freshRoots_iff _ _).mp hf).2 B (List.mem_append_left _ hB)⟩
  have hslot : w₃.slots w₃.F = a₁.slot := by
    rw [← hxF, hTh]
    exact (replay_slots gp r₃).2
      (fun B hB C hC => List.inj_on_of_nodup_map ((freshRoots_iff _ _).mp hfr).1 hB hC)
      a₁ (by simp)
  rw [← hslot]
  exact replay_finalized_mono gp r₃ hw hf

end Consensus.Goldilocks.Dynasty

end
