module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Replay
import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Triggers
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Replay

public section

/-! # Distinct roots of a replayed chain -/

namespace Consensus.Goldilocks.Dynasty

/-- A replayed chain whose blocks are determined by their roots has distinct roots. -/
theorem replay_roots_nodup (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hr : replay gp c = some s)
    (hi : ∀ B ∈ c, ∀ C ∈ c, B.root = C.root → B = C) :
    (c.map (·.root)).Nodup := by
  suffices (∀ B ∈ c, ∀ C ∈ c, B.root = C.root → B = C) →
      (c.map (·.root)).Nodup from this hi
  apply replay_induction gp (P := fun c _ =>
    (∀ B ∈ c, ∀ C ∈ c, B.root = C.root → B = C) → (c.map (·.root)).Nodup) ?_ ?_ hr
  · simp
  · intro pre u B t hp ih ht auth
    rw [List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨ih (fun X hX Y hY => auth X (List.mem_append_left _ hX)
      Y (List.mem_append_left _ hY)), by simp, ?_⟩
    intro root hroot other hB he
    have hBroot : other = B.root := List.mem_singleton.mp hB
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hroot
    have eq := auth X (List.mem_append_left _ hX) B (by simp) (he.trans hBroot)
    have bound := (replay_slots gp hp).1 X hX
    have advance := (Store.stateTransition_slot ht).2.2
    rw [eq] at bound
    omega

end Consensus.Goldilocks.Dynasty
end
