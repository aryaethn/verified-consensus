module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.StepBits
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run} {y : V} {i p : Nat}
  {e : LogEntry (Family.params (Reads.atCut r y i))} {B : Beacon (Fintype.card V)}
  {acp₀ : Header (Fintype.card V)}

/-- Replay the indexed block cut, rather than the whole event, to read its post-state. -/
theorem fgBeforeCall_succ_of_accepted (he : (eventLog r y i)[p]? = some e)
    (hc : e.cut = .fg (.block B true)) :
    fgBeforeCall r y i (p+1) = ((fgBeforeCall r y i p).onBlock B).getD (fgBeforeCall r y i p) := by
  simp only [fgBeforeCall, List.take_add_one, he, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil, hc]

/-- At an accepted block cut, viability bounds the child's height by the predecessor of
the pre-call maximum. If the bound does not already put it above justification, the
parent is at the justified height and descends from the cached justification. -/
theorem accepted_proposal_height_of_viable (he : (eventLog r y i)[p]? = some e)
    (hc : e.cut = .fg (.block B true)) {D : Beacon (Fintype.card V)}
    (hp : B.parent = some D.root)
    (hr : (fgBeforeCall r y i p).Reachable acp₀)
    (hv : (fgBeforeCall r y i p).IsViable D)
    (ha : ((fgBeforeCall r y i p).onBlock B).isSome) :
    let pre := fgBeforeCall r y i p
    let post := fgBeforeCall r y i (p+1)
    pre.hmax - 1 ≤ (post.σ B.root).h ∧
      (pre.hj < (post.σ B.root).h ∨ (pre.σ D.root).h = pre.hj ∧ pre.Anc pre.J D) := by
  dsimp only
  rw [fgBeforeCall_succ_of_accepted he hc]
  obtain ⟨post, ha⟩ := Option.isSome_iff_exists.mp ha
  rw [ha]
  obtain ⟨pr, σ, -, -, hpr, hs, -, hw, -⟩ := Store.onBlock_fields ha
  have hroot := Option.some.inj (hpr.symm.trans hp)
  subst pr
  simp only [Option.getD_some, hw, Function.update_self]
  have hmono : ((fgBeforeCall r y i p).σ D.root).h ≤ σ.h := by
    rcases (Store.step_fields hs).1 with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hj := Consensus.ProtocolBlocks.hj_lt_hmax_of_reachable hr
  rcases (Store.isViable_iff _ _).mp hv with h | ⟨h, hgap | hJ⟩
  · exact ⟨by omega, Or.inl (by omega)⟩
  · exact ⟨by omega, Or.inl (by omega)⟩
  · by_cases hh : (fgBeforeCall r y i p).hj < σ.h
    · exact ⟨by omega, Or.inl hh⟩
    · exact ⟨by omega, Or.inr ⟨by omega, hJ⟩⟩

end Consensus.EpbsGoldilocks

end
