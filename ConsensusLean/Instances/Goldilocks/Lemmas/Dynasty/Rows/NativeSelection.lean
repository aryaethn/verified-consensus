module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Participation
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection

public section

/-! # The model's selected committee is the run's vote-role selection -/

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape

set_option backward.isDefEq.respectTransparency false in
/-- At a nonnegative time `t`, a validator is in the vote committee of the native slot of `t`
exactly when its key is in the model's selected participation committee at `t`. -/
theorem native_mem_voteK_iff_selected {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (epochOf : Nat → Nat)
    (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
    (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid) {t : Time} (ht : 0 ≤ t)
    (x : Fin (Fintype.card V)) :
    x ∈ (voteK S epochOf rho).committee ((S.params (Model.pubOf E) hn).slot t) ↔
      rho.key x ∈ (Model.sysExternal _
        (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) V).selected E
        (rho.key, rho.sel) t := by
  have hslot : (t / (4 * (S.params (Model.pubOf E) hn).Δ)).toNat =
      (S.params (Model.pubOf E) hn).slot t := by
    have h := AC.slot_eq (S.params (Model.pubOf E) hn) ht
    omega
  have hrole : (Model.protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
      E).participationRole t =
      S.vote.participationKind.map
        (fun k => ShapeRole.duty ((S.params (Model.pubOf E) hn).slot t) k) := by
    rw [← hslot]
    rfl
  rw [← NodeAsChainShape.CanonicalTrace.mem_runCommittee_iff_selected rho,
    NodeAsChainShape.CanonicalTrace.runCommittee_eq, hrole]
  rw [(voteK S epochOf rho).bindsSel_iff rho S.vote.voteRole |>.1 (voteK_bindsSel S epochOf rho)]
  unfold VoteBinding.voteRole
  rcases S.vote.participationKind with _ | k
  · simp only [Option.map_none, Finset.mem_univ, iff_true]
    exact (Finset.ext_iff.1 (NodeAsChainShape.CanonicalTrace.selValid_poll rho
      hv.selValid rfl) x).2 (Finset.mem_univ x)
  · rfl

set_option backward.isDefEq.respectTransparency false in
/-- At nonnegative times the model's selected participation committee is the run's
actual vote-role selection at the native slot. -/
theorem native_selected_eq {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (epochOf : Nat → Nat)
    (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
    (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid) {t : Time} (ht : 0 ≤ t) :
    (Model.sysExternal _ (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        V).selected E
        (rho.key, rho.sel) t =
      (rho.sel (S.vote.voteRole ((S.params (Model.pubOf E) hn).slot t))).map
        rho.key.toEmbedding := by
  ext w
  obtain ⟨y, rfl⟩ := rho.key.surjective w
  rw [← native_mem_voteK_iff_selected S epochOf rho hn hv ht y,
    ((voteK S epochOf rho).bindsSel_iff rho S.vote.voteRole).mp (voteK_bindsSel S epochOf rho)]
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply]

end Consensus.Goldilocks.Dynasty

end
