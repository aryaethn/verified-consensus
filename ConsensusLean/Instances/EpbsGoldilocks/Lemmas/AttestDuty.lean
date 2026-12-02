module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family

public section

/-! # The FG update duty

`Family.act L .attest` runs the FG update only at a public time (composition.tex, the FG
update and the signing calendar): `act_attest_of_not_public` (the whole update, including the AC
source read, is skipped) and `act_attest_of_public` (the update as before). -/

namespace Consensus.EpbsGoldilocks.Family

variable {ep : EpbsParams} {p : Model.Public}

/-- Off the public grid the FG update duty does nothing. -/
theorem act_attest_of_not_public (L : Local ep p) (h : ¬ (params L).toParams.IsPublic L.time) :
    act L .attest = (L, []) := by
  unfold act; exact ite_eq_left_of_eq_true _ _ (eq_true h)

/-- At a public time the FG update duty reads the AC source and attests. -/
theorem act_attest_of_public (L : Local ep p) (h : (params L).toParams.IsPublic L.time) :
    act L .attest = (let r := Goldilocks.Node.acToFG L.node L.time
      match r.2.2 with
      | none => ({L with node := r.1}, [])
      | some B => match r.1.fg.attest r.1.record L.key B with
        | none => ({L with node := r.1}, [])
        | some (a, record) => ({L with node := {r.1 with record}}, [(.data (.fg a), [])])) := by
  unfold act; exact ite_eq_right_of_eq_false _ _ (eq_false (not_not.2 h))

end Consensus.EpbsGoldilocks.Family

end
