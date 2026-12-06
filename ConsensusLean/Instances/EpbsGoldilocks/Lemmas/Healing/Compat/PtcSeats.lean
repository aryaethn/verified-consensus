module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Economics
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockMove
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RoleRun
import ConsensusLean.Lemmas.Model.Credentials
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Lemmas.Model.View
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # PTC pool ballots have assigned signers

The PTC analogue of `PoolSeats`: every PTC ballot in an honest-run node's pool, at every cut, is
signed by a seat of its slot's PTC committee: a received ballot by its authentic carrier
(`disclosed_ptc_assigned`), the node's own by its PTC permission, which is its seat
(`Family.init`, kept by every call and restart). -/

public section

namespace Consensus.EpbsGoldilocks.Compat

open Goldilocks.AC (ACParams)

section AC

variable {sp : ACParams}

end AC

section Run

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **A disclosed PTC ballot has an assigned signer.** -/
theorem disclosed_ptc_assigned {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {a : PtcVote (Fintype.card V)} (hd : Disclosed ep r (.ptc a)) :
    a.signer ∈ r.2.sel (.ptc a.slot) := by
  obtain ⟨v, t, outer, hcomm, x, hx, hm, ha⟩ := hd
  have hauth : x.auth = .signed a.signer (.ptc a.slot) := ha
  have hObs : x ∈ r.2.Observed := Family.observed_of_communicated r hv ⟨v, t, outer, hcomm, hx⟩
  apply r.2.selected_of_observed hv hObs (Model.Obj.Contains.refl _) hauth
  intro b hb
  have hbm := hb.symm.trans hm
  cases hbm
  rfl

end Run

end Consensus.EpbsGoldilocks.Compat

end
