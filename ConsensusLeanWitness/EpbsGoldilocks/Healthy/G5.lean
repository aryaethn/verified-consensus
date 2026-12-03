module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Check

@[expose] public section

/-! # Healthy kit: the G5 bundles on HK

HK (`RH`): two honest validators, `Δ = 1`, horizon `18`. `v1` bids for slot 1 at time `2`, `v0`
proposes `B1` (`BH 1`) on that bid at `4`, `v1` releases its envelope at `4` and `v0` samples it
then, both PTC members vote at `6`, `v1` proposes `C2` (`BH 2`) binding `B1` FULL at `8`, `v0`
proposes `C3` at `12` and `v1` proposes `C4` at `16`. Every release reaches the other node at its
own time. The availability is `availH`: an envelope of the payload was released by the time; every
clause of `Admissible` holds for it on HK (`hk_admissible`). -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

theorem hk_valid' : (epbsSystem epH VH).Valid RH := hk_valid hkOk
theorem hk_noExcuse' : ¬ (epbsSystem epH VH).Excuse RH := hk_noExcuse hkOk
theorem hk_admissible' : Admissible epH RH availH :=
  hk_admissible hkOk servOk cutTimeOk sampOk orOk

/-- **G5(a) run bundle.** HK is a valid run without excuse, admissible for `availH`, and `v0`'s
honest read at the end of time `10` has `(B1, FULL)` on its confirmed chain: the FULL status comes
from the honest run itself (`C2` binds `B1` FULL), not from an FG import. The conclusion
`availH (payloadId B1) 10` holds as well: B1's envelope was released at `4`. -/
theorem g5a_run_bundle : (epbsSystem epH VH).Valid RH ∧ ¬ (epbsSystem epH VH).Excuse RH ∧
    Admissible epH RH availH ∧ HonestRead RH 0 10 ∧
    OnChain epH RH .confirmed 0 10 (BH 1) .full ∧ availH (payloadId (BH 1)) 10 :=
  ⟨hk_valid', hk_noExcuse', hk_admissible', honestRead_H (z := 10) (by decide),
    (onChain_iff hkOk endOk (z := 10) (by decide) 0 (BH 1) .full).2 g5aFacts.1,
    g5aFacts.2⟩

end Consensus.EpbsGoldilocks.Healthy

end
