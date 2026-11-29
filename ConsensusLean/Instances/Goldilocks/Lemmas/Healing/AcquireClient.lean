module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Geo
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Records
public import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Client
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.ServedBase
import ConsensusLean.Instances.Goldilocks.Lemmas.FGChain.FinalityPair

public section

/-! # Goldilocks Healing: HS.4 (b), the client subclaim

Client progress (P1/P2). HS.4 is retired (owner decision) and this subclaim is no longer proved;
the lemmas here, which its proof used, remain. At an honest
`fg_attest(C)` in the effective phase `(m, c)`, whose source `C` has state height `h ≥ ℓ`, entry
`E` and is allowed in the phase geometry, the client signs a matching attestation `(h, E)` (target
or timeout), or it signed one at an earlier cut:

* `height_pair` does not refuse. A lock at `h` naming `X ≠ E` was written by an earlier honest
  signing whose finality pair is `(h, X)` (`client_record_origin_from`, the record's only writer is
  `record_attestation`); that pair is a justification `(h, X)` of a state held by the signer
  (`finalityPair_justified`), so the node holds a block of state height `> h`: `h ≤ m − 1`, and
  with `h ≥ ℓ` the phase is not a contest and `h = m − 1`. A gap has no justification at `m − 1`;
  in the top-`J` case `J = X` (HR.2 (a)) and the allowed `C` extends `J`, so `X` and `E` are the
  entries of `C`'s chain at `h`: `X = E`.
* If `create_attestation` refuses without a conflicting lock, the target or timeout entry already
  names `E`. Its origin is an earlier signing (`client_record_origin_from`). -/

namespace Consensus.Goldilocks.Healing

open AC (ACParams Payload gbar)

/-! ## Justifications and finality pairs of a reachable store -/

namespace Store

variable {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- State heights are at least `1`. -/
theorem one_le_h (hr : st.Reachable acp₀) {B : NodeBlock P ACP} (hB : B ∈ st.tree) :
    1 ≤ (st.σ B.root).h := by
  obtain ⟨c, -, -, -, hc⟩ := Goldilocks.Store.chain_state_of_chain P ACP acp₀ _ hr B hB
  exact (FG.chain_invariants P.fg _ _ hc).1

end Store

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {K : AC.CommitteeDict sp.n}
  {ini : Fin sp.n → (goldilocksNode sp).State} {g ΔF : Time}

end Consensus.Goldilocks.Healing

end
