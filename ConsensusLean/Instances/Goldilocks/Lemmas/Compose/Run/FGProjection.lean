module
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.FGProjection

public section

/-! # The static FG projection at beacon viability -/

namespace Consensus.Goldilocks.Compose

variable {P : Params} {A : NodeAC P} {dg : Digest (List (FG.Att P.n)) A.Payload}
  {proposer : Nat → Fin P.n} {H : Set (Fin P.n)} {sg : A.Msg → Fin P.n} {tr : RunTrace A}
  {ini : Fin P.n → A.State}

/-- The personalized static FG projection at beacon viability. -/
theorem fg_projection_from (hq : ∀ y ∈ H, ({ A with initial := ini y } : NodeAC P).Requirements)
    (hg₀ : (P.genesisBlock A.genesisPayload).RootOk dg) (h : Node.LocalRun proposer dg H sg tr ini)
    (hnc : NoCollRun dg tr) : FGLocalRun A.genesisPayload H (tr.HonestBlocks H) tr.projFG :=
  fg_projection_from_viability (V := .beacon) hq hg₀ h hnc

/-- **C0.5 (c), the FG projection**: `fg_projection_from` at the initial starts. -/
theorem fg_projection : FGProjection :=
  fun _ _ _ _ _ _ _ hq hg₀ h hnc => fg_projection_from (fun _ _ => hq) hg₀ h hnc

end Consensus.Goldilocks.Compose

end
