module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalAssembly

public section

/-! # The facts of a final query's anchor window

`FinalWindowFacts Q` collects what the on-chain freshness of final reads consumes from the
four designated anchors `B 0 … B 3` of a final query `Q`: their designated honest own
proposals after the reset's drain, a height floor of each at an honest store, the capture of
`B 0` on the reader's finalized chain, the window width, and two exact justifications on the
replay of `B 3`'s stored chain at an honest engine cut. -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

/-- The anchor-window facts of a final query. In the justified window `a₁` enters a height
after `B 0`, `a₂` justifies exactly that height and `a₃ ≤ B 3` justifies exactly `a₂`'s
height, all on the replay of `B 3`'s stored chain at an honest engine cut. -/
def FinalWindowFacts (Q : FinalQueryAt S A V cfg M) : Prop :=
  ∃ (a : Time) (start : Nat) (B : Fin 4 → Blk Q.params) (q : Fin 4 → Nat),
    Healing.Growing.IsReset Q.trace (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a ∧
    (∀ i, Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
          Q.trace (B i).proposer (q i) (q i + 1) (B i) ∧
        (B i).slot = start + i.val * A.finalSlots ∧
        Q.query < Q.trace.time (q i + 1) ∧
        Q.trace.time (q i + 1) + Q.params.Δ ≤ Q.deadline ∧
        Q.trace.time (q i + 1) = Q.params.toParams.slotTime (B i).slot ∧
        Generic.HonestProposal Q.trace
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
          (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
          (B i).slot (B i).proposer (q i + 1) (B i)) ∧
    Healing.drainTime Q.params a ≤ Q.params.ts (B 0).slot ∧
    AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts (B 0).slot ∧
    (∀ i, ∃ (w : Fin (Fintype.card V)) (c : Nat),
      Q.run.2.key w ∉ Q.run.2.faultyAt (Q.trace.time c) ∧ Q.trace.time c ≤ Q.deadline ∧
      B i ∈ (Q.trace.state w c).fg.tree ∧
      Healing.Growing.HZ Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
        ((Q.trace.state w c).fg.σ (B i).root).h) ∧
    B 0 ∈ ((Q.run.2.stateBefore Q.cut Q.reader).st.1 Q.hn).fg.chains
      ((Q.run.2.stateBefore Q.cut Q.reader).st.1 Q.hn).fg.F.root ∧
    Q.params.ts (B 0).slot ≤ Q.query + 4 * ((Q.index.1 : Nat) : Time) * Q.params.Δ ∧
    ∃ (y : V) (j : Nat), j ≤ Q.run.2.events.length ∧
      Q.run.2.point.HonestAt y (Q.run.2.cutTime j) ∧
      B 3 ∈ ((Q.run.2.stateBefore j y).st.1 Q.hn).fg.toStore.tree ∧
      ∃ (q₁ m₁ m₂ m₃ : List (FGBlock (Fintype.card V))) (a₁ a₂ a₃ : FGBlock (Fintype.card V))
        (u₁ w₁ u₂ w₂ u₃ w₃ : ChainState (Fintype.card V)
          (PolicyApp (cfg.policies M (Fintype.card V)).toFGPolicy)),
        (((Q.run.2.stateBefore j y).st.1 Q.hn).fg.chains (B 3).root).map
            (Store.blockView AsChainShape.encodeAC) =
          q₁ ++ [a₁] ++ m₁ ++ [a₂] ++ m₂ ++ [a₃] ++ m₃ ∧
        replay { Q.params.toParams.fg with
          registry := policyRegistry (cfg.policies M _).toFGPolicy } q₁ = some u₁ ∧
        stateTransition { Q.params.toParams.fg with
          registry := policyRegistry (cfg.policies M _).toFGPolicy } u₁ a₁ = some w₁ ∧
        u₁.h < w₁.h ∧
        replay { Q.params.toParams.fg with
          registry := policyRegistry (cfg.policies M _).toFGPolicy } (q₁ ++ [a₁] ++ m₁) =
            some u₂ ∧
        stateTransition { Q.params.toParams.fg with
          registry := policyRegistry (cfg.policies M _).toFGPolicy } u₂ a₂ = some w₂ ∧
        u₂.h = w₁.h ∧ u₂.h < w₂.h ∧ w₂.hj = u₂.h ∧
        replay { Q.params.toParams.fg with
          registry := policyRegistry (cfg.policies M _).toFGPolicy }
            (q₁ ++ [a₁] ++ m₁ ++ [a₂] ++ m₂) = some u₃ ∧
        stateTransition { Q.params.toParams.fg with
          registry := policyRegistry (cfg.policies M _).toFGPolicy } u₃ a₃ = some w₃ ∧
        u₃.h = w₂.h ∧ u₃.h < w₃.h ∧ w₃.hj = u₃.h ∧
        (B 0).slot < a₁.slot ∧ a₃.slot ≤ (B 3).slot

/-- The body of `FinalWindowFacts`. -/
theorem finalWindowFacts_iff (Q : FinalQueryAt S A V cfg M) :
    FinalWindowFacts Q ↔
  ∃ (a : Time) (start : Nat) (B : Fin 4 → Blk Q.params) (q : Fin 4 → Nat),
    Healing.Growing.IsReset Q.trace (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a ∧
    (∀ i, Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
          Q.trace (B i).proposer (q i) (q i + 1) (B i) ∧
        (B i).slot = start + i.val * A.finalSlots ∧
        Q.query < Q.trace.time (q i + 1) ∧
        Q.trace.time (q i + 1) + Q.params.Δ ≤ Q.deadline ∧
        Q.trace.time (q i + 1) = Q.params.toParams.slotTime (B i).slot ∧
        Generic.HonestProposal Q.trace
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
          (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
          (B i).slot (B i).proposer (q i + 1) (B i)) ∧
    Healing.drainTime Q.params a ≤ Q.params.ts (B 0).slot ∧
    AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts (B 0).slot ∧
    (∀ i, ∃ (w : Fin (Fintype.card V)) (c : Nat),
      Q.run.2.key w ∉ Q.run.2.faultyAt (Q.trace.time c) ∧ Q.trace.time c ≤ Q.deadline ∧
      B i ∈ (Q.trace.state w c).fg.tree ∧
      Healing.Growing.HZ Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
        ((Q.trace.state w c).fg.σ (B i).root).h) ∧
    B 0 ∈ ((Q.run.2.stateBefore Q.cut Q.reader).st.1 Q.hn).fg.chains
      ((Q.run.2.stateBefore Q.cut Q.reader).st.1 Q.hn).fg.F.root ∧
    Q.params.ts (B 0).slot ≤ Q.query + 4 * ((Q.index.1 : Nat) : Time) * Q.params.Δ ∧
    ∃ (y : V) (j : Nat), j ≤ Q.run.2.events.length ∧
      Q.run.2.point.HonestAt y (Q.run.2.cutTime j) ∧
      B 3 ∈ ((Q.run.2.stateBefore j y).st.1 Q.hn).fg.toStore.tree ∧
      ∃ (q₁ m₁ m₂ m₃ : List (FGBlock (Fintype.card V))) (a₁ a₂ a₃ : FGBlock (Fintype.card V))
        (u₁ w₁ u₂ w₂ u₃ w₃ : ChainState (Fintype.card V)
          (PolicyApp (cfg.policies M (Fintype.card V)).toFGPolicy)),
        (((Q.run.2.stateBefore j y).st.1 Q.hn).fg.chains (B 3).root).map
            (Store.blockView AsChainShape.encodeAC) =
          q₁ ++ [a₁] ++ m₁ ++ [a₂] ++ m₂ ++ [a₃] ++ m₃ ∧
        replay { Q.params.toParams.fg with
          registry := policyRegistry (cfg.policies M _).toFGPolicy } q₁ = some u₁ ∧
        stateTransition { Q.params.toParams.fg with
          registry := policyRegistry (cfg.policies M _).toFGPolicy } u₁ a₁ = some w₁ ∧
        u₁.h < w₁.h ∧
        replay { Q.params.toParams.fg with
          registry := policyRegistry (cfg.policies M _).toFGPolicy } (q₁ ++ [a₁] ++ m₁) =
            some u₂ ∧
        stateTransition { Q.params.toParams.fg with
          registry := policyRegistry (cfg.policies M _).toFGPolicy } u₂ a₂ = some w₂ ∧
        u₂.h = w₁.h ∧ u₂.h < w₂.h ∧ w₂.hj = u₂.h ∧
        replay { Q.params.toParams.fg with
          registry := policyRegistry (cfg.policies M _).toFGPolicy }
            (q₁ ++ [a₁] ++ m₁ ++ [a₂] ++ m₂) = some u₃ ∧
        stateTransition { Q.params.toParams.fg with
          registry := policyRegistry (cfg.policies M _).toFGPolicy } u₃ a₃ = some w₃ ∧
        u₃.h = w₂.h ∧ u₃.h < w₃.h ∧ w₃.hj = u₃.h ∧
        (B 0).slot < a₁.slot ∧ a₃.slot ≤ (B 3).slot := Iff.rfl

end Consensus.Goldilocks.Dynasty.FinalProgress
end
