module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalLaterReport
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalRowCover
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Participation
import ConsensusLean.Lemmas.Tactic.Linarith
public section
namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

/-- Full common warm binders are applied before the fixed-reader tail.
Geometry/no-veto, renewals and the report-to-parent bridge remain separate. -/
theorem final_warm_acquired_report_row (Q : FinalQueryAt S A V cfg M)
    {v p : Fin (Fintype.card V)} {u k : Nat} {B P : Blk Q.params}
    {af bf ΔF hold T : Time} {m hfront : Nat} {top : Prop} {J : Blk Q.params}
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    (facts : Generic.SelectedQuorumFacts K Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}))
    (crossing : Generic.SelectedCrossingFacts facts)
    {s₀ n : Nat} {warmTop : Prop} {warmRoot : Blk Q.params}
    (hframe : Generic.FrameWindow Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})
      (Q.params.ts s₀) (Q.params.ts u + Q.params.Δ) n warmTop warmRoot)
    (hhorizon : ∀ horizon ∈ Q.trace.observationHorizon,
      Q.params.ts u + Q.params.Δ ≤ horizon)
    (hbudget : ∀ y j, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      Q.params.ts s₀ ≤ Q.trace.time j → Q.trace.time j ≤ Q.params.ts u + Q.params.Δ →
      ∀ pair quorum root height, facts.Counted y j pair quorum root height →
        facts.LiveBudget pair (Q.params.ts u + Q.params.Δ))
    (hnet : Q.run.2.log.PSync Q.run.2.point Q.gst)
    (hboot : ∀ x t, max Q.gst 0 ≤ t → t ≤ Q.run.2.horizon →
      t ≤ max Q.gst 0 + Q.run.1.ΔAC - 1 →
      x ∉ Q.run.2.faultyAt t → Q.run.1.awake x t = true)
    (hawake : ∀ y t, Q.run.2.key y ∉ Q.run.2.faultyAt t →
      AC.gbar Q.gst ≤ t → t ≤ bf → Q.trace.awake y t)
    (hf : ∀ d, 0 ≤ d → d ≤ bf →
      3 * ({x | Q.run.2.key x ∉ Q.run.2.faultyAt d}ᶜ :
        Set (Fin (Fintype.card V))).ncard ≤ Fintype.card V - 1)
    (hcs : ∀ d, 0 ≤ d → d ≤ bf → ∀ s : Nat,
      AC.gbar Q.gst ≤ Q.params.ts s → Q.params.ts s ≤ d →
      2 * ((voteK S (fun n => (cfg.policies M n).toFGPolicy) Q.run.2).committee s ∩
        {x | Q.run.2.key x ∉ Q.run.2.faultyAt d}ᶜ).ncard < Q.params.committeeSize)
    (hnr : ∀ y j, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      Q.trace.projAC.RestartAt y j → Q.trace.time j ≤ AC.gbar Q.gst)
    (hm : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts s₀)
    (hwarm : s₀ + 2 * Q.params.k ≤ u)
    (hub : Q.params.ts u + Q.params.Δ ≤ bf)
    (hBs : B.slot = u) {z : Fin (Fintype.card V)} {q a : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace z q a B)
    (hta : Q.trace.time a = Q.params.ts u)
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u)
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ))
    (hjoin : ∀ x, Q.run.2.key x ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ) →
      AC.JoinedAt Q.trace.projAC x (Q.params.ts u + Q.params.Δ))
    (win : Generic.FrameWindow Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) af bf m top J)
    (hbf : bf ≤ Q.deadline)
    (hlo : af ≤ Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ)
    (hgap : Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ ≤ bf)
    (hcut : Healing.cutZ Q.params.toParams Q.gst ≤
      Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ)
    (hmargin : AC.gbar Q.gst ≤ Q.params.ts u)
    (hpub : Q.params.toParams.IsPublic
      (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ))
    (hv : Q.run.2.key v ∉ Q.run.2.faultyAt
      (max (Healing.cutZ Q.params.toParams Q.gst)
        (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
          (A.signGap : Time) * Q.params.Δ)))
    (hselection : ∀ (_ : Q.run.2.ExecutionValid) (_ : ¬ Q.run.2.HashCollision)
      (_ : Generic.SelectedCrossingFacts facts)
      (_ : Generic.FrameWindow Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})
        (Q.params.ts s₀) (Q.params.ts u + Q.params.Δ) n warmTop warmRoot)
      (_ : ∀ horizon ∈ Q.trace.observationHorizon, Q.params.ts u + Q.params.Δ ≤ horizon)
      (_ : ∀ y j, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
        Q.params.ts s₀ ≤ Q.trace.time j → Q.trace.time j ≤ Q.params.ts u + Q.params.Δ →
        ∀ pair quorum root height, facts.Counted y j pair quorum root height →
          facts.LiveBudget pair (Q.params.ts u + Q.params.Δ))
      (_ : Q.run.2.log.PSync Q.run.2.point Q.gst) (_ : bf ≤ Q.run.2.horizon)
      (_ : ∀ x t, max Q.gst 0 ≤ t → t ≤ Q.run.2.horizon →
        t ≤ max Q.gst 0 + Q.run.1.ΔAC - 1 →
        x ∉ Q.run.2.faultyAt t → Q.run.1.awake x t = true)
      (_ : ∀ y t, Q.run.2.key y ∉ Q.run.2.faultyAt t →
        AC.gbar Q.gst ≤ t → t ≤ bf → Q.trace.awake y t)
      (_ : ∀ d, 0 ≤ d → d ≤ bf →
        3 * ({x | Q.run.2.key x ∉ Q.run.2.faultyAt d}ᶜ :
          Set (Fin (Fintype.card V))).ncard ≤ Fintype.card V - 1)
      (_ : ∀ d, 0 ≤ d → d ≤ bf → ∀ s : Nat,
        AC.gbar Q.gst ≤ Q.params.ts s → Q.params.ts s ≤ d →
        2 * ((voteK S (fun n => (cfg.policies M n).toFGPolicy) Q.run.2).committee s ∩
          {x | Q.run.2.key x ∉ Q.run.2.faultyAt d}ᶜ).ncard < Q.params.committeeSize)
      (_ : ∀ y j, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
        Q.trace.projAC.RestartAt y j → Q.trace.time j ≤ AC.gbar Q.gst)
      (_ : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts s₀)
      (_ : s₀ + 2 * Q.params.k ≤ u) (_ : Q.params.ts u + Q.params.Δ ≤ bf)
      (_ : B.slot = u)
      (_ : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
        Q.trace z q a B)
      (_ : Q.trace.time a = Q.params.ts u)
      (_ : z = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u)
      (_ : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ))
      (_ : ∀ x, Q.run.2.key x ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ) →
        AC.JoinedAt Q.trace.projAC x (Q.params.ts u + Q.params.Δ)),
      ∀ {y : Fin (Fintype.card V)} {j : Nat},
      Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      ∀ {ell : ACLabel (goldilocksNode Q.params)},
      AC.UpdateAt Q.trace.projAC y j u ell →
      Q.trace.time j ≤ bf → B ∈ ell.frame.tree →
      AC.getConfirmation Q.params (Q.trace.projAC.state y j) ell.frame u = some B ∧
      AC.fastSelect Q.params (Q.trace.projAC.state y j) ell.frame u B = some B)
    (hupdate : S.sign (Model.pubOf Q.run.1) v
        (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ) = true →
      ∃ j ell, AC.UpdateAt Q.trace.projAC v j u ell ∧
        Q.trace.time j = Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ ∧
        B ∈ ell.frame.viableTree ell.frame.tree ∧ ell.frame.viableAncestor B = B ∧
        ¬ AC.conflictsWithLock Q.params (Q.trace.projAC.state v j).locks
          ell.frame (Q.trace.time j) B ∧ B ∈ ell.frame.viableHeads)
    (hrenew : ∀ t, Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ < t →
      t ≤ Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
        (A.signGap : Time) * Q.params.Δ →
      ∀ i ell, Q.trace.projAC.CallAt v i ell → ell.call = .toFG →
      Q.trace.time i = t → ∀ r, u ≤ r →
      Q.params.ts r + 6 * Q.params.Δ < Q.trace.time i →
      ∃ j D CV, AC.FastUpdateAt Q.trace.projAC v j r D CV ∧
        Anc (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B D ∧
        ∃ C X l, C ∈ ell.frame.viableTree ell.frame.tree ∧
          l ∈ (Q.trace.projAC.state v i).locks ∧
          X ∈ ell.frame.tree ∧ X.root = l.block ∧
          (ell.frame.viableAncestor X).root = C.root ∧ l.fast = true ∧ r ≤ l.slot ∧
          Anc (Q.trace.HonestBlocksAt
            (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B C)
    (svc : Generic.Service Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst ΔF Q.deadline hold)
    (hna : ∀ y j att, Q.run.2.key y ∉ Q.run.2.faultyAt
        (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time j)) →
      Q.trace.SignAt y j att → Q.trace.time j < T → att.h ≤ hfront)
    (hbefore : Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ < T)
    (hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time k))
    (hc : Q.trace.IsCall p k)
    (hdelivery : Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ + ΔF ≤ Q.trace.time k)
    (hkb : Q.trace.time k ≤ Q.deadline)
    (hvk : Q.run.2.key v ∉ Q.run.2.faultyAt (Q.trace.time k))
    (hBk : B ∈ (Q.trace.state p k).fg.tree)
    (hBP : (Q.trace.state p k).fg.Anc B P)
    (heq : ((Q.trace.state p k).fg.σ B.root).h = ((Q.trace.state p k).fg.σ P.root).h)
    (hbridge : ∀ i C, Generic.ReportAt Q.trace v i C →
      Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ ≤ Q.trace.time i →
      Q.trace.time i ≤ Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
        (A.signGap : Time) * Q.params.Δ →
      Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B C →
      m - 1 ≤ ((Q.trace.state v i).fg.σ B.root).h ∧
      (top → ((Q.trace.state v i).fg.σ B.root).h = m - 1 →
        Anc (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) J B) ∧
      C ∈ (Q.trace.state p k).fg.tree ∧ (Q.trace.state p k).fg.Anc C P) :
    ∃ att j r, Q.trace.SignAt v j att ∧ att.WellFormed ∧ att.val = v ∧
      att.h = ((Q.trace.state p k).fg.σ P.root).h ∧
      att.T = ((Q.trace.state p k).fg.σ P.root).Th ∧
      Q.trace.time j ≤ Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
        (A.signGap : Time) * Q.params.Δ ∧
      r < k ∧ Q.trace.ProcessAttAt p r att := by
  exact final_acquired_report_row Q win hbf hlo hgap hcut hmargin hpub hv
    (hselection Q.valid Q.noCollision crossing hframe hhorizon hbudget hnet
      (hbf.trans Q.deadline_bounded) hboot hawake hf hcs hnr hm hwarm hub hBs ho hta
      hdes hz hjoin)
    hupdate hrenew svc hna hbefore hp hc hdelivery hkb hvk hBk hBP heq hbridge
end Consensus.Goldilocks.Dynasty.FinalProgress
end
