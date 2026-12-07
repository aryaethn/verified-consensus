module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.OldOrigin
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.OldPass
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Chain
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Provenance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transfer
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.PivotBase
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameLabels
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ReadPoint
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Origin
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Walk
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Pool
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Chain
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.ProposalCall
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Committee

public section

/-! # Goldilocks under `Sleepy` with growing faults: the proposal walk passes the old origins

The σ-copies of the first half of `Compose/Service/Pivot`: the old origins of slot `s`
(`OldOrigin`, by nodes honest at their event), the relay of honest heads to the slot's proposer,
and the walk's children towards an old origin. The proposer is honest at its proposal cut
(`t_s`); the voters, writers and relaying nodes are honest at their own cuts.

The counts in `proposal_best_toward_from` are at the proposer's cut, `d = t_s`, inside the
slot-`(s−1)` committee `K (s − 1)`: the pool's validators honest at `d` cast their votes (Lemma G,
`pool_vote_at`) and have one vote in it, the others are members of `K (s − 1)` in `(H d)ᶜ` (P);
the honest slot-`(s−1)` batch is `VotersAt (s − 1) d`, which outnumbers `K (s − 1) ∩ (H d)ᶜ`
(`faults_lt_voters`, `d = t_{s−1} + 4Δ`); an optimistic origin of label `s − 1` has
`3/4 · committeeSize` counted seats of `K (s − 1)` against
`2 |K (s − 1) ∩ (H d)ᶜ| < committeeSize`. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}

/-- A block held while honest with the genesis root is below every block held while honest. -/
theorem honestAt_genesis_root_anc {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hU : Coherent (tr.HonestBlocksAt H)) {B C : AC.Blk sp.n (List (FG.Att sp.n))}
    (hB : B ∈ tr.HonestBlocksAt H) (hr : B.root = sp.genesisRoot) (hC : C ∈ tr.HonestBlocksAt H) :
    Anc (tr.HonestBlocksAt H) B C := by
  rw [honestAt_eq_genesis hrun hU hB hr]
  exact (honestAt_genesis_anc hrun hC).2

/-- The proposer's restarts up to its proposal are at or before `t_{s−1}` (lifted at the
proposal's time). -/
theorem proposal_call_restarts_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {p : Fin sp.n} {i : Nat} (hp : p ∈ H (tr.time i))
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay)) :
    ∀ c ≤ i, tr.projAC.RestartAt p c →
      tr.projAC.time c ≤ sp.ts ((sp.slot (tr.time i) : Int) - 1) :=
  SleepyKernel.proposal_call_restarts_with hrun
  (goldilocks_ac_projection_from hrun hnc) hp hc hcall hd

/-- **A message sent or admitted from `a` by a node honest then is held by a later caller**
(forwarding, windowed): under the service from `a`, a slot-window message
sent at `τ ≥ a` by a node honest then is in the pool of a caller honest at a cut at or after
`τ + Δ`, whose restarts up to it are at or before `τ`, or its sender equivocates there. -/
theorem sync_from_forward_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b)
    {y X : Fin sp.n} {k : Nat} {v : Vote sp.n} (ha : a ≤ tr.time k) (hy : y ∈ H (tr.time k))
    (hsend : tr.projAC.SendOrAdmit y k v) (hb : tr.time k + sp.Δ ≤ b) {i : Nat}
    (hX : X ∈ H (tr.time i)) {ℓ : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt X i ℓ)
    (hrs : ∀ k' ≤ i, tr.projAC.RestartAt X k' → tr.time k' ≤ tr.time k)
    (hdl : tr.time k + sp.Δ ≤ tr.time i)
    (hslot : ∀ t, tr.time k ≤ t → t < tr.time k + sp.Δ →
      (sp.slot t : Int) - 1 ≤ v.slot ∧ v.slot ≤ sp.slot t) :
    v ∈ (tr.projAC.state X i).pool v.slot ∨
      v.val ∈ AC.equivocators {w | w ∈ (tr.projAC.state X i).pool v.slot} :=
  SleepyKernel.sync_from_forward_with hrun
  (goldilocks_ac_projection_from hrun hnc) hsync ha hy hsend hb
    hX hc hrs hdl hslot

/-- **A block accepted by `t_{s−1} + 2Δ` by a node honest then reaches the proposer** of slot
`s`, under the service from `a` with its catch-up before `a + κ ≤ max (t_{s−1} + 3Δ) 0`
(`SleepyServiceFrom`; at `a + κ ≤ 0` no acceptance is before `a`; the proposer awake since its
last restart at or before `t_{s−1}`): when the proposer's `Σ.F` is below it, it is in the
proposal's frame, accepted before `t_{s−1} + 3Δ`. An
acceptance from `a` on is relayed; an older one is caught up before `a + κ`. -/
theorem proposer_relay_from {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b)
    {p : Fin sp.n} {s i : Nat} (hp : p ∈ H (tr.time i))
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (hb : tr.time i ≤ b)
    (hκ : a + κ ≤ max (sp.ts ((s : Int) - 1) + 3 * sp.Δ) 0)
    {x : Fin sp.n} {B : AC.Blk sp.n (List (FG.Att sp.n))} (hB : B ∈ tr.HonestBlocksAt H)
    (hacc : B.root = sp.genesisRoot ∨ ∃ kx, x ∈ H (tr.time kx) ∧ tr.projAC.AcceptAt x kx B ∧
      tr.projAC.time kx ≤ sp.ts ((s : Int) - 1) + 2 * sp.Δ)
    (hFB : Anc (tr.HonestBlocksAt H) ℓp.frame.F B) :
    B ∈ ℓp.frame.tree ∧ AC.AcceptedBefore tr.projAC p B (sp.ts ((s : Int) - 1) + 3 * sp.Δ) :=
  SleepyKernel.proposer_relay_from_with hrun (goldilocks_ac_projection_from hrun hnc) hsync
    (SleepyKernel.stock_geometry hrun hnc b) hp hc hcall hd hti hb hκ hB hacc hFB

/-- **The head of a vote of a slot before `s`, cast by a node honest then, reaches the proposer**
of slot `s`: its voter accepted it (or it is genesis) by `t_{s−1} + Δ`, and
`proposer_relay_from`, under the service from `a` with its catch-up before
`a + κ ≤ max (t_{s−1} + 3Δ) 0`. -/
theorem proposer_accepts_head_from {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b)
    {p : Fin sp.n} {s i : Nat} (hp : p ∈ H (tr.time i))
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (hb : tr.time i ≤ b)
    (hκ : a + κ ≤ max (sp.ts ((s : Int) - 1) + 3 * sp.Δ) 0)
    {x : Fin sp.n} {j : Nat} {e : AC.Em sp (List (FG.Att sp.n))}
    (hv : HVoteAt tr H x j e) (hes : e.msg.slot + 1 ≤ s)
    {Hd : AC.Blk sp.n (List (FG.Att sp.n))} (hHd : Hd ∈ tr.HonestBlocksAt H)
    (hHdr : Hd.root = e.msg.head) (hFHd : Anc (tr.HonestBlocksAt H) ℓp.frame.F Hd) :
    Hd ∈ ℓp.frame.tree ∧ AC.AcceptedBefore tr.projAC p Hd (sp.ts ((s : Int) - 1) + 3 * sp.Δ) ∧
      Hd.slot ≤ e.msg.slot :=
  SleepyKernel.proposer_accepts_head_from_with hrun (goldilocks_ac_projection_from hrun hnc) hsync
    (SleepyKernel.stock_geometry hrun hnc b) hp hc hcall hd hti hb hκ hv hes hHd hHdr hFHd

/-- **The proposer holds every old origin of label `≥ ρ`, or it is below its `Σ.F`**, under the
service from `a ≤ t_ρ` with its catch-up before `a + κ ≤ max (t_{s−1} + 3Δ) 0` and the counts
from `σ₀ ≤ ρ`, given that the proposal's `Σ.F` is compatible with every origin of a label in
`[ρ, s)` (`hFc`): an old origin has a supporting vote of a slot before `s` by a node honest at it
(`honest_supporter_at`), whose head reaches the proposer when `Σ.F` is below the origin
(`proposer_accepts_head_from`); otherwise it is below `Σ.F`. -/
theorem proposal_holds_old_from {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b) {σ₀ : Nat}
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K σ₀ b) {ρ : Nat} (hσρ : σ₀ ≤ ρ) (haρ : a ≤ sp.ts ρ)
    {p : Fin sp.n} {s i : Nat} (hp : p ∈ H (tr.time i))
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (hb : tr.time i ≤ b)
    (hκ : a + κ ≤ max (sp.ts ((s : Int) - 1) + 3 * sp.Δ) 0)
    (hFc : ∀ O m, OriginWithin tr H O m b → ρ ≤ m → m < s →
      Compatible (tr.HonestBlocksAt H) ℓp.frame.F O) :
    ∀ O, OldOriginAbove tr H ρ s O →
      O ∈ ℓp.frame.tree ∨ Anc (tr.HonestBlocksAt H) O ℓp.frame.F :=
  SleepyKernel.proposal_holds_old_from_with hrun (goldilocks_ac_projection_from hrun hnc) hsync
    (SleepyKernel.stock_geometry hrun hnc b) stock_tickCalendar hKB hBK hσρ haρ hp hc hcall hd hti
        hb
    hκ hFc

/-- **The proposer holds every old origin, or it is below its `Σ.F`** (the form from `ρ = 0` and
`a = κ = 0`): `Σ.F`, on the origin chain, is compatible with every origin (S1). -/
theorem proposal_holds_old_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {b : Time} (hsync : SleepyServiceBefore tr H ΔF b)
    (hinv : SleepyInvariantUpTo tr H b) {p : Fin sp.n} {s i : Nat}
    (hp : p ∈ H (tr.time i))
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (hb : tr.time i ≤ b)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K 0 b) :
    ∀ O, OldOrigin tr H s O → O ∈ ℓp.frame.tree ∨ Anc (tr.HonestBlocksAt H) O ℓp.frame.F :=
  SleepyKernel.proposal_holds_old_at_with hrun (goldilocks_ac_projection_from hrun hnc) hsync
    (SleepyKernel.stock_geometry hrun hnc b) stock_tickCalendar hinv hp hc hcall hd hti hb hKB hBK

/-- **The support of an old origin at the votes of slot `s − 1`**: an old origin of slot `s`
within `b ≥ t_s` of a label below `s − 1` is extended by every slot-`(s−1)` vote by a node honest
at it, at a time `≤ b` (S2); otherwise it is an optimistic origin of label `s − 1`. -/
theorem OldOrigin.support_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini) {b : Time}
    (hinv : SleepyInvariantUpTo tr H b) {s : Nat} {O : AC.Blk sp.n (List (FG.Att sp.n))}
    (hO : OldOrigin tr H s O) (hb : sp.ts s ≤ b) :
    (∀ x j e, HVoteAt tr H x j e → e.msg.slot + 1 = s → tr.time j ≤ b →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg O) ∨
      ∃ x k CV, x ∈ H (tr.time k) ∧ AC.OptimisticLockAt tr.projAC x k (s - 1) O CV :=
  SleepyKernel.OldOrigin.support_at_with hrun hinv hO hb

/-- **The children towards a supported held block win the proposal walk**, under the service
from `a ≤ t_{s−1}` with its catch-up before `a + κ ≤ max (t_{s−1} + 3Δ) 0` and the counts from
`σ₀ ≤ s − 1`: at every block `X` (of the full viable tree, with the proposal's slot-`(s−1)` pool
view `pay`), a viable child `Cx` of `X` below a block `O` held by the proposer is the best eligible
child, when every slot-`(s−1)` vote by a node honest at it extends `O`, or `O` is an optimistic
origin of label `s − 1`. Counted at the proposer's cut, `d = t_s`, inside the slot-`(s−1)`
committee `K (s − 1)`: a validator honest at `d` has one vote in the pool (`pool_vote_at`,
`one_vote_per_slot_at`), the others are members of `K (s − 1)` in `(H d)ᶜ` (P). In the first
case every such vote is relayed to the proposer (`sync_from_forward_at`) and resolved there
(`proposer_accepts_head_from`), so the slot-`(s−1)` voters still honest at `d` support `O` and
outnumber `K (s − 1) ∩ (H d)ᶜ` (`faults_lt_voters`). For an optimistic origin of label `s − 1`,
its at least `3/4 · committeeSize` counted votes, all by members of `K (s − 1)`, are relayed
likewise, so each of its seats supports it or equivocates, against
`2 |K (s − 1) ∩ (H d)ᶜ| < committeeSize` (the slot count of `hBK`, `AC.isBest_of_cover`). -/
theorem proposal_best_toward_from {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b) {σ₀ : Nat}
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K σ₀ b) {p : Fin sp.n} {s i : Nat} (hp : p ∈ H (tr.time i))
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (hb : tr.time i ≤ b) (hs0 : 0 < s) (hσ₀ : σ₀ + 1 ≤ s)
    (ha : a ≤ sp.ts ((s : Int) - 1)) (hκ : a + κ ≤ max (sp.ts ((s : Int) - 1) + 3 * sp.Δ) 0)
    {O : AC.Blk sp.n (List (FG.Att sp.n))} (hOt : O ∈ ℓp.frame.tree)
    (hO : (∀ x j e, HVoteAt tr H x j e → e.msg.slot + 1 = s → tr.time j ≤ b →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg O) ∨
      ∃ x k CV, x ∈ H (tr.time k) ∧ AC.OptimisticLockAt tr.projAC x k (s - 1) O CV) :
    ∀ X Cx : AC.Blk sp.n (List (FG.Att sp.n)),
      Cx ∈ ℓp.frame.viableTree ℓp.frame.tree → Cx.parent = some X.root → ℓp.frame.Anc Cx O →
      AC.IsBest sp (AC.headScore sp ℓp.frame (AC.View.ofLists pay) ((s : Int) - 1))
        {B | B ∈ ℓp.frame.viableTree ℓp.frame.tree ∧ B.parent = some X.root ∧
          AC.headEligible sp ℓp.frame (tr.time i) (AC.View.ofLists pay) ((s : Int) - 1) B}
        Cx :=
  SleepyKernel.proposal_best_toward_from_with hrun (goldilocks_ac_projection_from hrun hnc) hsync
    (SleepyKernel.stock_geometry hrun hnc b) stock_tickCalendar hKB hBK hp hc hcall hd hti hb hs0
    hσ₀ ha hκ hOt hO

end Consensus.Goldilocks.Compose.Growing

end
