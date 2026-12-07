module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.HistoricalFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.HistoricalLeftRow
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.SourceLabels
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Participation
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Healed
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Viability
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Ancestry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.CommitteeBounds
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Service
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.HistoricalFrameWitness
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.HistoricalProvenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Frontier
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.RecordLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Service
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Timing
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.RecordLocks
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape Compose.Growing

set_option backward.isDefEq.respectTransparency false in
/-- Historically honest crossing signatures supply full-read viability without
requiring their signers to remain honest at the reader's observation. -/
theorem native_historical_held_origin_viable_read {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hcol : ¬ run.2.HashCollision) (ahead : Time) (hahead : 0 ≤ ahead)
    (hb : Valset.PairBudget _ (AsChainShape.interface S P) ahead run)
    {y : Fin (Fintype.card V)} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ run.2.horizon)
    (hi : ∀ k < i, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k ≤ t)
    (hy : run.2.key y ∉ run.2.faultyAt t)
    {B : AsChainShape.Blk (S.params (Model.pubOf run.1) hn)}
    (hBc : ∀ C s, OriginBefore
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun u => {v | run.2.key v ∉ run.2.faultyAt u}) C s i →
      Compatible ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun u => {v | run.2.key v ∉ run.2.faultyAt u})) B C)
    (hBt : B ∈ (Goldilocks.Node.frame
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i)).tree) :
    let frame := Goldilocks.Node.frame
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i)
    frame.Anc B frame.F ∨ B ∈ frame.viableTree frame.tree := by
  let facts := native_sleepy_historicalFacts S P run hn hv hcol ahead hahead hb
  let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
  let H := fun u => {v | run.2.key v ∉ run.2.faultyAt u}
  have sub : (tr.state y i).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ h => ⟨y, i, t, ht, hi, hy, h⟩
  apply SleepyKernel.held_viable_of_left_entries facts.coherent facts.store ht htb hi hy ?_ hBt
  intro E hE W hW hEW hET hlt
  obtain ⟨Z, _, a, _, ⟨k, hki, hs, hav⟩, _, haT⟩ :=
    native_left_signed_row S P run hn hv hcol ahead hahead hb y i t ht hi hy hW hEW hlt
  obtain ⟨E', hE', hr, hbefore⟩ := SleepyKernel.Historical.signed_row_before facts
    ((hi k hki).trans htb) hav hs
  have heq : E' = E := facts.coherent.1 hE' (sub hE) (hr.trans (haT.trans hET))
  rw [heq] at hbefore
  rcases hbefore with hg | ⟨C, s, hC, hEC⟩
  · have heq : E = (S.params (Model.pubOf run.1) hn).toParams.genesisBlock
        (goldilocksNode (S.params (Model.pubOf run.1) hn)).genesisPayload :=
      facts.coherent.1 (sub hE) (sub (facts.store.genesis y i t ht htb hi hy).1) hg
    rw [heq]
    exact Or.inl (((facts.store.genesis y i t ht htb hi hy).2.2.2.2 B hBt.1).mono sub)
  · have hC' : OriginBefore tr H C s i := by
      obtain ⟨x, j, CV, hj, hx, ho⟩ := originBefore_iff.1 hC
      exact originBefore_iff.2 ⟨x, j, CV, hj.trans hki, hx, ho⟩
    rcases hBc C s hC' with hBC | hCB
    · exact Anc.total facts.coherent hEC hBC
    · exact Or.inl (hEC.trans hCB)

/-- Held-store geometry through `b` restricts to every earlier bound. -/
private theorem heldStoreGeometry_mono {P : Params} {A : NodeAC P} {b b' : Time}
    {tr : RunTrace A} {H : Time → Set (Fin P.n)} (g : Generic.HeldStoreGeometry b tr H)
    (h : b' ≤ b) : Generic.HeldStoreGeometry b' tr H where
  height y i t ht htb := g.height y i t ht (htb.trans h)
  chain y i t ht htb := g.chain y i t ht (htb.trans h)
  genesis y i t ht htb := g.genesis y i t ht (htb.trans h)
  cache y i t ht htb := g.cache y i t ht (htb.trans h)
  hj_lt_hmax y i t ht htb := g.hj_lt_hmax y i t ht (htb.trans h)
  J_self_entry y i t ht htb := g.J_self_entry y i t ht (htb.trans h)
  entry y i t ht htb := g.entry y i t ht (htb.trans h)
  entry_at_height y i t ht htb := g.entry_at_height y i t ht (htb.trans h)
  lift_anc y i t ht htb := g.lift_anc y i t ht (htb.trans h)
  shared_state y i t z k u ht htb hi hy hu hub :=
    g.shared_state y i t z k u ht (htb.trans h) hi hy hu (hub.trans h)
  tree_mono y i t ht htb := g.tree_mono y i t ht (htb.trans h)
  F_mono y i t ht htb := g.F_mono y i t ht (htb.trans h)
  frameOK y i t ht htb := g.frameOK y i t ht (htb.trans h)
  pending_justified y i t ht htb := g.pending_justified y i t ht (htb.trans h)
  hj_mono y i t ht htb := g.hj_mono y i t ht (htb.trans h)
  jmax y i t ht htb := g.jmax y i t ht (htb.trans h)
  J_entry y i t ht htb := g.J_entry y i t ht (htb.trans h)

/-- Historical sleepy suppliers through `b` restrict to every earlier bound. -/
private theorem historicalFacts_mono {sp : AC.ACParams}
    {law : OnBlockLaw sp.toParams (AC.Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {b b' : Time}
    {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)}
    {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (facts : SleepyKernel.HistoricalFacts law labels b proposer dg H tr ini) (h : b' ≤ b) :
    SleepyKernel.HistoricalFacts law labels b' proposer dg H tr ini :=
  ⟨facts.run, facts.pairing, facts.calendar, facts.eventLaws, facts.acRun, facts.coherent,
    heldStoreGeometry_mono facts.store h, facts.sources,
    fun y i t ht htb => facts.cacheSigned y i t ht (htb.trans h)⟩

section Native

variable {V : Type} [Fintype V] [DecidableEq V]
  (S : Setup) (P : ∀ n, PolicyConfig n)
  (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
  (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
  (hcol : ¬ run.2.HashCollision) (ahead : Time) (hahead : 0 ≤ ahead)
  (hb : Valset.PairBudget _ (AsChainShape.interface S P) ahead run)

include hv hcol hahead hb

set_option backward.isDefEq.respectTransparency false in
/-- Native historical signatures instantiate the shared frozen-frame geometry. -/
theorem native_historical_vote_frame_upTo
    {b : Time} (hbh : b ≤ run.2.horizon) {K : AC.CommitteeDict (Fintype.card V)}
    (hKB : CommitteeFacts (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) K)
    {ΔF : Time}
    (hsync : SleepyServiceBefore (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) ΔF b)
    (hBK : CommitteeBoundsFrom (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) K 0 b) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ {s y i ℓ e}, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ℓ e →
      e.msg.slot = s + 1 → tr.time i ≤ b →
    ∀ {B}, (∀ C j, OriginWithin tr H C j b → j ≤ s →
      Compatible (tr.HonestBlocksAt H) B C) →
    (∃ x k e', HVoteAt tr H x k e' ∧ e'.msg.slot = s ∧
      AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B) →
    B ∈ ℓ.frame.viableTree
      (AC.voterBlockTree (S.params (Model.pubOf run.1) hn) e.readPoint ℓ.frame (s + 1)) ∨
      Anc (tr.HonestBlocksAt H) B ℓ.frame.F := by
  dsimp only
  intro s y i ℓ e hy hc hs hib B hBc hw
  let facts := historicalFacts_mono
    (native_sleepy_historicalFacts S P run hn hv hcol ahead hahead hb) hbh
  apply SleepyKernel.Historical.vote_frame_of_rows facts hKB hsync hBK hy hc hs hib
    (fun a => ∃ j < i,
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).SignAt a.val j a ∧
      run.2.key a.val ∉ run.2.faultyAt
        ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j))
    (facts.cache_rows (facts.run.time_nonneg i) hib
      (fun q hq => facts.run.time_mono hq.le) hy) ?_
    (native_historical_vote_frame_sources S (fun n => (P n).toFGPolicy) run.2 hn hv
      _ _ _ _ _ _ facts K hKB hBK.twoK hy hc hs hib) hBc hw
  intro E hE W hW hEW hlt
  obtain ⟨Z, hZ, a, ha, hsig, _, haT⟩ :=
    native_left_signed_row S P run hn hv hcol ahead hahead hb y i _
      (facts.run.time_nonneg i) (fun q hq => facts.run.time_mono hq.le) hy hW hEW hlt
  exact ⟨Z, hZ, a, ha, hsig, haT⟩

/-- The shared finite frontier induction now consumes historical row sources
under the native pair budget, without an observation budget. -/
theorem native_historical_frontier_upTo
    {b : Time} (hbh : b ≤ run.2.horizon) {K : AC.CommitteeDict (Fintype.card V)}
    (hKB : CommitteeFacts (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) K)
    {ΔF : Time}
    (hsync : SleepyServiceBefore (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) ΔF b)
    (hBK : CommitteeBoundsFrom (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) K 0 b) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ g s, HealedOriginsBelow tr H g 0 0 s b ∧
      HealedVotesBelow tr H g 0 0 s b := by
  dsimp only
  intro g
  let facts := historicalFacts_mono
    (native_sleepy_historicalFacts S P run hn hv hcol ahead hahead hb) hbh
  have svc : SleepyServiceFrom (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) ΔF 0 0 b :=
    ⟨hsync.deltaF, le_rfl,
    (fun x i v hx hv _ => hsync.message x i v hx hv (facts.run.time_nonneg i)),
    (fun x i B hx hB _ => hsync.acRelay x i B hx hB (facts.run.time_nonneg i)),
    (fun x i B hx hB _ => hsync.relay x i B hx hB (facts.run.time_nonneg i)),
    (fun _ i _ _ _ hi => absurd hi (not_lt.2 (facts.run.time_nonneg i))),
    (fun _ i _ _ _ hi => absurd hi (not_lt.2 (facts.run.time_nonneg i)))⟩
  refine SleepyKernel.frontier_at facts.run facts.calendar facts.acRun facts.coherent
    facts.store hKB svc hBK (s₀ := 0) (g := g) le_rfl le_rfl
    (by have := (S.params (Model.pubOf run.1) hn).toParams.hΔ
        simp only [add_zero, AC.ACParams.ts]; positivity)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.zero_le _)
    (fun s _ hP y i ℓ e hy hc hs hib B j hBm hj hw => ?_)
    ⟨healedOriginsBelow_iff.2 fun _ _ _ _ h => absurd h (Nat.not_lt_zero _),
      healedVotesBelow_iff.2 fun _ _ _ _ _ _ _ _ h₁ h₂ => by omega⟩
  exact native_historical_vote_frame_upTo S P run hn hv hcol ahead hahead hb hbh hKB hsync hBK
    hy hc hs hib
    (fun C j' hC hj' => healedOriginsBelow_iff.1 hP B j C j' (by omega) (by omega)
      hBm (.of_origin (Nat.zero_le _) hC)) hw

/-- Historical native suppliers close the unchanged sleepy invariant on the
original trace and horizon using only the consumption-time pair budget. -/
theorem native_historical_sleepy_invariant_upTo
    {b : Time} (hb0 : 0 ≤ b) (hbh : b ≤ run.2.horizon) {K : AC.CommitteeDict (Fintype.card V)}
    (hKB : CommitteeFacts (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) K)
    {ΔF : Time}
    (hsync : SleepyServiceBefore (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) ΔF b)
    (hBK : CommitteeBoundsFrom (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) K 0 b) :
    SleepyInvariantUpTo (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) b := by
  let facts := historicalFacts_mono
    (native_sleepy_historicalFacts S P run hn hv hcol ahead hahead hb) hbh
  let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
  let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
  have hF := native_historical_frontier_upTo S P run hn hv hcol ahead hahead hb hbh hKB hsync hBK 0
  have hcomp : ∀ C s C' s', OriginWithin tr H C s b →
      OriginWithin tr H C' s' b → Compatible (tr.HonestBlocksAt H) C C' := by
    intro C s C' s' hC hC'
    exact healedOriginsBelow_iff.1 (hF (max s s' + 1)).1 C s C' s' (by omega) (by omega)
      (.of_origin (Nat.zero_le _) hC) (.of_origin (Nat.zero_le _) hC')
  refine ⟨hcomp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C s hC y i e he hib hs
    exact healedVotesBelow_iff.1 (hF e.msg.slot).2 C s (.of_origin (Nat.zero_le _) hC)
      y i e he hib hs le_rfl
  · intro y i t ht hi htb hy
    have good := Compose.RecordLocks.good_iff.1
      (SleepyKernel.held_good_state facts.run facts.coherent facts.store ht htb hi hy)
    obtain ⟨C, hC, hr, hO⟩ := Compose.RecordLocks.recOK_iff.1 good.1
    refine ⟨C, hC, hr, hO.imp_right ?_⟩
    rintro ⟨s, hs⟩
    exact ⟨s, (SleepyKernel.originBefore_of_upTo facts.run hs).within
      (fun k hk => (hi k hk).trans htb)⟩
  · intro y i t ht hi htb hy
    exact SleepyKernel.Historical.held_caches_on_chain facts ht htb hi hy
  · intro y i t ht hi htb hy l hl
    have good := Compose.RecordLocks.good_iff.1
      (SleepyKernel.held_good_state facts.run facts.coherent facts.store ht htb hi hy)
    obtain ⟨L, hL, hr, C, hC, hLC⟩ := Compose.RecordLocks.lockOK_iff.1 (good.2 l hl)
    exact ⟨L, hL, hr, onOriginChainWithin_iff.2 (Or.inr
      ⟨C, l.slot, (SleepyKernel.originBefore_of_upTo facts.run hC).within
        (fun k hk => (hi k hk).trans htb),
        hLC.mono (RunTrace.honestBlocks_upTo_subset facts.run.time_mono ht)⟩)⟩
  · intro y i hy hi ℓ C hC
    let t := min (tr.time i) b
    have ht : 0 ≤ t := le_min (facts.run.time_nonneg i) hb0
    have hit : ∀ k < i, tr.time k ≤ t := fun k hk =>
      le_min (facts.run.time_mono hk.le) (hi k hk)
    have hyt : y ∈ H t := facts.run.antitone (min_le_left _ _) hy
    have hbefore := (SleepyKernel.Historical.provenance_at facts i).2.1
      t ht (min_le_right _ _) hit y hyt hy ℓ C hC
    rw [SleepyKernel.Historical.before_iff] at hbefore
    rw [onOriginChainWithin_iff]
    exact hbefore.imp_right fun ⟨D, s, hD, hCD⟩ =>
      ⟨D, s, hD.within hi, hCD⟩
  · intro y i t ht hi htb hy C s hC hCt
    exact native_historical_held_origin_viable_read S P run hn hv hcol ahead hahead hb
      ht (htb.trans hbh) hi hy (fun C' s' hC' => hcomp C s C' s' hC
        (hC'.within fun k hk => (hi k hk).trans htb)) hCt

/-- `native_historical_vote_frame_upTo` at the horizon. -/
theorem native_historical_vote_frame_at
    {K : AC.CommitteeDict (Fintype.card V)}
    (hKB : CommitteeFacts (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) K)
    {ΔF : Time}
    (hsync : SleepyServiceBefore (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) ΔF run.2.horizon)
    (hBK : CommitteeBoundsFrom (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) K 0 run.2.horizon) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ {s y i ℓ e}, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ℓ e →
      e.msg.slot = s + 1 → tr.time i ≤ run.2.horizon →
    ∀ {B}, (∀ C j, OriginWithin tr H C j run.2.horizon → j ≤ s →
      Compatible (tr.HonestBlocksAt H) B C) →
    (∃ x k e', HVoteAt tr H x k e' ∧ e'.msg.slot = s ∧
      AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B) →
    B ∈ ℓ.frame.viableTree
      (AC.voterBlockTree (S.params (Model.pubOf run.1) hn) e.readPoint ℓ.frame (s + 1)) ∨
      Anc (tr.HonestBlocksAt H) B ℓ.frame.F :=
  native_historical_vote_frame_upTo S P run hn hv hcol ahead hahead hb le_rfl hKB hsync hBK

/-- `native_historical_frontier_upTo` at the horizon. -/
theorem native_historical_frontier_at
    {K : AC.CommitteeDict (Fintype.card V)}
    (hKB : CommitteeFacts (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) K)
    {ΔF : Time}
    (hsync : SleepyServiceBefore (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) ΔF run.2.horizon)
    (hBK : CommitteeBoundsFrom (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) K 0 run.2.horizon) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ g s, HealedOriginsBelow tr H g 0 0 s run.2.horizon ∧
      HealedVotesBelow tr H g 0 0 s run.2.horizon :=
  native_historical_frontier_upTo S P run hn hv hcol ahead hahead hb le_rfl hKB hsync hBK

/-- `native_historical_sleepy_invariant_upTo` at the horizon. -/
theorem native_historical_sleepy_invariant_at
    {K : AC.CommitteeDict (Fintype.card V)}
    (hKB : CommitteeFacts (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) K)
    {ΔF : Time}
    (hsync : SleepyServiceBefore (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) ΔF run.2.horizon)
    (hBK : CommitteeBoundsFrom (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) K 0 run.2.horizon) :
    SleepyInvariantUpTo (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) run.2.horizon :=
  native_historical_sleepy_invariant_upTo S P run hn hv hcol ahead hahead hb hv.horizon_nonneg
    le_rfl hKB hsync hBK

/-- Native delivery and η-sleepy committee participation through `b` discharge all
invariant suppliers up to `b`, with no horizon or observation budget beyond the pair
budget. -/
theorem sleepy_invariant_of_native_pair_regime_upTo {b : Time} (hb0 : 0 ≤ b)
    (hbh : b ≤ run.2.horizon)
    (hnet : run.2.log.Delivers run.2.point
      (fun a => max a 0 + run.1.ΔAC - 1) (fun a => max a 0 + run.1.ΔFG - 1) b)
    {θ : ℚ} {η c W : Time} (hθ : 1 / 2 ≤ θ)
    (hc : 8 * (S.params (Model.pubOf run.1) hn).Δ ≤ c + 1)
    (hW : 5 * (S.params (Model.pubOf run.1) hn).Δ ≤ W)
    (hsl : run.2.point.CommitteeSleepyOn
      (fun t => (run.2.sel (S.vote.voteRole
        ((S.params (Model.pubOf run.1) hn).slot t))).map run.2.key.toEmbedding)
      θ η c W 0 b) :
    SleepyInvariantUpTo (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) b := by
  have hσ : (0 : Time) ≤ (S.params (Model.pubOf run.1) hn).ts 0 +
      (S.params (Model.pubOf run.1) hn).Δ := by
    have := (S.params (Model.pubOf run.1) hn).toParams.hΔ
    simp only [AC.ACParams.ts, mul_zero]
    linarith
  exact native_historical_sleepy_invariant_upTo S P run hn hv hcol ahead hahead hb hb0 hbh
    (native_committeeFacts S (fun n => (P n).toFGPolicy) run.2 hn hv hcol)
    (native_sleepyServiceBefore_upTo S (fun n => (P n).toFGPolicy) run.2 hn hv hcol hbh hnet)
    (native_committee_bounds S (fun n => (P n).toFGPolicy) run.2 hn hv hcol hθ hc hW hbh hsl
      hσ (le_max_right _ _))

/-- Native synchrony and sleepy committee participation discharge all invariant
suppliers, with no horizon or observation budget beyond the pair budget. This is
`sleepy_invariant_of_native_pair_regime_upTo` at the horizon. -/
theorem sleepy_invariant_of_native_pair_regime
    (hnet : run.2.log.PSync run.2.point 0)
    {θ : ℚ} {c W : Time} (hθ : 1 / 2 ≤ θ)
    (hc : 8 * (S.params (Model.pubOf run.1) hn).Δ ≤ c + 1)
    (hW : 5 * (S.params (Model.pubOf run.1) hn).Δ ≤ W)
    (hsl : run.2.point.CommitteeSleepyOn
      (fun t => (run.2.sel (S.vote.voteRole
        ((S.params (Model.pubOf run.1) hn).slot t))).map run.2.key.toEmbedding)
      θ 0 c W 0 run.2.horizon) :
    SleepyInvariantUpTo (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) run.2.horizon :=
  sleepy_invariant_of_native_pair_regime_upTo S P run hn hv hcol ahead hahead hb
    hv.horizon_nonneg le_rfl hnet hθ hc hW hsl

end Native
end Consensus.Goldilocks.Dynasty
end
