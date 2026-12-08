module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Service.AgreeKernel
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeVoteHeads
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.DrivenProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.SuffixFrame
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Kernel.SuffixRelay
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Kernel.SuffixHold
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Kernel.FrameFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativePrefix
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Native unanimity of a post-drain slot

The native instance of `SleepyKernel.honest_votes_eq_proposal_kernel`: on the projected trace,
every honest vote of slot `u` heads the actual proposal of slot `u`, from the early-vote
agreement before `t_u + Δ` and the deadline certificates (the pivot `D` with its viable suffix,
the voter-tree viability of the proposal, the suffix transfer and the old-child exclusion),
without a frame window. -/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)
open Compose.Growing

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

set_option backward.isDefEq.respectTransparency false in
/-- **Native slot unanimity from deadline certificates.** The actual proposal `B` of slot
`u > 0`, an own proposal of its designated proposer honest through `t_u + Δ`, made at the call
`i` with duty head `d`, heads every honest slot-`u` vote up to `b`, given a pivot `D` on its walk
and, at each honest deadline vote, the walk certificate `hvot`, the suffix transfer `hsuf`, the
voter-tree viability of `B` (`hvt`) and the old-child exclusion (`hold`). Early votes are
native (`projectedTrace_early_vote_head_eq`). -/
theorem projectedTrace_votes_eq_proposal_of (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision)
    {u : Nat} (hu : 0 < u) {B : Blk (S.params (pubOf E) hn)} (hBs : B.slot = u)
    {z : Fin (Fintype.card V)} {q a : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S epochOf rho hn) z q a B)
    (hta : (projectedTrace S epochOf rho hn).time a = (S.params (pubOf E) hn).ts u)
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer rho hn u)
    (hz : rho.key z ∉ rho.faultyAt
      ((S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ))
    {b : Time} (hub : (S.params (pubOf E) hn).ts u ≤ b) {i : Nat}
    {ℓp : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)}
    (hc : (projectedTrace S epochOf rho hn).projAC.CallAt z i ℓp)
    (hd :
        (AC.acProposal (S.params (pubOf E) hn) ((projectedTrace S epochOf rho hn).projAC.state z i)
      ℓp.frame ((projectedTrace S epochOf rho hn).time i)).2 = some (d, pay))
    (hti : (projectedTrace S epochOf rho hn).time i = (S.params (pubOf E) hn).ts u)
    (hPQ : B.parent = some d.head.root)
    {D : Blk (S.params (pubOf E) hn)} (hsD : ℓp.frame.Anc d.start D)
    (hDQ : ℓp.frame.Anc D d.head)
    (hvot : ∀ y j ℓy e, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      AC.CastAt (projectedTrace S epochOf rho hn).projAC y j ℓy e →
      (projectedTrace S epochOf rho hn).time j ≤ b → e.msg.slot = u →
      (projectedTrace S epochOf rho hn).time j =
        (S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ →
      (∀ x j' e', j' < j → HVoteAt (projectedTrace S epochOf rho hn)
          (fun t => {x | rho.key x ∉ rho.faultyAt t}) x j' e' →
        e'.msg.slot = u → e'.msg.head = B.root) →
      ∃ X, (X = B ∨ (ℓp.frame.Anc D X ∧ ℓp.frame.Anc X d.head)) ∧
        ℓy.frame.Anc (AC.getAnchor (S.params (pubOf E) hn) e.readPoint ℓy.frame
          ((projectedTrace S epochOf rho hn).time j)) X ∧
        ℓy.frame.Anc X (AC.getHead (S.params (pubOf E) hn) e.readPoint ℓy.frame
          ((projectedTrace S epochOf rho hn).time j)
          (ℓy.frame.viableTree (AC.voteDomain (S.params (pubOf E) hn) e.readPoint ℓy.frame u))
          (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ℓy.frame u) ((u : Int) - 1)))
    (hsuf : ∀ y j ℓy e, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      AC.CastAt (projectedTrace S epochOf rho hn).projAC y j ℓy e → e.msg.slot = u →
      (projectedTrace S epochOf rho hn).time j ≤ b →
      (projectedTrace S epochOf rho hn).time j =
        (S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ →
      ∀ X, ℓp.frame.Anc D X → ℓp.frame.Anc X d.head →
        Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
            (fun t => {x | rho.key x ∉ rho.faultyAt t}))
          (AC.getAnchor (S.params (pubOf E) hn) e.readPoint ℓy.frame
            ((projectedTrace S epochOf rho hn).time j)) X →
        X ≠ d.head →
        ∀ C, AC.IsBest (S.params (pubOf E) hn)
            (AC.headScore (S.params (pubOf E) hn) ℓp.frame (AC.View.ofLists pay) ((u : Int) - 1))
            {C' | C' ∈ ℓp.frame.viableTree ℓp.frame.tree ∧ C'.parent = some X.root ∧
              AC.headEligible (S.params (pubOf E)
                  hn) ℓp.frame ((projectedTrace S epochOf rho hn).time i)
                (AC.View.ofLists pay) ((u : Int) - 1) C'} C →
          AC.IsBest (S.params (pubOf E) hn)
            (AC.headScore (S.params (pubOf E) hn) ℓy.frame
              (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ℓy.frame u) ((u : Int) - 1))
            {C' | C' ∈ ℓy.frame.viableTree
                (AC.voterBlockTree (S.params (pubOf E) hn) e.readPoint ℓy.frame u) ∧
              C'.parent = some X.root ∧
              AC.headEligible (S.params (pubOf E)
                  hn) ℓy.frame ((projectedTrace S epochOf rho hn).time j)
                (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ℓy.frame u)
                ((u : Int) - 1) C'} C)
    (hvt : ∀ y j ℓy e, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      AC.CastAt (projectedTrace S epochOf rho hn).projAC y j ℓy e → e.msg.slot = u →
      (projectedTrace S epochOf rho hn).time j ≤ b →
      (projectedTrace S epochOf rho hn).time j =
        (S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ →
      B ∈ ℓy.frame.viableTree (AC.voterBlockTree (S.params (pubOf E) hn) e.readPoint ℓy.frame u))
    (hold : ∀ y j ℓy e, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      AC.CastAt (projectedTrace S epochOf rho hn).projAC y j ℓy e → e.msg.slot = u →
      (projectedTrace S epochOf rho hn).time j ≤ b →
      (projectedTrace S epochOf rho hn).time j =
        (S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ →
      ∀ C ∈ ℓy.frame.viableTree (AC.voterBlockTree (S.params (pubOf E) hn) e.readPoint ℓy.frame u),
        C.parent = some d.head.root → C.slot < u →
        ¬ AC.headEligible (S.params (pubOf E)
            hn) ℓy.frame ((projectedTrace S epochOf rho hn).time j)
          (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ℓy.frame u)
          ((u : Int) - 1) C) :
    ∀ x j e, rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      AC.VoteAt (projectedTrace S epochOf rho hn).projAC x j e → e.msg.slot = u →
      (projectedTrace S epochOf rho hn).time j ≤ b → e.msg.head = B.root := by
  have hrun := projectedTrace_goldilocksRun S epochOf rho hn hv hcol
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hΔ := (S.params (pubOf E) hn).toParams.hΔ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hBp, -, -, -, -, -⟩ :=
    ownProposalAt_honestProposal S epochOf rho hn ho (by rw [hBs]; exact hta)
  have hzi : rho.key z ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i) :=
    hac.localRun.antitone (by rw [hti]; linarith) hz
  have hFt : ℓp.frame.F ∈ ((projectedTrace S epochOf rho hn).state z i).fg.tree := by
    have h := (AC.frameIn_of_callAt (hac.upTo (hac.localRun.time_nonneg i)).localRun hzi
      ((Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩)).1.rooted.1
    rw [SleepyKernel.frame_of_projAC_at hrun hzi hc] at h ⊢
    exact h.1
  have hgen := (SleepyKernel.genesis_anc_at (heldStoreGeometry S epochOf rho hn b hv hcol)
    (hac.localRun.time_nonneg i) (hti ▸ hub) (fun _ hk => hac.localRun.time_mono hk.le) hzi
    hFt).1
  intro x j e hx hvote hes hjb
  exact SleepyKernel.honest_votes_eq_proposal_kernel hrun hac hgen hz hBp hBs hc hd hti hPQ hsD
    hDQ (fun y j e hw hes _ hearly => projectedTrace_early_vote_head_eq S epochOf rho hn hv hcol
        hu ho
      hta hBs hz hdes (hVoteAt_iff.1 hw).1 (hVoteAt_iff.1 hw).2 hes hearly)
    hvot hsuf hvt hold x j e (hVoteAt_iff.2 ⟨hx, hvote⟩) hes hjb

set_option backward.isDefEq.respectTransparency false in
/-- **Native deadline suffix transfer after GST.** For the actual own proposal `B` of slot
`u > 0` by its designated proposer honest through `t_u + Δ`, made at the call `i`, and a pivot
`D` whose walk to `d.head` is through viable heads, every honest deadline voter of slot `u`
that holds `B` as a viable head ranks the children above its anchor as the proposer did.
The native gst window service and catch-up (`projectedTrace_sync_window_before`,
`projectedTrace_catch_window_before`) feed `ServiceKernel.suffix_agree_before` on the prefix
through the vote. -/
theorem projectedTrace_suffix_agree_after_gst (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {g : Time} (hnet : rho.log.PSync rho.point g)
    (hboot : ∀ v t, max g 0 ≤ t → t ≤ rho.horizon →
      t ≤ max g 0 + E.ΔAC - 1 → v ∉ rho.faultyAt t → E.awake v t = true)
    {u : Nat} (hu : 0 < u)
    (hstart : AC.gbar g + 2 * (S.params (pubOf E) hn).Δ ≤
      (S.params (pubOf E) hn).ts ((u : Int) - 1))
    (hhor : (S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ ≤ rho.horizon)
    {B : Blk (S.params (pubOf E) hn)} (hBs : B.slot = u)
    {z : Fin (Fintype.card V)} (hBp : B.proposer = z)
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer rho hn u)
    (hz : rho.key z ∉ rho.faultyAt
      ((S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ)) {i : Nat}
    {ℓp : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)}
    (hc : (projectedTrace S epochOf rho hn).projAC.CallAt z i ℓp) (hcall : ℓp.call = .proposal)
    (hd :
        (AC.acProposal (S.params (pubOf E) hn) ((projectedTrace S epochOf rho hn).projAC.state z i)
      ℓp.frame ((projectedTrace S epochOf rho hn).time i)).2 = some (d, pay))
    (hti : (projectedTrace S epochOf rho hn).time i = (S.params (pubOf E) hn).ts u)
    (hpay : B.acPayload = pay) (hPQ : B.parent = some d.head.root)
    {D : Blk (S.params (pubOf E) hn)} (hsD : ℓp.frame.Anc d.start D)
    (hviab : ∀ X, ℓp.frame.Anc D X → ℓp.frame.Anc X d.head → X ∈ ℓp.frame.viableHeads)
    {y : Fin (Fintype.card V)} {j : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j))
    {ℓy : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hcy : AC.CastAt (projectedTrace S epochOf rho hn).projAC y j ℓy e) (hes : e.msg.slot = u)
    (htj : (projectedTrace S epochOf rho hn).time j =
      (S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ)
    (hBt : B ∈ ℓy.frame.tree) (hBv : B ∈ ℓy.frame.viableHeads) :
    ∀ X, ℓp.frame.Anc D X → ℓp.frame.Anc X d.head →
      Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {x | rho.key x ∉ rho.faultyAt t}))
        (AC.getAnchor (S.params (pubOf E) hn) e.readPoint ℓy.frame
          ((projectedTrace S epochOf rho hn).time j)) X →
      X ≠ d.head →
      ∀ C, AC.IsBest (S.params (pubOf E) hn)
          (AC.headScore (S.params (pubOf E) hn) ℓp.frame (AC.View.ofLists pay) ((u : Int) - 1))
          {C' | C' ∈ ℓp.frame.viableTree ℓp.frame.tree ∧ C'.parent = some X.root ∧
            AC.headEligible (S.params (pubOf E)
                hn) ℓp.frame ((projectedTrace S epochOf rho hn).time i)
              (AC.View.ofLists pay) ((u : Int) - 1) C'} C →
        AC.IsBest (S.params (pubOf E) hn)
          (AC.headScore (S.params (pubOf E) hn) ℓy.frame
            (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ℓy.frame u) ((u : Int) - 1))
          {C' | C' ∈ ℓy.frame.viableTree
              (AC.voterBlockTree (S.params (pubOf E) hn) e.readPoint ℓy.frame u) ∧
            C'.parent = some X.root ∧
            AC.headEligible (S.params (pubOf E)
                hn) ℓy.frame ((projectedTrace S epochOf rho hn).time j)
              (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ℓy.frame u)
              ((u : Int) - 1) C'} C := by
  let sp := S.params (pubOf E) hn
  let tr := projectedTrace S epochOf rho hn
  let H := fun t => {x | rho.key x ∉ rho.faultyAt t}
  have hrun := projectedTrace_goldilocksRun S epochOf rho hn hv hcol
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hm := hac.localRun.time_mono
  have hΔ := sp.toParams.hΔ
  have hj0 := hac.localRun.time_nonneg j
  have hij : tr.time i ≤ tr.time j := by rw [hti, htj]; linarith
  have hzj : rho.key z ∉ rho.faultyAt (tr.time j) := by rw [htj]; exact hz
  have hzi : rho.key z ∉ rho.faultyAt (tr.time i) := hac.localRun.antitone hij hzj
  have hstore := heldStoreGeometry S epochOf rho hn (tr.time j) hv hcol
  have hgen := (SleepyKernel.genesis_anc_at hstore hj0 le_rfl
    (fun _ hk => hm hk.le) hy (B := ℓy.frame.F) (by
      have h := (AC.frameIn_of_callAt (hac.upTo hj0).localRun hy
        ((Trace.upTo_callAt _).mpr ⟨le_rfl, hcy.1⟩)).1.rooted.1
      rw [SleepyKernel.frame_of_projAC_at hrun hy hcy.1] at h ⊢
      exact h.1)).1
  have hunique := SleepyKernel.proposal_unique_frame_at hrun hac hgen hu hz hdes hBp hBs hy
    hcy.1 htj hBt
  -- the prefix through the vote, with its native window service and catch-up
  have hrd := projectedTrace_acRun_upTo S epochOf rho hn hv hcol hj0
  have window := AC.serviceWindowBefore_of_sync
    (projectedTrace_sync_window_before S epochOf rho hn hv hcol hnet hj0 (htj ▸ hhor))
  have caught := projectedTrace_catch_window_before S epochOf rho hn hv hcol hnet hboot hj0
  have hdU {X : Blk sp} (hX : X ∈ ℓp.frame.tree) :
      X ∈ (tr.upTo (tr.time j)).HonestBlocks (H (tr.time j)) :=
    SleepyKernel.mem_upTo_of_frame hrun hzj hij hc hX
  have hd' : (AC.acProposal sp ((tr.projAC.upTo (tr.time j)).state z i) ℓp.frame
      ((tr.projAC.upTo (tr.time j)).time i)).2 = some (d, pay) := by
    rw [Trace.upTo_state tr.projAC z (d := tr.time j) (fun k hk => (hm hk.le).trans hij)]
    exact hd
  intro X hDX hXQ hanc hne C hC
  have hXt : X ∈ ℓp.frame.tree := by
    by_cases h : X = d.head
    · exact h ▸ Goldilocks.AC.acProposal_head_mem (AC.frameIn_of_callAt (hac.upTo
        (hac.localRun.time_nonneg i)).localRun hzi ((Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩)).1 hd
    · exact (Anc.mem hXQ h).1
  exact Compose.ServiceKernel.suffix_agree_before hrd hu window caught (by positivity) hstart hzj
    hy hdes
    ((Trace.upTo_callAt _).mpr ⟨hij, hc⟩) hcall hd' hti
    (AC.upTo_castAt.mpr ⟨le_rfl, hcy⟩) hes htj hij le_rfl hBt hBs hpay hPQ hBv hunique hsD hviab
    (fun X' B' hX' hB' hXB' => SleepyKernel.frame_viable_descendant_at hrun hstore hzi hij hc hX'
      hB' (hXB'.mono (SleepyKernel.upTo_subset hrun hj0)))
    X hDX hXQ (SleepyKernel.anc_upTo_of_right hrun hstore hj0 le_rfl (hdU hXt) hanc) hne C hC

set_option backward.isDefEq.respectTransparency false in
/-- **The actual proposal is a viable head of the deadline voter after GST.** The own proposal
`B` of slot `u > 0`, accepted by its proposer (honest through `t_u + Δ`) at `t_u`, reaches every
honest deadline voter of slot `u` through the native gst window service and catch-up; with the
voter's finalized block below `B` and `B` viable in the voter's store once held, `B` lies in the
viable voter block tree. -/
theorem projectedTrace_proposal_at_voter_after_gst (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {g : Time} (hnet : rho.log.PSync rho.point g)
    (hboot : ∀ v t, max g 0 ≤ t → t ≤ rho.horizon →
      t ≤ max g 0 + E.ΔAC - 1 → v ∉ rho.faultyAt t → E.awake v t = true)
    {u : Nat} (hu : 0 < u)
    (hstart : AC.gbar g + 2 * (S.params (pubOf E) hn).Δ ≤
      (S.params (pubOf E) hn).ts ((u : Int) - 1))
    (hhor : (S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ ≤ rho.horizon)
    {B : Blk (S.params (pubOf E) hn)} (hBs : B.slot = u)
    {z : Fin (Fintype.card V)} {q k : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S epochOf rho hn) z q k B)
    (hta : (projectedTrace S epochOf rho hn).time k = (S.params (pubOf E) hn).ts u)
    (hz : rho.key z ∉ rho.faultyAt
      ((S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ))
    {y : Fin (Fintype.card V)} {j : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j))
    {ℓy : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hcy : AC.CastAt (projectedTrace S epochOf rho hn).projAC y j ℓy e) (hes : e.msg.slot = u)
    (htj : (projectedTrace S epochOf rho hn).time j =
      (S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ)
    (hfB : Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {x | rho.key x ∉ rho.faultyAt t})) ℓy.frame.F B)
    (hviable : B ∈ ((projectedTrace S epochOf rho hn).state y j).fg.tree →
      ((projectedTrace S epochOf rho hn).state y j).fg.IsViable B) :
    B ∈ ℓy.frame.viableTree (AC.voterBlockTree (S.params (pubOf E) hn) e.readPoint ℓy.frame u) := by
  let sp := S.params (pubOf E) hn
  let tr := projectedTrace S epochOf rho hn
  obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
  have hrun := projectedTrace_goldilocksRun S epochOf rho hn hv hcol
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hm := hac.localRun.time_mono
  have hΔ := sp.toParams.hΔ
  have hj0 := hac.localRun.time_nonneg j
  have hzj : rho.key z ∉ rho.faultyAt (tr.time j) := by rw [htj]; exact hz
  obtain ⟨-, -, -, -, -, hkc, -⟩ := (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho
  obtain ⟨hacc, htk1⟩ := projected_accept_ac_next S epochOf rho hn hkc
  have hkj : tr.time (k + 1) ≤ tr.time j := by rw [htk1, hta, htj]; linarith
  have hrd := projectedTrace_acRun_upTo S epochOf rho hn hv hcol hj0
  have window := AC.serviceWindowBefore_of_sync
    (projectedTrace_sync_window_before S epochOf rho hn hv hcol hnet hj0 (htj ▸ hhor))
  have caught := projectedTrace_catch_window_before S epochOf rho hn hv hcol hnet hboot hj0
  have hacc' : ACTrace.AcceptAt (tr.projAC.upTo (tr.time j)) z (k + 1) B :=
    ACTrace.upTo_acceptAt.mpr ⟨hkj, hacc⟩
  have hBU : B ∈ (tr.upTo (tr.time j)).HonestBlocks
      {x | rho.key x ∉ rho.faultyAt (tr.time j)} := by
    obtain ⟨ℓa, hca, -⟩ := id hacc'
    exact (AC.frameIn_of_callAt hrd.localRun hzj hca).2
      ((AC.accept_newU sp hrd.localRun.toU hzj hacc').1 ℓa hca)
  have hFU := SleepyKernel.anc_upTo_of_right hrun
    (heldStoreGeometry S epochOf rho hn (tr.time j) hv hcol) hj0 le_rfl hBU hfB
  have hcy' := AC.upTo_castAt.mpr ⟨le_rfl, hcy⟩
  have hrs := (SleepyKernel.honest_vote_restarts hrd.localRun hy hcy' hes).1
  have htprev : sp.ts (u' : Int) ≤ sp.ts ((u' + 1 : Nat) : Int) := (AC.ts_le_iff sp).2 (by omega)
  have hstart' : AC.gbar g + 2 * sp.Δ ≤ sp.ts (u' : Int) := by
    have h : ((u' + 1 : Nat) : Int) - 1 = u' := by omega
    rw [h] at hstart
    exact hstart
  have hPt : B ∈ ℓy.frame.tree :=
    Compose.ServiceKernel.relay_mem_window_before hrd.localRun window caught hzj hy hBU hcy'.1
      le_rfl (by change _ ≤ tr.time j; rw [htj]; push_cast at htprev ⊢; linarith) hrs
      (Or.inr ⟨k + 1, hacc', by
        change max (tr.time (k + 1)) _ + sp.Δ ≤ tr.time j
        rw [htk1, hta, htj, max_eq_left htprev]⟩) hFU
  obtain ⟨hΦy, hΦyU⟩ := AC.frameIn_of_callAt hrd.localRun hy hcy'.1
  have hfPy : ℓy.frame.Anc ℓy.frame.F B :=
    ProtocolBlocks.Frame.anc_tree_of_anc_U hrd.localRun.coherent hΦy hΦyU hΦy.rooted.1 hFU hPt
  have hdom : B ∈ AC.voterBlockTree sp e.readPoint ℓy.frame (u' + 1) :=
    ⟨hPt, Or.inr ⟨B, hPt, hBs, .refl⟩⟩
  refine Frame.mem_viableTree_iff.mpr ⟨hdom, hfPy, B, hdom, ?_, .refl⟩
  rw [SleepyKernel.frame_of_projAC_at hrun hy hcy.1] at hPt ⊢
  exact ⟨hPt.1, hPt.2, hviable hPt.1⟩

set_option backward.isDefEq.respectTransparency false in
/-- **No old child of the duty head is eligible at a deadline voter after GST.** For the actual
own proposal `B` of slot `u > 0` by its designated proposer honest through `t_u + Δ`, made at
the call `i` with duty head `Q = d.head`, viable in the proposer's frame and in the honest
deadline voter's frame, no child of `Q` older than `u` in the voter's viable voter tree is
eligible. `ServiceKernel.old_child_ineligible_before` on the prefix through the vote, with the
native gst window service and catch-up. -/
theorem projectedTrace_old_child_ineligible_after_gst (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {g : Time} (hnet : rho.log.PSync rho.point g)
    (hboot : ∀ v t, max g 0 ≤ t → t ≤ rho.horizon →
      t ≤ max g 0 + E.ΔAC - 1 → v ∉ rho.faultyAt t → E.awake v t = true)
    {u : Nat} (hu : 0 < u)
    (hstart : AC.gbar g + 2 * (S.params (pubOf E) hn).Δ ≤
      (S.params (pubOf E) hn).ts ((u : Int) - 1))
    (hhor : (S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ ≤ rho.horizon)
    {B : Blk (S.params (pubOf E) hn)} (hBs : B.slot = u)
    {z : Fin (Fintype.card V)} (hBp : B.proposer = z)
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer rho hn u)
    (hz : rho.key z ∉ rho.faultyAt
      ((S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ)) {i : Nat}
    {ℓp : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)}
    (hc : (projectedTrace S epochOf rho hn).projAC.CallAt z i ℓp) (hcall : ℓp.call = .proposal)
    (hd :
        (AC.acProposal (S.params (pubOf E) hn) ((projectedTrace S epochOf rho hn).projAC.state z i)
      ℓp.frame ((projectedTrace S epochOf rho hn).time i)).2 = some (d, pay))
    (hti : (projectedTrace S epochOf rho hn).time i = (S.params (pubOf E) hn).ts u)
    (hpay : B.acPayload = pay) (hPQ : B.parent = some d.head.root)
    (hQp : d.head ∈ ℓp.frame.viableHeads)
    {y : Fin (Fintype.card V)} {j : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j))
    {ℓy : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hcy : AC.CastAt (projectedTrace S epochOf rho hn).projAC y j ℓy e) (hes : e.msg.slot = u)
    (htj : (projectedTrace S epochOf rho hn).time j =
      (S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ)
    (hBt : B ∈ ℓy.frame.tree) (hQy : d.head ∈ ℓy.frame.viableHeads) :
    ∀ C ∈ ℓy.frame.viableTree (AC.voterBlockTree (S.params (pubOf E) hn) e.readPoint ℓy.frame u),
      C.parent = some d.head.root → C.slot < u →
      ¬ AC.headEligible (S.params (pubOf E) hn) ℓy.frame ((projectedTrace S epochOf rho hn).time j)
        (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ℓy.frame u)
        ((u : Int) - 1) C := by
  let sp := S.params (pubOf E) hn
  let tr := projectedTrace S epochOf rho hn
  have hrun := projectedTrace_goldilocksRun S epochOf rho hn hv hcol
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hm := hac.localRun.time_mono
  have hΔ := sp.toParams.hΔ
  have hj0 := hac.localRun.time_nonneg j
  have hij : tr.time i ≤ tr.time j := by rw [hti, htj]; linarith
  have hzj : rho.key z ∉ rho.faultyAt (tr.time j) := by rw [htj]; exact hz
  have hzi : rho.key z ∉ rho.faultyAt (tr.time i) := hac.localRun.antitone hij hzj
  have hstore := heldStoreGeometry S epochOf rho hn (tr.time j) hv hcol
  have hgen := (SleepyKernel.genesis_anc_at hstore hj0 le_rfl
    (fun _ hk => hm hk.le) hy (B := ℓy.frame.F) (by
      have h := (AC.frameIn_of_callAt (hac.upTo hj0).localRun hy
        ((Trace.upTo_callAt _).mpr ⟨le_rfl, hcy.1⟩)).1.rooted.1
      rw [SleepyKernel.frame_of_projAC_at hrun hy hcy.1] at h ⊢
      exact h.1)).1
  have hunique := SleepyKernel.proposal_unique_frame_at hrun hac hgen hu hz hdes hBp hBs hy
    hcy.1 htj hBt
  have hrd := projectedTrace_acRun_upTo S epochOf rho hn hv hcol hj0
  have window := AC.serviceWindowBefore_of_sync
    (projectedTrace_sync_window_before S epochOf rho hn hv hcol hnet hj0 (htj ▸ hhor))
  have caught := projectedTrace_catch_window_before S epochOf rho hn hv hcol hnet hboot hj0
  have hd' : (AC.acProposal sp ((tr.projAC.upTo (tr.time j)).state z i) ℓp.frame
      ((tr.projAC.upTo (tr.time j)).time i)).2 = some (d, pay) := by
    rw [Trace.upTo_state tr.projAC z (d := tr.time j) (fun k hk => (hm hk.le).trans hij)]
    exact hd
  exact Compose.ServiceKernel.old_child_ineligible_before hrd hu window caught (by positivity)
    hstart hzj hy hdes ((Trace.upTo_callAt _).mpr ⟨hij, hc⟩) hcall hd' hti
    (AC.upTo_castAt.mpr ⟨le_rfl, hcy⟩) hes htj hij le_rfl hBt hBs hpay hPQ hunique hQp hQy
    (fun X' B' hX' hB' hXB' => SleepyKernel.frame_viable_descendant_at hrun hstore hzi hij hc hX'
      hB' (hXB'.mono (SleepyKernel.upTo_subset hrun hj0)))

end Consensus.Goldilocks.Dynasty.Simulation

end
