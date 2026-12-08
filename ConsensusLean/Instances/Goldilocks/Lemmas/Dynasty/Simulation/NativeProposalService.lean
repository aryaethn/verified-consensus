module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativePrefix
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.ProposalCore
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SelectedQuorum
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HeldStoreGeometry
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.Obligations
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeVoteLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.OwnProposalWindow
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeProposalCut
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.DrivenProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.HeadLock
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Origin
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.UnanimousStep
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.CatchProjection
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- An actual selected proposal precedes every same-slot optimistic write
by a validator still honest at the receiving clock. The half bound is charged
to that clock's actual selected committee, not to an earlier honest set. -/
theorem projectedTrace_no_optimistic_before_proposal
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {d : Time} (hd : 0 ≤ d) {ip s : Nat}
    {lp : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hcp : (projectedTrace S epochOf rho hn).projAC.CallAt
      (NodeAsChainShape.CanonicalTrace.runProposer rho hn s) ip lp)
    (hp : lp.call = .proposal)
    (htp : (projectedTrace S epochOf rho hn).time ip = (S.params (pubOf E) hn).ts s)
    (hip : (projectedTrace S epochOf rho hn).time ip ≤ d) (hs : 0 < s)
    (hz : rho.key (NodeAsChainShape.CanonicalTrace.runProposer rho hn s) ∉ rho.faultyAt d)
    (hhalf : 2 * ((voteK S epochOf rho).committee s ∩
      {x | rho.key x ∉ rho.faultyAt d}ᶜ).ncard < (S.params (pubOf E) hn).committeeSize) :
    ∀ x, rho.key x ∉ rho.faultyAt d → ∀ k < ip, ∀ C CV,
      ¬ AC.OptimisticLockAt (projectedTrace S epochOf rho hn).projAC x k s C CV := by
  let tr := projectedTrace S epochOf rho hn
  let H := fun t => {x | rho.key x ∉ rho.faultyAt t}
  have hac := Dynasty.projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hr := hac.upTo hd
  intro x hx k hki C CV hO
  have hkd := (hac.localRun.time_mono hki.le).trans hip
  obtain ⟨ell, A, hpt, hsl, hsel, _⟩ :=
    (AC.upTo_optimisticLockAt hac.localRun.time_mono).mpr ⟨hkd, hO⟩
  have h34 := AC.optimisticSelect_pass hsel
  rw [hsl] at h34
  change 2 * ((voteK S epochOf rho).committee s ∩ (H d)ᶜ).ncard <
    (S.params (pubOf E) hn).committeeSize at hhalf
  obtain ⟨y, ⟨v, hvp, rfl, _⟩, hy⟩ :
      ∃ y ∈ AC.optimisticVoters (S.params (pubOf E) hn) A ell.frame s C, y ∈ H d := by
    obtain ⟨y, hmem, hnot⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
      (s := (voteK S epochOf rho).committee s ∩ (H d)ᶜ)
      (t := AC.optimisticVoters (S.params (pubOf E) hn) A ell.frame s C) (by omega)
    refine ⟨y, hmem, not_not.mp fun h => hnot ⟨?_, h⟩⟩
    obtain ⟨v, hvp, rfl, _⟩ := hmem
    have hpost := AC.optimisticPoint_pool_postU hr.localRun.toU hx hpt s hvp
    rw [Trace.upTo_state _ x (i := k + 1)
      (fun q hq => (hac.localRun.time_mono (Nat.le_of_lt_succ hq)).trans hkd)] at hpost
    rw [projectedTrace_projAC] at hpost
    exact nativeACTrace_pool_member S epochOf rho hn hv x (k + 1) s v hpost
  obtain ⟨hvs, j, hj, e, ⟨ellv, hcv, hev⟩, rfl⟩ :=
    AC.optimisticPoint_pool_voteU hr.toU hx hpt hvp hy
  have hcv' := ((Trace.upTo_callAt _).mp hcv).2
  have hev' : AC.CastAt tr.projAC e.msg.val j ellv e := ⟨hcv', hev⟩
  have hjd := (hac.localRun.time_mono hj).trans hkd
  have hafter := projectedTrace_proposal_cut_lt S epochOf rho hn hv hcol hcp hp htp hs
    (hac.localRun.antitone hjd hy) (hac.localRun.antitone hjd hz) hev' hvs
  omega

/-- A native cast's head is an actual held block with a prior receipt, unless
it is genesis. The signer is only required honest at its actual cast clock. -/
theorem projectedTrace_cast_head_receipt
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {x : Fin (Fintype.card V)} {i : Nat}
    (hx : rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hc : AC.CastAt (projectedTrace S epochOf rho hn).projAC x i ell e) :
    ∃ B ∈ ell.frame.tree, B.root = e.msg.head ∧
      (B.root = (S.params (pubOf E) hn).genesisRoot ∨
        ∃ k ≤ i, (projectedTrace S epochOf rho hn).projAC.AcceptAt x k B) := by
  let tr := projectedTrace S epochOf rho hn
  have hac := Dynasty.projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hr := hac.upTo (hac.localRun.time_nonneg i)
  have hc' := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hPhi := (AC.frameIn_of_callAt hr.localRun hx hc'.1).1
  obtain ⟨B, hB, hBr, _⟩ := AC.castAt_head_anc hr.localRun hx hc'
    (C := ell.frame.F) (Or.inr rfl)
    (fun L hL => AC.compatible_F hPhi hL.1) .refl
  refine ⟨B, hB, hBr, ?_⟩
  by_cases hg : B.root = (S.params (pubOf E) hn).genesisRoot
  · exact Or.inl hg
  · right
    have hheld : B ∈ ((nativeTrace S epochOf rho hn).state x i).fg.tree := by
      rw [nativeACTrace_frame_eq S epochOf rho hn
        (by simpa only [← projectedTrace_projAC] using hc.1)] at hB
      exact hB.1
    obtain ⟨k, hki, hk⟩ := nativeTrace_held_origin S epochOf rho hn x i hheld hg
    have hk' := (projectedTrace_callAt S epochOf rho hn _ _ _).mpr hk
    exact ⟨k + 1, hki, (projected_accept_ac_next S epochOf rho hn hk').1⟩

/-- A deadline cast supplies the early historical head receipt needed by the
proposal-held service. The receipt is earlier than the strict two-delay cut. -/
theorem projectedTrace_vote_head_early_receipt
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {x : Fin (Fintype.card V)} {i m : Nat}
    (hx : rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hc : AC.CastAt (projectedTrace S epochOf rho hn).projAC x i ell e)
    (hes : e.msg.slot = m) :
    ∃ B ∈ ell.frame.tree, B.root = e.msg.head ∧
      (B.root = (S.params (pubOf E) hn).genesisRoot ∨
        ∃ k ≤ i, rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k) ∧
          (projectedTrace S epochOf rho hn).projAC.AcceptAt x k B ∧
          (projectedTrace S epochOf rho hn).time k <
            (S.params (pubOf E) hn).ts m + 2 * (S.params (pubOf E) hn).Δ) := by
  have hac := Dynasty.projectedTrace_acRun S epochOf rho hn hv rfl hcol
  obtain ⟨B, hB, hBr, hg | ⟨k, hki, hk⟩⟩ :=
    projectedTrace_cast_head_receipt S epochOf rho hn hv hcol hx hc
  · exact ⟨B, hB, hBr, Or.inl hg⟩
  · have hr := hac.upTo (hac.localRun.time_nonneg i)
    have hc' := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
    have hslot := (AC.castAt_specU hr.localRun.toU hx hc').2.1
    have hit := AC.vote_time_leU hr.localRun.toU hx ⟨ell, hc'⟩
    change (projectedTrace S epochOf rho hn).time i ≤ _ at hit
    rw [← hslot, hes] at hit
    have hkt := hac.localRun.time_mono hki
    change (projectedTrace S epochOf rho hn).time k ≤ (projectedTrace S epochOf rho
        hn).time i at hkt
    have hΔ := (S.params (pubOf E) hn).toParams.hΔ
    exact ⟨B, hB, hBr, Or.inr ⟨k, hki, hac.localRun.antitone hkt hx, hk, by linarith⟩⟩

/-- Every actual historically honest vote supplies an early release and an
actual historical head receipt. No viability of the signed head is assumed. -/
theorem projectedTrace_historical_vote_service_source
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {x : Fin (Fintype.card V)} {j m : Nat}
    (hx : rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j))
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hvote : AC.VoteAt (projectedTrace S epochOf rho hn).projAC x j e) (hes : e.msg.slot = m) :
    (projectedTrace S epochOf rho hn).projAC.SendOrAdmit x j e.msg ∧
      (S.params (pubOf E) hn).ts m ≤ (projectedTrace S epochOf rho hn).time j ∧
      (projectedTrace S epochOf rho hn).time j <
        (S.params (pubOf E) hn).ts m + 2 * (S.params (pubOf E) hn).Δ ∧
      ∃ B ∈ (projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {x | rho.key x ∉ rho.faultyAt t}), B.root = e.msg.head ∧
        (B.root = (S.params (pubOf E) hn).genesisRoot ∨
          ∃ k ≤ j, rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k) ∧
            (projectedTrace S epochOf rho hn).projAC.AcceptAt x k B ∧
            (projectedTrace S epochOf rho hn).time k <
              (S.params (pubOf E) hn).ts m + 2 * (S.params (pubOf E) hn).Δ) := by
  have hac := Dynasty.projectedTrace_acRun S epochOf rho hn hv rfl hcol
  obtain ⟨ell, hc, he⟩ := hvote
  have hr := hac.upTo (hac.localRun.time_nonneg j)
  have hc' := AC.upTo_castAt.mpr ⟨le_rfl, hc, he⟩
  have hslot := (AC.castAt_specU hr.localRun.toU hx hc').2.1
  change e.msg.slot = (S.params (pubOf E) hn).slot
    ((projectedTrace S epochOf rho hn).time j) at hslot
  have htime := AC.vote_time_leU hr.localRun.toU hx ⟨ell, hc'⟩
  change (projectedTrace S epochOf rho hn).time j ≤ (S.params (pubOf E) hn).ts
    ((S.params (pubOf E) hn).slot ((projectedTrace S epochOf rho hn).time j)) +
      (S.params (pubOf E) hn).Δ at htime
  rw [← hslot, hes] at htime
  have hlo : (S.params (pubOf E) hn).ts m ≤ (projectedTrace S epochOf rho hn).time j :=
    (AC.ts_le_iff_le_slot _ (hac.localRun.time_nonneg j) (m : Int)).mpr (by
      change (m : Int) ≤ ((S.params (pubOf E) hn).slot
        ((projectedTrace S epochOf rho hn).time j) : Int)
      rw [← hslot, hes])
  obtain ⟨B, hB, hBr, hsource⟩ :=
    projectedTrace_vote_head_early_receipt S epochOf rho hn hv hcol hx ⟨hc, he⟩ hes
  have hBU := (AC.frameIn_of_callAt hr.localRun hx hc'.1).2 hB
  exact ⟨⟨ell, hc, Or.inl ⟨e, he, rfl⟩⟩, hlo,
    by linarith only [htime, (S.params (pubOf E) hn).toParams.hΔ], B, hBU, hBr, hsource⟩

/-- Native catch-up retains the historical block universe at the actual AC
reader, rather than replacing it with the reader's static honest prefix. -/
theorem projectedTrace_historical_ac_catch
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {g : Time} (hnet : rho.log.PSync rho.point g)
    (hboot : ∀ v t, max g 0 ≤ t → t ≤ rho.horizon →
      t ≤ max g 0 + E.ΔAC - 1 → v ∉ rho.faultyAt t → E.awake v t = true)
    {x y : Fin (Fintype.card V)} {i j : Nat}
    {B : Blk (S.params (pubOf E) hn)}
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hx : rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    (hi : (projectedTrace S epochOf rho hn).projAC.AcceptAt x i B)
    (hit : (projectedTrace S epochOf rho hn).time i < AC.gbar g)
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j))
    (hj : (projectedTrace S epochOf rho hn).projAC.CallAt y j ell)
    (hjt : AC.gbar g + 2 * (S.params (pubOf E) hn).Δ ≤
      (projectedTrace S epochOf rho hn).time j)
    (hF : Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {x | rho.key x ∉ rho.faultyAt t})) ell.frame.F B) :
    ∃ k ≤ j, (projectedTrace S epochOf rho hn).projAC.AcceptAt y k B ∧
      (projectedTrace S epochOf rho hn).time k < AC.gbar g + 2 * (S.params (pubOf E) hn).Δ := by
  let tr := projectedTrace S epochOf rho hn
  let H := fun t => {x | rho.key x ∉ rho.faultyAt t}
  have hr := Dynasty.projectedTrace_acRun S epochOf rho hn hv rfl hcol
  apply acCatchAt_of_trace hr.localRun.antitone hr.localRun.time_mono
    (hc := projectedTrace_catchRun S epochOf rho hn hv hcol hnet hboot)
    (hx := hx) (hi := hi) (hit := hit) (hy := hy) (hj := hj) (hjt := hjt) (hF := hF)
  · intro y i j hy hij
    have h := nativeTrace_finalized_anc S epochOf rho hn y hij
    rw [projectedTrace_state, projectedTrace_state, project_eq, project_eq]
    apply h.mono
    exact nativeTrace_tree_in_honestBlocksAt S epochOf rho hn hv tr
      (funext (projectedTrace_time S epochOf rho hn))
      (fun y k => by rw [projectedTrace_state, project_eq]) H y j
      (by simpa only [tr, projectedTrace_time] using hy)
  · intro y i ell B hy hc hb
    obtain ⟨q, hq, hac⟩ := nativeTrace_block_prev S epochOf rho hn
      ((nativeACTrace_callAt S epochOf rho hn _ _ _).mp
        (by simpa only [tr, projectedTrace_projAC] using Compose.projAC_callAt.mpr hc)) hb
    have hac' : tr.AcceptAt y q B := (projectedTrace_callAt S epochOf rho hn _ _ _).mpr hac
    have ht := (projectedTrace_acceptance_nativeAC_next S epochOf rho hn hac').2
    refine ⟨q, hq, hac', ?_⟩
    simpa only [tr, hq, nativeACTrace_time_eq, projectedTrace_time] using ht.symm
  · intro y i B hy hac
    obtain ⟨ell, hc, hb⟩ := (projectedTrace_acceptance_nativeAC_next S epochOf rho hn hac).1
    refine ⟨ell, Compose.projAC_callAt.mp ?_, hb, ?_⟩
    · simpa only [tr, projectedTrace_projAC] using hc
    · have ht := (projectedTrace_acceptance_nativeAC_next S epochOf rho hn hac).2
      simpa only [tr, nativeACTrace_time_eq, projectedTrace_time] using ht
  · intro y i ell hy hc
    rw [projectedTrace_projAC] at hc
    rw [nativeACTrace_frame_eq S epochOf rho hn hc, projectedTrace_state, project_eq]
    rfl

/-- A historically honest early vote and its actual head receipt reach a
successful native proposal. The proposal's execution supplies its own restart
bound; no global restart assumption is needed for this delivery service. -/
theorem projectedTrace_heldAtProposal_of_historical_vote
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {g : Time} (hnet : rho.log.PSync rho.point g)
    (hboot : ∀ v t, max g 0 ≤ t → t ≤ rho.horizon →
      t ≤ max g 0 + E.ΔAC - 1 → v ∉ rho.faultyAt t → E.awake v t = true)
    {m : Nat} (hg : AC.gbar g ≤ (S.params (pubOf E) hn).ts m)
    (hhor : (S.params (pubOf E) hn).ts m + 2 * (S.params (pubOf E) hn).Δ ≤ rho.horizon)
    {y x : Fin (Fintype.card V)} {i k : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (projectedTrace S epochOf rho hn).projAC.CallAt y i ell)
    (hcall : ell.call = .proposal)
    (hti : (projectedTrace S epochOf rho hn).time i = (S.params (pubOf E) hn).ts (m + 1 : Nat))
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)}
    (hd : (AC.acProposal (S.params (pubOf E) hn)
      ((projectedTrace S epochOf rho hn).projAC.state y i) ell.frame
      ((projectedTrace S epochOf rho hn).time i)).2 = some (d, pay))
    {v : AC.Vote (Fintype.card V)} (hvs : v.slot = m)
    (hx : rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    (hmsg : (projectedTrace S epochOf rho hn).projAC.SendOrAdmit x k v)
    (hlo : (S.params (pubOf E) hn).ts m ≤ (projectedTrace S epochOf rho hn).time k)
    (hhi : (projectedTrace S epochOf rho hn).time k <
      (S.params (pubOf E) hn).ts m + 2 * (S.params (pubOf E) hn).Δ)
    {B : Blk (S.params (pubOf E) hn)}
    (hBU : B ∈ (projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {x | rho.key x ∉ rho.faultyAt t}))
    (hBr : B.root = v.head)
    (hFB : Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {x | rho.key x ∉ rho.faultyAt t})) ell.frame.F B)
    (hsource : B.root = (S.params (pubOf E) hn).genesisRoot ∨
      ∃ w q, rho.key w ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time q) ∧
        (projectedTrace S epochOf rho hn).projAC.AcceptAt w q B ∧
        (projectedTrace S epochOf rho hn).time q <
          (S.params (pubOf E) hn).ts m + 2 * (S.params (pubOf E) hn).Δ) :
    AC.HeldAtProposal ((projectedTrace S epochOf rho hn).projAC.state y i) ell.frame m v := by
  have hac := Dynasty.projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hs := nativeACTrace_syncACAt S epochOf rho hn hv hcol hnet
  rw [← projectedTrace_projAC] at hs
  apply Healing.Growing.UnanimousStep.proposal_held_of_service_atWith hac
    (hsync := ?_) (hcatch := ?_) hg hy hc hcall hti hd hvs hx hmsg hlo hhi hBU hBr hFB hsource
  · constructor
    · intro x i v hx hi hgi hit y j ell hy hj hdl
      exact hs.1 x i v hx hi hgi (hit.trans hhor) y j ell hy hj hdl
    · intro x i B hx hi hgi hit y j ell hy hj hdl hF
      exact hs.2 x i B hx hi hgi (hit.trans hhor) y j ell hy hj hdl hF
  · intro w q B hw hq hqt y i ell hy hc ht hF
    exact projectedTrace_historical_ac_catch S epochOf rho hn hv hcol hnet hboot
      hw hq hqt hy hc ht hF

/-- Actual votes are held at a successful proposal whenever its finalized
head precedes their signed head in the historical block universe. -/
theorem projectedTrace_heldAtProposal_of_vote
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {g : Time} (hnet : rho.log.PSync rho.point g)
    (hboot : ∀ v t, max g 0 ≤ t → t ≤ rho.horizon →
      t ≤ max g 0 + E.ΔAC - 1 → v ∉ rho.faultyAt t → E.awake v t = true)
    {m : Nat} (hg : AC.gbar g ≤ (S.params (pubOf E) hn).ts m)
    (hhor : (S.params (pubOf E) hn).ts m + 2 * (S.params (pubOf E) hn).Δ ≤ rho.horizon)
    {y : Fin (Fintype.card V)} {i : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (projectedTrace S epochOf rho hn).projAC.CallAt y i ell)
    (hcall : ell.call = .proposal)
    (hti : (projectedTrace S epochOf rho hn).time i = (S.params (pubOf E) hn).ts (m + 1 : Nat))
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)}
    (hd : (AC.acProposal (S.params (pubOf E) hn)
      ((projectedTrace S epochOf rho hn).projAC.state y i) ell.frame
      ((projectedTrace S epochOf rho hn).time i)).2 = some (d, pay)) :
    ∀ x, rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i) → ∀ j e,
      AC.VoteAt (projectedTrace S epochOf rho hn).projAC x j e →
      (projectedTrace S epochOf rho hn).time j ≤ (projectedTrace S epochOf rho hn).time i →
      e.msg.slot = m → ∀ head ∈ (projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {x | rho.key x ∉ rho.faultyAt t}), head.root = e.msg.head →
        Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {x | rho.key x ∉ rho.faultyAt t})) ell.frame.F head →
        AC.HeldAtProposal ((projectedTrace S epochOf rho hn).projAC.state y
            i) ell.frame m e.msg := by
  intro x hx j e hvote hji hes head hhead hroot hanc
  have hac := Dynasty.projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hxj := hac.localRun.antitone hji hx
  obtain ⟨hmsg, hlo, hhi, B, hBU, hBr, hsource⟩ :=
    projectedTrace_historical_vote_service_source S epochOf rho hn hv hcol hxj hvote hes
  obtain rfl : B = head := hac.localRun.coherent.1 hBU hhead (hBr.trans hroot.symm)
  exact projectedTrace_heldAtProposal_of_historical_vote S epochOf rho hn hv hcol hnet hboot
    hg hhor hy hc hcall hti hd hes hxj hmsg hlo hhi hBU hBr hanc
    (hsource.imp_right fun ⟨q, _, hq, ha, ht⟩ => ⟨x, q, hq, ha, ht⟩)

/-- Selected pools, including intermediate optimistic-check pools, are committee
members of their slot. -/
theorem projectedTrace_committeePAt (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision) :
    AC.CommitteePAt (voteK S epochOf rho) (projectedTrace S epochOf rho hn).projAC
      (fun t => {y | rho.key y ∉ rho.faultyAt t}) := by
  have hac := Dynasty.projectedTrace_acRun S epochOf rho hn hv rfl hcol
  rw [projectedTrace_projAC]
  refine ⟨?_, ?_⟩
  · intro t y hy i hb s v hp
    exact nativeACTrace_pool_member S epochOf rho hn hv y i s v hp
  · intro y i ell A hy hp s v hvp
    have hr := hac.localRun
    rw [projectedTrace_projAC] at hr
    have hr' := hr.upTo (hr.time_nonneg i)
    have hp' := (AC.upTo_optimisticPoint hr.time_mono).mpr ⟨le_rfl, hp⟩
    have hpost := AC.optimisticPoint_pool_postU hr'.toU hy hp' s hvp
    rw [Trace.upTo_state _ y (i := i + 1)
      (fun k hk => hr.time_mono (Nat.le_of_lt_succ hk))] at hpost
    exact nativeACTrace_pool_member S epochOf rho hn hv y (i + 1) s v hpost

/-- At an honest warm proposal call, the receiving vote majority, committee pools
and holding of votes above the proposal's finalized tip are all native. -/
theorem projectedTrace_proposal_receiving_services
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {g hi : Time} (hnet : rho.log.PSync rho.point g) (hb : hi ≤ rho.horizon)
    (hboot : ∀ v t, max g 0 ≤ t → t ≤ rho.horizon →
      t ≤ max g 0 + E.ΔAC - 1 → v ∉ rho.faultyAt t → E.awake v t = true)
    (hawake : ∀ y t, rho.key y ∉ rho.faultyAt t → AC.gbar g ≤ t → t ≤ hi →
      (projectedTrace S epochOf rho hn).awake y t)
    (hf : ∀ t, 0 ≤ t → t ≤ hi →
      3 * ({y | rho.key y ∉ rho.faultyAt t}ᶜ : Set (Fin (Fintype.card V))).ncard ≤
        Fintype.card V - 1)
    (hcs : ∀ t, 0 ≤ t → t ≤ hi → ∀ r : Nat,
      AC.gbar g ≤ (S.params (pubOf E) hn).ts r → (S.params (pubOf E) hn).ts r ≤ t →
      2 * ((voteK S epochOf rho).committee r ∩ {y | rho.key y ∉ rho.faultyAt t}ᶜ).ncard <
        (S.params (pubOf E) hn).committeeSize)
    (hnr : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).projAC.RestartAt y j →
      (projectedTrace S epochOf rho hn).time j ≤ hi →
      (projectedTrace S epochOf rho hn).time j ≤ AC.gbar g)
    {m : Nat} (hgm : AC.gbar g + 4 * (S.params (pubOf E) hn).Δ ≤ (S.params (pubOf E) hn).ts m)
    {y : Fin (Fintype.card V)} {i : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (projectedTrace S epochOf rho hn).projAC.CallAt y i ell) (hcall : ell.call = .proposal)
    (hti : (projectedTrace S epochOf rho hn).time i = (S.params (pubOf E) hn).ts (m + 1 : Nat))
    (hib : (projectedTrace S epochOf rho hn).time i ≤ hi) :
    (S.params (pubOf E) hn).committeeSize ≤
      2 * {x | rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i) ∧ ∃ j e,
        AC.VoteAt ((projectedTrace S epochOf rho hn).projAC.upTo
          ((projectedTrace S epochOf rho hn).time i)) x j e ∧ e.msg.slot = m}.ncard ∧
    (∀ v ∈ ((projectedTrace S epochOf rho hn).projAC.state y i).pool m,
      v.val ∈ (voteK S epochOf rho).committee m) ∧
    (∀ d pay,
      (AC.acProposal (S.params (pubOf E) hn) ((projectedTrace S epochOf rho hn).projAC.state y i)
        ell.frame ((projectedTrace S epochOf rho hn).time i)).2 = some (d, pay) →
      ∀ x, rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i) → ∀ j e,
      AC.VoteAt (projectedTrace S epochOf rho hn).projAC x j e →
      (projectedTrace S epochOf rho hn).time j ≤ (projectedTrace S epochOf rho hn).time i →
      e.msg.slot = m →
      ∀ head ∈ (projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {x | rho.key x ∉ rho.faultyAt t}), head.root = e.msg.head →
      Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {x | rho.key x ∉ rho.faultyAt t})) ell.frame.F head →
      AC.HeldAtProposal ((projectedTrace S epochOf rho hn).projAC.state y
          i) ell.frame m e.msg) := by
  let sp := S.params (pubOf E) hn
  let tr := projectedTrace S epochOf rho hn
  let H := fun t => {y | rho.key y ∉ rho.faultyAt t}
  have hac := Dynasty.projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hsize := voteK_ncard S epochOf rho hn hv
  have hΔ := sp.toParams.hΔ
  have ht0 : 0 ≤ tr.time i := hac.localRun.time_nonneg i
  have hnext := AC.ts_succ m (sp := sp)
  have hhalf := hcs _ ht0 hib m (by linarith) (by change tr.time i = _ at hti; rw [hti]; linarith)
  have hbatch' := projectedTrace_warm_vote_batch S epochOf rho hn hv hcol hnet hb hboot hawake hf
    hcs hnr hgm (by change tr.time i = _ at hti; rw [hti]; linarith) hib
  refine ⟨?_, ?_, ?_⟩
  · have hsub : (voteK S epochOf rho).committee m ∩ H (tr.time i) ⊆
        {z | z ∈ H (tr.time i) ∧ ∃ j e,
          AC.VoteAt (tr.projAC.upTo (tr.time i)) z j e ∧ e.msg.slot = m} := by
      intro z hz
      obtain ⟨j, e, hvote, hes, htj⟩ := hbatch' z hz
      exact ⟨hz.2, j, e, AC.upTo_voteAt.mpr ⟨by
        change tr.time j ≤ tr.time i
        change tr.time i = _ at hti
        rw [hti]; linarith, hvote⟩, hes⟩
    have hle := Set.ncard_le_ncard hsub
    have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard
      ((voteK S epochOf rho).committee m) (H (tr.time i)) (Set.toFinite _)
    rw [hsize m, Set.sdiff_eq_compl_inter, Set.inter_comm _ ((voteK S epochOf rho).committee m)]
      at hsplit
    change ((voteK S epochOf rho).committee m ∩ H (tr.time i)).ncard +
      ((voteK S epochOf rho).committee m ∩ (H (tr.time i))ᶜ).ncard = sp.committeeSize at hsplit
    change sp.committeeSize ≤ 2 *
      {z | z ∈ H (tr.time i) ∧ ∃ j e,
        AC.VoteAt (tr.projAC.upTo (tr.time i)) z j e ∧ e.msg.slot = m}.ncard
    change 2 * ((voteK S epochOf rho).committee m ∩ (H (tr.time i))ᶜ).ncard <
      sp.committeeSize at hhalf
    omega
  · exact (projectedTrace_committeePAt S epochOf rho hn hv hcol).1 (tr.time i) y hy i
      (fun k hk => hac.localRun.time_mono hk.le) m
  · intro d pay hd
    have hlimit : sp.ts m + 2 * sp.Δ ≤ rho.horizon := by
      change tr.time i = _ at hti
      have : sp.ts m + 2 * sp.Δ ≤ tr.time i := by rw [hti]; linarith
      exact (this.trans hib).trans hb
    exact projectedTrace_heldAtProposal_of_vote S epochOf rho hn hv hcol hnet hboot
      (by linarith) hlimit hy hc hcall hti hd

/-- Native receiving services propagate a supplied first vote batch and early
viable witness. All window and counted budgets use the same receiving horizon. -/
theorem projectedTrace_later_heads_of_early_call
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {g hi : Time} (hnet : rho.log.PSync rho.point g) (hb : hi ≤ rho.horizon)
    (hboot : ∀ v t, max g 0 ≤ t → t ≤ rho.horizon →
      t ≤ max g 0 + E.ΔAC - 1 → v ∉ rho.faultyAt t → E.awake v t = true)
    (hawake : ∀ y t, rho.key y ∉ rho.faultyAt t → AC.gbar g ≤ t → t ≤ hi →
      (projectedTrace S epochOf rho hn).awake y t)
    (hf : ∀ t, 0 ≤ t → t ≤ hi →
      3 * ({y | rho.key y ∉ rho.faultyAt t}ᶜ : Set (Fin (Fintype.card V))).ncard ≤
        Fintype.card V - 1)
    (hcs : ∀ t, 0 ≤ t → t ≤ hi → ∀ r : Nat,
      AC.gbar g ≤ (S.params (pubOf E) hn).ts r → (S.params (pubOf E) hn).ts r ≤ t →
      2 * ((voteK S epochOf rho).committee r ∩ {y | rho.key y ∉ rho.faultyAt t}ᶜ).ncard <
        (S.params (pubOf E) hn).committeeSize)
    (hnr : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).projAC.RestartAt y j →
      (projectedTrace S epochOf rho hn).time j ≤ hi →
      (projectedTrace S epochOf rho hn).time j ≤ AC.gbar g)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S epochOf rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}))
    (crossing : Generic.SelectedCrossingFacts facts)
    {law : OnBlockLaw (S.params (pubOf E) hn).toParams (AC.Payload (Fintype.card V))}
    {labels : RunTrace.EventLabels (goldilocksNode (S.params (pubOf E) hn))} {ini}
    {ownOrigin : Fin (Fintype.card V) → Nat → Blk (S.params (pubOf E) hn) → Prop}
    (hrun : Growing.GoldilocksRunWith law labels
      (NodeAsChainShape.CanonicalTrace.runProposer rho hn)
      (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}) (projectedTrace S epochOf rho hn) ini ownOrigin)
    (hinput : ∀ v j src a, rho.key v ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).CallAt v j (.fg (.attest src (some a))) →
      let σ := ((projectedTrace S epochOf rho hn).state v j).fg.σ
        (((projectedTrace S epochOf rho hn).state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    {lo : Time} {M s N : Nat} {top : Prop} {J : Blk (S.params (pubOf E) hn)}
    (hframe : Generic.FrameWindow (projectedTrace S epochOf rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}) lo hi M top J)
    (geometry : Generic.HeldStoreGeometry hi (projectedTrace S epochOf rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}))
    (hhorizon : ∀ horizon ∈ (projectedTrace S epochOf rho hn).observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      lo ≤ (projectedTrace S epochOf rho hn).time j → (projectedTrace S epochOf rho
          hn).time j ≤ hi →
      ∀ cfg Q root k, facts.Counted y j cfg Q root k → facts.LiveBudget cfg hi)
    (hg : AC.gbar g + 4 * (S.params (pubOf E) hn).Δ ≤ (S.params (pubOf E) hn).ts s)
    (hN : (S.params (pubOf E) hn).ts N ≤ hi)
    (hlo : lo ≤ (S.params (pubOf E) hn).ts (s + 1 : Nat))
    {X Q : Blk (S.params (pubOf E) hn)}
    (hXQ : Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {y | rho.key y ∉ rho.faultyAt t})) X Q)
    {w : Fin (Fintype.card V)} {a : Nat}
    (hw : rho.key w ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time a))
    (halo : lo ≤ (projectedTrace S epochOf rho hn).time a)
    (hahi : (projectedTrace S epochOf rho hn).time a ≤ hi)
    {ellw : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (ha : (projectedTrace S epochOf rho hn).projAC.CallAt w a ellw)
    (hat : (projectedTrace S epochOf rho hn).time a <
      (S.params (pubOf E) hn).ts s + 2 * (S.params (pubOf E) hn).Δ)
    (hvi : Q ∈ ellw.frame.viableHeads)
    (hbase : ∀ y i e, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i) →
      AC.VoteAt (projectedTrace S epochOf rho hn).projAC y i e →
      (projectedTrace S epochOf rho hn).time i ≤ hi → e.msg.slot = s + 1 →
      AC.VoteExtends ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {y | rho.key y ∉ rho.faultyAt t})) e.msg X) :
    ∀ r, s + 1 ≤ r → r ≤ N →
      (∀ y i e, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i) →
        AC.VoteAt (projectedTrace S epochOf rho hn).projAC y i e →
        (projectedTrace S epochOf rho hn).time i ≤ hi → e.msg.slot = r →
        AC.VoteExtends ((projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {y | rho.key y ∉ rho.faultyAt t})) e.msg X) ∧
      (s + 2 ≤ r → ∀ y i ell,
        rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i) →
        (projectedTrace S epochOf rho hn).projAC.CallAt y i ell → ell.call = .proposal →
        (projectedTrace S epochOf rho hn).time i = (S.params (pubOf E) hn).ts r →
        (projectedTrace S epochOf rho hn).time i ≤ hi → ∀ d pay,
        (AC.acProposal (S.params (pubOf E) hn) ((projectedTrace S epochOf rho hn).projAC.state y i)
          ell.frame ((projectedTrace S epochOf rho hn).time i)).2 = some (d, pay) →
          Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
            (fun t => {y | rho.key y ∉ rho.faultyAt t})) X d.head) := by
  let sp := S.params (pubOf E) hn
  let tr := projectedTrace S epochOf rho hn
  let H := fun t => {y | rho.key y ∉ rho.faultyAt t}
  have hac := Dynasty.projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hPK := projectedTrace_committeePAt S epochOf rho hn hv hcol
  have hTK := projectedTrace_committeeT S epochOf rho hn hv hcol
  have hsize := voteK_ncard S epochOf rho hn hv
  have hΔ := sp.toParams.hΔ
  have hs := nativeACTrace_syncACAt S epochOf rho hn hv hcol hnet
  rw [← projectedTrace_projAC] at hs
  have hsync : ∀ m : Nat, s + 1 ≤ m → m + 1 ≤ N →
      SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H)
        g (sp.ts m + 2 * sp.Δ) tr.projAC := by
    intro m _ hmN
    have hmn := (AC.ts_le_iff sp).mpr (show (m + 1 : Nat) ≤ (N : Int) by exact_mod_cast hmN)
    have hlimit : sp.ts m + 2 * sp.Δ ≤ rho.horizon := by
      rw [AC.ts_succ] at hmn
      exact (by linarith : sp.ts m + 2 * sp.Δ ≤ hi).trans hb
    constructor
    · intro x i v hx hi hgi hit y j ell hy hj hdl
      exact hs.1 x i v hx hi hgi (hit.trans hlimit) y j ell hy hj hdl
    · intro x i B hx hi hgi hit y j ell hy hj hdl hF
      exact hs.2 x i B hx hi hgi (hit.trans hlimit) y j ell hy hj hdl hF
  have hbatch := fun {m c} => projectedTrace_warm_vote_batch S epochOf rho hn hv hcol hnet hb
    hboot hawake hf hcs hnr (m := m) (c := c)
  have hfault := fun {m t} =>
    projectedTrace_warm_faultBoundK S epochOf rho hn hv hcol hawake hnr (m := m) (t := t)
  apply Dynasty.later_heads_of_early_call S epochOf rho hn hv facts crossing hrun hac
    hPK hTK hsize hinput hframe geometry hhorizon hbudget hsync
    (fun _ _ _ hw hac ht _ _ _ hy hc hti hF =>
      projectedTrace_historical_ac_catch S epochOf rho hn hv hcol hnet hboot
        hw hac ht hy hc hti hF)
    (by linarith) hlo hXQ hw halo hahi ha hat hvi hbase
  · intro m hsm _ y i ell e hy hc he hib
    have hr := hac.upTo (hac.localRun.time_nonneg i)
    have hslot := (AC.castAt_specU hr.localRun.toU hy
      (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)).2.1.symm.trans he
    change sp.slot (tr.time i) = m + 1 at hslot
    have ht0 : 0 ≤ tr.time i := hac.localRun.time_nonneg i
    have hstart : sp.ts (m + 1 : Nat) ≤ tr.time i :=
      (AC.ts_le_iff_le_slot sp ht0 (m + 1 : Nat)).mpr (by omega)
    have hsm' := (AC.ts_le_iff sp).mpr (show (s : Int) ≤ m by omega)
    have hgm : AC.gbar g + 4 * sp.Δ ≤ sp.ts m := hg.trans hsm'
    have hnext := AC.ts_succ m (sp := sp)
    have hprev : AC.gbar g ≤ sp.ts ((sp.slot (tr.time i) : Int) - 1) := by
      rw [hslot, show ((m + 1 : Nat) : Int) - 1 = m by omega]
      linarith
    refine ⟨hbatch hgm (by linarith) hib,
      hfault hib hprev (by linarith) (hcs _ ht0 hib m (by linarith) (by linarith)),
      hcs _ ht0 hib (m + 1) (by linarith) hstart⟩
  · intro m hsm hmN y i ell hy hc hcall hti hib
    have ht0 : 0 ≤ tr.time i := hac.localRun.time_nonneg i
    have hsm' := (AC.ts_le_iff sp).mpr (show (s : Int) ≤ m by omega)
    have hgm : AC.gbar g + 4 * sp.Δ ≤ sp.ts m := hg.trans hsm'
    have hnext := AC.ts_succ m (sp := sp)
    refine ⟨?_, projectedTrace_proposal_receiving_services S epochOf rho hn hv hcol hnet hb hboot
      hawake hf hcs hnr hgm hy hc hcall hti hib⟩
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact hcs _ ht0 hib r (by linarith) (by rw [hti]; linarith)
    · have heq : r = m + 1 := Finset.mem_singleton.mp hr
      subst r
      exact hcs _ ht0 hib (m + 1) (by rw [hnext]; linarith) hti.ge

end Consensus.Goldilocks.Dynasty.Simulation
end
