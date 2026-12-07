module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativePrefix
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.ProposalCore
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.DrivenProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.HeadLock
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.UnanimousStep
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.CatchProjection
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

/-- A native cast's head is an actual held block with a prior receipt, unless
it is genesis. The signer is only required honest at its actual cast clock. -/
theorem projectedTrace_cast_head_receipt
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {x : Fin (Fintype.card V)} {i : Nat}
    (hx : rho.key x ∉ rho.faultyAt ((projectedTrace S P rho hn).time i))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hc : AC.CastAt (projectedTrace S P rho hn).projAC x i ell e) :
    ∃ B ∈ ell.frame.tree, B.root = e.msg.head ∧
      (B.root = (S.params (pubOf E) hn).genesisRoot ∨
        ∃ k ≤ i, (projectedTrace S P rho hn).projAC.AcceptAt x k B) := by
  let tr := projectedTrace S P rho hn
  have hac := Dynasty.projectedTrace_acRun S P rho hn hv rfl hcol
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
    have hheld : B ∈ ((nativeTrace S P rho hn).state x i).fg.tree := by
      rw [nativeACTrace_frame_eq S P rho hn
        (by simpa only [← projectedTrace_projAC] using hc.1)] at hB
      exact hB.1
    obtain ⟨k, hki, hk⟩ := nativeTrace_held_origin S P rho hn x i hheld hg
    have hk' := (projectedTrace_callAt S P rho hn _ _ _).mpr hk
    exact ⟨k + 1, hki, (projected_accept_ac_next S P rho hn hk').1⟩

/-- A deadline cast supplies the early historical head receipt needed by the
proposal-held service. The receipt is earlier than the strict two-delay cut. -/
theorem projectedTrace_vote_head_early_receipt
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {x : Fin (Fintype.card V)} {i m : Nat}
    (hx : rho.key x ∉ rho.faultyAt ((projectedTrace S P rho hn).time i))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hc : AC.CastAt (projectedTrace S P rho hn).projAC x i ell e)
    (hes : e.msg.slot = m) :
    ∃ B ∈ ell.frame.tree, B.root = e.msg.head ∧
      (B.root = (S.params (pubOf E) hn).genesisRoot ∨
        ∃ k ≤ i, rho.key x ∉ rho.faultyAt ((projectedTrace S P rho hn).time k) ∧
          (projectedTrace S P rho hn).projAC.AcceptAt x k B ∧
          (projectedTrace S P rho hn).time k <
            (S.params (pubOf E) hn).ts m + 2 * (S.params (pubOf E) hn).Δ) := by
  have hac := Dynasty.projectedTrace_acRun S P rho hn hv rfl hcol
  obtain ⟨B, hB, hBr, hg | ⟨k, hki, hk⟩⟩ :=
    projectedTrace_cast_head_receipt S P rho hn hv hcol hx hc
  · exact ⟨B, hB, hBr, Or.inl hg⟩
  · have hr := hac.upTo (hac.localRun.time_nonneg i)
    have hc' := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
    have hslot := (AC.castAt_specU hr.localRun.toU hx hc').2.1
    have hit := AC.vote_time_leU hr.localRun.toU hx ⟨ell, hc'⟩
    change (projectedTrace S P rho hn).time i ≤ _ at hit
    rw [← hslot, hes] at hit
    have hkt := hac.localRun.time_mono hki
    change (projectedTrace S P rho hn).time k ≤ (projectedTrace S P rho hn).time i at hkt
    have hΔ := (S.params (pubOf E) hn).toParams.hΔ
    exact ⟨B, hB, hBr, Or.inr ⟨k, hki, hac.localRun.antitone hkt hx, hk, by linarith⟩⟩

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
    (hx : rho.key x ∉ rho.faultyAt ((projectedTrace S P rho hn).time i))
    (hi : (projectedTrace S P rho hn).projAC.AcceptAt x i B)
    (hit : (projectedTrace S P rho hn).time i < AC.gbar g)
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time j))
    (hj : (projectedTrace S P rho hn).projAC.CallAt y j ell)
    (hjt : AC.gbar g + 2 * (S.params (pubOf E) hn).Δ ≤
      (projectedTrace S P rho hn).time j)
    (hF : Anc ((projectedTrace S P rho hn).HonestBlocksAt
      (fun t => {x | rho.key x ∉ rho.faultyAt t})) ell.frame.F B) :
    ∃ k ≤ j, (projectedTrace S P rho hn).projAC.AcceptAt y k B ∧
      (projectedTrace S P rho hn).time k < AC.gbar g + 2 * (S.params (pubOf E) hn).Δ := by
  let tr := projectedTrace S P rho hn
  let H := fun t => {x | rho.key x ∉ rho.faultyAt t}
  have hr := Dynasty.projectedTrace_acRun S P rho hn hv rfl hcol
  apply acCatchAt_of_trace hr.localRun.antitone hr.localRun.time_mono
    (hc := projectedTrace_catchRun S P rho hn hv hcol hnet hboot)
    (hx := hx) (hi := hi) (hit := hit) (hy := hy) (hj := hj) (hjt := hjt) (hF := hF)
  · intro y i j hy hij
    have h := nativeTrace_finalized_anc S P rho hn y hij
    rw [projectedTrace_state, projectedTrace_state, project_eq, project_eq]
    apply h.mono
    exact nativeTrace_tree_in_honestBlocksAt S P rho hn hv tr
      (funext (projectedTrace_time S P rho hn))
      (fun y k => by rw [projectedTrace_state, project_eq]) H y j
      (by simpa only [tr, projectedTrace_time] using hy)
  · intro y i ell B hy hc hb
    obtain ⟨q, hq, hac⟩ := nativeTrace_block_prev S P rho hn
      ((nativeACTrace_callAt S P rho hn _ _ _).mp
        (by simpa only [tr, projectedTrace_projAC] using Compose.projAC_callAt.mpr hc)) hb
    have hac' : tr.AcceptAt y q B := (projectedTrace_callAt S P rho hn _ _ _).mpr hac
    have ht := (projectedTrace_acceptance_nativeAC_next S P rho hn hac').2
    refine ⟨q, hq, hac', ?_⟩
    simpa only [tr, hq, nativeACTrace_time_eq, projectedTrace_time] using ht.symm
  · intro y i B hy hac
    obtain ⟨ell, hc, hb⟩ := (projectedTrace_acceptance_nativeAC_next S P rho hn hac).1
    refine ⟨ell, Compose.projAC_callAt.mp ?_, hb, ?_⟩
    · simpa only [tr, projectedTrace_projAC] using hc
    · have ht := (projectedTrace_acceptance_nativeAC_next S P rho hn hac).2
      simpa only [tr, nativeACTrace_time_eq, projectedTrace_time] using ht
  · intro y i ell hy hc
    rw [projectedTrace_projAC] at hc
    rw [nativeACTrace_frame_eq S P rho hn hc, projectedTrace_state, project_eq]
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
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time i))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (projectedTrace S P rho hn).projAC.CallAt y i ell)
    (hcall : ell.call = .proposal)
    (hti : (projectedTrace S P rho hn).time i = (S.params (pubOf E) hn).ts (m + 1 : Nat))
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)}
    (hd : (AC.acProposal (S.params (pubOf E) hn)
      ((projectedTrace S P rho hn).projAC.state y i) ell.frame
      ((projectedTrace S P rho hn).time i)).2 = some (d, pay))
    {v : AC.Vote (Fintype.card V)} (hvs : v.slot = m)
    (hx : rho.key x ∉ rho.faultyAt ((projectedTrace S P rho hn).time k))
    (hmsg : (projectedTrace S P rho hn).projAC.SendOrAdmit x k v)
    (hlo : (S.params (pubOf E) hn).ts m ≤ (projectedTrace S P rho hn).time k)
    (hhi : (projectedTrace S P rho hn).time k <
      (S.params (pubOf E) hn).ts m + 2 * (S.params (pubOf E) hn).Δ)
    {B : Blk (S.params (pubOf E) hn)}
    (hBU : B ∈ (projectedTrace S P rho hn).HonestBlocksAt
      (fun t => {x | rho.key x ∉ rho.faultyAt t}))
    (hBr : B.root = v.head)
    (hFB : Anc ((projectedTrace S P rho hn).HonestBlocksAt
      (fun t => {x | rho.key x ∉ rho.faultyAt t})) ell.frame.F B)
    (hsource : B.root = (S.params (pubOf E) hn).genesisRoot ∨
      ∃ w q, rho.key w ∉ rho.faultyAt ((projectedTrace S P rho hn).time q) ∧
        (projectedTrace S P rho hn).projAC.AcceptAt w q B ∧
        (projectedTrace S P rho hn).time q <
          (S.params (pubOf E) hn).ts m + 2 * (S.params (pubOf E) hn).Δ) :
    AC.HeldAtProposal ((projectedTrace S P rho hn).projAC.state y i) ell.frame m v := by
  have hac := Dynasty.projectedTrace_acRun S P rho hn hv rfl hcol
  have hs := nativeACTrace_syncACAt S P rho hn hv hcol hnet
  rw [← projectedTrace_projAC] at hs
  apply Healing.Growing.UnanimousStep.proposal_held_of_service_atWith hac
    (hsync := ?_) (hcatch := ?_) hg hy hc hcall hti hd hvs hx hmsg hlo hhi hBU hBr hFB hsource
  · constructor
    · intro x i v hx hi hgi hit y j ell hy hj hdl
      exact hs.1 x i v hx hi hgi (hit.trans hhor) y j ell hy hj hdl
    · intro x i B hx hi hgi hit y j ell hy hj hdl hF
      exact hs.2 x i B hx hi hgi (hit.trans hhor) y j ell hy hj hdl hF
  · intro w q B hw hq hqt y i ell hy hc ht hF
    exact projectedTrace_historical_ac_catch S P rho hn hv hcol hnet hboot
      hw hq hqt hy hc ht hF

end Consensus.Goldilocks.Dynasty.Simulation
end
