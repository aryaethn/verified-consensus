module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedOwnBlock
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProposalOrigin
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Ready
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Native proposal causality before honest votes -/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

private theorem proposal_before_native_block_call (hv : rho.ExecutionValid)
    {p y : Fin (Fintype.card V)} {ip k s : Nat}
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hcp : (projectedTrace S epochOf rho hn).projAC.CallAt p ip ell)
    (hp : ell.call = .proposal)
    (htp : (projectedTrace S epochOf rho hn).time ip = (S.params (pubOf E) hn).ts s)
    {B : Blk (S.params (pubOf E) hn)} {acc : Bool}
    (hc : (nativeTrace S epochOf rho hn).CallAt y k (.fg (.block B acc)))
    (hBs : B.slot = s) (hBp : B.proposer = p)
    (hh : rho.key p ∉ rho.faultyAt ((nativeTrace S epochOf rho hn).time k)) : ip < k := by
  have hcpn := (nativeACTrace_callAt S epochOf rho hn p ip ell).mp
    ((projectedTrace_projAC S epochOf rho hn) ▸ hcp)
  obtain ⟨b, t, hb, hlo, hhi, htime⟩ :=
    Dynasty.nativeACTrace_proposal_tick_origin S epochOf rho hn hv
      ((projectedTrace_projAC S epochOf rho hn) ▸ hcp) hp
  have hts : t = (S.params (pubOf E) hn).ts s := by
    simpa only [nativeACTrace_time_eq, ← projectedTrace_time, htp] using htime.symm
  obtain ⟨a, j, hja, hak, hj, _, _, _⟩ :=
    nativeTrace_block_call_proposal_return S epochOf rho hn hv hc (hBp ▸ hh)
  rw [hBs, hBp, ← hts] at hj
  have hbj : b = j := by
    exact hv.nodup.getElem_inj_iff.mp
      ((List.getElem?_eq_some_iff.mp hb).2.trans (List.getElem?_eq_some_iff.mp hj).2.symm)
  subst j
  rcases hja.lt_or_eq with hba | rfl
  · have hm := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt hba)
    change nativeCutMap S epochOf rho hn (b + 1) ≤ nativeCutMap S epochOf rho hn a at hm
    omega
  · obtain ⟨a, r, e, ha, hga, hka, hnodea⟩ := nativeTrace_origin S epochOf rho hn hc.2
    have hat := nativeTrace_at S epochOf rho hn ha hga
    have hlast : k < nativeCutMap S epochOf rho hn (a + 1) := by
      rw [nativeCutMap_succ, nativeEventAddresses_length S epochOf rho hn ha]
      have := (List.getElem?_eq_some_iff.mp hga).1
      omega
    have hba : b ≤ a := by
      by_contra! h
      have hm := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt h)
      change nativeCutMap S epochOf rho hn (a + 1) ≤ nativeCutMap S epochOf rho hn b at hm
      omega
    rcases hba.lt_or_eq with hba | rfl
    · have hm := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt hba)
      change nativeCutMap S epochOf rho hn (b + 1) ≤ nativeCutMap S epochOf rho hn a at hm
      omega
    · have heq : e = .tick (rho.key p) t := Option.some.inj (ha.symm.trans hb)
      have hyp : y = p := by
        rw [hc.1, heq] at hnodea
        simpa only [Model.Event.node, Model.Run.ownKey, rho.key.symm_apply_apply] using hnodea
      subst y
      apply Dynasty.nativeTrace_proposal_before_fg_block_same_event S epochOf rho hn hv hc hcpn hp
      obtain ⟨c, q, f, hf, hgf, hip, _⟩ := nativeTrace_origin S epochOf rho hn hcpn.2
      have hft := nativeTrace_at S epochOf rho hn hf hgf
      have hlastp : ip < nativeCutMap S epochOf rho hn (c + 1) := by
        rw [nativeCutMap_succ, nativeEventAddresses_length S epochOf rho hn hf]
        have := (List.getElem?_eq_some_iff.mp hgf).1
        omega
      have hca : c = b := by
        rcases lt_trichotomy c b with h | h | h
        · have hm := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt h)
          change nativeCutMap S epochOf rho hn (c + 1) ≤ nativeCutMap S epochOf rho hn b at hm
          omega
        · exact h
        · have hm := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt h)
          change nativeCutMap S epochOf rho hn (b + 1) ≤ nativeCutMap S epochOf rho hn c at hm
          omega
      have hpub : (S.params (pubOf E) hn).toParams.IsPublic t := by
        rw [hts]
        refine ⟨4 * (s : Int), ?_⟩
        simp only [AC.ACParams.ts]
        ring
      have hseg (q : Nat) : nativeSegmentStart S epochOf rho hn b q = 0 := by
        rw [nativeSegmentStart_eq, hb]
        simp only [hpub, ite_true]
      rw [hka, hat.2.2.1, hip, hft.2.2.1, hca, hseg, hseg]

/-- Honesty is charged at the consuming vote cut, not only the earlier
proposal clock. A later honest signing prefix therefore supplies both
honesty hypotheses by antitonicity. -/
theorem projectedTrace_proposal_cut_lt (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {ip s : Nat} {lp : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hcp : (projectedTrace S epochOf rho hn).projAC.CallAt
      (NodeAsChainShape.CanonicalTrace.runProposer rho hn s) ip lp)
    (hp : lp.call = .proposal)
    (htp : (projectedTrace S epochOf rho hn).time ip = (S.params (pubOf E) hn).ts s)
    (hs : 0 < s) {y : Fin (Fintype.card V)} {i : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    (hz : rho.key (NodeAsChainShape.CanonicalTrace.runProposer rho hn s) ∉
      rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hc : AC.CastAt (projectedTrace S epochOf rho hn).projAC y i ell e)
    (hes : e.msg.slot = s) : ip < i := by
  let sp := S.params (pubOf E) hn
  let tr := projectedTrace S epochOf rho hn
  let H := fun t => {x | rho.key x ∉ rho.faultyAt t}
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hr := hac.upTo (hac.localRun.time_nonneg i)
  have hc' := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  by_cases hearly : tr.time i < sp.ts s + sp.Δ
  · obtain ⟨B, hB, hBs, _⟩ := AC.cast_proposalU hr.localRun.toU hy hc'
      (by rw [Trace.upTo_time, hes]; exact hearly)
    rw [hes] at hBs
    have hPhi := AC.frameIn_of_callAt hr.localRun hy hc'.1
    have hgen : sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload ∈
        tr.HonestBlocksAt H := by
      refine ⟨y, i, tr.time i, hac.localRun.time_nonneg i,
        fun k hk => hac.localRun.time_mono hk.le, hy, ?_⟩
      rw [projectedTrace_state, project_eq]
      exact genesis_held (nativeTrace_store_reachable S epochOf rho hn y i)
    have hg : B.root ≠ sp.genesisRoot := by
      intro heq
      have he := hac.localRun.coherent.1 (hPhi.2 hB) hgen heq
      have hzero := congrArg Block.slot he
      simp only [Params.genesisBlock] at hzero
      omega
    have hBp := hac.honest.proposer B ⟨y, i, ell, hy, hc.1, hB⟩ hg
    rw [hBs] at hBp
    have hheld : B ∈ ((nativeTrace S epochOf rho hn).state y i).fg.tree := by
      have hcn := (projectedTrace_projAC S epochOf rho hn) ▸ hc.1
      rw [nativeACTrace_frame_eq S epochOf rho hn hcn,
        Consensus.Goldilocks.Store.toFrame_tree] at hB
      exact hB.1
    obtain ⟨j, hji, hj⟩ := nativeTrace_held_origin S epochOf rho hn y i hheld hg
    have hzj : rho.key (NodeAsChainShape.CanonicalTrace.runProposer rho hn s) ∉
        rho.faultyAt ((nativeTrace S epochOf rho hn).time j) := by
      rw [← projectedTrace_time]
      exact hac.localRun.antitone (hac.localRun.time_mono hji.le) hz
    exact (proposal_before_native_block_call S epochOf rho hn hv hcp hp htp hj hBs hBp
        hzj).trans hji
  · by_contra! h
    have hm := hac.localRun.time_mono h
    change tr.time i ≤ tr.time ip at hm
    change tr.time ip = sp.ts s at htp
    have hd := sp.toParams.hΔ
    linarith only [htp, hm, hearly, hd]

end Consensus.Goldilocks.Dynasty.Simulation

end
