module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Proposal.Stable
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.FrozenFrame
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.ResetSuppliers
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.HalfCommittee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Restart
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Agree
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Ready
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Head
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The operational proposal's view agrees with the voter's, under growing faults

`reset_views_agree_at`: the proposal's view and a slot-`(s+1)` voter's merged view
agree on common held targets, for a proposer honest through `t_{s+1} + hold` and a voter honest
at its cast. -/

namespace Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

open AC (ACParams Payload)
open Regimes.Growing (hold)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n} {g ΔF a b : Time}
variable {fgHold : Time}

/-- The operational proposal's view and a slot-`(s+1)` voter's merged view agree on common held
targets, for a proposer honest through `t_{s+1} + hold` and a voter honest at its cast. -/
theorem reset_views_agree_at {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK fgHold)
    {p y : Fin sp.n} {k i j s : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hpH : p ∈ H (sp.ts (s + 1 : Nat) + hold sp)) (hdesignated : p = proposer (s + 1))
    (hactual : tr.ProposesAt p k P) (hPs : P.slot = s + 1)
    {ellp elly : ACLabel (goldilocksNode sp)}
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hci : tr.projAC.CallAt p i ellp) (hcall : ellp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ellp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts (s + 1 : Nat)) (hpay : P.acPayload = pay)
    (hy : y ∈ H (tr.time j)) {e : AC.Em sp (List (FG.Att sp.n))}
    (hcy : AC.CastAt tr.projAC y j elly e) (hes : e.msg.slot = s + 1)
    (hib : tr.time i ≤ b) (hjb : tr.time j ≤ b)
    (hPy : P ∈ elly.frame.tree) (hg : AC.gbar g ≤ sp.ts s)
    (hgi : AC.gbar g + 2 * sp.Δ ≤ tr.time i)
    (hgj : AC.gbar g + 2 * sp.Δ ≤ tr.time j)
    (hjoi : sp.ts (sp.slot (AC.gbar g) + 1 : Nat) + sp.Δ ≤ tr.time i)
    (hjoj : sp.ts (sp.slot (AC.gbar g) + 1 : Nat) + sp.Δ ≤ tr.time j) :
    AC.equivocators (AC.View.ofLists pay).votes =
        AC.equivocators (AC.mergedVoteView sp e.readPoint elly.frame (s + 1)).votes ∧
      AC.voters (AC.View.ofLists pay).votes =
        AC.voters (AC.mergedVoteView sp e.readPoint elly.frame (s + 1)).votes ∧
      ∀ X ∈ ellp.frame.tree, X ∈ elly.frame.tree →
        AC.supporters ellp.frame (AC.View.ofLists pay) s X =
          AC.supporters elly.frame (AC.mergedVoteView sp e.readPoint elly.frame (s + 1)) s X := by
  have hc := hp.catchUp
  have hm := hp.run.time_mono
  have hac := Compose.Growing.goldilocks_ac_projection_from hp.run hp.noColl
  have hr := (hac.upTo (hp.run.time_nonneg j)).localRun
  have hcy' := AC.upTo_castAt.mpr (And.intro le_rfl hcy)
  have htj : tr.time j ≤ sp.ts (s + 1 : Nat) + hold sp := by
    have ht := (Compose.cast_head_fcRoot hr hp.run.vstart hy hcy').2
    change tr.time j ≤ sp.ts e.msg.slot + sp.Δ at ht
    simpa only [hes, hold] using ht
  have hpi : p ∈ H (tr.time i) := hp.run.antitone
    (by rw [hti]; exact le_add_of_nonneg_right sp.toParams.hΔ.le) hpH
  have hpmax : p ∈ H (max (tr.time i) (tr.time j)) := hp.run.antitone
    (max_le (by rw [hti]; exact le_add_of_nonneg_right sp.toParams.hΔ.le) htj) hpH
  have hrp := (hac.upTo (hp.run.time_nonneg i)).localRun
  have hci' := (Trace.upTo_callAt tr.projAC).mpr (And.intro le_rfl hci)
  have hsync := KernelProof.reset_syncACAt hp (lo := sp.ts s) (hi := sp.ts (s + 1 : Nat))
    ((le_max_left g 0).trans hg)
  apply AC.Growing.view_agree hac hpmax hy hdesignated ⟨hci, hcall, d, hd⟩ hti hcy hes
    ⟨P, hPy, hPs, hpay⟩ hsync
  · intro B hB _ hstamp hF
    exact hp.reset_frozen_frame_at hpi hy hci hti hcy hib hgi hjoi hB hstamp hF
  · intro v hv B hB hBr hF
    by_cases hearly : tr.time j < sp.ts (s + 1 : Nat) + sp.Δ
    · obtain ⟨Q, hQ, hQs, hsup⟩ := (AC.cast_readyU hr.toU hy hcy' (by rw [hes]; exact hearly)).1
      rw [hes] at hQs hsup
      obtain rfl := Outcome.proposal_unique_before_hold hp.run hp.noColl hpH hdesignated
        hactual hPs (by omega) hy hcy.1 htj hQ hQs
      have hslot : sp.slot (tr.time i) = s + 1 := by
        rw [hti]
        exact AC.slot_of_mem sp _ le_rfl ((AC.ts_lt_iff sp).mpr (by omega))
      have hpay' : pay = AC.voteViewList (tr.projAC.state p i) ellp.frame (s : Int) ⊤ := by
        rw [AC.acProposal_payload hd, hslot]
        congr 1
        push_cast
        ring
      have hsip : (tr.projAC.upTo (tr.time i)).state p i = tr.projAC.state p i :=
        Trace.upTo_state _ p (fun q hq => hm hq.le)
      have hvs : v.slot + 1 = s + 1 := by
        rw [hpay'] at hv
        simp only [AC.voteViewList, AC.ACState.poolAt, Int.toNat_natCast, List.filter_filter,
          List.mem_filter, List.mem_ite_nil_left, not_lt, Nat.cast_nonneg, true_and,
          Bool.and_eq_true, decide_eq_true_eq] at hv
        rw [AC.state_pool_slotU sp hrp.toU hp.run.vstart hpi i s v (hsip.symm ▸ hv.1)]
      obtain ⟨B', hB', hBr', _⟩ := hsup v (by rw [AC.declaredSupportVotes, hpay]; exact hv) hvs
      rwa [hac.localRun.coherent.1 ((AC.frameIn_of_callAt hrp hpi hci').2 hB)
        ((AC.frameIn_of_callAt hr hy hcy'.1).2 hB') (hBr.trans hBr'.symm)]
    · have hframe := Outcome.frame_of_call hp.run hpi hci
      have hBt : B ∈ (tr.state p i).fg.tree := by rw [hframe] at hB; exact hB.1
      have hpre := hp.run.upTo (hp.run.time_nonneg i)
      have hBt' : B ∈ ((tr.upTo (tr.time i)).state p i).fg.tree := by
        rwa [Trace.upTo_state tr p (fun q hq => hm hq.le)]
      rcases Compose.tree_cases hpre.toLocalRun hpi hBt' with hgen | ⟨q, hqi, hacc⟩
      · have hBy := Store.genesis_mem (fg_reachable_at hp.run (hp.run.time_nonneg j)
          (fun q hq => hm hq.le) hy)
        rw [← hgen] at hBy
        rw [Outcome.frame_of_call hp.run hy hcy.1]
        exact ⟨hBy, store_anc_of_honest_anc_at hp.run hp.noColl (hp.run.time_nonneg j)
          (fun q hq => hm hq.le) hy
          (by rwa [Outcome.frame_of_call hp.run hy hcy.1] at hF) hBy⟩
      · obtain ⟨hqt, hacc⟩ := (RunTrace.upTo_acceptAt tr).mp hacc
        exact Outcome.accept_mem_frame hp (hp.run.antitone hqt hpi) hy hacc hcy.1 hjb
          hgj hjoj (by have ht := hm hqi.le; rw [hti] at ht; linarith) hF

end Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

end
