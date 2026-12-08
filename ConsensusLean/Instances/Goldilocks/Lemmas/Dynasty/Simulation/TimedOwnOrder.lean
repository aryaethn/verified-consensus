module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedOwnBlock
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProposalOrigin

public section

/-! # Accepted own sources precede every native own proposal observation -/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- A proposal observation, even a refused one, has an accepted native own
source no later than its cut. The same-event case uses the quiet leading
prefix rather than replacing acceptance with the observed refusal. -/
theorem projectedTrace_proposes_ownProposalAt_before (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision)
    {z : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hc : (projectedTrace S epochOf rho hn).ProposesAt z k B)
    (hh : rho.key z ∉ rho.faultyAt ((S.params (pubOf E) hn).ts B.slot)) :
    ∃ q, q + 1 ≤ k ∧
      Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
        (projectedTrace S epochOf rho hn) z q (q + 1) B ∧
      (projectedTrace S epochOf rho hn).time (q + 1) = (S.params (pubOf E) hn).ts B.slot := by
  obtain ⟨hblock, hprop, ht⟩ := hc
  have hhonest : rho.key z ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k) := by
    rw [ht]
    exact hh
  obtain ⟨q, hown, htime, _⟩ := projectedTrace_block_call_ownProposalAt S epochOf rho hn hv hcol
    hblock.1 hhonest (hprop ▸ hhonest)
  rw [hprop] at hown
  obtain ⟨l, hq, hl, _, _, hacc, hsame, _⟩ :=
    (Compose.ownProposalAt_iff _ _ _ _ _ _).mp hown
  have hqn := (projectedTrace_callAt S epochOf rho hn _ _ _).mp hq
  obtain ⟨acc, hk⟩ := hblock.1
  have hkn := (projectedTrace_callAt S epochOf rho hn _ _ _).mp hk
  have hbound : q + 1 ≤ k := by
    obtain ⟨a, p, e, ha, hga, hka, hnodea⟩ := nativeTrace_origin S epochOf rho hn hkn.2
    obtain ⟨b, r, f, hb, hgb, hqb, hnodeb⟩ := nativeTrace_origin S epochOf rho hn hqn.2
    have hat := nativeTrace_at S epochOf rho hn ha hga
    have hbt := nativeTrace_at S epochOf rho hn hb hgb
    have hjac := (nativeACTrace_callAt S epochOf rho hn _ _ _).mpr hqn
    obtain ⟨d, t, hd, hlo, hhi, htimeq⟩ :=
      Dynasty.nativeACTrace_proposal_tick_origin S epochOf rho hn hv hjac hl
    have hlast : q < nativeCutMap S epochOf rho hn (b + 1) := by
      rw [nativeCutMap_succ, nativeEventAddresses_length S epochOf rho hn hb]
      have := (List.getElem?_eq_some_iff.mp hgb).1
      omega
    have hbd : b = d := by
      rcases lt_trichotomy b d with h | h | h
      · have hm := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt h)
        change nativeCutMap S epochOf rho hn (b + 1) ≤ nativeCutMap S epochOf rho hn d at hm
        omega
      · exact h
      · have hm := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt h)
        change nativeCutMap S epochOf rho hn (d + 1) ≤ nativeCutMap S epochOf rho hn b at hm
        omega
    have hftick : f = .tick (rho.key z) t := Option.some.inj (hb.symm.trans (hbd ▸ hd))
    subst f
    have hclock : t = (S.params (pubOf E) hn).ts B.slot := by
      have htq : (projectedTrace S epochOf rho hn).time q =
          (S.params (pubOf E) hn).ts B.slot := hsame.trans htime
      simpa only [nativeACTrace_time_eq, ← projectedTrace_time, htq] using htimeq.symm
    have hnode : e.node = rho.key z := by
      rw [← hkn.1, hnodea]
      exact (rho.key.apply_symm_apply _).symm
    have het : e.time = t := by
      have heclock := timedCutsAt_clock S epochOf rho hn hv ha rfl (List.mem_of_getElem? hga)
      have hkt : (nativeTrace S epochOf rho hn).time k = (S.params (pubOf E) hn).ts B.slot := by
        rw [← projectedTrace_time]
        exact ht
      exact heclock.symm.trans (hkt.trans hclock.symm)
    rcases lt_trichotomy b a with hba | hba | hab
    · have hlen : r < (nativeEventAddresses S epochOf rho hn b).length := by
        rw [nativeEventAddresses_length S epochOf rho hn hb]
        exact (List.getElem?_eq_some_iff.mp hgb).1
      have hlt := nativeIndex_lt S epochOf rho hn (l := p) hba hlen
      omega
    · have hevent : (nativeTrace S epochOf rho hn).event k =
        (nativeTrace S epochOf rho hn).event q := by
        rw [hka, hat.2.2.1, hqb, hbt.2.2.1, hba]
        have he : rho.events[a]? = some (.tick (rho.key z) t) := hba ▸ hb
        have hpublic : (S.params (pubOf E) hn).toParams.IsPublic t := by
          rw [hclock]
          exact ⟨4 * (B.slot : Int), by simp only [AC.ACParams.ts]; ring⟩
        simp only [nativeSegmentStart_eq, he, hpublic, ite_true]
      have hlt := Dynasty.nativeTrace_proposal_before_fg_block_same_event S epochOf rho hn hv
        hkn hqn hl hevent
      omega
    · have ho := NodeAsChainShape.CanonicalTrace.keyLe_of_lt rho hv ha hb hab
      cases e with
      | tick v u =>
        change v = rho.key z at hnode
        change u = t at het
        subst v u
        have heq := hv.nodup.getElem_inj_iff.mp
          ((List.getElem?_eq_some_iff.mp ha).2.trans (List.getElem?_eq_some_iff.mp hb).2.symm)
        omega
      | restart v u =>
        simp only [Model.Event.node] at hga
        rw [timedCutsAt_restart S epochOf rho hn _ _ _ ha, restartCuts_eq] at hga
        have hm := List.mem_of_getElem? hga
        simp [Node.restart, Node.acCall] at hm
      | deliver v o u =>
        change u = t at het
        simp [Model.Event.keyLe, Model.Event.time, Model.Event.phase, het] at ho
  exact ⟨q, hbound, hown, htime⟩

end Consensus.Goldilocks.Dynasty.Simulation
end
