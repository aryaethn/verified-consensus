module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeDriven
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDriven

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

private theorem honestProposal_upTo
    (hv : rho.ExecutionValid) {d : Time} {y : Fin (Fintype.card V)} {s : Nat}
    {B : Blk (S.params (pubOf E) hn)}
    (hp : AC.HonestProposal (projectedTrace S epochOf rho hn).projAC y s B)
    (hd : (S.params (pubOf E) hn).ts s ≤ d) :
    AC.HonestProposal ((projectedTrace S epochOf rho hn).projAC.upTo d) y s B := by
  obtain ⟨k, l, dh, pay, hc, hl, hr, ht, hpar, hs, hy, hpay, j, hkj, ha, hjt⟩ := hp
  have hm : Monotone (projectedTrace S epochOf rho hn).projAC.time := by
    intro a b hab
    simp only [projectedTrace_projAC, nativeACTrace_time_eq]
    exact nativeTrace_time_mono S epochOf rho hn hv hab
  refine ⟨k, l, dh, pay, (Trace.upTo_callAt _).mpr ⟨ht.trans_le hd, hc⟩,
    hl, ?_, ht, hpar, hs, hy, hpay, j, hkj,
    ACTrace.upTo_acceptAt.mpr ⟨hjt.trans_le hd, ha⟩, hjt⟩
  rw [Trace.upTo_state _ y (fun q hq => (hm hq.le).trans (ht.trans_le hd))]
  exact hr

/-- Restrict native driving to a read prefix: validators need remain honest
only through that prefix, not through the rest of the engine run. -/
theorem projectedTrace_driven_upTo (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    (H : Set (Fin (Fintype.card V))) (d : Time)
    (hh : ∀ y ∈ H, ∀ t ≤ d, rho.key y ∉ rho.faultyAt t) :
    AC.Driven (NodeAsChainShape.CanonicalTrace.runProposer rho hn)
      ((projectedTrace S epochOf rho hn).projAC.upTo d) H := by
  let tr := (projectedTrace S epochOf rho hn).projAC
  have hm : Monotone tr.time := by
    intro a b hab
    simp only [show tr = nativeACTrace S epochOf rho hn from projectedTrace_projAC S epochOf rho hn,
      nativeACTrace_time_eq]
    exact nativeTrace_time_mono S epochOf rho hn hv hab
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy k B hc hg
    obtain ⟨hkd, hc⟩ := ACTrace.upTo_acceptAt.mp hc
    have hon := hh y hy _ hkd
    rw [projectedTrace_projAC] at hon hc
    obtain ⟨hp, hs, Pb, hpar, hslot, hgen | ⟨j, hj, ha⟩⟩ :=
      nativeACTrace_blocks S epochOf rho hn hv hon hc
    · refine ⟨hp, ?_, Pb, hpar, hslot, Or.inl hgen⟩
      simpa only [Trace.upTo_time, projectedTrace_projAC] using hs
    · refine ⟨hp, ?_, Pb, hpar, hslot, Or.inr ⟨j, hj, ?_⟩⟩
      · simpa only [Trace.upTo_time, projectedTrace_projAC] using hs
      · apply ACTrace.upTo_acceptAt.mpr
        exact ⟨(hm hj.le).trans hkd, by rwa [projectedTrace_projAC]⟩
  · intro y hy k B hc hg hp
    obtain ⟨hkd, hc⟩ := ACTrace.upTo_acceptAt.mp hc
    have hprop := projected_driven_honest_slot S epochOf rho hn hv hcol
      (hh y hy _ hkd) hc hg (hh _ hp _ hkd)
    have hs := (nativeACTrace_blocks S epochOf rho hn hv
      (by simpa only [← projectedTrace_projAC] using hh y hy _ hkd)
      (by simpa only [← projectedTrace_projAC] using hc)).2.1
    have ht0 : 0 ≤ tr.time k := by
      simp only [tr, projectedTrace_projAC, nativeACTrace_time_eq]
      obtain ⟨l, hl, _⟩ := hc
      rw [projectedTrace_projAC] at hl
      exact ((nativeTrace_awake_iff S epochOf rho hn y _).mp
        (nativeTrace_awake_of_call S epochOf rho hn hv
          ((nativeACTrace_callAt S epochOf rho hn _ _ _).mp hl))).2.1
    have hts : (S.params (pubOf E) hn).ts B.slot ≤ tr.time k := by
      apply (AC.ts_le_iff_le_slot (S.params (pubOf E) hn) ht0 _).mpr
      simp only [tr, projectedTrace_projAC]
      exact_mod_cast hs
    exact honestProposal_upTo S epochOf rho hn hv hprop (hts.trans hkd)
  · intro y hy t ht hp hw
    obtain ⟨hw, htd⟩ := (Trace.upTo_awake tr y t).mp hw
    dsimp only [tr] at hw
    rw [projectedTrace_projAC] at hw
    obtain ⟨k, l, hc, hl, htime⟩ := nativeACTrace_tick_of_awake S epochOf rho hn hv
      (hh y hy t htd) hp hw
    have htime' : tr.time k = t := by
      simpa only [tr, projectedTrace_projAC] using htime
    exact ⟨k, l, (Trace.upTo_callAt tr).mpr
      ⟨htime'.trans_le htd, by simpa only [tr, projectedTrace_projAC] using hc⟩, hl, htime'⟩
  · intro s hs y hy he hw hj
    obtain ⟨hw, hsd⟩ := (Trace.upTo_awake tr y _).mp hw
    have hj' : AC.JoinedAt tr y ((S.params (pubOf E) hn).ts s) :=
      (AC.upTo_joinedAt hsd).mp hj
    obtain ⟨k, l, hc, hl, ht, hprop⟩ := projected_driven_proposal S epochOf rho hn hv hcol
      s hs y (hh y hy _ hsd) he hw hj'
    refine ⟨k, l, (Trace.upTo_callAt tr).mpr ⟨ht.trans_le hsd, hc⟩, hl, ht, ?_⟩
    intro hp
    have hp' : ∃ pay, AC.ProposalAt tr y k l pay := by
      obtain ⟨pay, hp⟩ := hp
      refine ⟨pay, ?_⟩
      obtain ⟨hc, hl, dh, hr⟩ := hp
      refine ⟨(Trace.upTo_callAt tr).mp hc |>.2, hl, dh, ?_⟩
      rw [Trace.upTo_state tr y (fun q hq => (hm hq.le).trans (ht.trans_le hsd))] at hr
      exact hr
    obtain ⟨B, hB⟩ := hprop hp'
    exact ⟨B, honestProposal_upTo S epochOf rho hn hv hB hsd⟩
  · intro y hy i j l l' hi hj htick ht hm'
    have hi := (Trace.upTo_callAt tr).mp hi |>.2
    have hj := (Trace.upTo_callAt tr).mp hj |>.2
    dsimp only [tr] at hi hj
    rw [projectedTrace_projAC] at hi hj
    apply nativeACTrace_tick_first S epochOf rho hn hv hi hj htick ?_ hm'
    simpa only [Trace.upTo_time, projectedTrace_projAC] using ht
  · intro y hy i j l l' hi hj hp ht hc
    exact projected_driven_proposal_first S epochOf rho hn hv
      ((Trace.upTo_callAt tr).mp hi).2 ((Trace.upTo_callAt tr).mp hj).2 hp ht hc

/-- Validators honest at a read horizon drive the whole retained prefix;
monotone corruption supplies all earlier honesty obligations. -/
theorem projectedTrace_driven_at (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    (d : Time) :
    AC.Driven (NodeAsChainShape.CanonicalTrace.runProposer rho hn)
      ((projectedTrace S epochOf rho hn).projAC.upTo d)
      {y | rho.key y ∉ rho.faultyAt d} := by
  apply projectedTrace_driven_upTo S epochOf rho hn hv hcol _ d
  intro y hy t ht hf
  exact hy (rho.faultyAt_mono ht hf)

end Consensus.Goldilocks.Dynasty.Simulation

end
