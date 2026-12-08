module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedCredentials
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.SourceRelease

public section

/-! # Bounded publication sources of native block calls

Refused and accepted admissions retain the same authenticated source. The
event-index bound is kept for subsequent native own-publication ordering.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Every call attributed to a still-honest proposer has an actual source
release at or before its engine event, including refused calls. -/
theorem nativeTrace_block_call_released_before (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    {acc : Bool} (hc : (nativeTrace S epochOf rho hn).CallAt y k (.fg (.block B acc)))
    (hh : rho.key B.proposer ∉ rho.faultyAt ((nativeTrace S epochOf rho hn).time k)) :
    ∃ i q e, rho.events[i]? = some e ∧
      (timedCutsAt S epochOf rho hn e.node i)[q]? = some (e.time, .fg (.block B acc)) ∧
      k = nativeCutMap S epochOf rho hn i + q ∧
      ∃ j ≤ i, ∃ t ≤ (nativeTrace S epochOf rho hn).time k,
        rho.SendsAt (rho.key B.proposer) j t ∧
          blockObj (S.params (pubOf E) hn) B ∈ rho.releasesAt j := by
  classical
  obtain ⟨i, q, e, he, hq, hk, _⟩ := nativeTrace_origin S epochOf rho hn hc.2
  have ht := nativeTrace_at S epochOf rho hn he hq
  have hclock := timedCutsAt_clock S epochOf rho hn hv he rfl (List.mem_of_getElem? hq)
  have htime : (nativeTrace S epochOf rho hn).time k = e.time := by
    rw [hk, ht.2.1, hclock]
  have hq' : (timedCutsAt S epochOf rho hn e.node i)[q]? =
      some (e.time, .fg (.block B acc)) := by rwa [htime] at hq
  obtain ⟨_, _, hs⟩ := timedCutsAt_block_call_source S epochOf rho hn he B hq'
  have hview : blockObj (S.params (pubOf E) hn) B ∈ rho.ViewIdx e.node (i + 1) := by
    apply rho.mem_viewIdx_iff.mpr
    rcases hs with hs | ⟨o, ho, hc⟩
    · exact ⟨i, _, Nat.lt_succ_self _, Or.inl ⟨e.time, hs⟩, Model.Obj.Contains.refl _⟩
    · exact ⟨i, o, Nat.lt_succ_self _, Or.inr ⟨e.time, ho ▸ he⟩, hc⟩
  have hcut : rho.cutTime (i + 1) = (nativeTrace S epochOf rho hn).time k := by
    simpa only [Model.Run.cutTime, Nat.add_sub_cancel, he] using htime.symm
  have hsign : rho.signerOf (blockObj (S.params (pubOf E) hn) B) =
      some (rho.key B.proposer) := by
    simp only [Model.Run.signerOf, blockObj_eq, Model.Obj.signer?, Model.Obj.auth,
      Option.map_some]
  obtain ⟨j, hj, t, ht, hs, hr⟩ := signed_view_released_before S epochOf rho hv
    (Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp he).1) hview (hcut ▸ hh) hsign
  exact ⟨i, q, e, he, hq', hk, j, by omega, t, hcut ▸ ht, hs, hr⟩

/-- An honestly attributed native block was published at its own slot
start, in an engine event no later than its processing event. -/
theorem nativeTrace_block_call_proposal_source (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    {acc : Bool} (hc : (nativeTrace S epochOf rho hn).CallAt y k (.fg (.block B acc)))
    (hh : rho.key B.proposer ∉ rho.faultyAt ((nativeTrace S epochOf rho hn).time k)) :
    0 < B.slot ∧ (S.params (pubOf E) hn).ts B.slot ≤ (nativeTrace S epochOf rho hn).time k ∧
      ∃ j, rho.events[j]? =
        some (.tick (rho.key B.proposer) ((S.params (pubOf E) hn).ts B.slot)) ∧
        nativeCutMap S epochOf rho hn j ≤ k ∧
        blockObj (S.params (pubOf E) hn) B ∈ rho.releasesAt j := by
  obtain ⟨i, q, e, _, _, hk, j, hj, t, ht, hs, hr⟩ :=
    nativeTrace_block_call_released_before S epochOf rho hn hv hc hh
  obtain ⟨he, hslot, htime, _⟩ := released_proposal_tick S epochOf rho hn hv hs hr
    (hd := headerOf (S.params (pubOf E) hn) B) rfl rfl
  change 0 < B.slot at hslot
  change t = (S.params (pubOf E) hn).ts B.slot at htime
  rw [htime] at ht he
  exact ⟨hslot, ht, j, he,
    (nativeCutMap_mono S epochOf rho hn hj).trans (hk ▸ Nat.le_add_right _ _), hr⟩

end Consensus.Goldilocks.Dynasty.Simulation
end
