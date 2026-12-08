module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Correct
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Main
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Client
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Run

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks Model FGProjection FGProjection.RunCuts

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- Non-framing uses the local FG signing record, not the collision-free global
projection: both observed objects must actually have been released. It needs no availability
predicate, so it holds on the unrestricted system. -/
theorem nonFraming_unrestricted : (epbsSystem ep V).HoldsAlways (epbsSystem ep V).NonFraming := by
  rintro ⟨E, rho⟩ hv v d hvh hconv
  obtain ⟨o, ho, o', ho', hs, hs', hc⟩ := hconv
  have hn : 0 < (pubOf E).n := Fintype.card_pos_iff.mpr ⟨v⟩
  have released {w : (protoOf (epbsFamily ep) E).Object}
      (hw : (⟨E, w⟩ : (epbsSystem ep V).Obs) ∈ (epbsSystem ep V).honestEvidenceBy ⟨E, rho⟩ d)
      (hsw : rho.signerOf w = some v) : ∃ j, w ∈ rho.releasesAt j := by
    obtain ⟨u, i, hi, ht, _, q, hq, heq⟩ := hw
    obtain rfl : w = q := eq_of_heq (Sigma.mk.inj heq).2
    have hui : v ∉ rho.faultyAt (rho.cutTime i) := fun h => hvh (rho.faultyAt_mono ht h)
    obtain ⟨j, _, _, _, hj⟩ :=
      rho.signed_seen_released hv hi (rho.viewIdx_closure hq) hui hsw
    exact ⟨j, hj⟩
  have signed {w : (protoOf (epbsFamily ep) E).Object} {a : FG.Att (pubOf E).n}
      (hw : ∃ j, w ∈ rho.releasesAt j) (hm : w.msg = .data (.fg a)) :
      ∃ i, (runTrace rho hn).projFG.SignAt a.val i a := by
    obtain ⟨j, hj⟩ := hw
    exact signAt_of_release rho hn hv hj hm
  simp only [protoOf, epbsFamily] at hc
  split at hc
  · rename_i a b ha hb
    have hslash := of_decide_eq_true hc
    obtain ⟨i, hi⟩ := signed (released ho hs) ha
    obtain ⟨j, hj⟩ := signed (released ho' hs') hb
    rw [← hslash.1] at hj
    obtain ⟨ins, hins, hsign⟩ := Store.signed_run_of_exec (H := Set.univ)
      ⟨fun y _ => fg_init rho hn y, fun k ℓ hl _ => fg_exec rho hn k ℓ hl⟩
      (Set.mem_univ a.val) (i+j+1)
    exact FG.client_safety _ _ _ hins a (hsign i (by omega) a hi)
      b (hsign j (by omega) b hj) hslash
  · contradiction

theorem nonFraming : NonFraming ep V := fun r hv => nonFraming_unrestricted r hv.1

end Consensus.EpbsGoldilocks.Correct

end
