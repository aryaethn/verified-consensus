module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Acceptance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTrace

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)
  (hn : 1 ≤ Fintype.card V)

/-- A successful native FG cut has its actual AC block call immediately after
it, at the same time and inside the same engine event. -/
theorem accepted_nativeACTrace_at {i k : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).Object}
    (he : rho.events[i]? = some e) {t : Time}
    {B : Blk (S.params (pubOf E) hn)}
    (hc : (timedCutsAt S P rho hn e.node i)[k]? = some (t, .fg (.block B true))) :
    (nativeACTrace S P rho hn).AcceptAt (rho.ownKey e.node)
        (nativeCutMap S P rho hn i + (k + 1)) B ∧
      (nativeACTrace S P rho hn).time (nativeCutMap S P rho hn i + (k + 1)) = t ∧
      nativeCutMap S P rho hn i + (k + 1) < nativeCutMap S P rho hn (i + 1) := by
  obtain ⟨fg, _, _, hnext⟩ := timedMicroState_accept_next S P rho hn e.node i k t B hc
  have ht := nativeTrace_at S P rho hn he hnext
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨_, (nativeACTrace_callAt S P rho hn _ _ _).mpr ⟨ht.1, ht.2.2.2.2.1⟩, rfl⟩
  · rw [nativeACTrace_time_eq]
    exact ht.2.1
  · rw [nativeCutMap_succ]
    have hlen := (List.getElem?_eq_some_iff.mp hnext).1
    rw [nativeEventAddresses_length S P rho hn he]
    omega

/-- A carrier traversal's accepted cut supplies the indexed AC acceptance
strictly before any later engine boundary and any strict time bound. -/
theorem accepted_nativeACTrace_before {i k j : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).Object}
    (he : rho.events[i]? = some e) {t d : Time}
    {B : Blk (S.params (pubOf E) hn)}
    (hc : (timedCutsAt S P rho hn e.node i)[k]? = some (t, .fg (.block B true)))
    (hij : i < j) (ht : t < d) :
    ∃ a < nativeCutMap S P rho hn j,
      (nativeACTrace S P rho hn).AcceptAt (rho.ownKey e.node) a B ∧
      (nativeACTrace S P rho hn).time a < d := by
  obtain ⟨ha, hat, hab⟩ := accepted_nativeACTrace_at S P rho hn he hc
  exact ⟨_, hab.trans_le (nativeCutMap_mono S P rho hn (Nat.succ_le_of_lt hij)),
    ha, hat ▸ ht⟩

end Consensus.Goldilocks.Dynasty.Simulation

end
