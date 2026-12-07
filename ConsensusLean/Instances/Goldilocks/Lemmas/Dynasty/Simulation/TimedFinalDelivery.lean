module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedBlockService
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierStamp
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Goldilocks.Simulation
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

private theorem event_before_boundary (hv : rho.ExecutionValid) {i r : Nat}
    (hr : r ≤ rho.events.length)
    {e : Model.Event V (protoOf (compiled (AsChainShape.goldilocks S P)) E).Object}
    (he : rho.events[i]? = some e) (ht : e.time < rho.cutTime r) : i < r := by
  cases r with
  | zero =>
    have hnon : 0 ≤ e.time := (hv.in_horizon _ (List.mem_of_getElem? he)).1
    simp only [Model.Run.cutTime] at ht
    exact (not_lt_of_ge hnon ht).elim
  | succ r =>
    have hf := List.getElem?_eq_getElem (show r < rho.events.length by omega)
    have htime : rho.cutTime (r + 1) = (rho.events[r]).time := by
      simp only [Model.Run.cutTime, hf]
    rw [htime] at ht
    by_contra hnlt
    have horder := Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt
      rho hv hf he (show r < i by omega)
    exact (not_lt_of_ge (horder.elim le_of_lt (fun h => h.1.le))) ht

/-- Holding strictly before an engine read cut has an actual earlier origin,
including a read at the end of the run where there is no next event. -/
theorem held_before_boundary (hv : rho.ExecutionValid) {w : V} {r : Nat}
    (hr : r ≤ rho.events.length) {o : Wire (Fintype.card V) S.vote} {d : Time}
    (hh : rho.log.Held rho.point w o d) (hd : d < rho.cutTime r) :
    ∃ j < r, ∃ u ≤ d, (rho.SendsAt w j u ∧ o ∈ rho.releasesAt j) ∨
      rho.events[j]? = some (.deliver w o u) := by
  obtain ⟨u, hu, hs, _⟩ := hh
  rcases hs with ⟨j, hj, ho⟩ | ⟨j, hj⟩
  · refine ⟨j, ?_, u, hu, Or.inl ⟨hj, ho⟩⟩
    rcases hj with hj | ⟨q, hj⟩ <;>
      exact event_before_boundary S P rho hv hr hj (hu.trans_lt hd)
  · exact ⟨j, event_before_boundary S P rho hv hr hj (hu.trans_lt hd),
      u, hu, Or.inr hj⟩

/-- A released forwarding carrier reaches a ready engine reader before its
boundary. Local publication uses its real source call; receipt uses traversal,
and neither branch assumes that the block is admitted at the reader. -/
theorem released_block_before_boundary (hv : rho.ExecutionValid)
    {g : Time} (hnet : rho.log.PSync rho.point g)
    {x y : Fin (Fintype.card V)} {i r : Nat} {t a : Time}
    {o : Wire (Fintype.card V) S.vote}
    {p : Option (Wire (Fintype.card V) S.vote)} {B : Blk (S.params (pubOf E) hn)}
    (hr : r ≤ rho.events.length)
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (x, t, p, B))
    (hrel : rho.releases (rho.key x) o t) (hx : rho.key x ∉ rho.faultyAt t)
    (hi : (projectedTrace S P rho hn).BlockCallAt x i B)
    (ht : (projectedTrace S P rho hn).time i = t)
    (hta : t ≤ a) (hga : g ≤ a)
    (hbound : a + E.ΔAC ≤ rho.cutTime r)
    (hhor : rho.cutTime r ≤ rho.horizon)
    (hy : rho.key y ∉ rho.faultyAt (rho.cutTime r))
    (hawake : rho.point.AwakeOnClosed (rho.key y) a (a + E.ΔAC - 1)) :
    ∃ k < nativeCutMap S P rho hn r,
      t ≤ (projectedTrace S P rho hn).time k ∧
      (projectedTrace S P rho hn).BlockCallAt y k B ∧
      (projectedTrace S P rho hn).time k < rho.cutTime r := by
  have hrow : ¬ rho.log.fgAtt o := by
    rw [forwardObj_of_decodeForward _ _ _ _ _ _ hd]
    change ¬ isFGAtt (forwardObj (S.params (pubOf E) hn) x t p B)
    simp only [forwardObj, isFGAtt, IsAttObj, not_false_eq_true]
  have hmax : max a g = a := max_eq_left hga
  have hdl : max a g + E.ΔAC - 1 < rho.cutTime r := by rw [hmax]; linarith
  have hh := hnet.msgs _ _ _ hrel hx hrow (rho.key y) a hta
    (hdl.le.trans hhor) (hdl.le.trans hhor)
    (fun h => hy (rho.faultyAt_mono hdl.le h)) (hmax.symm ▸ hawake)
  obtain ⟨j, hjr, u, hud, horigin⟩ := held_before_boundary S P rho hv hr hh hdl
  rcases horigin with ⟨hsend, hrelease⟩ | hdelivery
  · have hd' : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
        some (rho.ownKey (rho.key x), t, p, B) := by
      simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using hd
    have hkey := released_carrier_signer S P rho hn hsend hrelease hd'
    have hxy : x = y := by
      simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using hkey
    subst y
    obtain ⟨acc, hc⟩ := hi
    have hcall := (projectedTrace_callAt S P rho hn _ _ _).mp hc
    obtain ⟨q, b, e, he, hik, htime, _, hcut⟩ :=
      nativeTrace_time_event S P rho hn hv hcall.2
    have hsource : t < rho.cutTime r := by
      have hΔ := E.ΔAC_pos
      linarith
    have hqr : q < r := event_before_boundary S P rho hv hr he (by
      simpa only [← htime, ← ht, projectedTrace_time] using hsource)
    have hlen : i < nativeCutMap S P rho hn (q + 1) := by
      rw [hik, nativeCutMap_succ, nativeEventAddresses_length S P rho hn he]
      have := (List.getElem?_eq_some_iff.mp hcut).1
      omega
    exact ⟨i, hlen.trans_le (nativeCutMap_mono S P rho hn hqr), ht.ge, ⟨acc, hc⟩,
      ht ▸ hsource⟩
  · have htu := received_forward_stamp_le_of_stamp_at S P rho hn hv
      hdelivery (.refl _) hx hd
    simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using
      received_forward_block_between S P rho hn hv hdelivery hd htu
        (hud.trans_lt hdl) hjr

/-- An honest native acceptance has an actual forwarding publication and is
processed before a ready reader's engine cut. The final delay is reserved for
the reader's own catch-up interval, not for a fictitious call at the boundary. -/
theorem accepted_block_before_ready_boundary (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {g : Time} (hnet : rho.log.PSync rho.point g)
    {x : Fin (Fintype.card V)} {i r : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hr : r ≤ rho.events.length) (hhor : rho.cutTime r ≤ rho.horizon)
    (hx : rho.key x ∉ rho.faultyAt ((projectedTrace S P rho hn).time i))
    (hi : (projectedTrace S P rho hn).AcceptAt x i B)
    {y : Fin (Fintype.card V)} {c : Time}
    (hy : rho.point.Ready c (rho.key y) (rho.cutTime r))
    (hc : E.ΔAC ≤ c + 1)
    (hzero : 0 ≤ rho.cutTime r - E.ΔAC)
    (hg : g + E.ΔAC ≤ rho.cutTime r)
    (hbudget : (projectedTrace S P rho hn).time i + E.ΔAC ≤ rho.cutTime r) :
    ∃ k < nativeCutMap S P rho hn r,
      (projectedTrace S P rho hn).time i ≤ (projectedTrace S P rho hn).time k ∧
      (projectedTrace S P rho hn).BlockCallAt y k B ∧
      (projectedTrace S P rho hn).time k < rho.cutTime r := by
  have hcall := (projectedTrace_callAt S P rho hn _ _ _).mp hi
  have hxn : rho.key x ∉ rho.faultyAt ((nativeTrace S P rho hn).time i) := by
    simpa only [projectedTrace_time] using hx
  obtain ⟨hroot, hpnone, _⟩ := nativeTrace_block_observed S P rho hn hv hcall hxn
  obtain ⟨a, t, hsend, ht, hsource⟩ :=
    nativeTrace_acceptance_carrier_or_proposal S P rho hn hv hcall
  have hxt : rho.key x ∉ rho.faultyAt t := ht ▸ hxn
  have hcarrier : ∃ p, let o := forwardObj (S.params (pubOf E) hn) x t p B
      rho.releases (rho.key x) o t ∧
      decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
        some (x, t, p, B) := by
    rcases hsource with hrelease | ⟨p, hp, _, hdecode⟩
    · obtain ⟨p, hrel, _, hdecode⟩ :=
        released_proposal_carrier S P rho hn hv hcol hsend hrelease hxt hpnone hroot
      exact ⟨p, hrel, hdecode⟩
    · exact ⟨p, ⟨a, hsend, hp⟩, hdecode⟩
  obtain ⟨p, hrel, hdecode⟩ := hcarrier
  have htime : (projectedTrace S P rho hn).time i = t := by
    rw [projectedTrace_time, ht]
  rw [← htime] at hrel hdecode
  apply released_block_before_boundary S P rho hn hv hnet hr hdecode hrel hx
    ⟨true, hi⟩ rfl (a := rho.cutTime r - E.ΔAC)
    (by linarith) (by linarith) (by linarith) hhor hy.1
  intro u hu hub
  apply hy.2 u (max_le (hzero.trans hu) (by linarith))
  have := E.ΔAC_pos
  linarith

end Consensus.Goldilocks.Dynasty.Simulation

end
