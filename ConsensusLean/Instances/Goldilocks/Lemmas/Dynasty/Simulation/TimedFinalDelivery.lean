module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedBlockService
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierStamp
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedBlockValidity
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Goldilocks.Simulation
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

private theorem event_before_boundary (hv : rho.ExecutionValid) {i r : Nat}
    (hr : r ≤ rho.events.length)
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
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
      exact event_before_boundary S epochOf rho hv hr hj (hu.trans_lt hd)
  · exact ⟨j, event_before_boundary S epochOf rho hv hr hj (hu.trans_lt hd),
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
    (hi : (projectedTrace S epochOf rho hn).BlockCallAt x i B)
    (ht : (projectedTrace S epochOf rho hn).time i = t)
    (hta : t ≤ a) (hga : g ≤ a)
    (hbound : a + E.ΔAC ≤ rho.cutTime r)
    (hhor : rho.cutTime r ≤ rho.horizon)
    (hy : rho.key y ∉ rho.faultyAt (rho.cutTime r))
    (hawake : rho.point.AwakeOnClosed (rho.key y) a (a + E.ΔAC - 1)) :
    ∃ k < nativeCutMap S epochOf rho hn r,
      t ≤ (projectedTrace S epochOf rho hn).time k ∧
      (projectedTrace S epochOf rho hn).BlockCallAt y k B ∧
      (projectedTrace S epochOf rho hn).time k < rho.cutTime r := by
  have hrow : ¬ rho.log.fgAtt o := by
    rw [forwardObj_of_decodeForward _ _ _ _ _ _ hd]
    change ¬ isFGAtt (forwardObj (S.params (pubOf E) hn) x t p B)
    simp only [forwardObj, isFGAtt, IsAttObj, not_false_eq_true]
  have hmax : max a g = a := max_eq_left hga
  have hdl : max a g + E.ΔAC - 1 < rho.cutTime r := by rw [hmax]; linarith
  have hh := hnet.msgs _ _ _ hrel hx hrow (rho.key y) a hta
    (hdl.le.trans hhor) (hdl.le.trans hhor)
    (fun h => hy (rho.faultyAt_mono hdl.le h)) (hmax.symm ▸ hawake)
  obtain ⟨j, hjr, u, hud, horigin⟩ := held_before_boundary S epochOf rho hv hr hh hdl
  rcases horigin with ⟨hsend, hrelease⟩ | hdelivery
  · have hd' : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
        some (rho.ownKey (rho.key x), t, p, B) := by
      simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using hd
    have hkey := released_carrier_signer S epochOf rho hn hsend hrelease hd'
    have hxy : x = y := by
      simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using hkey
    subst y
    obtain ⟨acc, hc⟩ := hi
    have hcall := (projectedTrace_callAt S epochOf rho hn _ _ _).mp hc
    obtain ⟨q, b, e, he, hik, htime, _, hcut⟩ :=
      nativeTrace_time_event S epochOf rho hn hv hcall.2
    have hsource : t < rho.cutTime r := by
      have hΔ := E.ΔAC_pos
      linarith
    have hqr : q < r := event_before_boundary S epochOf rho hv hr he (by
      simpa only [← htime, ← ht, projectedTrace_time] using hsource)
    have hlen : i < nativeCutMap S epochOf rho hn (q + 1) := by
      rw [hik, nativeCutMap_succ, nativeEventAddresses_length S epochOf rho hn he]
      have := (List.getElem?_eq_some_iff.mp hcut).1
      omega
    exact ⟨i, hlen.trans_le (nativeCutMap_mono S epochOf rho hn hqr), ht.ge, ⟨acc, hc⟩,
      ht ▸ hsource⟩
  · have htu := received_forward_stamp_le_of_stamp_at S epochOf rho hn hv
      hdelivery (.refl _) hx hd
    simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using
      received_forward_block_between S epochOf rho hn hv hdelivery hd htu
        (hud.trans_lt hdl) hjr

/-- An honest native acceptance has an actual forwarding publication and is
processed before a ready reader's engine cut. The final delay is reserved for
the reader's own catch-up interval, not for a fictitious call at the boundary. -/
theorem accepted_block_before_ready_boundary (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {g : Time} (hnet : rho.log.PSync rho.point g)
    {x : Fin (Fintype.card V)} {i r : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hr : r ≤ rho.events.length) (hhor : rho.cutTime r ≤ rho.horizon)
    (hx : rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    (hi : (projectedTrace S epochOf rho hn).AcceptAt x i B)
    {y : Fin (Fintype.card V)} {c : Time}
    (hy : rho.point.Ready c (rho.key y) (rho.cutTime r))
    (hc : E.ΔAC ≤ c + 1)
    (hzero : 0 ≤ rho.cutTime r - E.ΔAC)
    (hg : g + E.ΔAC ≤ rho.cutTime r)
    (hbudget : (projectedTrace S epochOf rho hn).time i + E.ΔAC ≤ rho.cutTime r) :
    ∃ k < nativeCutMap S epochOf rho hn r,
      (projectedTrace S epochOf rho hn).time i ≤ (projectedTrace S epochOf rho hn).time k ∧
      (projectedTrace S epochOf rho hn).BlockCallAt y k B ∧
      (projectedTrace S epochOf rho hn).time k < rho.cutTime r := by
  have hcall := (projectedTrace_callAt S epochOf rho hn _ _ _).mp hi
  have hxn : rho.key x ∉ rho.faultyAt ((nativeTrace S epochOf rho hn).time i) := by
    simpa only [projectedTrace_time] using hx
  obtain ⟨hroot, hpnone, _⟩ := nativeTrace_block_observed S epochOf rho hn hv hcall hxn
  obtain ⟨a, t, hsend, ht, hsource⟩ :=
    nativeTrace_acceptance_carrier_or_proposal S epochOf rho hn hv hcall
  have hxt : rho.key x ∉ rho.faultyAt t := ht ▸ hxn
  have hcarrier : ∃ p, let o := forwardObj (S.params (pubOf E) hn) x t p B
      rho.releases (rho.key x) o t ∧
      decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
        some (x, t, p, B) := by
    rcases hsource with hrelease | ⟨p, hp, _, hdecode⟩
    · obtain ⟨p, hrel, _, hdecode⟩ :=
        released_proposal_carrier S epochOf rho hn hv hcol hsend hrelease hxt hpnone hroot
      exact ⟨p, hrel, hdecode⟩
    · exact ⟨p, ⟨a, hsend, hp⟩, hdecode⟩
  obtain ⟨p, hrel, hdecode⟩ := hcarrier
  have htime : (projectedTrace S epochOf rho hn).time i = t := by
    rw [projectedTrace_time, ht]
  rw [← htime] at hrel hdecode
  apply released_block_before_boundary S epochOf rho hn hv hnet hr hdecode hrel hx
    ⟨true, hi⟩ rfl (a := rho.cutTime r - E.ΔAC)
    (by linarith) (by linarith) (by linarith) hhor hy.1
  intro u hu hub
  apply hy.2 u (max_le (hzero.trans hu) (by linarith))
  have := E.ΔAC_pos
  linarith

/-- Holding before an arbitrary engine boundary gives actual native admission
under finalized ancestry. This also covers the last read cut, without inventing
a subsequent event. Self-publication uses the source's held-block origin. -/
theorem carrier_service_reader_accepts_at_boundary (hv : rho.ExecutionValid)
    (v : V) (a : Nat) {y : Fin (Fintype.card V)} {r j : Nat} {d t : Time}
    (hr : r ≤ rho.events.length)
    {o : Wire (Fintype.card V) S.vote}
    (ho : CarrierBlocks (stateAt S epochOf rho hn v a).fg.tree o)
    {B : Blk (S.params (pubOf E) hn)} {p : Option (Wire (Fintype.card V) S.vote)}
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey v, t, p, B))
    (hs : 0 < B.slot)
    (hh : rho.log.Held rho.point (rho.key y) o d) (hde : d < rho.cutTime r)
    (ha : ∀ (i : Nat) (u : Time),
      rho.events[i]? = some (.deliver (rho.key y) o u) → t ≤ u)
    (har : a ≤ r) (hrj : nativeCutMap S epochOf rho hn r ≤ j)
    {U : Set (Blk (S.params (pubOf E) hn))} (hU : Goldilocks.Coherent U)
    (hsrc : (stateAt S epochOf rho hn v a).fg.tree ⊆ U)
    (hreader : ((nativeTrace S epochOf rho hn).state y j).fg.tree ⊆ U)
    (hFB : Goldilocks.Anc U ((nativeTrace S epochOf rho hn).state y j).fg.F B) :
    ∃ k < j, (nativeTrace S epochOf rho hn).CallAt y k (.fg (.block B true)) := by
  obtain ⟨i, hir, u, _, hservice⟩ := held_before_boundary S epochOf rho hv hr hh hde
  have hb := carrier_decoded_child_held S epochOf rho hn hv v a ho (.refl _) hd
  have hg := held_positive_nonGenesis S epochOf rho hn v a hb hs
  rcases hservice with ⟨hsend, hrelease⟩ | hdelivery
  · have hkey := released_carrier_signer S epochOf rho hn hsend hrelease hd
    have hvy : v = rho.key y := rho.key.symm.injective hkey
    apply nativeTrace_held_origin S epochOf rho hn y j ?_ hg
    apply nativeTrace_tree_mono S epochOf rho hn y
      ((nativeCutMap_mono S epochOf rho hn har).trans hrj)
    rw [nativeTrace_state_boundary, ← hvy]
    exact hb
  · exact delivered_parent_first_reader_accepts S epochOf rho hn hdelivery hU B
      (rho.ownKey v) t p hd
      (receipt_source_clock S epochOf rho hn hv hdelivery (ha i u hdelivery)) hg
      (delivery_visit_before_reader S epochOf rho hn hdelivery hir hrj) hreader
      (carrier_source_stores S epochOf rho hn hv v a ho hsrc) hFB

/-- Deadline-bounded admission at a read boundary. The local-publication case
retains its real source acceptance witness; remote delivery supplies its own
acceptance time from traversal, rather than from processing alone. -/
theorem carrier_service_reader_accepts_before_boundary (hv : rho.ExecutionValid)
    (v : V) (a : Nat) {y : Fin (Fintype.card V)} {r j : Nat} {d t D : Time}
    (hr : r ≤ rho.events.length)
    {o : Wire (Fintype.card V) S.vote}
    (ho : CarrierBlocks (stateAt S epochOf rho hn v a).fg.tree o)
    {B : Blk (S.params (pubOf E) hn)} {p : Option (Wire (Fintype.card V) S.vote)}
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey v, t, p, B))
    (hs : 0 < B.slot)
    (hh : rho.log.Held rho.point (rho.key y) o d)
    (hdD : d < D) (hD : D ≤ rho.cutTime r)
    (ha : ∀ (i : Nat) (u : Time),
      rho.events[i]? = some (.deliver (rho.key y) o u) → t ≤ u)
    (hrj : nativeCutMap S epochOf rho hn r ≤ j)
    (hown : v = rho.key y → ∃ k < j,
      (nativeACTrace S epochOf rho hn).AcceptAt y k B ∧
        (nativeACTrace S epochOf rho hn).time k < D)
    {U : Set (Blk (S.params (pubOf E) hn))} (hU : Goldilocks.Coherent U)
    (hsrc : (stateAt S epochOf rho hn v a).fg.tree ⊆ U)
    (hreader : ((nativeTrace S epochOf rho hn).state y j).fg.tree ⊆ U)
    (hFB : Goldilocks.Anc U ((nativeTrace S epochOf rho hn).state y j).fg.F B) :
    ∃ k < j, (nativeACTrace S epochOf rho hn).AcceptAt y k B ∧
      (nativeACTrace S epochOf rho hn).time k < D := by
  obtain ⟨i, hir, u, hud, hservice⟩ :=
    held_before_boundary S epochOf rho hv hr hh (hdD.trans_le hD)
  have hb := carrier_decoded_child_held S epochOf rho hn hv v a ho (.refl _) hd
  have hg := held_positive_nonGenesis S epochOf rho hn v a hb hs
  rcases hservice with ⟨hsend, hrelease⟩ | hdelivery
  · have hkey := released_carrier_signer S epochOf rho hn hsend hrelease hd
    exact hown (rho.key.symm.injective hkey)
  · exact delivered_parent_first_reader_accepts_before S epochOf rho hn hv hdelivery hir hrj
      (hud.trans_lt hdD) hU B (rho.ownKey v) t p hd
      (receipt_source_clock S epochOf rho hn hv hdelivery (ha i u hdelivery)) hg hreader
      (carrier_source_stores S epochOf rho hn hv v a ho hsrc) hFB

/-- Network synchrony and reader readiness supply actual admission at an
arbitrary engine cut, conditional only on the carrier's admission ancestry
and its publication/clock facts. -/
theorem carrier_ready_reader_accepts_at_boundary (hv : rho.ExecutionValid)
    {g : Time} (hnet : rho.log.PSync rho.point g)
    (v : V) (a : Nat) {y : Fin (Fintype.card V)} {r j : Nat} {t τ c : Time}
    (hr : r ≤ rho.events.length) (hhor : rho.cutTime r ≤ rho.horizon)
    {o : Wire (Fintype.card V) S.vote}
    (ho : CarrierBlocks (stateAt S epochOf rho hn v a).fg.tree o)
    {B : Blk (S.params (pubOf E) hn)} {p : Option (Wire (Fintype.card V) S.vote)}
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey v, t, p, B))
    (hs : 0 < B.slot)
    (hrel : rho.releases v o τ) (hhonest : rho.point.HonestAt v τ)
    (hdelay : E.ΔAC ≤ c + 1) (hτ : τ ≤ rho.cutTime r - E.ΔAC)
    (htime : max 0 g + E.ΔAC ≤ rho.cutTime r)
    (hready : rho.point.Ready c (rho.key y) (rho.cutTime r))
    (ha : ∀ (i : Nat) (u : Time),
      rho.events[i]? = some (.deliver (rho.key y) o u) → t ≤ u)
    (har : a ≤ r) (hrj : nativeCutMap S epochOf rho hn r ≤ j)
    {U : Set (Blk (S.params (pubOf E) hn))} (hU : Goldilocks.Coherent U)
    (hsrc : (stateAt S epochOf rho hn v a).fg.tree ⊆ U)
    (hreader : ((nativeTrace S epochOf rho hn).state y j).fg.tree ⊆ U)
    (hFB : Goldilocks.Anc U ((nativeTrace S epochOf rho hn).state y j).fg.F B) :
    ∃ k < j, (nativeTrace S epochOf rho hn).CallAt y k (.fg (.block B true)) := by
  have hrow : ¬ rho.log.fgAtt o := by
    rw [forwardObj_of_decodeForward _ _ _ _ _ _ hd]
    change ¬ isFGAtt (forwardObj (S.params (pubOf E) hn) (rho.ownKey v) t p B)
    simp only [forwardObj, isFGAtt, IsAttObj, not_false_eq_true]
  have hh := publication_held_ready S epochOf rho hnet hrel hhonest hrow
    hhor hdelay hτ htime hready
  exact carrier_service_reader_accepts_at_boundary S epochOf rho hn hv v a hr ho hd hs hh
    (by linarith) ha har hrj hU hsrc hreader hFB

/-- Every native micro-cut before an engine boundary is timed no later than
that boundary, including the terminal read. -/
theorem projectedTrace_prefix_before_boundary (hv : rho.ExecutionValid) {r : Nat}
    (hr : r ≤ rho.events.length) {k : Nat} (hk : k < nativeCutMap S epochOf rho hn r) :
    (projectedTrace S epochOf rho hn).time k ≤ rho.cutTime r := by
  have hlen : k < (nativeAddresses S epochOf rho hn r).length := by
    rwa [nativeCutMap_eq] at hk
  obtain ⟨⟨i, j⟩, ha⟩ : ∃ p, (nativeAddresses S epochOf rho hn r)[k]? = some p :=
    ⟨_, List.getElem?_eq_getElem hlen⟩
  obtain ⟨e, he, hi, hki, hj⟩ := nativeAddress_origin S epochOf rho hn ha
  have hg := List.getElem?_eq_getElem hj
  have ht := nativeTrace_at S epochOf rho hn he hg
  have htime := timedCutsAt_clock S epochOf rho hn hv he rfl (List.mem_of_getElem? hg)
  rw [projectedTrace_time, hki, ht.2.1, htime]
  cases r with
  | zero => omega
  | succ r =>
    have hf := List.getElem?_eq_getElem (show r < rho.events.length by omega)
    have hcut : rho.cutTime (r + 1) = (rho.events[r]).time := by
      simp only [Model.Run.cutTime, hf]
    rw [hcut]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · exact (Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt rho hv he hf hi).elim
        le_of_lt (fun h => h.1.le)
    · exact (congrArg Model.Event.time (Option.some.inj (he.symm.trans hf))).le

/-- An honest accepted block with publication slack is actually admitted by
a ready boundary reader whenever its final cache lies below the block.
Carrier provenance, receipt clocks and both honest histories are derived;
source honesty is needed only at its acceptance time. -/
theorem accepted_ready_reader_accepts_at_boundary (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {g : Time} (hnet : rho.log.PSync rho.point g)
    {x y : Fin (Fintype.card V)} {k r : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hr : r ≤ rho.events.length) (hhor : rho.cutTime r ≤ rho.horizon)
    (hx : rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    (hk : (projectedTrace S epochOf rho hn).AcceptAt x k B)
    {c : Time} (hc : E.ΔAC ≤ c + 1)
    (hbudget : (projectedTrace S epochOf rho hn).time k + E.ΔAC ≤ rho.cutTime r)
    (hg : max 0 g + E.ΔAC ≤ rho.cutTime r)
    (hy : rho.point.Ready c (rho.key y) (rho.cutTime r))
    (hFB : Goldilocks.Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun u => {z | rho.key z ∉ rho.faultyAt u}))
      ((nativeTrace S epochOf rho hn).state y (nativeCutMap S epochOf rho hn r)).fg.F B) :
    ∃ j < nativeCutMap S epochOf rho hn r,
      (nativeTrace S epochOf rho hn).CallAt y j (.fg (.block B true)) := by
  have hcall := (projectedTrace_callAt S epochOf rho hn _ _ _).mp hk
  have hxn : rho.key x ∉ rho.faultyAt ((nativeTrace S epochOf rho hn).time k) := by
    simpa only [projectedTrace_time] using hx
  obtain ⟨hroot, hpnone, _⟩ := nativeTrace_block_observed S epochOf rho hn hv hcall hxn
  obtain ⟨Pb, _, hslot, _⟩ := nativeTrace_accept_parent S epochOf rho hn hcall
  have hs : 0 < B.slot := (Nat.zero_le Pb.slot).trans_lt hslot
  obtain ⟨a, t, hsend, ht, hsource⟩ :=
    nativeTrace_acceptance_carrier_or_proposal S epochOf rho hn hv hcall
  have hkt : (projectedTrace S epochOf rho hn).time k = t := by
    rw [projectedTrace_time, ht]
  have hxt : rho.key x ∉ rho.faultyAt t := ht ▸ hxn
  have hcarrier : ∃ p, let o := forwardObj (S.params (pubOf E) hn) x t p B
      rho.releases (rho.key x) o t ∧
      CarrierBlocks (stateAt S epochOf rho hn (rho.key x) (a + 1)).fg.tree o ∧
      decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
        some (x, t, p, B) := by
    rcases hsource with hrelease | ⟨p, hp, ho, hd⟩
    · exact released_proposal_carrier S epochOf rho hn hv hcol hsend hrelease hxt hpnone hroot
    · exact ⟨p, ⟨a, hsend, hp⟩, ho, hd⟩
  obtain ⟨p, hrel, ho, hd⟩ := hcarrier
  obtain ⟨e, he, het⟩ : ∃ e, rho.events[a]? = some e ∧ e.time = t := by
    rcases hsend with he | ⟨o, he⟩ <;> exact ⟨_, he, rfl⟩
  have har : a + 1 ≤ r := by
    apply event_before_boundary S epochOf rho hv hr he
    rw [het, ← hkt]
    linarith [E.ΔAC_pos]
  have hat : rho.cutTime (a + 1) = t := by
    simpa only [Model.Run.cutTime, Nat.add_sub_cancel, he] using het
  apply carrier_ready_reader_accepts_at_boundary S epochOf rho hn hv hnet (rho.key x) (a + 1)
    hr hhor ho (by simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using hd)
    hs hrel hxt hc (by rw [← hkt]; linarith) hg hy
    (fun i u hi => received_forward_stamp_le_of_stamp_at S epochOf rho hn hv hi (.refl _) hxt hd)
    har le_rfl (projectedTrace_honest_blocks_coherent S epochOf rho hn hv hcol) ?_ ?_ hFB
  · intro C hC
    refine ⟨x, nativeCutMap S epochOf rho hn (a + 1), t, ?_, ?_, hxt, ?_⟩
    · exact hkt ▸ projectedTrace_time_nonneg S epochOf rho hn hv k
    · intro q hq
      rw [← hat]
      exact projectedTrace_prefix_before_boundary S epochOf rho hn hv
        (har.trans hr) hq
    · rwa [projectedTrace_state, project_eq, nativeTrace_state_boundary]
  · intro C hC
    refine ⟨y, nativeCutMap S epochOf rho hn r, rho.cutTime r, ?_, ?_, hy.1, ?_⟩
    · have hnon := projectedTrace_time_nonneg S epochOf rho hn hv k
      linarith [E.ΔAC_pos]
    · exact fun q hq => projectedTrace_prefix_before_boundary S epochOf rho hn hv hr hq
    · rwa [projectedTrace_state, project_eq]

end Consensus.Goldilocks.Dynasty.Simulation

end
