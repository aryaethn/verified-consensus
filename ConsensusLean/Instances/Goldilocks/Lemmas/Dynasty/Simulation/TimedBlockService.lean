module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRelay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedOwnAcceptance
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ReceiptTiming
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierStamp
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.ProcessingCut
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Deadline

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Goldilocks.Simulation
open Consensus.Model (pubOf protoOf)

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- A timely decoded block is processed even when the native registry handler
refuses it. Block delivery does not require finalized ancestry or freshness. -/
theorem visitCuts_block_head (st : AsChainShape.State sp R binding)
    (io : VoteAuth sp.n binding) hs (B : Blk sp)
    (hd : Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs
      (blockObj sp B) = some (.block B))
    (ht : B.slot ≤ sp.toParams.slotOf st.envelope.now) :
    ∃ acc, (visitCuts io hs st (blockObj sp B))[0]? = some (.fg (.block B acc)) := by
  classical
  have hp : ∃ acc, (processOneCuts io hs st (blockObj sp B))[0]? =
      some (.fg (.block B acc)) := by
    rw [processOneCuts_block _ _ _ _ _ hd]
    unfold Node.onBlock
    rw [ite_eq_right (not_lt.mpr ht)]
    split <;> exact ⟨_, rfl⟩
  obtain ⟨acc, hp⟩ := hp
  refine ⟨acc, ?_⟩
  rw [blockObj_eq] at hp ⊢
  rw [visitCuts_mk]
  dsimp only
  split
  · exact hp
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hp).1]
    exact hp

/-- Parent traversal leaves the carrier's child as an actual FG call,
regardless of acceptance. The stamp bounds its slot time. -/
theorem forward_visit_block_call (st : AsChainShape.State sp R binding)
    (io : VoteAuth sp.n binding) hs {o : Wire sp.n binding}
    {x : Fin sp.n} {t : Time} {p : Option (Wire sp.n binding)} {B : Blk sp}
    (hd : decodeForward sp hs o = some (x, t, p, B))
    (ht : t ≤ st.envelope.now) :
    ∃ acc, .fg (.block B acc) ∈ visitCuts io hs st o := by
  have timely (s : AsChainShape.State sp R binding)
      (htime : t ≤ s.envelope.now) : B.slot ≤ sp.toParams.slotOf s.envelope.now := by
    apply Nat.le_findGreatest _ ((decodeForward_child hd).2.trans htime)
    have hcast := (le_slotTime sp.toParams B.slot).trans
      ((decodeForward_child hd).2.trans htime)
    exact (Int.le_toNat (le_trans (Int.natCast_nonneg _) hcast)).2 hcast
  have hdecode := canonEvent_block_of_decode io hs B (decodeForward_child hd).1
  have heq := forwardObj_of_decodeForward hs o x t p B hd
  rw [heq]
  cases p with
  | none =>
    rw [visitCuts_forward_genesis]
    obtain ⟨acc, hc⟩ := visitCuts_block_head st io hs B hdecode (timely st ht)
    exact ⟨acc, List.mem_of_getElem? hc⟩
  | some parent =>
    rw [visitCuts_forward_parent]
    let post := NodeAsChainShape.visit (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st parent
    have hnow : post.envelope.now = st.envelope.now :=
      congrArg Prod.snd (visit_identity io hs st parent)
    obtain ⟨acc, hc⟩ := visitCuts_block_head post io hs B hdecode
      (timely post (hnow.symm ▸ ht))
    exact ⟨acc, List.mem_append_right _ (List.mem_of_getElem? hc)⟩

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Actual receipt of a timely carrier supplies an indexed native block call
at the receipt clock, preserving both service-time bounds. -/
theorem received_forward_block_between (hv : rho.ExecutionValid)
    {v : V} {i r : Nat} {u t D : Time} {o : Wire (Fintype.card V) S.vote}
    {x : Fin (Fintype.card V)} {p : Option (Wire (Fintype.card V) S.vote)}
    {B : Blk (S.params (pubOf E) hn)}
    (he : rho.events[i]? = some (.deliver v o u))
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (x, t, p, B))
    (htu : t ≤ u) (hud : u < D) (hir : i < r) :
    ∃ k < nativeCutMap S epochOf rho hn r, t ≤ (projectedTrace S epochOf rho hn).time k ∧
      (projectedTrace S epochOf rho hn).BlockCallAt (rho.ownKey v) k B ∧
      (projectedTrace S epochOf rho hn).time k < D := by
  obtain ⟨acc, hc⟩ := forward_visit_block_call (stateAt S epochOf rho hn v i)
    _ _ hd ((receipt_clock_eq S epochOf rho hn hv he).symm ▸ htu)
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hc
  have hcut : (timedCutsAt S epochOf rho hn v i)[q]? = some (u, .fg (.block B acc)) := by
    rw [timedCutsAt_deliver S epochOf rho hn v i u o he]
    rw [List.getElem?_map,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp hq).1, hq]
    rw [receipt_clock_eq S epochOf rho hn hv he]
    rfl
  have hat := nativeTrace_at S epochOf rho hn he hcut
  have hlen : nativeCutMap S epochOf rho hn i + q < nativeCutMap S epochOf rho hn (i + 1) := by
    rw [nativeCutMap_succ, nativeEventAddresses_length S epochOf rho hn he]
    dsimp only [Model.Event.node]
    have := (List.getElem?_eq_some_iff.mp hcut).1
    omega
  have htime : (projectedTrace S epochOf rho hn).time (nativeCutMap S epochOf rho hn i + q) = u :=
      by
    rw [projectedTrace_time]
    exact hat.2.1
  refine ⟨_, hlen.trans_le (nativeCutMap_mono S epochOf rho hn hir),
    htime.symm ▸ htu, ⟨acc, ?_⟩, htime.symm ▸ hud⟩
  exact (projectedTrace_callAt S epochOf rho hn _ _ _).mpr ⟨hat.1, hat.2.2.2.2.1⟩

/-- Holding a stamped carrier yields a bounded actual block call. Self-release
uses the source's native call, never a fictitious network receipt. -/
theorem held_forward_block_before_call (hv : rho.ExecutionValid)
    {x y : Fin (Fintype.card V)} {j : Nat} {t d D : Time}
    {o : Wire (Fintype.card V) S.vote}
    {p : Option (Wire (Fintype.card V) S.vote)} {B : Blk (S.params (pubOf E) hn)}
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (x, t, p, B))
    (hx : rho.key x ∉ rho.faultyAt t)
    (hh : rho.log.Held rho.point (rho.key y) o d) (hdD : d < D)
    (hj : (projectedTrace S epochOf rho hn).IsCall y j)
    (hread : D ≤ (projectedTrace S epochOf rho hn).time j)
    (hown : x = y → ∃ k ≤ j, t ≤ (projectedTrace S epochOf rho hn).time k ∧
      (projectedTrace S epochOf rho hn).BlockCallAt y k B ∧
      (projectedTrace S epochOf rho hn).time k < D) :
    ∃ k ≤ j, t ≤ (projectedTrace S epochOf rho hn).time k ∧
      (projectedTrace S epochOf rho hn).BlockCallAt y k B ∧
      (projectedTrace S epochOf rho hn).time k < D := by
  obtain ⟨c, hc⟩ := hj
  have hcn := (projectedTrace_callAt S epochOf rho hn y j c).mp hc
  obtain ⟨r, q, e, he, hjr, ht, hnode, _⟩ :=
    nativeTrace_time_event S epochOf rho hn hv hcn.2
  have hDe : D ≤ e.time := by
    rwa [projectedTrace_time, ht] at hread
  obtain ⟨i, hir, u, hud, horigin⟩ := held_before_origin S epochOf rho hv he hh
    (hdD.trans_le hDe)
  rcases horigin with ⟨hsend, hrelease⟩ | hdelivery
  · have hd' : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
        some (rho.ownKey (rho.key x), t, p, B) := by
      simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using hd
    have hkey := released_carrier_signer S epochOf rho hn hsend hrelease hd'
    exact hown (by simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using hkey)
  · have htu := received_forward_stamp_le_of_stamp_at S epochOf rho hn hv
      hdelivery (.refl _) hx hd
    obtain ⟨k, hk, hlo, hb, htime⟩ := received_forward_block_between S epochOf rho hn hv
      hdelivery hd htu (hud.trans_lt hdD) hir
    have hbound : nativeCutMap S epochOf rho hn r ≤ j := hjr ▸ Nat.le_add_right _ _
    refine ⟨k, hk.le.trans hbound, hlo, ?_, htime⟩
    simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using hb

/-- A released carrier is delivered at the processing cut's own deadline,
with the publication stamp as the lower time bound. -/
theorem projectedTrace_carrier_block_delivered (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {g : Time} (hnet : rho.log.PSync rho.point g)
    {x y : Fin (Fintype.card V)} {j : Nat} {t : Time}
    {o : Wire (Fintype.card V) S.vote}
    {p : Option (Wire (Fintype.card V) S.vote)} {B : Blk (S.params (pubOf E) hn)}
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (x, t, p, B))
    (hrel : rho.releases (rho.key x) o t) (hx : rho.key x ∉ rho.faultyAt t)
    (ht : 0 ≤ t)
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j))
    (hj : (projectedTrace S epochOf rho hn).IsCall y j)
    (hdeadline : (projectedTrace S epochOf rho hn).deadline y j (max t g)
      (S.params (pubOf E) hn).Δ ≤ (projectedTrace S epochOf rho hn).time j)
    (hown : ∀ k, (projectedTrace S epochOf rho hn).IsCall y k →
      t < (projectedTrace S epochOf rho hn).deadline y k (max t g)
        (S.params (pubOf E) hn).Δ →
      (projectedTrace S epochOf rho hn).deadline y k (max t g)
        (S.params (pubOf E) hn).Δ ≤ (projectedTrace S epochOf rho hn).time k →
      x = y → ∃ q ≤ k, t ≤ (projectedTrace S epochOf rho hn).time q ∧
        (projectedTrace S epochOf rho hn).BlockCallAt y q B ∧
        (projectedTrace S epochOf rho hn).time q <
          (projectedTrace S epochOf rho hn).deadline y k (max t g)
            (S.params (pubOf E) hn).Δ) :
    (projectedTrace S epochOf rho hn).BlockDeliveredBy y j t (max t g) B := by
  let tr := projectedTrace S epochOf rho hn
  have hr := projectedTrace_localRun S epochOf rho hn hv hcol
  have hhor : tr.time j ≤ rho.horizon :=
    ((nativeTrace_awake_iff S epochOf rho hn y _).mp
      ((projectedTrace_awake S epochOf rho hn y _).mp
        (projectedTrace_awake_of_call S epochOf rho hn hv hj))).2.2
  obtain ⟨k, hkj, ⟨hlo, hb⟩, htime⟩ :=
    RunTrace.service_at_processing_cut_of_time_mono hr.time_mono hr.antitone
      (inScope := fun k => tr.deadline y k (max t g) (S.params (pubOf E) hn).Δ ≤
        rho.horizon)
      (processed := fun k => t ≤ tr.time k ∧ tr.BlockCallAt y k B)
      (fun hkj _ h =>
        (RunTrace.deadline_mono_cut_of_time_mono tr hr.time_mono y _ _ hkj).trans h)
      (by
        intro k hy hk hhor hdl
        have hrow : ¬ rho.log.fgAtt o := by
          rw [forwardObj_of_decodeForward _ _ _ _ _ _ hd]
          change ¬ isFGAtt (forwardObj (S.params (pubOf E) hn) x t p B)
          simp only [forwardObj, isFGAtt, IsAttObj, not_false_eq_true]
        obtain ⟨d, hh, hdD⟩ := projectedTrace_publication_held_before_psync
          S epochOf rho hn hv hcol hnet hrel hx hrow hy hk ht hhor hdl
        have hlt : t < tr.deadline y k (max t g) (S.params (pubOf E) hn).Δ := by
          have hΔ : 0 < (S.params (pubOf E) hn).Δ := E.ΔAC_pos
          exact lt_of_le_of_lt (le_max_left t g)
            ((lt_add_of_pos_right _ hΔ).trans_le (RunTrace.self_add_le_deadline _ _ _ _ _))
        obtain ⟨q, hqk, hlo, hb, htime⟩ := held_forward_block_before_call S epochOf rho hn hv
          hd hx hh hdD hk hdl (hown k hk hlt hdl)
        obtain ⟨acc, hc⟩ := hb
        exact ⟨q, hqk, ⟨_, hc⟩, ⟨hlo, acc, hc⟩, htime⟩)
      hy hj (hdeadline.trans hhor) hdeadline
  exact ⟨k, hkj, hlo, hb, htime⟩

/-- A source block call and its same-clock carrier discharge self-service as
well as network receipt. Equal-time event ordering needs no extra premise. -/
theorem projectedTrace_block_delivered_of_carrier (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {g : Time} (hnet : rho.log.PSync rho.point g)
    {x y : Fin (Fintype.card V)} {i j : Nat}
    {o : Wire (Fintype.card V) S.vote}
    {p : Option (Wire (Fintype.card V) S.vote)} {B : Blk (S.params (pubOf E) hn)}
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (x, (projectedTrace S epochOf rho hn).time i, p, B))
    (hrel : rho.releases (rho.key x) o ((projectedTrace S epochOf rho hn).time i))
    (hx : rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    (hi : (projectedTrace S epochOf rho hn).BlockCallAt x i B)
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j))
    (hj : (projectedTrace S epochOf rho hn).IsCall y j)
    (hdeadline : (projectedTrace S epochOf rho hn).deadline y j
      (max ((projectedTrace S epochOf rho hn).time i) g) (S.params (pubOf E) hn).Δ ≤
        (projectedTrace S epochOf rho hn).time j) :
    (projectedTrace S epochOf rho hn).BlockDeliveredBy y j
      ((projectedTrace S epochOf rho hn).time i)
      (max ((projectedTrace S epochOf rho hn).time i) g) B := by
  apply projectedTrace_carrier_block_delivered S epochOf rho hn hv hcol hnet hd hrel hx
    (projectedTrace_time_nonneg S epochOf rho hn hv i) hy hj hdeadline
  intro k _ hlt hdl hxy
  subst x
  have hik : i ≤ k := by
    by_contra hnlt
    have hki := projectedTrace_time_mono S epochOf rho hn hv (Nat.le_of_not_ge hnlt)
    exact (not_lt_of_ge hki) (hlt.trans_le hdl)
  exact ⟨i, hik, le_rfl, hi, hlt⟩

/-- Native block service includes both accepted receipts and ordinary own
block origins, using actual same-clock forwarding publications. -/
theorem projectedTrace_block_service (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {g : Time} (hnet : rho.log.PSync rho.point g)
    {x : Fin (Fintype.card V)} {i : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hx : rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    (hi : (projectedTrace S epochOf rho hn).AcceptAt x i B ∨
      (projectedTrace S epochOf rho hn).OwnBlockAt x i B)
    (y : Fin (Fintype.card V)) (j : Nat)
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j))
    (hj : (projectedTrace S epochOf rho hn).IsCall y j)
    (hd : (projectedTrace S epochOf rho hn).deadline y j
      (max ((projectedTrace S epochOf rho hn).time i) g) (S.params (pubOf E) hn).Δ ≤
        (projectedTrace S epochOf rho hn).time j) :
    (projectedTrace S epochOf rho hn).BlockDeliveredBy y j
      ((projectedTrace S epochOf rho hn).time i)
      (max ((projectedTrace S epochOf rho hn).time i) g) B := by
  have ha := hi.elim id (projectedTrace_ownBlockAt_accept S epochOf rho hn hv hcol hx)
  have hc := (projectedTrace_callAt S epochOf rho hn _ _ _).mp ha
  have hxn : rho.key x ∉ rho.faultyAt ((nativeTrace S epochOf rho hn).time i) := by
    simpa only [projectedTrace_time] using hx
  obtain ⟨hroot, hpnone, _⟩ := nativeTrace_block_observed S epochOf rho hn hv hc hxn
  obtain ⟨a, t, hsend, ht, hsource⟩ :=
    nativeTrace_acceptance_carrier_or_proposal S epochOf rho hn hv hc
  have hxt : rho.key x ∉ rho.faultyAt t := ht ▸ hxn
  have hcarrier : ∃ p, let o := forwardObj (S.params (pubOf E) hn) x t p B
      rho.releases (rho.key x) o t ∧
      decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
        some (x, t, p, B) := by
    rcases hsource with hrelease | ⟨p, hr, _, hdecode⟩
    · obtain ⟨p, hrel, _, hdecode⟩ :=
        released_proposal_carrier S epochOf rho hn hv hcol hsend hrelease hxt hpnone hroot
      exact ⟨p, hrel, hdecode⟩
    · exact ⟨p, ⟨a, hsend, hr⟩, hdecode⟩
  obtain ⟨p, hrel, hdecode⟩ := hcarrier
  have htime : (projectedTrace S epochOf rho hn).time i = t := by
    rw [projectedTrace_time, ht]
  rw [← htime] at hrel hdecode
  exact projectedTrace_block_delivered_of_carrier S epochOf rho hn hv hcol hnet
    hdecode hrel hx ⟨true, ha⟩ hy hj hd

end Consensus.Goldilocks.Dynasty.Simulation

end
