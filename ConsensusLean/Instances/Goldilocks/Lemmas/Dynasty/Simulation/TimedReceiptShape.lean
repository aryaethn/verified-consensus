module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSegments
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.EngineQueue

/-! Canonical receipt boundaries in delivery and private-clock engine cut lists. -/

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

theorem receiptShape_onBlock (self : Fin sp.n) (st : NodeState (goldilocksNode sp) R)
    (t : Time) (B : (goldilocksNode sp).Blk) :
    ReceiptShape (Node.onBlock AsChainShape.encodeAC self st t B).2 := by
  rcases Node.onBlock_cuts_cases AsChainShape.encodeAC self t st B with
      h | h | ⟨fg, _, _, h⟩ <;> rw [h]
  · exact .nil
  · exact .tagged _ _ (.block B) (by rw [admissionTag_eq]) .nil
  · exact .accepted B _ [] rfl .nil

theorem receiptShape_processOneCuts (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) : ReceiptShape (processOneCuts io hs st o) := by
  cases he : Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs o with
  | none => rw [processOneCuts_none io hs st o he]; exact .nil
  | some e =>
    cases e with
    | block B =>
      rw [processOneCuts_block io hs st o B he]
      exact receiptShape_onBlock _ _ _ _
    | message m =>
      rw [processOneCuts_message io hs st o m he]
      exact .tagged _ [] (.message m) (by rw [admissionTag_eq]; rfl) .nil
    | attestation a =>
      rw [processOneCuts_attestation io hs st o a he]
      exact .tagged _ [] (.attestation a) (by rw [admissionTag_eq]) .nil
    | tick x due => rw [processOneCuts_tick io hs st o x due he]; exact .nil
    | restart => rw [processOneCuts_restart io hs st o he]; exact .nil

mutual
theorem receiptShape_visitCuts (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) : ReceiptShape (visitCuts io hs st o) := by
  classical
  cases o with
  | mk a m cs =>
    rw [visitCuts_mk]
    dsimp only
    split
    · exact receiptShape_processOneCuts io hs st _
    · exact receiptShape_append (receiptShape_processOneCuts io hs st _)
        (receiptShape_visitListCuts io hs _ cs)

theorem receiptShape_visitListCuts (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (os : List (Wire sp.n binding)) : ReceiptShape (visitListCuts io hs st os) := by
  cases os with
  | nil => rw [visitListCuts_nil]; exact .nil
  | cons o os =>
    rw [visitListCuts_cons]
    exact receiptShape_append (receiptShape_visitCuts io hs st o)
      (receiptShape_visitListCuts io hs _ os)
end

theorem receiptShape_admissionCuts (as : List (FG.Att sp.n)) :
    ReceiptShape (admissionCuts as) := by
  induction as with
  | nil => rw [admissionCuts_nil]; exact .nil
  | cons a as ih =>
    rw [admissionCuts_cons]
    exact .tagged _ _ (.attestation a) (by rw [admissionTag_eq]) ih

theorem receiptShape_pollCuts (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) (hd : st.envelope.fgDue = false) :
    ReceiptShape (pollCuts release st) := by
  have hf : (afterFlush release st).envelope.fgDue = false := by
    rw [afterFlush_eq]
    split <;> exact hd
  rw [pollCuts_eq]
  dsimp only
  rw [hf]
  simp only [Bool.false_eq_true, ite_false, List.append_nil]
  split
  · exact receiptShape_admissionCuts _
  · exact .nil

theorem receiptShape_recordOwnCuts (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (hs : List (Blocks.Header Info × Nat)) :
    ReceiptShape (recordOwnCuts st o hs) := by
  rw [recordOwnCuts_eq]
  split
  · rw [recordBlockCuts_eq]
    split
    · exact receiptShape_onBlock _ _ _ _
    · exact .nil
  · exact .nil

open Shape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
theorem receiptShape_releaseCuts (k : Model.Key (pubOf E))
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        cs :
    ReceiptShape (releaseCuts S epochOf rho hn k nd cs) := by
  induction cs generalizing nd with
  | nil => rw [releaseCuts_nil]; exact .nil
  | cons c cs ih =>
    rw [releaseCuts_cons]
    split
    · exact receiptShape_append (receiptShape_recordOwnCuts _ _ _) (ih _)
    · exact ih _

omit [DecidableEq V] in
theorem receiptShape_dutyCuts_poll (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) t
    (hd : (nd.st.1 hn).envelope.fgDue = false) :
    ReceiptShape (dutyCuts S epochOf rho hn v nd (.poll t)) := by
  rw (config := { transparency := .default }) [dutyCuts_eq]
  split
  · apply receiptShape_append
    · rw [actCuts_poll]
      exact receiptShape_pollCuts _ _ hd
    · exact receiptShape_releaseCuts S epochOf rho hn _ _ _
  · exact .nil

omit [DecidableEq V] in
theorem receiptShape_engineDeliveryCuts (v : V) t
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) o
    (ht : 0 ≤ t) (hd : (nd.st.1 hn).envelope.fgDue = false) :
    ReceiptShape (engineDeliveryCuts S epochOf rho hn v t nd o) := by
  rw [engineDeliveryCuts_eq, dutiesGossipCuts_eq]
  apply receiptShape_append (receiptShape_visitCuts _ _ _ _)
  apply receiptShape_append
  · have hlist :
      (protoOf
          (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).deliverDuties t =
        [.poll t.toNat] := Goldilocks.Simulation.deliverDuties_eq S t ht
    rw (config := { transparency := .default })
      [hlist, dutiesCuts_cons, dutiesCuts_nil, List.append_nil]
    apply receiptShape_dutyCuts_poll S epochOf rho hn
    exact (process_due (nd.st.1 hn) o _).trans hd
  · exact receiptShape_releaseCuts S epochOf rho hn _ _ _

theorem receiptShape_timedDelivery (hv : rho.ExecutionValid) {v : V} {i : Nat} {t : Time}
    {o : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some (.deliver v o t)) :
    ReceiptShape ((timedCutsAt S epochOf rho hn v i).map Prod.snd) := by
  have hl : (timedCutsAt S epochOf rho hn v i).map Prod.snd =
      engineEventCuts S epochOf rho hn v (rho.stateBefore i) (.deliver v o t) := by
    rw [timedCutsAt_eq S epochOf rho hn v he, List.map_map]
    exact congrFun List.map_id_fun _
  rw [hl, engineEventCuts_deliver, ite_eq_left rfl]
  exact receiptShape_engineDeliveryCuts S epochOf rho hn v t _ o
    (hv.in_horizon _ (List.mem_of_getElem? he)).1 (engine_outbox_due S epochOf rho hn hv v i).2

omit [DecidableEq V] in
theorem receiptShape_privateDuties (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (ShapeDuty S.vote.Kind))
    (hds : ∀ d ∈ ds, (∃ t, d = .poll t) ∨ ∃ t, d = .pollPropose t)
    (hsel : rho.ownKey v ∈ rho.sel .poll)
    (hp : ¬ (S.params (pubOf E) hn).toParams.IsPublic (nd.st.1 hn).envelope.now)
    (hd : (nd.st.1 hn).envelope.fgDue = false) :
    ReceiptShape (dutiesCuts S epochOf rho hn v nd ds) := by
  induction ds generalizing nd with
  | nil =>
    rw (config := { transparency := .default }) [dutiesCuts_nil]
    exact .nil
  | cons d ds ih =>
    rw (config := { transparency := .default }) [dutiesCuts_cons]
    have htail : ∀ d ∈ ds, (∃ t, d = .poll t) ∨ ∃ t, d = .pollPropose t :=
      fun d hm => hds d (List.mem_cons_of_mem _ hm)
    rcases hds d List.mem_cons_self with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · apply receiptShape_append (receiptShape_dutyCuts_poll S epochOf rho hn _ _ _ hd)
      apply ih _ htail
      · rw (config := { transparency := .default }) [dutyStep_poll_now S epochOf rho hn _ _ _ hsel]
        exact hp
      · exact dutyStep_poll_due S epochOf rho hn _ _ _ hsel
    · have he : NodeAsChainShape.nodeTick
          (AsChainShape.adapter (S.sign (pubOf E)) (S.release (pubOf E)))
          (nd.st.1 hn) = nd.st.1 hn := by
        unfold NodeAsChainShape.nodeTick
        dsimp only [AsChainShape.adapter]
        rw (config := { transparency := .default }) [ite_eq_right hp]
      apply receiptShape_append
      · rw (config := { transparency := .default }) [dutyCuts_eq]
        split
        · apply receiptShape_append
          · rw (config := { transparency := .default })
              [actCuts_pollPropose, tickCuts_eq, ite_eq_right hp]
            exact .nil
          · exact receiptShape_releaseCuts S epochOf rho hn _ _ _
        · exact .nil
      · apply ih _ htail
        · rw (config := { transparency := .default })
            [dutyStep_pollPropose_state S epochOf rho hn _ _ _ hsel, he]
          exact hp
        · rw (config := { transparency := .default })
            [dutyStep_pollPropose_state S epochOf rho hn _ _ _ hsel, he]
          exact hd

omit [DecidableEq V] in
theorem receiptShape_enginePrivateTick (v : V) t
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ht : 0 ≤ t) (hsel : rho.ownKey v ∈ rho.sel .poll)
    (hp : ¬ (S.params (pubOf E) hn).toParams.IsPublic t)
    (hd : (nd.st.1 hn).envelope.fgDue = false) :
    ReceiptShape (engineTickCuts S epochOf rho hn v t nd) := by
  rw [engineTickCuts_eq]
  split
  · rw [dutiesGossipCuts_eq]
    apply receiptShape_append
    · have hprop : (skeleton (pubOf E) S.vote).proposeAt t = [] := by
        rcases Goldilocks.Simulation.Skeleton.proposeAt_cases (skeleton (pubOf E) S.vote) t with
          ⟨he, _⟩ | ⟨s, _, _, hs⟩
        · exact he
        · apply (hp _).elim
          rw [hs, ← Goldilocks.Simulation.slotTime_eq S hn s]
          exact (S.params (pubOf E) hn).toParams.slotTime_public s
      have hlist : (protoOf
          (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties t
          =
          [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat,
            .poll t.toNat, .poll t.toNat] := by
        change (skeleton (pubOf E) S.vote).duties t = _
        simp only [Skeleton.duties, Skeleton.stepAt, skeleton, ht, ite_true,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append]
        simp only [List.nil_append]
        rw (config := { transparency := .default }) [hprop]
        rfl
      refine receiptShape_privateDuties S epochOf rho hn v _ _ ?_ hsel ?_ ?_
      · rw [hlist]
        intro d hm
        change d ∈ ([.poll t.toNat, .poll t.toNat, .pollPropose t.toNat,
          .poll t.toNat, .poll t.toNat] : List (ShapeDuty S.vote.Kind)) at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl <;>
          first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩
      · exact hp
      · exact hd
    · exact receiptShape_releaseCuts S epochOf rho hn _ _ _
  · exact .nil

theorem receiptShape_timedPrivateTick (hv : rho.ExecutionValid) {v : V} {i : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t))
    (hp : ¬ (S.params (pubOf E) hn).toParams.IsPublic t) :
    ReceiptShape ((timedCutsAt S epochOf rho hn v i).map Prod.snd) := by
  have hl : (timedCutsAt S epochOf rho hn v i).map Prod.snd =
      engineEventCuts S epochOf rho hn v (rho.stateBefore i) (.tick v t) := by
    rw [timedCutsAt_eq S epochOf rho hn v he, List.map_map]
    exact congrFun List.map_id_fun _
  rw [hl, engineEventCuts_tick, ite_eq_left rfl]
  exact receiptShape_enginePrivateTick S epochOf rho hn v t _
    (hv.in_horizon _ (List.mem_of_getElem? he)).1 (engine_poll_selected S epochOf rho hv v)
    hp (engine_outbox_due S epochOf rho hn hv v i).2

theorem nativeSegmentStart_eq_iff (hv : rho.ExecutionValid) {i a q : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some e)
    (ha : a < (timedCutsAt S epochOf rho hn e.node i).length)
    (hstart : nativeSegmentStart S epochOf rho hn i a = a)
    (hq : q < (timedCutsAt S epochOf rho hn e.node i).length) :
    nativeSegmentStart S epochOf rho hn i q = a ↔
      a ≤ q ∧ q < a + nativeSegmentLength S epochOf rho hn i a := by
  classical
  cases e with
  | deliver v o t =>
    simp only [nativeSegmentStart_eq, he] at hstart ⊢
    simp only [nativeSegmentLength_eq, he]
    exact receiptStart_eq_iff (receiptShape_timedDelivery S epochOf rho hn hv he)
      (by simpa only [List.length_map, Model.Event.node] using ha) hstart
      (by simpa only [List.length_map, Model.Event.node] using hq)
  | tick v t =>
    by_cases hp : (S.params (pubOf E) hn).toParams.IsPublic t
    · simp only [nativeSegmentStart_eq, he, hp, ite_true] at hstart ⊢
      simp only [nativeSegmentLength_eq, he, hp, ite_true, List.length_map]
      omega
    · simp only [nativeSegmentStart_eq, he, hp, ite_false] at hstart ⊢
      simp only [nativeSegmentLength_eq, he, hp, ite_false]
      exact receiptStart_eq_iff (receiptShape_timedPrivateTick S epochOf rho hn hv he hp)
        (by simpa only [List.length_map, Model.Event.node] using ha) hstart
        (by simpa only [List.length_map, Model.Event.node] using hq)
  | restart v t =>
    simp only [nativeSegmentStart_eq, he] at hstart ⊢
    simp only [nativeSegmentLength_eq, he, List.length_map]
    omega

theorem nativeSegmentLength_bound {i a : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some e)
    (ha : a < (timedCutsAt S epochOf rho hn e.node i).length)
    (hstart : nativeSegmentStart S epochOf rho hn i a = a) :
    0 < nativeSegmentLength S epochOf rho hn i a ∧
      a + nativeSegmentLength S epochOf rho hn i a ≤
          (timedCutsAt S epochOf rho hn e.node i).length := by
  classical
  cases e with
  | deliver v o t =>
    simp only [nativeSegmentLength_eq, he]
    exact ⟨receiptLength_pos _ _, by
      simpa only [List.length_map, Model.Event.node] using
        receiptLength_bound (cs := (timedCutsAt S epochOf rho hn v i).map Prod.snd)
          (by simpa only [List.length_map, Model.Event.node] using ha)⟩
  | tick v t =>
    by_cases hp : (S.params (pubOf E) hn).toParams.IsPublic t
    · simp only [nativeSegmentStart_eq, he, hp, ite_true] at hstart
      simp only [nativeSegmentLength_eq, he, hp, ite_true, List.length_map]
      omega
    · simp only [nativeSegmentLength_eq, he, hp, ite_false]
      exact ⟨receiptLength_pos _ _, by
        simpa only [List.length_map, Model.Event.node] using
          receiptLength_bound (cs := (timedCutsAt S epochOf rho hn v i).map Prod.snd)
            (by simpa only [List.length_map, Model.Event.node] using ha)⟩
  | restart v t =>
    simp only [nativeSegmentStart_eq, he] at hstart
    simp only [nativeSegmentLength_eq, he, List.length_map]
    omega

theorem nativeSegmentLabels_length {i a : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some e)
    (ha : a < (timedCutsAt S epochOf rho hn e.node i).length)
    (hstart : nativeSegmentStart S epochOf rho hn i a = a) :
    (nativeSegmentLabels S epochOf rho hn i a).length = nativeSegmentLength S epochOf rho hn i
        a := by
  have hb := (nativeSegmentLength_bound S epochOf rho hn he ha hstart).2
  rw [nativeSegmentLabels_eq, he, List.length_take, List.length_drop, List.length_map]
  exact Nat.min_eq_left (by omega)

theorem nativeSegmentLabels_getElem {i a q : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some e) (hq : q < nativeSegmentLength S epochOf rho hn i a) :
    (nativeSegmentLabels S epochOf rho hn i a)[q]? =
      ((timedCutsAt S epochOf rho hn e.node i)[a + q]?).map Prod.snd := by
  rw [nativeSegmentLabels_eq, he, List.getElem?_take_of_lt hq, List.getElem?_drop,
    List.getElem?_map]

theorem nativeSegmentLabels_delivery_tag (hv : rho.ExecutionValid) {v : V} {i a : Nat}
    {t : Time}
        {o : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some (.deliver v o t))
    (ha : a < (timedCutsAt S epochOf rho hn v i).length)
    (hstart : nativeSegmentStart S epochOf rho hn i a = a) :
    ∃ tag, deliveryTag (nativeSegmentLabels S epochOf rho hn i a) = some tag := by
  have hs : receiptStart ((timedCutsAt S epochOf rho hn v i).map Prod.snd) a = a := by
    simpa only [nativeSegmentStart_eq, he, Model.Event.node] using hstart
  obtain ⟨c, tag, hc, ht⟩ := receiptStart_tagged
    (receiptShape_timedDelivery S epochOf rho hn hv he)
        (by simpa only [List.length_map] using ha) hs
  have hlen := nativeSegmentLength_bound S epochOf rho hn he ha hstart
  have hhead : (nativeSegmentLabels S epochOf rho hn i a)[0]? = some c := by
    rw [nativeSegmentLabels_getElem S epochOf rho hn he hlen.1, Nat.add_zero]
    simpa only [List.getElem?_map, Model.Event.node] using hc
  cases hl : nativeSegmentLabels S epochOf rho hn i a with
  | nil => simp only [hl, List.getElem?_nil] at hhead; contradiction
  | cons d ds =>
    simp only [hl, List.getElem?_cons_zero, Option.some.injEq] at hhead
    subst d
    exact ⟨tag, by rw [deliveryTag_eq, List.filterMap_cons, ht]; rfl⟩

theorem nativeSegmentLabels_private_tick_tag (hv : rho.ExecutionValid) {v : V} {i a : Nat}
    {t : Time} (he : rho.events[i]? = some (.tick v t))
    (hp : ¬ (S.params (pubOf E) hn).toParams.IsPublic t)
    (ha : a < (timedCutsAt S epochOf rho hn v i).length)
    (hstart : nativeSegmentStart S epochOf rho hn i a = a) :
    ∃ tag, deliveryTag (nativeSegmentLabels S epochOf rho hn i a) = some tag := by
  have hs : receiptStart ((timedCutsAt S epochOf rho hn v i).map Prod.snd) a = a := by
    simpa only [nativeSegmentStart_eq, he, hp, ite_false, Model.Event.node] using hstart
  obtain ⟨c, tag, hc, ht⟩ := receiptStart_tagged
    (receiptShape_timedPrivateTick S epochOf rho hn hv he hp)
    (by simpa only [List.length_map] using ha) hs
  have hlen := nativeSegmentLength_bound S epochOf rho hn he ha hstart
  have hhead : (nativeSegmentLabels S epochOf rho hn i a)[0]? = some c := by
    rw [nativeSegmentLabels_getElem S epochOf rho hn he hlen.1, Nat.add_zero]
    simpa only [List.getElem?_map, Model.Event.node] using hc
  cases hl : nativeSegmentLabels S epochOf rho hn i a with
  | nil => simp only [hl, List.getElem?_nil] at hhead; contradiction
  | cons d ds =>
    simp only [hl, List.getElem?_cons_zero, Option.some.injEq] at hhead
    subst d
    exact ⟨tag, by rw [deliveryTag_eq, List.filterMap_cons, ht]; rfl⟩

end Consensus.Goldilocks.Dynasty.Simulation
end
