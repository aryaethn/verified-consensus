module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedAdmissionTags
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.EngineQueue
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTickLabels

public section

/-! # Admission coverage of native receipts

A receipt traversal with no labelled admission has no cuts. This uses the
native handler, including refusals and recursively processed children.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation
open Goldilocks.AsChainShape
variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

private theorem no_admission_append {cs ds : List (Cut (goldilocksNode sp))}
    (h : deliveryTag (cs ++ ds) = none) :
    deliveryTag cs = none ∧ deliveryTag ds = none := by
  rw [deliveryTag_eq, List.filterMap_append, List.head?_eq_none_iff,
    List.append_eq_nil_iff] at h
  exact ⟨by rw [deliveryTag_eq, List.head?_eq_none_iff]; exact h.1,
    by rw [deliveryTag_eq, List.head?_eq_none_iff]; exact h.2⟩

theorem processOneCuts_eq_nil_of_no_admission (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (h : deliveryTag (processOneCuts io hs st o) = none) :
    processOneCuts io hs st o = [] := by
  cases he : Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs o with
  | none => exact processOneCuts_none io hs st o he
  | some e =>
    cases e with
    | tick x due => exact processOneCuts_tick io hs st o x due he
    | restart => exact processOneCuts_restart io hs st o he
    | block b =>
      rw [processOneCuts_block io hs st o b he] at h ⊢
      rcases Node.onBlock_cuts_cases AsChainShape.encodeAC st.envelope.self
          st.envelope.now st.node b with hn | hn | ⟨fg, _, _, hn⟩
      · exact hn
      · rw [hn] at h; simp [deliveryTag_eq, admissionTag_eq] at h
      · rw [hn] at h; simp [deliveryTag_eq, admissionTag_eq] at h
    | message m =>
      rw [processOneCuts_message io hs st o m he] at h
      simp [Node.onMessage, Node.acCall, deliveryTag_eq, admissionTag_eq] at h
    | attestation a =>
      rw [processOneCuts_attestation io hs st o a he] at h
      simp [Node.onAttestation, deliveryTag_eq, admissionTag_eq] at h

mutual
theorem visitCuts_eq_nil_of_no_admission (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (h : deliveryTag (visitCuts io hs st o) = none) :
    visitCuts io hs st o = [] := by
  classical
  cases o with
  | mk a m cs =>
    rw [visitCuts_mk] at h ⊢
    dsimp only at h ⊢
    split at h
    · rename_i hr
      rw [ite_eq_left hr]
      exact processOneCuts_eq_nil_of_no_admission io hs st _ h
    · rename_i hr
      rw [ite_eq_right hr]
      obtain ⟨hp, ht⟩ := no_admission_append h
      rw [processOneCuts_eq_nil_of_no_admission io hs st _ hp,
        visitListCuts_eq_nil_of_no_admission io hs _ cs ht, List.nil_append]

theorem visitListCuts_eq_nil_of_no_admission (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (os : List (Wire sp.n binding)) (h : deliveryTag (visitListCuts io hs st os) = none) :
    visitListCuts io hs st os = [] := by
  cases os with
  | nil => exact visitListCuts_nil io hs st
  | cons o os =>
    rw [visitListCuts_cons] at h ⊢
    obtain ⟨ho, hos⟩ := no_admission_append h
    rw [visitCuts_eq_nil_of_no_admission io hs st o ho,
      visitListCuts_eq_nil_of_no_admission io hs _ os hos, List.nil_append]
end

theorem visitCuts_has_admission (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (h : visitCuts io hs st o ≠ []) :
    ∃ tag, deliveryTag (visitCuts io hs st o) = some tag := by
  exact Option.ne_none_iff_exists'.mp (fun hn =>
    h (visitCuts_eq_nil_of_no_admission io hs st o hn))

theorem admissionCuts_eq_nil_of_no_admission (as : List (FG.Att sp.n))
    (h : deliveryTag (admissionCuts as : List (Cut (goldilocksNode sp))) = none) :
    admissionCuts as = ([] : List (Cut (goldilocksNode sp))) := by
  cases as with
  | nil => exact admissionCuts_nil
  | cons a as =>
    rw [admissionCuts_cons] at h
    change deliveryTag ([.fg (.attestation a)] ++ admissionCuts as) = none at h
    have hp := (no_admission_append h).1
    simp [deliveryTag_eq, admissionTag_eq] at hp

theorem pollCuts_eq_nil_of_no_admission (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) (hd : st.envelope.fgDue = false)
    (h : deliveryTag (pollCuts release st) = none) : pollCuts release st = [] := by
  have hf : (afterFlush release st).envelope.fgDue = false := by
    rw [afterFlush_eq]
    split <;> exact hd
  rw [pollCuts_eq] at h ⊢
  dsimp only at h ⊢
  rw [hf] at h ⊢
  simp only [Bool.false_eq_true, ite_false, List.append_nil] at h ⊢
  split at h
  · rename_i hr
    rw [ite_eq_left hr]
    exact admissionCuts_eq_nil_of_no_admission _ h
  · rename_i hr
    rw [ite_eq_right hr]

private theorem blockCuts_eq_nil_of_no_admission (st : AsChainShape.State sp R binding)
    (b : (goldilocksNode sp).Blk)
    (h : deliveryTag (Node.onBlock AsChainShape.encodeAC st.envelope.self
      st.node st.envelope.now b).2 = none) :
    (Node.onBlock AsChainShape.encodeAC st.envelope.self st.node st.envelope.now b).2 = [] := by
  rcases Node.onBlock_cuts_cases AsChainShape.encodeAC st.envelope.self
      st.envelope.now st.node b with hn | hn | ⟨fg, _, _, hn⟩
  · exact hn
  · rw [hn] at h; simp [deliveryTag_eq, admissionTag_eq] at h
  · rw [hn] at h; simp [deliveryTag_eq, admissionTag_eq] at h

private theorem recordOwnCuts_eq_nil_of_no_admission (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) hs (h : deliveryTag (recordOwnCuts st o hs) = none) :
    recordOwnCuts st o hs = [] := by
  rw [recordOwnCuts_eq] at h ⊢
  split
  · dsimp only at h
    rw [recordBlockCuts_eq] at h ⊢
    split at h
    · exact blockCuts_eq_nil_of_no_admission st _ h
    · rfl
  · rfl

open Shape
open Consensus.Model (pubOf protoOf)
variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
theorem releaseCuts_eq_nil_of_no_admission (k : Model.Key (pubOf E))
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        cs
    (h : deliveryTag (releaseCuts S epochOf rho hn k nd cs) = none) :
    releaseCuts S epochOf rho hn k nd cs = [] := by
  induction cs generalizing nd with
  | nil => exact releaseCuts_nil S epochOf rho hn k nd
  | cons c cs ih =>
    rw [releaseCuts_cons] at h ⊢
    split at h
    · rename_i hr
      rw [ite_eq_left hr]
      obtain ⟨hc, ht⟩ := no_admission_append h
      rw [recordOwnCuts_eq_nil_of_no_admission _ _ _ hc, ih _ ht, List.nil_append]
    · rename_i hr
      rw [ite_eq_right hr]
      exact ih nd h

omit [DecidableEq V] in
theorem dutyCuts_poll_eq_nil_of_no_admission (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        t
    (hd : (nd.st.1 hn).envelope.fgDue = false)
    (h : deliveryTag (dutyCuts S epochOf rho hn v nd (.poll t)) = none) :
    dutyCuts S epochOf rho hn v nd (.poll t) = [] := by
  rw (config := { transparency := .default }) [dutyCuts_eq] at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i hr
    rw [ite_eq_left hr]
    obtain ⟨hc, ht⟩ := no_admission_append h
    rw [actCuts_poll] at hc ⊢
    rw [pollCuts_eq_nil_of_no_admission _ _ hd hc,
      releaseCuts_eq_nil_of_no_admission S epochOf rho hn _ _ _ ht, List.nil_append]
  · rename_i hr
    rw [ite_eq_right hr]

omit [DecidableEq V] in
theorem engineDeliveryCuts_eq_nil_of_no_admission (v : V) t
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        o
    (ht : 0 ≤ t) (hd : (nd.st.1 hn).envelope.fgDue = false)
    (h : deliveryTag (engineDeliveryCuts S epochOf rho hn v t nd o) = none) :
    engineDeliveryCuts S epochOf rho hn v t nd o = [] := by
  rw [engineDeliveryCuts_eq] at h ⊢
  obtain ⟨hr, hdut⟩ := no_admission_append h
  rw [visitCuts_eq_nil_of_no_admission _ _ _ _ hr, List.nil_append]
  rw [dutiesGossipCuts_eq] at hdut ⊢
  dsimp only at hdut ⊢
  obtain ⟨hds, hg⟩ := no_admission_append hdut
  rw [releaseCuts_eq_nil_of_no_admission S epochOf rho hn _ _ _ hg, List.append_nil]
  have hlist : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
      E).deliverDuties
      t =
      [.poll t.toNat] := Goldilocks.Simulation.deliverDuties_eq S t ht
  rw (config := { transparency := .default })
    [hlist, dutiesCuts_cons, dutiesCuts_nil, List.append_nil] at hds ⊢
  apply dutyCuts_poll_eq_nil_of_no_admission S epochOf rho hn v _ _ _ hds
  exact (process_due (nd.st.1 hn) o _).trans hd

theorem timedDelivery_has_admission (hv : rho.ExecutionValid) {v : V} {i : Nat} {t : Time}
    {o : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some (.deliver v o t))
    (hne : timedCutsAt S epochOf rho hn v i ≠ []) :
    ∃ tag, deliveryTag ((timedCutsAt S epochOf rho hn v i).map Prod.snd) = some tag := by
  apply Option.ne_none_iff_exists'.mp
  intro h
  have hl := timedCutsAt_labels S epochOf rho hn he
  change (timedCutsAt S epochOf rho hn v i).map Prod.snd = _ at hl
  rw [hl, engineEventCuts_deliver] at h
  simp only [Model.Event.node, ite_true] at h
  have hz := engineDeliveryCuts_eq_nil_of_no_admission S epochOf rho hn v t _ o
    (hv.in_horizon _ (List.mem_of_getElem? he)).1 (engine_outbox_due S epochOf rho hn hv v i).2 h
  have hmap : (timedCutsAt S epochOf rho hn v i).map Prod.snd = [] := by
    rw [hl, engineEventCuts_deliver]
    simp only [Model.Event.node, ite_true, hz]
  exact hne (List.map_eq_nil_iff.mp hmap)

end Consensus.Goldilocks.Dynasty.Simulation
end
