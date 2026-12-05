module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OwnCarried
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WrapRun
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease

/-! # What a node releases carries AC messages it has seen

A draining duty releases its outbox candidates before its forwards; the node's own emission
that a forward carries is released and recorded, so marked seen, before it. Every AC message an
object a node releases carries is in its `seen` list after the event, and no released object is
of a later slot than its event (`release_carried_seen_own`, `released_now`). -/

public section

namespace Consensus.EpbsGoldilocks.Family

open Wire Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

section Engine

variable (r : (epbsSystem ep V).Run) (v : V)

/-- The HEAD seats of the node. -/
def SelH (s : Nat) : Prop := r.2.ownKey v ∈ r.2.sel (.c1 s)

/-- The PTC seats of the node. -/
def SelP (s : Nat) : Prop := r.2.ownKey v ∈ r.2.sel (.ptc s)

/-- **The joint invariant of an event**: the wrapper and carried-objects invariants, and every
object released so far carries AC messages the node has seen and is not of a future slot. -/
structure JQ (W0 : List (Nat × Object (pubOf r.1).n))
    (Rev S : List (protoOf (epbsFamily ep) r.1).Object) (C : List (Candidate (pubOf r.1).n))
    (F : List (Forward (pubOf r.1).n)) (L : Local ep (pubOf r.1)) : Prop where
  wq : WQ (r.2.ownKey v) W0 Rev S F L
  cq : CQ (r.2.ownKey v) (SelH r v) (SelP r v) C F L
  claim : ∀ O ∈ Rev, (∀ x ∈ O.carried, IsAC x → x ∈ L.seen) ∧ ¬ futureSlot L O

variable {r v} {W0 : List (Nat × Object (pubOf r.1).n)}

theorem JQ.congR {Rev Rev' S : List (protoOf (epbsFamily ep) r.1).Object}
    {C : List (Candidate (pubOf r.1).n)} {F : List (Forward (pubOf r.1).n)}
    {L : Local ep (pubOf r.1)} (h : JQ r v W0 Rev S C F L) (he : Rev = Rev') :
    JQ r v W0 Rev' S C F L := he ▸ h

/-- Recording a released object that carries seen AC messages and is not of a future slot. -/
theorem JQ.record {Rev S : List (protoOf (epbsFamily ep) r.1).Object}
    {C : List (Candidate (pubOf r.1).n)} {F : List (Forward (pubOf r.1).n)}
    {L : Local ep (pubOf r.1)} (h : JQ r v W0 Rev S C F L)
    (c : (protoOf (epbsFamily ep) r.1).Object)
    (ds : List (Item (pubOf r.1).n × Nat))
    (hc : (∀ x ∈ c.carried, IsAC x → x ∈ L.seen) ∧ ¬ futureSlot L c) :
    JQ r v W0 (Rev ++ [c]) (S ++ [c]) C F (Family.recordOwn L c ds) := by
  have hcS : InCl (S ++ [c]) c := InCl.of_mem (List.mem_append_right _ List.mem_cons_self)
  have hw : WQ (r.2.ownKey v) W0 (Rev ++ [c]) (S ++ [c]) F L :=
    (h.wq.monoS (List.subset_append_left _ _)).monoR (List.subset_append_left _ _)
      fun x hx => (List.mem_append.mp hx).elim
        (fun hx => (h.wq.rel x hx).mono (List.subset_append_left _ _))
        (fun hx => (List.mem_singleton.mp hx) ▸ hcS)
  have hs := seen_recordOwn L c ds
  have ht : (Family.recordOwn L c ds).time = L.time := (Prod.mk.inj (recordOwn_key_time L c ds)).2
  refine ⟨hw.recordOwn hcS ds, h.cq.recordOwn c ds, fun O hO => ?_⟩
  rcases List.mem_append.mp hO with hO | hO
  · obtain ⟨h1, h2⟩ := h.claim O hO
    exact ⟨fun x hx ha => hs (h1 x hx ha), not_future_mono h2 ht.ge⟩
  · obtain rfl := List.mem_singleton.mp hO
    exact ⟨fun x hx ha => hs (hc.1 x hx ha), not_future_mono hc.2 ht.ge⟩

/-- Records of released objects that carry seen AC messages and are not of a future slot. -/
theorem releaseAll_jq (nd : Model.Node (protoOf (epbsFamily ep) r.1))
    (cs : List (protoOf (epbsFamily ep) r.1).Object)
    {Rev : List (protoOf (epbsFamily ep) r.1).Object}
    {C : List (Candidate (pubOf r.1).n)} {F : List (Forward (pubOf r.1).n)}
    (h : JQ r v W0 Rev nd.seen C F nd.st)
    (hcs : ∀ c ∈ cs, (∀ x ∈ c.carried, IsAC x → x ∈ nd.st.seen) ∧ ¬ futureSlot nd.st c) :
    JQ r v W0 (Rev ++ (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd cs).2)
        (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd cs).1.seen C F
        (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd cs).1.st ∧
      (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd cs).1.seen =
        nd.seen ++ (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd cs).2 := by
  induction cs generalizing nd Rev with
  | nil => simpa [releaseAll] using h
  | cons c cs ih =>
    unfold releaseAll
    split
    · have h1 := h.record c (digests r.2.hash c) (hcs c List.mem_cons_self)
      have hs := seen_recordOwn nd.st c (digests r.2.hash c)
      have ht : (Family.recordOwn nd.st c (digests r.2.hash c)).time = nd.st.time :=
        (Prod.mk.inj (recordOwn_key_time nd.st c _)).2
      obtain ⟨h2, h3⟩ := ih ⟨(protoOf (epbsFamily ep) r.1).recordOwn nd.st c
        (digests r.2.hash c), nd.seen ++ [c]⟩ h1 fun c' hc' =>
          ⟨fun x hx ha => hs ((hcs c' (List.mem_cons_of_mem _ hc')).1 x hx ha),
            not_future_mono (hcs c' (List.mem_cons_of_mem _ hc')).2 ht.ge⟩
      dsimp only at h2 h3 ⊢
      refine ⟨by simpa [List.append_assoc] using h2, by simpa [List.append_assoc] using h3⟩
    · exact ih nd h fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')

end Engine

section Pop

variable {p : Model.Public} {k : Fin p.n} {sH sP : Nat → Prop}

theorem Pend.cons {L : Local ep p} {c0 : Candidate p.n} {D : List (Candidate p.n)}
    {x : Object p.n} (h : Pend k sH sP L (c0 :: D) x) :
    Pend k sH sP L [c0] x ∨ Pend k sH sP L D x := by
  obtain ⟨m, cs, h1, h2, h3⟩ := pend_iff.mp h
  rcases List.mem_cons.mp h2 with h2 | h2
  · exact Or.inl (pend_iff.mpr ⟨m, cs, h1, h2 ▸ List.mem_singleton_self _, h3⟩)
  · exact Or.inr (pend_iff.mpr ⟨m, cs, h1, h2, h3⟩)

/-- Moving the head in-flight candidate out, its own emissions marked seen. -/
theorem CQ.pop {L : Local ep p} {c0 : Candidate p.n} {C : List (Candidate p.n)}
    {F : List (Forward p.n)} (h : CQ k sH sP (c0 :: C) F L)
    (hp : ∀ x, Pend k sH sP L [c0] x → x ∈ L.seen) : CQ k sH sP C F L where
  key := h.key
  mayH := h.mayH
  mayP := h.mayP
  out c hc := h.out c (List.mem_cons_of_mem _ hc)
  relay := h.relay
  wrap := h.wrap
  fly f hf x hx ha := (h.fly f hf x hx ha).elim Or.inl fun h' => h'.cons.elim
    (fun h'' => Or.inl (hp x h'')) Or.inr
  fwd f hf x hx ha := (h.fwd f hf x hx ha).elim Or.inl fun h' => h'.cons.elim
    (fun h'' => Or.inl (hp x h'')) Or.inr
  fut := h.fut
  now c hc := h.now c (List.mem_cons_of_mem _ hc)

theorem CQ.popF {L : Local ep p} {f : Forward p.n} {F : List (Forward p.n)}
    (h : CQ k sH sP [] (f :: F) L) : CQ k sH sP [] F L where
  key := h.key
  mayH := h.mayH
  mayP := h.mayP
  out := h.out
  relay := h.relay
  wrap := h.wrap
  fly f' hf := h.fly f' (List.mem_cons_of_mem _ hf)
  fwd := h.fwd
  fut := h.fut
  now := h.now

end Pop

section Release

variable {r : (epbsSystem ep V).Run} {v : V} {W0 : List (Nat × Object (pubOf r.1).n)}

/-- An own ballot candidate the node may cast is signed. -/
theorem pend_selected {L : Local ep (pubOf r.1)} {c0 : Candidate (pubOf r.1).n}
    {x : Object (pubOf r.1).n} (d : Duty)
    (h : Pend (r.2.ownKey v) (SelH r v) (SelP r v) L [c0] x) :
    r.2.ownKey v ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).candidateRole d c0.1) ∧
      x = Obj.mk (.signed (r.2.ownKey v) ((protoOf (epbsFamily ep) r.1).candidateRole d c0.1))
        c0.1 c0.2 ∧ ∃ m, c0.1 = .data (.ac m) := by
  obtain ⟨m, cs, h1, h2, h3⟩ := pend_iff.mp h
  obtain rfl := List.mem_singleton.mp h2
  refine ⟨?_, by rw [h1]; rfl, m, rfl⟩
  change r.2.ownKey v ∈ r.2.sel (msgRole m)
  rcases rec_iff.mp h3 with ⟨a, rfl, ha, -⟩ | ⟨b, rfl, hb, -⟩
  · exact ha
  · exact hb

/-- **The in-flight candidates are released in order**, each own emission marked seen. -/
theorem releaseC (d : Duty)
    (g : Candidate (pubOf r.1).n → Option (protoOf (epbsFamily ep) r.1).Object)
    (hg : ∀ c, g c = if r.2.ownKey v ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).candidateRole d c.1)
      then some (Obj.mk (.signed (r.2.ownKey v) ((protoOf (epbsFamily ep) r.1).candidateRole d c.1))
        c.1 c.2) else none)
    (C : List (Candidate (pubOf r.1).n)) (nd : Model.Node (protoOf (epbsFamily ep) r.1))
    {Rev : List (protoOf (epbsFamily ep) r.1).Object} {F : List (Forward (pubOf r.1).n)}
    (h : JQ r v W0 Rev nd.seen C F nd.st) :
    JQ r v W0 (Rev ++ (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd
          (C.filterMap g)).2)
        (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd (C.filterMap g)).1.seen
        [] F
        (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd (C.filterMap g)).1.st ∧
      (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd (C.filterMap g)).1.seen =
        nd.seen ++ (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd
          (C.filterMap g)).2 := by
  induction C generalizing nd Rev with
  | nil => simpa [releaseAll] using h
  | cons c0 C ih =>
    rw [List.filterMap_cons]
    by_cases hsel : r.2.ownKey v ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).candidateRole d c0.1)
    · rw [hg, ite_eq_left_of_eq_true _ _ (eq_true hsel)]
      dsimp only
      unfold releaseAll
      let s0 : (protoOf (epbsFamily ep) r.1).Object :=
        Obj.mk (.signed (r.2.ownKey v) ((protoOf (epbsFamily ep) r.1).candidateRole d c0.1))
          c0.1 c0.2
      have hout : ∀ x ∈ c0.2, x ∈ nd.st.seen := h.cq.out c0 List.mem_cons_self
      have hnow : ¬ futureSlot nd.st s0 := msgNow_iff.mp (h.cq.now c0 List.mem_cons_self) _ _
      have hb : (releasable nd.seen s0 &&
          (protoOf (epbsFamily ep) r.1).dependencies.ready (closure nd.seen) s0) = true := by
        rw [Bool.and_eq_true]
        refine ⟨?_, rfl⟩
        unfold releasable
        rw [List.all_eq_true]
        intro z hz
        obtain ⟨y, hy, hyz⟩ := inCl_iff.mp (h.wq.seen z (hout z hz))
        exact decide_eq_true (List.mem_flatMap.mpr ⟨y, hy, hyz⟩)
      split
      swap
      · exact absurd hb (by assumption)
      have h1 := h.record s0 (digests r.2.hash s0) ⟨fun x hx _ => hout x hx, hnow⟩
      set L1 := Family.recordOwn nd.st s0 (digests r.2.hash s0)
      have hF : ¬ Forwarding s0 → ¬ futureSlot nd.st s0 → (∀ i, s0.msg ≠ .item i) →
          s0 ∈ L1.seen := mem_seen_recordOwn nd.st s0 _
      have h2 : JQ r v W0 (Rev ++ [s0]) (nd.seen ++ [s0]) C F L1 := by
        refine ⟨h1.wq, h1.cq.pop fun x hx => ?_, h1.claim⟩
        obtain ⟨-, rfl, m, hm⟩ := pend_selected d hx
        refine hF ?_ hnow ?_
        · rintro ⟨t, h' | ⟨m', h'⟩⟩ <;> (change c0.1 = _ at h'; rw [hm] at h'; cases h')
        · intro i h'; change c0.1 = _ at h'; rw [hm] at h'; cases h'
      obtain ⟨h3, h4⟩ := ih ⟨L1, nd.seen ++ [s0]⟩ h2
      exact ⟨h3.congR (by rw [List.append_assoc]; rfl), h4.trans (List.append_assoc _ _ _)⟩
    · rw [hg, ite_eq_right_of_eq_false _ _ (eq_false hsel)]
      refine ih nd ⟨h.wq, h.cq.pop fun x hx => absurd (pend_selected d hx).1 hsel, h.claim⟩

end Release

end Consensus.EpbsGoldilocks.Family

end
