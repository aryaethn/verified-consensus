module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OwnCarried
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WrapRun
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance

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

section ReleaseF

variable {r : (epbsSystem ep V).Run} {v : V} {W0 : List (Nat × Object (pubOf r.1).n)}

theorem sgnFwd_carried (f : Forward (pubOf r.1).n) : (sgnFwd r v f).carried = f.2.2 := by
  rw [sgnFwd_eq]
  obtain ⟨t, m, cs⟩ := f
  cases m <;> rfl

theorem sgnFwd_now (L : Local ep (pubOf r.1)) (f : Forward (pubOf r.1).n) :
    ¬ futureSlot L (sgnFwd r v f) := by
  rw [sgnFwd_eq]
  obtain ⟨t, m, cs⟩ := f
  intro hf
  unfold futureSlot at hf
  cases m <;> rcases hf with ⟨x, hx, -⟩ | ⟨x, hx, -⟩ | ⟨x, hx, -⟩ <;> cases hx

/-- **The in-flight forwards are released in order**, carrying seen AC messages. -/
theorem releaseF (Fs : List (Forward (pubOf r.1).n))
    (nd : Model.Node (protoOf (epbsFamily ep) r.1))
    {Rev : List (protoOf (epbsFamily ep) r.1).Object}
    (h : JQ r v W0 Rev nd.seen [] Fs nd.st) :
    JQ r v W0 (Rev ++ (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd
          (Fs.map (sgnFwd r v))).2)
        (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd
          (Fs.map (sgnFwd r v))).1.seen [] []
        (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd
          (Fs.map (sgnFwd r v))).1.st ∧
      (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd
          (Fs.map (sgnFwd r v))).1.seen =
        nd.seen ++ (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd
          (Fs.map (sgnFwd r v))).2 := by
  induction Fs generalizing nd Rev with
  | nil => simpa [releaseAll] using h
  | cons f Fs ih =>
    rw [List.map_cons]
    unfold releaseAll
    have hcar : ∀ x ∈ (sgnFwd r v f).carried, IsAC x → x ∈ nd.st.seen := by
      intro x hx ha
      rw [sgnFwd_carried] at hx
      rcases h.cq.fly f List.mem_cons_self x hx ha with h' | h'
      · exact h'
      · obtain ⟨m, cs, -, h2, -⟩ := pend_iff.mp h'
        cases h2
    by_cases hb : (releasable nd.seen (sgnFwd r v f) &&
        (protoOf (epbsFamily ep) r.1).dependencies.ready (closure nd.seen) (sgnFwd r v f)) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
      have h1 := h.record (sgnFwd r v f) (digests r.2.hash (sgnFwd r v f))
        ⟨hcar, sgnFwd_now _ f⟩
      have hc : InCl (nd.seen ++ [sgnFwd r v f]) (sgnFwd r v f) :=
        InCl.of_mem (List.mem_append_right _ List.mem_cons_self)
      have h2 : JQ r v W0 (Rev ++ [sgnFwd r v f]) (nd.seen ++ [sgnFwd r v f]) [] Fs
          (Family.recordOwn nd.st (sgnFwd r v f) (digests r.2.hash (sgnFwd r v f))) := by
        have hw : WQ (r.2.ownKey v) W0 (Rev ++ [sgnFwd r v f]) (nd.seen ++ [sgnFwd r v f]) Fs
            nd.st :=
          h.wq.pop r (List.subset_append_left _ _) (List.subset_append_left _ _)
            (fun x hx => (List.mem_append.mp hx).elim
              (fun hx => (h.wq.rel x hx).mono (List.subset_append_left _ _))
              (fun hx => (List.mem_singleton.mp hx) ▸ hc))
            fun hf => by
              have hw : wobj (r.2.ownKey v) f = sgnFwd r v f := (sgnFwd_none r v hf).symm
              exact ⟨hw ▸ List.mem_append_right _ List.mem_cons_self, hw ▸ hc⟩
        exact ⟨hw.recordOwn hc _, h1.cq.popF, h1.claim⟩
      obtain ⟨h3, h4⟩ := ih ⟨_, nd.seen ++ [sgnFwd r v f]⟩ h2
      exact ⟨h3.congR (by rw [List.append_assoc]; rfl), h4.trans (List.append_assoc _ _ _)⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
      refine ih nd ⟨h.wq.pop r (fun _ h => h) (fun _ h => h) h.wq.rel fun hf => ?_, h.cq.popF,
        h.claim⟩
      exfalso
      apply hb
      have hcar' : ∀ z ∈ f.2.2, z ∈ closure nd.seen := by
        intro z hz
        rcases fwdOrd_iff.mp h.wq.ord [] f (Fs ++ nd.st.forwards) rfl hf z hz with
          h1 | ⟨g, hg, -⟩
        · obtain ⟨y, hy, hyz⟩ := inCl_iff.mp h1
          exact List.mem_flatMap.mpr ⟨y, hy, hyz⟩
        · cases hg
      rw [Bool.and_eq_true]
      refine ⟨?_, rfl⟩
      unfold releasable
      rw [List.all_eq_true]
      intro z hz
      rw [sgnFwd_carried] at hz
      exact decide_eq_true (hcar' z hz)

end ReleaseF

section Duty

variable {p : Model.Public}

theorem seen_process (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    L.seen ⊆ (Family.process L o ds).seen := by
  unfold Family.process
  refine List.foldlRecOn (motive := fun U : Local ep p => L.seen ⊆ U.seen) _ _ (fun _ h => h) ?_
  intro U hU x _ y hy
  exact seen_retry _ _ (by rw [seen_release]; exact seen_ingest U x ds (hU hy))

theorem seen_act (L : Local ep p) (d : Duty) : L.seen ⊆ (act L d).1.seen := by
  classical
  cases d with
  | receive t =>
    have : (act L (.receive t)).1.seen = (L.inbox.foldl (fun u e => Family.process u e.1 e.2)
        ({L with time := t, inbox := []} : Local ep p)).seen := rfl
    rw [this]
    refine List.foldlRecOn (motive := fun U : Local ep p => L.seen ⊆ U.seen) _ _
      (fun _ h => h) ?_
    intro U hU e _ y hy
    exact seen_process U e.1 e.2 (hU hy)
  | tick t =>
    have : (act L (.tick t)).1.seen = L.seen := rfl
    rw [this]
  | release =>
    have : (act L .release).1.seen = (Family.release L).seen := rfl
    rw [this, seen_release]
  | retry =>
    have : (act L .retry).1.seen = (Family.retry L.pending.length L).seen := rfl
    rw [this]; exact seen_retry _ _
  | propose s =>
    have : (act L (.propose s)).1.seen = L.seen := by simp only [Family.act]; split <;> rfl
    rw [this]
  | offer s =>
    have : (act L (.offer s)).1.seen = L.seen := by simp only [Family.act]; split <;> rfl
    rw [this]
  | attest =>
    have : (act L .attest).1.seen = L.seen := by
      simp only [Family.act]
      split; · rfl
      split; · rfl
      split <;> rfl
    rw [this]

end Duty

section DutyRun

variable {r : (epbsSystem ep V).Run} {v : V} {W0 : List (Nat × Object (pubOf r.1).n)}

variable (r v) in
/-- The engine's signing of an own candidate of duty `d`. -/
noncomputable def gSig (d : Duty) (c : Candidate (pubOf r.1).n) :
    Option (protoOf (epbsFamily ep) r.1).Object :=
  if r.2.ownKey v ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).candidateRole d c.1) then
    some (Obj.mk (.signed (r.2.ownKey v) ((protoOf (epbsFamily ep) r.1).candidateRole d c.1))
      c.1 c.2)
  else none

theorem signed_split (d : Duty) (hsel : r.2.ownKey v ∈ r.2.sel .localDuty)
    (hs : r.2.ownKey v ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).role d))
    (L : Local ep (pubOf r.1)) :
    r.2.signedCandidate v d ((protoOf (epbsFamily ep) r.1).act L d).2 =
      (actSplit L d).1.filterMap (gSig r v d) ++ (actSplit L d).2.map (sgnFwd r v) := by
  change r.2.signedCandidate v d (Family.act L d).2 = _
  refine (congrArg (r.2.signedCandidate v d) (act_split L d)).trans ?_
  unfold Model.Run.signedCandidate
  rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
  refine (List.filterMap_append ..).trans (congrArg₂ (· ++ ·) rfl (filterMap_fwds r v _ ?_ _))
  intro f
  rw [sgnFwd_eq]
  obtain ⟨t, m, cs⟩ := f
  cases m <;> exact ite_eq_left_of_eq_true _ _ (eq_true hsel)

/-- **A duty** keeps the joint invariant. -/
theorem dutyStep_jq (hsel : r.2.ownKey v ∈ r.2.sel .localDuty)
    (nd : Model.Node (protoOf (epbsFamily ep) r.1)) (d : Duty)
    {Rev : List (protoOf (epbsFamily ep) r.1).Object} (h : JQ r v W0 Rev nd.seen [] [] nd.st)
    (htick : ∀ t, d = .tick t → t = nd.st.time) (hrec : ∀ t, d = .receive t → nd.st.time ≤ t)
    (hprop : ∀ s, d = .propose s → s ≤ (params nd.st).slot nd.st.time) :
    JQ r v W0 (Rev ++ (r.2.dutyStep v nd d).2) (r.2.dutyStep v nd d).1.seen [] []
        (r.2.dutyStep v nd d).1.st ∧
      (r.2.dutyStep v nd d).1.seen = nd.seen ++ (r.2.dutyStep v nd d).2 := by
  rw (config := {transparency := .default}) [r.2.dutyStep_eq]
  by_cases hs : r.2.ownKey v ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).role d)
  · have hc := signed_split (r := r) (v := v) d hsel hs nd.st
    rw [ite_eq_left_of_eq_true _ _ (eq_true hs), hc, releaseAll_append]
    dsimp only
    have ht : nd.st.time ≤ (Family.act nd.st d).1.time := by
      rw [(Prod.mk.inj (act_key_time nd.st d)).2]
      cases d with
      | receive t => exact hrec t rfl
      | _ => exact le_rfl
    have hseen := seen_act nd.st d
    have hA : JQ r v W0 Rev nd.seen (actSplit nd.st d).1 (actSplit nd.st d).2
        (Family.act nd.st d).1 :=
      ⟨h.wq.act d, h.cq.act d htick hrec hprop, fun O hO =>
        ⟨fun x hx ha => hseen ((h.claim O hO).1 x hx ha), not_future_mono (h.claim O hO).2 ht⟩⟩
    obtain ⟨h1, h2⟩ := releaseC d (gSig r v d) (fun _ => rfl) _
      ⟨((protoOf (epbsFamily ep) r.1).act nd.st d).1, nd.seen⟩ hA
    obtain ⟨h3, h4⟩ := releaseF _ _ h1
    exact ⟨h3.congR (List.append_assoc _ _ _), by rw [h4, h2, List.append_assoc]⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
    exact ⟨h.congR (List.append_nil _).symm, (List.append_nil _).symm⟩

end DutyRun

section RunDuties

variable {r : (epbsSystem ep V).Run} {v : V} {W0 : List (Nat × Object (pubOf r.1).n)}

/-- A duty moves the clock only by receiving. -/
theorem dutyStep_time (nd : Model.Node (protoOf (epbsFamily ep) r.1)) (d : Duty) :
    (r.2.dutyStep v nd d).1.st.time = nd.st.time ∨
      ∃ t, d = .receive t ∧ (r.2.dutyStep v nd d).1.st.time = t := by
  rw (config := {transparency := .default}) [r.2.dutyStep_eq]
  by_cases hs : r.2.ownKey v ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).role d)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
    have h := releaseAll_invariant_digests r v
      (fun L => L.time = ((protoOf (epbsFamily ep) r.1).act nd.st d).1.time)
      ⟨((protoOf (epbsFamily ep) r.1).act nd.st d).1, nd.seen⟩
      (r.2.signedCandidate v d ((protoOf (epbsFamily ep) r.1).act nd.st d).2)
      (fun L o _ hL => ((Prod.mk.inj (recordOwn_key_time L o _)).2).trans hL) rfl
    rw [h]
    have ha := (Prod.mk.inj (act_key_time nd.st d)).2
    cases d with
    | receive t => exact Or.inr ⟨t, rfl, ha⟩
    | _ => exact Or.inl ha
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
    exact Or.inl rfl

/-- **Duties at time `T`** keep the joint invariant. -/
theorem runDuties_jq (hsel : r.2.ownKey v ∈ r.2.sel .localDuty) (T : Time) (ds : List Duty)
    (hds : ∀ d ∈ ds, (∀ t, d = .tick t → t = T) ∧ (∀ t, d = .receive t → t = T))
    (nd : Model.Node (protoOf (epbsFamily ep) r.1))
    (hprop : ∀ s, Duty.propose s ∈ ds → s ≤ (params nd.st).slot T)
    (hT : nd.st.time ≤ T)
    (hfix : ∀ d ∈ ds, ((∃ t, d = .tick t) ∨ ∃ s, d = .propose s) → nd.st.time = T)
    {Rev : List (protoOf (epbsFamily ep) r.1).Object} (h : JQ r v W0 Rev nd.seen [] [] nd.st) :
    JQ r v W0 (Rev ++ (r.2.runDuties v nd ds).2) (r.2.runDuties v nd ds).1.seen [] []
        (r.2.runDuties v nd ds).1.st ∧
      (r.2.runDuties v nd ds).1.seen = nd.seen ++ (r.2.runDuties v nd ds).2 := by
  induction ds generalizing nd Rev with
  | nil =>
    rw (config := {transparency := .default}) [r.2.runDuties_nil]
    exact ⟨h.congR (List.append_nil _).symm, (List.append_nil _).symm⟩
  | cons d ds ih =>
    rw (config := {transparency := .default}) [r.2.runDuties_cons]
    dsimp only
    obtain ⟨hd1, hd2⟩ := hds d List.mem_cons_self
    obtain ⟨h1, h2⟩ := dutyStep_jq hsel nd d h
      (fun t ht => by rw [hd1 t ht, hfix d List.mem_cons_self (Or.inl ⟨t, ht⟩)])
      (fun t ht => by rw [hd2 t ht]; exact hT)
      (fun s hs => by
        rw [hfix d List.mem_cons_self (Or.inr ⟨s, hs⟩)]
        exact hprop s (hs ▸ List.mem_cons_self))
    have hstep : (r.2.dutyStep v nd d).1.st.time = nd.st.time ∨
        (r.2.dutyStep v nd d).1.st.time = T :=
      (dutyStep_time (v := v) nd d).imp_right fun ⟨t, ht, h'⟩ => h'.trans (hd2 t ht)
    obtain ⟨h3, h4⟩ := ih (fun d' hd' => hds d' (List.mem_cons_of_mem _ hd'))
      (r.2.dutyStep v nd d).1 (fun s hs => hprop s (List.mem_cons_of_mem _ hs))
      (hstep.elim (fun h => h ▸ hT) (fun h => h.le))
      (fun d' hd' hk => hstep.elim (fun h => h.trans (hfix d' (List.mem_cons_of_mem _ hd') hk))
        id) h1
    exact ⟨h3.congR (List.append_assoc _ _ _), by rw [h4, h2, List.append_assoc]⟩

end RunDuties

section Events

variable {r : (epbsSystem ep V).Run} {v : V} {W0 : List (Nat × Object (pubOf r.1).n)}

theorem gossip_jq (nd : Model.Node (protoOf (epbsFamily ep) r.1)) (t : Time)
    {Rev : List (protoOf (epbsFamily ep) r.1).Object} (h : JQ r v W0 Rev nd.seen [] [] nd.st) :
    JQ r v W0 (Rev ++ (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd
          (gossipCandidates (protoOf (epbsFamily ep) r.1) nd.st t)).2)
        (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd
          (gossipCandidates (protoOf (epbsFamily ep) r.1) nd.st t)).1.seen [] []
        (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd
          (gossipCandidates (protoOf (epbsFamily ep) r.1) nd.st t)).1.st ∧
      (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd
          (gossipCandidates (protoOf (epbsFamily ep) r.1) nd.st t)).1.seen =
        nd.seen ++ (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd
          (gossipCandidates (protoOf (epbsFamily ep) r.1) nd.st t)).2 := by
  refine releaseAll_jq nd _ h fun c hc => ?_
  obtain ⟨mc, hmc, rfl⟩ := mem_gossipCandidates.mp hc
  change mc ∈ (if nd.st.relay.isEmpty then [] else [(.data .forwarded, nd.st.relay)]) at hmc
  split at hmc
  · cases hmc
  · obtain rfl := List.mem_singleton.mp hmc
    refine ⟨fun x hx _ => h.cq.relay x hx, fun hf => ?_⟩
    unfold futureSlot at hf
    rcases hf with ⟨x, hx, -⟩ | ⟨x, hx, -⟩ | ⟨x, hx, -⟩ <;> cases hx

/-- The slot of a proposal duty of a tick is the tick's slot. -/
theorem duties_propose (L : Local ep (pubOf r.1)) {t : Time} (ht : 0 ≤ t) {s : Nat}
    (hs : Duty.propose s ∈ (protoOf (epbsFamily ep) r.1).duties t) :
    s ≤ (params L).slot t := by
  have he := ProtocolBlocks.slot_eq (params L) ht
  change Duty.propose s ∈ [Duty.tick t] ++
    (if t > 0 ∧ t % (4 * r.1.ΔAC) = 0 then [.propose (t / (4 * r.1.ΔAC)).toNat] else []) ++
    (if t % (4 * r.1.ΔAC) = 2 * r.1.ΔAC then [.offer ((t / (4 * r.1.ΔAC)).toNat + 1)] else []) ++
    [.receive t, .release, .attest, .retry] at hs
  split_ifs at hs <;> simp at hs
  all_goals
    subst hs
    change ((params L).slot t : Int) = t / (4 * r.1.ΔAC) at he
    omega

theorem duties_ok {p : Model.Public} {t : Time} {d : Duty}
    (hd : d ∈ (epbsFamily ep p).duties t) :
    (∀ t', d = .tick t' → t' = t) ∧ (∀ t', d = .receive t' → t' = t) := by
  change d ∈ [Duty.tick t] ++
    (if t > 0 ∧ t % (4 * p.ΔAC) = 0 then [.propose (t / (4 * p.ΔAC)).toNat] else []) ++
    (if t % (4 * p.ΔAC) = 2 * p.ΔAC then [.offer ((t / (4 * p.ΔAC)).toNat + 1)] else []) ++
    [.receive t, .release, .attest, .retry] at hd
  refine ⟨fun t' h' => ?_, fun t' h' => ?_⟩ <;> subst h' <;> split_ifs at hd <;> simp at hd <;>
    exact hd

/-- **A tick** keeps the joint invariant from its clock state. -/
theorem tick_jq (hv : (epbsSystem ep V).Valid r) (nd : Model.Node (protoOf (epbsFamily ep) r.1))
    (t : Time) (ht0 : 0 ≤ t)
    (h : JQ r v W0 [] nd.seen [] []
      ((protoOf (epbsFamily ep) r.1).clock nd.st t (mempool r.2.inbox v t))) :
    JQ r v W0 (r.2.tick nd v t).2 (r.2.tick nd v t).1.seen [] [] (r.2.tick nd v t).1.st ∧
      (r.2.tick nd v t).1.seen = nd.seen ++ (r.2.tick nd v t).2 := by
  have hsel : r.2.ownKey v ∈ r.2.sel .localDuty := by
    rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
    exact Finset.mem_univ _
  cases hw : r.1.awake v t
  · rw [r.2.tick_of_asleep nd v t hw]
    exact ⟨h, (List.append_nil _).symm⟩
  · rw [r.2.tick_of_awake nd v t hw]
    obtain ⟨h1, h2⟩ := runDuties_jq hsel t ((protoOf (epbsFamily ep) r.1).duties t)
      (fun d hd => duties_ok hd)
      ⟨(protoOf (epbsFamily ep) r.1).clock nd.st t (mempool r.2.inbox v t), nd.seen⟩
      (fun s hs => duties_propose _ ht0 hs) le_rfl (fun _ _ _ => rfl) h
    obtain ⟨h3, h4⟩ := gossip_jq _ t h1
    exact ⟨h3.congR (by rw [List.nil_append]), by rw [h4, h2, List.append_assoc]⟩

/-- **A delivery** keeps the joint invariant from its processed state. -/
theorem deliver_jq (hv : (epbsSystem ep V).Valid r) (nd : Model.Node (protoOf (epbsFamily ep) r.1))
    (o : (protoOf (epbsFamily ep) r.1).Object) (t : Time) (hT : nd.st.time ≤ t)
    (h : JQ r v W0 [] (nd.seen ++ [o]) [] []
      ((protoOf (epbsFamily ep) r.1).process nd.st o (digests r.2.hash o))) :
    JQ r v W0 (r.2.deliver nd v o t).2 (r.2.deliver nd v o t).1.seen [] []
        (r.2.deliver nd v o t).1.st ∧
      (r.2.deliver nd v o t).1.seen = nd.seen ++ [o] ++ (r.2.deliver nd v o t).2 := by
  have hsel : r.2.ownKey v ∈ r.2.sel .localDuty := by
    rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
    exact Finset.mem_univ _
  rw (config := {transparency := .default}) [r.2.deliver_eq]
  obtain ⟨h1, h2⟩ := runDuties_jq hsel t ((protoOf (epbsFamily ep) r.1).deliverDuties t)
    (fun d hd => by
      change d ∈ [Duty.receive t, .release] at hd
      refine ⟨fun t' h' => ?_, fun t' h' => ?_⟩
      · subst h'; simp at hd
      · subst h'; simpa using hd)
    ⟨(protoOf (epbsFamily ep) r.1).process nd.st o (digests r.2.hash o), nd.seen ++ [o]⟩
    (fun s hs => by change Duty.propose s ∈ [Duty.receive t, .release] at hs; simp at hs) hT
    (fun d hd hk => by
      change d ∈ [Duty.receive t, .release] at hd
      simp at hd
      rcases hd with rfl | rfl <;> rcases hk with ⟨_, h'⟩ | ⟨_, h'⟩ <;> cases h') h
  obtain ⟨h3, h4⟩ := gossip_jq _ t h1
  exact ⟨h3.congR (by rw [List.nil_append]), by rw [h4, h2, List.append_assoc]⟩

end Events

section Cut

variable (r : (epbsSystem ep V).Run) (v : V)

/-- What a node keeps between events: its permissions only for its seats, wrappers that are not
AC messages, forwards carrying only seen AC messages, and no seen object of a future slot. -/
def OCut (L : Local ep (pubOf r.1)) : Prop :=
  (∀ s, L.node.ac.mayHead s = true → SelH r v s) ∧ (∀ s, L.node.ac.mayPtc s = true → SelP r v s) ∧
    (∀ e ∈ L.wrappers, ¬ IsAC e.2) ∧ (∀ f ∈ L.forwards, ∀ x ∈ f.2.2, IsAC x → x ∈ L.seen) ∧
    ∀ o ∈ L.seen, ¬ futureSlot L o

theorem oCut_iff {L : Local ep (pubOf r.1)} : OCut r v L ↔
    (∀ s, L.node.ac.mayHead s = true → SelH r v s) ∧ (∀ s, L.node.ac.mayPtc s = true → SelP r v s) ∧
      (∀ e ∈ L.wrappers, ¬ IsAC e.2) ∧ (∀ f ∈ L.forwards, ∀ x ∈ f.2.2, IsAC x → x ∈ L.seen) ∧
      ∀ o ∈ L.seen, ¬ futureSlot L o := Iff.rfl

variable {r v}

/-- The carried-objects invariant at the start of an event, from a cut state. -/
theorem cq_start {L U : Local ep (pubOf r.1)} (hO : OCut r v L) (hk : L.key = r.2.ownKey v)
    (hob : L.outbox = []) (hkU : U.key = L.key) (hm : SameMay L.node.ac U.node.ac)
    (hs : U.seen = L.seen) (ht : L.time ≤ U.time) (ho : U.outbox = L.outbox)
    (hr : U.relay = []) (hw : U.wrappers = L.wrappers) (hf : U.forwards = L.forwards) :
    CQ (r.2.ownKey v) (SelH r v) (SelP r v) [] [] U := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := (oCut_iff r v).mp hO
  exact {
    key := hkU.trans hk
    mayH := fun s h => h1 s (by rw [(sameMay_iff.mp hm).1] at h; exact h)
    mayP := fun s h => h2 s (by rw [(sameMay_iff.mp hm).2] at h; exact h)
    out := fun c hc => by rw [ho, hob] at hc; cases hc
    relay := fun x hx => by rw [hr] at hx; cases hx
    wrap := fun e he => h3 e (hw ▸ he)
    fly := fun f hf' => by cases hf'
    fwd := fun f hf' x hx ha => Or.inl (hs ▸ h4 f (hf ▸ hf') x hx ha)
    fut := fun o hoU => not_future_mono (h5 o (hs ▸ hoU)) ht
    now := fun c hc => by rw [ho, hob] at hc; cases hc }

/-- The cut state after an event, from the joint invariant at its end. -/
theorem oCut_end {W0 : List (Nat × Object (pubOf r.1).n)}
    {Rev S : List (protoOf (epbsFamily ep) r.1).Object} {L : Local ep (pubOf r.1)}
    (h : JQ r v W0 Rev S [] [] L) (hob : L.outbox = []) : OCut r v L :=
  (oCut_iff r v).mpr ⟨h.cq.mayH, h.cq.mayP, h.cq.wrap, fun f hf x hx ha =>
    (h.cq.fwd f hf x hx ha).elim id (fun h' => by
      obtain ⟨m, cs, -, h2, -⟩ := pend_iff.mp h'
      rw [hob] at h2; cases h2), h.cq.fut⟩

/-- **The joint invariant at the end of a node's tick or delivery**, from the cut before it. -/
theorem event_jq (hv : (epbsSystem ep V).Valid r) {i : Nat}
    {ev : Model.Event V (protoOf (epbsFamily ep) r.1).Object} (he : r.2.events[i]? = some ev)
    (hw : ev.node = v) (hnr : ∀ w u, ev ≠ .restart w u)
    (hO : OCut r v (r.2.stateBefore i v).st) :
    ∃ S, JQ r v (r.2.stateBefore i v).st.wrappers (r.2.releasesAt i)
      S [] [] (r.2.stateBefore (i + 1) v).st := by
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨hk, -, hle, -⟩ := key_time_queuedHeads r hv v hil.le
  have hcut : r.2.cutTime (i + 1) = ev.time := by simp only [Model.Run.cutTime, he]
  have hev : r.2.cutTime i ≤ ev.time := hcut ▸
    ((sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono i (i + 1) (by omega) hil
  have hW := wcut_atCut r hv v i
  have hm0 := forwards_msg_atCut r hv v i
  have hob := outbox_nil_atCut r hv v i
  unfold Reads.atCut at hW hm0 hob
  have hWQ := wq_of_cut hW hk hm0
  rw [r.2.stateBefore_succ he]
  set nd := r.2.stateBefore i v
  cases ev with
  | tick w t =>
    change w = v at hw
    subst w
    simp only [Model.Run.step, Function.update_self]
    have hrel : r.2.releasesAt i = (r.2.tick nd v t).2 := by
      simp only [Model.Run.releasesAt, he]; rfl
    have ht0 : 0 ≤ t := (hv.in_horizon _ (List.mem_of_getElem? he)).1
    have h0 : JQ r v nd.st.wrappers [] nd.seen [] []
        ((protoOf (epbsFamily ep) r.1).clock nd.st t (mempool r.2.inbox v t)) :=
      ⟨hWQ.same rfl rfl rfl rfl rfl rfl,
        cq_start hO hk hob rfl (sameMay_iff.mpr ⟨rfl, rfl⟩) rfl (hle.trans hev) rfl rfl rfl rfl,
        fun O hO' => by cases hO'⟩
    rw [hrel]
    exact ⟨_, (tick_jq hv nd t ht0 h0).1⟩
  | deliver w o t =>
    change w = v at hw
    subst w
    simp only [Model.Run.step, Function.update_self]
    have hrel : r.2.releasesAt i = (r.2.deliver nd v o t).2 := by
      simp only [Model.Run.releasesAt, he]; rfl
    have ho : InCl (nd.seen ++ [o]) o := InCl.of_mem (List.mem_append_right _ List.mem_cons_self)
    have hWQ' : WQ (r.2.ownKey v) nd.st.wrappers [] (nd.seen ++ [o]) []
        ((protoOf (epbsFamily ep) r.1).process nd.st o (digests r.2.hash o)) := by
      refine (hWQ.monoS (List.subset_append_left _ _)).keep rfl (fun z hz => Or.inl hz)
        (fun e he' => ?_) rfl rfl
      rcases List.mem_append.mp he' with he' | he'
      · exact Or.inl (List.mem_append_left _ he')
      rcases List.mem_append.mp he' with he' | he'
      · exact Or.inl (List.mem_append_right _ he')
      · rw [List.mem_singleton.mp he']; exact Or.inr ho
    have h0 : JQ r v nd.st.wrappers [] (nd.seen ++ [o]) [] []
        ((protoOf (epbsFamily ep) r.1).process nd.st o (digests r.2.hash o)) :=
      ⟨hWQ', cq_start hO hk hob rfl (SameMay.refl _) rfl le_rfl rfl rfl rfl rfl,
        fun O hO' => by cases hO'⟩
    rw [hrel]
    exact ⟨_, (deliver_jq hv nd o t (hle.trans hev) h0).1⟩
  | restart w u => exact absurd rfl (hnr w u)

end Cut

section Final

variable {r : (epbsSystem ep V).Run}

/-- **What a node keeps at every cut.** -/
theorem oCut_atCut (hv : (epbsSystem ep V).Valid r) (v : V) (i : Nat) :
    OCut r v (Reads.atCut r v i) := by
  induction i with
  | zero =>
    refine (oCut_iff r v).mpr ⟨fun s hs => ?_, fun s hs => ?_, fun e he => ?_, fun f hf => ?_,
      fun o ho => ?_⟩
    · change decide (r.2.ownKey v ∈ r.2.sel (.c1 s)) = true at hs
      exact (of_decide_eq_true hs : r.2.ownKey v ∈ r.2.sel (.c1 s))
    · change decide (r.2.ownKey v ∈ r.2.sel (.ptc s)) = true at hs
      exact (of_decide_eq_true hs : r.2.ownKey v ∈ r.2.sel (.ptc s))
    · change e ∈ ([] : List (Nat × Object (pubOf r.1).n)) at he; cases he
    · change f ∈ ([] : List (Forward (pubOf r.1).n)) at hf; cases hf
    · change o ∈ ([] : List (Object (pubOf r.1).n)) at ho; cases ho
  | succ i ih =>
    have hob1 := outbox_nil_atCut r hv v (i + 1)
    unfold Reads.atCut at ih hob1 ⊢
    cases he : r.2.events[i]? with
    | none =>
      have hl : r.2.events.length ≤ i := List.getElem?_eq_none_iff.mp he
      have hs : r.2.stateBefore (i + 1) = r.2.stateBefore i := by
        simp only [Model.Run.stateBefore, List.take_of_length_le hl,
          List.take_of_length_le (by omega : r.2.events.length ≤ i + 1)]
      rw [hs]; exact ih
    | some ev =>
      have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
      by_cases hw : ev.node = v
      swap
      · rw [r.2.stateBefore_succ he]
        cases ev <;> simp only [Model.Event.node] at hw <;>
          simpa only [Model.Run.step, Function.update_of_ne (Ne.symm hw)] using ih
      by_cases hr : ∃ w u, ev = .restart w u
      · obtain ⟨w, u, rfl⟩ := hr
        change w = v at hw
        subst w
        obtain ⟨-, -, hle, -⟩ := key_time_queuedHeads r hv v hil.le
        have hcut : r.2.cutTime (i + 1) = u := by simp only [Model.Run.cutTime, he]; rfl
        have hev : r.2.cutTime i ≤ u := hcut ▸
          ((sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono i (i + 1)
            (by omega) hil
        rw [r.2.stateBefore_succ he]
        simp only [Model.Run.step, Function.update_self]
        obtain ⟨h1, h2, h3, h4, h5⟩ := (oCut_iff r v).mp ih
        exact (oCut_iff r v).mpr ⟨h1, h2, h3, h4, fun o ho =>
          not_future_mono (h5 o ho) (hle.trans hev)⟩
      · push Not at hr
        obtain ⟨S, hJ⟩ := event_jq hv he hw hr ih
        exact oCut_end hJ hob1

/-- **No object in a node's `seen` list is of a future slot at its clock.** -/
theorem seen_not_future (hv : (epbsSystem ep V).Valid r) (v : V) (k : Nat) :
    ∀ o ∈ (Reads.atCut r v k).seen, ¬ futureSlot (Reads.atCut r v k) o :=
  ((oCut_iff r v).mp (oCut_atCut hv v k)).2.2.2.2

/-- **Every AC message an object a node releases carries is in its `seen` list after the
event.** -/
theorem release_carried_seen_own (hv : (epbsSystem ep V).Valid r)
    {y : V} {k : Nat} {t : Time} (hs : r.2.SendsAt y k t)
    {O : (Model.protoOf (epbsFamily ep) r.1).Object} (hO : O ∈ r.2.releasesAt k)
    {o : Object (Fintype.card V)} (ho : o ∈ O.carried) {m : Message (Fintype.card V)}
    (hm : o.msg = .data (.ac m)) : o ∈ (Reads.atCut r y (k+1)).seen := by
  have hev : ∃ ev, r.2.events[k]? = some ev ∧ ev.node = y ∧ (∀ w u, ev ≠ .restart w u) ∧
      ev.time = t := by
    rcases hs with h | ⟨o, h⟩
    · exact ⟨_, h, rfl, (fun w u h' => by cases h'), rfl⟩
    · exact ⟨_, h, rfl, (fun w u h' => by cases h'), rfl⟩
  obtain ⟨ev, he, hw, hnr, het⟩ := hev
  obtain ⟨S, hJ⟩ := event_jq hv he hw hnr (oCut_atCut hv y k)
  exact (hJ.claim O hO).1 o ho (isAC_iff.mpr ⟨m, hm⟩)

/-- **No object a node releases is of a later slot than its event.** -/
theorem released_now (hv : (epbsSystem ep V).Valid r) {y : V} {k : Nat} {t : Time}
    (hs : r.2.SendsAt y k t) {O : (Model.protoOf (epbsFamily ep) r.1).Object}
    (hO : O ∈ r.2.releasesAt k) : ¬ futureSlot {Reads.atCut r y (k + 1) with time := t} O := by
  have hev : ∃ ev, r.2.events[k]? = some ev ∧ ev.node = y ∧ (∀ w u, ev ≠ .restart w u) ∧
      ev.time = t := by
    rcases hs with h | ⟨o, h⟩
    · exact ⟨_, h, rfl, (fun w u h' => by cases h'), rfl⟩
    · exact ⟨_, h, rfl, (fun w u h' => by cases h'), rfl⟩
  obtain ⟨ev, he, hw, hnr, het⟩ := hev
  obtain ⟨S, hJ⟩ := event_jq hv he hw hnr (oCut_atCut hv y k)
  have hil : k < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨-, -, hle, -⟩ := key_time_queuedHeads r hv y (Nat.succ_le_of_lt hil)
  have hcut : r.2.cutTime (k + 1) = t := by simp only [Model.Run.cutTime, he]; exact het
  exact not_future_mono (hJ.claim O hO).2 (by change _ ≤ t; rw [← hcut]; exact hle)

/-- **A part signed by a key honest at the release is not of a later slot than the release.** -/
theorem released_signed_parts_now (hv : (epbsSystem ep V).Valid r) :
    ∀ x j t (O : (Model.protoOf (epbsFamily ep) r.1).Object), r.2.point.HonestAt x t →
      r.2.SendsAt x j t → O ∈ r.2.releasesAt j →
      ∀ o ∈ O.parts, ∀ k ro, o.auth = .signed k ro → r.2.key k ∉ r.2.faultyAt t →
        ¬ futureSlot {Reads.atCut r x j with time := t} o := by
  intro x j t O _ hs hO o ho k ro ha hk
  have hv' : r.2.ExecutionValid := hv
  obtain ⟨j', hj', τ', hs', ho'⟩ :=
    FGProjection.RunCuts.signed_part_released r.2 hv' (Or.inl ⟨hs, hO⟩) ho ha
      hk
  have h1 := released_now hv hs' ho'
  have hτ : τ' ≤ t := by
    have := FGProjection.RunCuts.evTime_mono r.2 hv' hj'
    rwa [FGProjection.RunCuts.sendsAt_time r.2 hs',
      FGProjection.RunCuts.sendsAt_time r.2 hs] at this
  exact not_future_mono h1 hτ

end Final

end Consensus.EpbsGoldilocks.Family

end
