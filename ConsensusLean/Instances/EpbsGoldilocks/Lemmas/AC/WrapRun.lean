module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WrapStep
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledCut
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance

/-! # New block wrappers are released in their event

A node's draining duty releases its queued forwards in queue order, each carrying parts of what
the engine has seen or wrappers released just before it, so every block forward passes the
release guard; the wrapper map entry of a block is that forward's signed object. A block forward
queued in an event is drained in it (`forwards_msg_atCut`), so every wrapper a node adds to its
map in an event is released, as that object, at that event (`new_wrapper_released`). -/

public section

namespace Consensus.EpbsGoldilocks.Family

open Wire Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

section Engine


theorem WQ.congrR {p : Model.Public} {L : Local ep p} {k : Fin p.n}
    {W0 : List (Nat × Object p.n)} {R R' S : List (Object p.n)} {F : List (Forward p.n)}
    (h : WQ k W0 R S F L) (he : R = R') : WQ k W0 R' S F L := he ▸ h

/-- Records of released objects keep the invariant, with the released objects added to the
log and to the released list. -/
theorem releaseAll_wq (r : (epbsSystem ep V).Run) {k : Fin (pubOf r.1).n}
    {W0 : List (Nat × Object (pubOf r.1).n)} (v : V) (nd : Model.Node (protoOf (epbsFamily ep) r.1))
    (cs : List (protoOf (epbsFamily ep) r.1).Object) {R : List (protoOf (epbsFamily ep) r.1).Object}
    {F : List (Forward (pubOf r.1).n)} (h : WQ k W0 R nd.seen F nd.st) :
    WQ k W0 (R ++ (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd cs).2)
        (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd cs).1.seen F
        (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd cs).1.st ∧
      (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd cs).1.seen =
        nd.seen ++ (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd cs).2 := by
  induction cs generalizing nd R with
  | nil => simpa [releaseAll] using h
  | cons c cs ih =>
    unfold releaseAll
    split
    · have hc : InCl (nd.seen ++ [c]) c :=
        InCl.of_mem (List.mem_append_right _ List.mem_cons_self)
      have h1 : WQ k W0 (R ++ [c]) (nd.seen ++ [c]) F nd.st :=
        (h.monoS (List.subset_append_left _ _)).monoR (List.subset_append_left _ _)
          fun x hx => (List.mem_append.mp hx).elim
            (fun hx => (h.rel x hx).mono (List.subset_append_left _ _))
            (fun hx => (List.mem_singleton.mp hx) ▸ hc)
      obtain ⟨h2, h3⟩ := ih ⟨(protoOf (epbsFamily ep) r.1).recordOwn nd.st c
        (digests r.2.hash c), nd.seen ++ [c]⟩ (h1.recordOwn hc _)
      dsimp only at h2 h3 ⊢
      refine ⟨by simpa [List.append_assoc] using h2, by simpa [List.append_assoc] using h3⟩
    · exact ih nd h

/-- The signed forward candidate of a queued forward. -/
noncomputable def sgnFwd (r : (epbsSystem ep V).Run) (v : V) (f : Forward (pubOf r.1).n) :
    (protoOf (epbsFamily ep) r.1).Object :=
  .mk (.signed (r.2.ownKey v) .localDuty) (forwardCandidate f).1 (forwardCandidate f).2

theorem sgnFwd_eq (r : (epbsSystem ep V).Run) (v : V) (f : Forward (pubOf r.1).n) :
    sgnFwd r v f =
      .mk (.signed (r.2.ownKey v) .localDuty) (forwardCandidate f).1 (forwardCandidate f).2 :=
  by rfl

theorem sgnFwd_none (r : (epbsSystem ep V).Run) (v : V) {f : Forward (pubOf r.1).n}
    (hf : f.2.1 = none) :
    sgnFwd r v f = wobj (r.2.ownKey v) f := by
  obtain ⟨t, m, cs⟩ := f
  change m = none at hf
  subst hf
  rw [wobj_eq]
  rfl

/-- Moving the head of the in-flight forwards out: released, or a message forward. -/
theorem WQ.pop (r : (epbsSystem ep V).Run) {k : Fin (pubOf r.1).n}
    {W0 : List (Nat × Object (pubOf r.1).n)} {L : Local ep (pubOf r.1)}
    {R R' S S' : List (protoOf (epbsFamily ep) r.1).Object}
    {f : Forward (pubOf r.1).n} {Fs : List (Forward (pubOf r.1).n)}
    (h : WQ k W0 R S (f :: Fs) L) (hS : S ⊆ S') (hR : R ⊆ R')
    (hR' : ∀ c ∈ R', InCl S' c)
    (hf : f.2.1 = none → wobj k f ∈ R' ∧ InCl S' (wobj k f)) : WQ k W0 R' S' Fs L where
  key := h.key
  seen z hz := (h.seen z hz).mono hS
  queue e he := (h.queue e he).mono hS
  base e he := (h.base e he).mono hS
  rel := hR'
  wrap e he := by
    rcases h.wrap e he with h1 | h1 | ⟨g, hg, hgn, hge⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl (hR h1))
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact Or.inr (Or.inl (hge ▸ (hf hgn).1))
      · exact Or.inr (Or.inr ⟨g, hg, hgn, hge⟩)
  ord := by
    refine fwdOrd_iff.mpr fun pre g post he hg z hz => ?_
    rcases fwdOrd_iff.mp h.ord (f :: pre) g post
      (by simp only [List.cons_append, he]) hg z hz with h1 | ⟨g', hg', hgn', hz'⟩
    · exact Or.inl (h1.mono hS)
    · rcases List.mem_cons.mp hg' with rfl | hg'
      · exact Or.inl (hz' ▸ (hf hgn').2)
      · exact Or.inr ⟨g', hg', hgn', hz'⟩

/-- **The in-flight forwards are released in order**, each block forward passing the guard. -/
theorem releaseAll_fwds (r : (epbsSystem ep V).Run) {k : Fin (pubOf r.1).n}
    {W0 : List (Nat × Object (pubOf r.1).n)} (v : V) (hk : k = r.2.ownKey v)
    (Fs : List (Forward (pubOf r.1).n))
    (nd : Model.Node (protoOf (epbsFamily ep) r.1)) {R : List (protoOf (epbsFamily ep) r.1).Object}
    (h : WQ k W0 R nd.seen Fs nd.st) :
    WQ k W0 (R ++ (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd
          (Fs.map (sgnFwd r v))).2)
        (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd
          (Fs.map (sgnFwd r v))).1.seen []
        (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd
          (Fs.map (sgnFwd r v))).1.st ∧
      (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd
          (Fs.map (sgnFwd r v))).1.seen =
        nd.seen ++ (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd
          (Fs.map (sgnFwd r v))).2 := by
  induction Fs generalizing nd R with
  | nil => simpa [releaseAll] using h
  | cons f Fs ih =>
    rw [List.map_cons]
    unfold releaseAll
    by_cases hb : (releasable nd.seen (sgnFwd r v f) &&
        (protoOf (epbsFamily ep) r.1).dependencies.ready (closure nd.seen) (sgnFwd r v f)) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
      set c := sgnFwd r v f
      have hc : InCl (nd.seen ++ [c]) c :=
        InCl.of_mem (List.mem_append_right _ List.mem_cons_self)
      have h1 : WQ k W0 (R ++ [c]) (nd.seen ++ [c]) Fs nd.st :=
        h.pop r (List.subset_append_left _ _) (List.subset_append_left _ _)
          (fun x hx => (List.mem_append.mp hx).elim
            (fun hx => (h.rel x hx).mono (List.subset_append_left _ _))
            (fun hx => (List.mem_singleton.mp hx) ▸ hc))
          fun hf => by
            have hw : wobj k f = c := by rw [hk]; exact (sgnFwd_none r v hf).symm
            exact ⟨hw ▸ List.mem_append_right _ List.mem_cons_self, hw ▸ hc⟩
      obtain ⟨h2, h3⟩ := ih ⟨(protoOf (epbsFamily ep) r.1).recordOwn nd.st c
        (digests r.2.hash c), nd.seen ++ [c]⟩ (h1.recordOwn hc _)
      dsimp only at h2 h3 ⊢
      refine ⟨by simpa [List.append_assoc] using h2, by simpa [List.append_assoc] using h3⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
      refine ih nd (h.pop r (fun _ h => h) (fun _ h => h) h.rel fun hf => ?_)
      -- a block forward is releasable: its parts are parts of the log
      exfalso
      apply hb
      have hcar : ∀ z ∈ f.2.2, z ∈ closure nd.seen := by
        intro z hz
        rcases fwdOrd_iff.mp h.ord [] f (Fs ++ nd.st.forwards) rfl hf z hz with h1 | ⟨g, hg, -⟩
        · obtain ⟨y, hy, hyz⟩ := inCl_iff.mp h1
          exact List.mem_flatMap.mpr ⟨y, hy, hyz⟩
        · cases hg
      rw [Bool.and_eq_true]
      refine ⟨?_, rfl⟩
      unfold releasable
      rw [List.all_eq_true]
      intro z hz
      rw [sgnFwd_none r v hf, wobj_eq] at hz
      exact decide_eq_true (hcar z hz)

/-- A signing of the forwards that signs each as its forward object. -/
theorem filterMap_fwds (r : (epbsSystem ep V).Run) (v : V)
    (g : Model.Msg (Item (pubOf r.1).n) (Body (pubOf r.1).n) × List (Object (pubOf r.1).n) →
      Option (protoOf (epbsFamily ep) r.1).Object)
    (hg : ∀ f, g (forwardCandidate f) = some (sgnFwd r v f)) (Fs : List (Forward (pubOf r.1).n)) :
    (Fs.map forwardCandidate).filterMap g = Fs.map (sgnFwd r v) := by
  induction Fs with
  | nil => rfl
  | cons f Fs ih => rw [List.map_cons, List.filterMap_cons, hg, ih]; rfl

/-- **A duty** keeps the invariant: its forwards are released, with everything it releases
added to the log and to the released list. -/
theorem dutyStep_wq (r : (epbsSystem ep V).Run) {k : Fin (pubOf r.1).n}
    {W0 : List (Nat × Object (pubOf r.1).n)} (v : V) (hk : k = r.2.ownKey v)
    (hsel : r.2.ownKey v ∈ r.2.sel .localDuty) (nd : Model.Node (protoOf (epbsFamily ep) r.1))
    (d : Duty) {R : List (protoOf (epbsFamily ep) r.1).Object}
    (h : WQ k W0 R nd.seen [] nd.st) :
    WQ k W0 (R ++ (r.2.dutyStep v nd d).2) (r.2.dutyStep v nd d).1.seen []
        (r.2.dutyStep v nd d).1.st ∧
      (r.2.dutyStep v nd d).1.seen = nd.seen ++ (r.2.dutyStep v nd d).2 := by
  rw (config := {transparency := .default}) [r.2.dutyStep_eq]
  by_cases hs : r.2.ownKey v ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).role d)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
    have hU := h.act d
    set A := (actSplit nd.st d).1
    set Fs := (actSplit nd.st d).2
    have hc : r.2.signedCandidate v d ((protoOf (epbsFamily ep) r.1).act nd.st d).2 =
        r.2.signedCandidate v d A ++ Fs.map (sgnFwd r v) := by
      change r.2.signedCandidate v d (Family.act nd.st d).2 = _
      refine (congrArg (r.2.signedCandidate v d) (act_split nd.st d)).trans ?_
      unfold Model.Run.signedCandidate
      rw [ite_eq_left_of_eq_true _ _ (eq_true hs), ite_eq_left_of_eq_true _ _ (eq_true hs)]
      refine (List.filterMap_append ..).trans (congrArg (_ ++ ·) (filterMap_fwds r v _ ?_ Fs))
      intro f
      obtain ⟨t, m, cs⟩ := f
      cases m <;> exact ite_eq_left_of_eq_true _ _ (eq_true hsel)
    rw [hc, releaseAll_append]
    dsimp only
    obtain ⟨h1, h2⟩ := releaseAll_wq r v ⟨((protoOf (epbsFamily ep) r.1).act nd.st d).1, nd.seen⟩
      (r.2.signedCandidate v d A) (R := R) hU
    obtain ⟨h3, h4⟩ := releaseAll_fwds r v hk Fs _ h1
    refine ⟨by simpa [List.append_assoc] using h3, ?_⟩
    rw [h4, h2]
    simp [List.append_assoc]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
    simpa using h

theorem runDuties_wq (r : (epbsSystem ep V).Run) {k : Fin (pubOf r.1).n}
    {W0 : List (Nat × Object (pubOf r.1).n)} (v : V) (hk : k = r.2.ownKey v)
    (hsel : r.2.ownKey v ∈ r.2.sel .localDuty) (ds : List Duty)
    (nd : Model.Node (protoOf (epbsFamily ep) r.1)) {R : List (protoOf (epbsFamily ep) r.1).Object}
    (h : WQ k W0 R nd.seen [] nd.st) :
    WQ k W0 (R ++ (r.2.runDuties v nd ds).2) (r.2.runDuties v nd ds).1.seen []
        (r.2.runDuties v nd ds).1.st ∧
      (r.2.runDuties v nd ds).1.seen = nd.seen ++ (r.2.runDuties v nd ds).2 := by
  induction ds generalizing nd R with
  | nil =>
    rw (config := {transparency := .default}) [r.2.runDuties_nil]
    simpa using h
  | cons d ds ih =>
    rw (config := {transparency := .default}) [r.2.runDuties_cons]
    dsimp only
    obtain ⟨h1, h2⟩ := dutyStep_wq r v hk hsel nd d h
    obtain ⟨h3, h4⟩ := ih _ h1
    refine ⟨by simpa [List.append_assoc] using h3, ?_⟩
    rw [h4, h2, List.append_assoc]

/-- **A tick** keeps the invariant, everything it releases added to the log and to the released
list. -/
theorem tick_wq (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r)
    {k : Fin (pubOf r.1).n} {W0 : List (Nat × Object (pubOf r.1).n)} (v : V)
    (hk : k = r.2.ownKey v) (nd : Model.Node (protoOf (epbsFamily ep) r.1)) (t : Time)
    (h : WQ k W0 [] nd.seen [] nd.st) :
    WQ k W0 (r.2.tick nd v t).2 (r.2.tick nd v t).1.seen [] (r.2.tick nd v t).1.st ∧
      (r.2.tick nd v t).1.seen = nd.seen ++ (r.2.tick nd v t).2 := by
  have hsel : r.2.ownKey v ∈ r.2.sel .localDuty := by
    rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
    exact Finset.mem_univ _
  have h₀ : WQ k W0 [] nd.seen []
      ((protoOf (epbsFamily ep) r.1).clock nd.st t (mempool r.2.inbox v t)) :=
    h.same rfl rfl rfl rfl rfl rfl
  cases hw : r.1.awake v t
  · rw [r.2.tick_of_asleep nd v t hw]
    exact ⟨h₀, by simp⟩
  · rw [r.2.tick_of_awake nd v t hw]
    obtain ⟨h1, h2⟩ := runDuties_wq r v hk hsel ((protoOf (epbsFamily ep) r.1).duties t)
      ⟨(protoOf (epbsFamily ep) r.1).clock nd.st t (mempool r.2.inbox v t), nd.seen⟩ h₀
    obtain ⟨h3, h4⟩ := releaseAll_wq r v _ _ h1
    refine ⟨h3.congrR (congrArg (· ++ _) (List.nil_append _)), ?_⟩
    rw [h4, h2, List.append_assoc]

/-- **A delivery** keeps the invariant, the delivered object and everything released added to
the log. -/
theorem deliver_wq (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r)
    {k : Fin (pubOf r.1).n} {W0 : List (Nat × Object (pubOf r.1).n)} (v : V)
    (hk : k = r.2.ownKey v) (nd : Model.Node (protoOf (epbsFamily ep) r.1))
    (o : (protoOf (epbsFamily ep) r.1).Object) (t : Time) (h : WQ k W0 [] nd.seen [] nd.st) :
    WQ k W0 (r.2.deliver nd v o t).2 (r.2.deliver nd v o t).1.seen []
        (r.2.deliver nd v o t).1.st ∧
      (r.2.deliver nd v o t).1.seen = nd.seen ++ [o] ++ (r.2.deliver nd v o t).2 := by
  have hsel : r.2.ownKey v ∈ r.2.sel .localDuty := by
    rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
    exact Finset.mem_univ _
  have ho : InCl (nd.seen ++ [o]) o := InCl.of_mem (List.mem_append_right _ List.mem_cons_self)
  have h₀ : WQ k W0 [] (nd.seen ++ [o]) []
      ((protoOf (epbsFamily ep) r.1).process nd.st o (digests r.2.hash o)) := by
    refine (h.monoS (List.subset_append_left _ _)).keep rfl (fun z hz => Or.inl hz)
      (fun e he => ?_) rfl rfl
    rcases List.mem_append.mp he with he | he
    · exact Or.inl (List.mem_append_left _ he)
    rcases List.mem_append.mp he with he | he
    · exact Or.inl (List.mem_append_right _ he)
    · rw [List.mem_singleton.mp he]; exact Or.inr ho
  rw (config := {transparency := .default}) [r.2.deliver_eq]
  obtain ⟨h1, h2⟩ := runDuties_wq r v hk hsel ((protoOf (epbsFamily ep) r.1).deliverDuties t)
    ⟨(protoOf (epbsFamily ep) r.1).process nd.st o (digests r.2.hash o), nd.seen ++ [o]⟩ h₀
  obtain ⟨h3, h4⟩ := releaseAll_wq r v _ _ h1
  refine ⟨h3.congrR (congrArg (· ++ _) (List.nil_append _)), ?_⟩
  rw [h4, h2, List.append_assoc]

end Engine

/-! ## Along the run -/

section Cut

variable {p : Model.Public}

/-- What a node holds at a cut, its wrappers included, is a part of its engine log `S`. -/
def WCut (L : Local ep p) (S : List (Object p.n)) : Prop :=
  (∀ z ∈ L.seen, InCl S z) ∧ (∀ e ∈ L.pending ++ L.inbox, InCl S e.1) ∧
    ∀ e ∈ L.wrappers, InCl S e.2

theorem wCut_iff {L : Local ep p} {S : List (Object p.n)} : WCut L S ↔
    (∀ z ∈ L.seen, InCl S z) ∧ (∀ e ∈ L.pending ++ L.inbox, InCl S e.1) ∧
      ∀ e ∈ L.wrappers, InCl S e.2 := Iff.rfl

theorem wq_of_cut {L : Local ep p} {S : List (Object p.n)} {k : Fin p.n} (hW : WCut L S)
    (hk : L.key = k) (hm : ∀ f ∈ L.forwards, f.2.1 ≠ none) : WQ k L.wrappers [] S [] L where
  key := hk
  seen := (wCut_iff.mp hW).1
  queue := (wCut_iff.mp hW).2.1
  base := (wCut_iff.mp hW).2.2
  rel c hc := by cases hc
  wrap e he := Or.inl he
  ord := fwdOrd_iff.mpr fun pre f post he hf => absurd hf (hm f (by
    rw [List.nil_append] at he; rw [he]; exact List.mem_append_right _ List.mem_cons_self))

theorem wq_wrap {L : Local ep p} {S R : List (Object p.n)} {k : Fin p.n}
    {W0 : List (Nat × Object p.n)} (h : WQ k W0 R S [] L) (hm : ∀ f ∈ L.forwards, f.2.1 ≠ none)
    {e : Nat × Object p.n} (he : e ∈ L.wrappers) : e ∈ W0 ∨ e.2 ∈ R := by
  rcases h.wrap e he with h1 | h1 | ⟨f, hf, hn, -⟩
  · exact Or.inl h1
  · exact Or.inr h1
  · exact absurd hn (hm f (by simpa using hf))

theorem wcut_of_wq {L : Local ep p} {S R : List (Object p.n)} {k : Fin p.n}
    {W0 : List (Nat × Object p.n)} (h : WQ k W0 R S [] L)
    (hm : ∀ f ∈ L.forwards, f.2.1 ≠ none) : WCut L S :=
  wCut_iff.mpr ⟨h.seen, h.queue, fun e he =>
    (wq_wrap h hm he).elim (h.base e) (h.rel _)⟩

end Cut

/-- **What a node holds at every cut** is a part of its engine log, its wrappers included. -/
theorem wcut_atCut (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r) (v : V)
    (i : Nat) : WCut (Reads.atCut r v i) (r.2.stateBefore i v).seen := by
  induction i with
  | zero =>
    refine wCut_iff.mpr ⟨fun z hz => ?_, fun e he => ?_, fun e he => ?_⟩
    · change z ∈ ([] : List (Object (pubOf r.1).n)) at hz; cases hz
    · change e ∈ ([] : List (Object (pubOf r.1).n × List (Item (pubOf r.1).n × Nat))) ++ []
        at he
      simp at he
    · change e ∈ ([] : List (Nat × Object (pubOf r.1).n)) at he; cases he
  | succ i ih =>
    have hm1 := forwards_msg_atCut r hv v (i + 1)
    unfold Reads.atCut at ih hm1 ⊢
    cases he : r.2.events[i]? with
    | none =>
      have hl : r.2.events.length ≤ i := List.getElem?_eq_none_iff.mp he
      have hs : r.2.stateBefore (i + 1) = r.2.stateBefore i := by
        simp only [Model.Run.stateBefore, List.take_of_length_le hl,
          List.take_of_length_le (by omega : r.2.events.length ≤ i + 1)]
      rw [hs]; exact ih
    | some ev =>
      have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
      rw [r.2.stateBefore_succ he] at hm1 ⊢
      by_cases hw : ev.node = v
      swap
      · cases ev <;> simp only [Model.Event.node] at hw <;>
          simpa only [Model.Run.step, Function.update_of_ne (Ne.symm hw)] using ih
      have hk := (key_time_queuedHeads r hv v hil.le).1
      have hm0 := forwards_msg_atCut r hv v i
      unfold Reads.atCut at hm0
      cases ev with
      | tick w t =>
        change w = v at hw
        subst w
        simp only [Model.Run.step, Function.update_self] at hm1 ⊢
        exact wcut_of_wq (tick_wq r hv v rfl _ t (wq_of_cut ih hk hm0)).1 hm1
      | deliver w o t =>
        change w = v at hw
        subst w
        simp only [Model.Run.step, Function.update_self] at hm1 ⊢
        exact wcut_of_wq (deliver_wq r hv v rfl _ o t (wq_of_cut ih hk hm0)).1 hm1
      | restart w u =>
        change w = v at hw
        subst w
        simp only [Model.Run.step, Function.update_self]
        obtain ⟨h1, -, h3⟩ := wCut_iff.mp ih
        refine wCut_iff.mpr ⟨h1, fun e he => ?_, h3⟩
        change e ∈ ([] : List (Object (pubOf r.1).n × List (Item (pubOf r.1).n × Nat))) ++ []
          at he
        simp at he

/-- **Every wrapper a node adds to its map in an event is released, as that object, at that
event.** -/
theorem new_wrapper_released {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) :
    ∀ x i (e : Nat × Object (Fintype.card V)), r.2.point.HonestAt x (evtTime r i) →
      e ∈ (Reads.atCut r x (i + 1)).wrappers → e ∉ (Reads.atCut r x i).wrappers →
      r.2.SendsAt x i (evtTime r i) ∧ e.2 ∈ r.2.releasesAt i := by
  intro x i e _ hin hnot
  have hm1 := forwards_msg_atCut r hv x (i + 1)
  have hW := wcut_atCut r hv x i
  unfold Reads.atCut at hin hnot hm1 hW
  cases he : r.2.events[i]? with
  | none =>
    exfalso
    have hl : r.2.events.length ≤ i := List.getElem?_eq_none_iff.mp he
    have hs : r.2.stateBefore (i + 1) = r.2.stateBefore i := by
      simp only [Model.Run.stateBefore, List.take_of_length_le hl,
        List.take_of_length_le (by omega : r.2.events.length ≤ i + 1)]
    rw [hs] at hin; exact hnot hin
  | some ev =>
    have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
    have ht : evtTime r i = ev.time := by
      unfold evtTime; simp only [Model.Run.cutTime, he]
    rw [r.2.stateBefore_succ he] at hin hm1
    by_cases hw : ev.node = x
    swap
    · exfalso
      cases ev <;> simp only [Model.Event.node] at hw <;>
        simp only [Model.Run.step, Function.update_of_ne (Ne.symm hw)] at hin <;> exact hnot hin
    have hk := (key_time_queuedHeads r hv x hil.le).1
    have hm0 := forwards_msg_atCut r hv x i
    unfold Reads.atCut at hm0
    cases ev with
    | tick w t =>
      change w = x at hw
      subst w
      simp only [Model.Run.step, Function.update_self] at hin hm1
      have hrel : r.2.releasesAt i = (r.2.tick (r.2.stateBefore i x) x t).2 := by
        simp only [Model.Run.releasesAt, he]
      refine ⟨Or.inl (by rw [he, ht]; rfl), ?_⟩
      rcases wq_wrap (tick_wq r hv x rfl _ t (wq_of_cut hW hk hm0)).1 hm1 hin with h | h
      · exact absurd h hnot
      · rw [hrel]; exact h
    | deliver w o t =>
      change w = x at hw
      subst w
      simp only [Model.Run.step, Function.update_self] at hin hm1
      have hrel : r.2.releasesAt i = (r.2.deliver (r.2.stateBefore i x) x o t).2 := by
        simp only [Model.Run.releasesAt, he]
      refine ⟨Or.inr ⟨o, by rw [he, ht]; rfl⟩, ?_⟩
      rcases wq_wrap (deliver_wq r hv x rfl _ o t (wq_of_cut hW hk hm0)).1 hm1 hin with h | h
      · exact absurd h hnot
      · rw [hrel]; exact h
    | restart w u =>
      exfalso
      change w = x at hw
      subst w
      simp only [Model.Run.step, Function.update_self] at hin
      exact hnot hin

end Consensus.EpbsGoldilocks.Family

end
