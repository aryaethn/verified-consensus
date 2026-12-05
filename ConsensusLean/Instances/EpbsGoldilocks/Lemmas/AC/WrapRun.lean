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

end Engine

end Consensus.EpbsGoldilocks.Family

end
