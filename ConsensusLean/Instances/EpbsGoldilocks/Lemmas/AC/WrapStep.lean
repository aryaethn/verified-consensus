module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family
import ConsensusLean.Lemmas.Model.Objects

/-! # Block wrappers along the node's own steps

A node queues the forward of a block it accepts together with the wrapper it records in its map:
the same signed object, carrying its own wrapper of the parent and the processed object. Along
the protocol's steps, with the node's engine `seen` log `S` fixed, every object the node holds is
a part of an object of `S` (`InCl`), and every new wrapper is paired with a queued block forward
whose carried objects are parts of `S` or the wrappers of earlier block forwards (`WQ`). -/

public section

namespace Consensus.EpbsGoldilocks.Family

open Wire Model

variable {ep : EpbsParams} {p : Model.Public}

/-- `z` is a part of an object of `S`. -/
def InCl (S : List (Object p.n)) (z : Object p.n) : Prop := ∃ y ∈ S, Obj.Contains y z

theorem inCl_iff {S : List (Object p.n)} {z : Object p.n} :
    InCl S z ↔ ∃ y ∈ S, Obj.Contains y z := Iff.rfl

theorem InCl.of_mem {S : List (Object p.n)} {z : Object p.n} (h : z ∈ S) : InCl S z :=
  ⟨z, h, Obj.Contains.refl z⟩

theorem InCl.mono {S S' : List (Object p.n)} {z : Object p.n} (h : InCl S z) (hs : S ⊆ S') :
    InCl S' z := let ⟨y, hy, hc⟩ := h; ⟨y, hs hy, hc⟩

theorem InCl.part {S : List (Object p.n)} {z w : Object p.n} (h : InCl S z)
    (hw : Obj.Contains z w) : InCl S w := let ⟨y, hy, hc⟩ := h; ⟨y, hy, hc.trans hw⟩

/-- The signed wrapper of a block forward. -/
def wobj (k : Fin p.n) (f : Forward p.n) : Object p.n :=
  .mk (.signed k .localDuty) (.data (.forward f.1)) f.2.2

theorem wobj_eq (k : Fin p.n) (f : Forward p.n) :
    wobj k f = .mk (.signed k .localDuty) (.data (.forward f.1)) f.2.2 := by rfl

/-- Every block forward carries parts of `S` or the wrappers of earlier block forwards. -/
def FwdOrd (k : Fin p.n) (S : List (Object p.n)) (Fs : List (Forward p.n)) : Prop :=
  ∀ pre f post, Fs = pre ++ f :: post → f.2.1 = none →
    ∀ z ∈ f.2.2, InCl S z ∨ ∃ g ∈ pre, g.2.1 = none ∧ z = wobj k g

theorem fwdOrd_iff {k : Fin p.n} {S : List (Object p.n)} {Fs : List (Forward p.n)} :
    FwdOrd k S Fs ↔ ∀ pre f post, Fs = pre ++ f :: post → f.2.1 = none →
      ∀ z ∈ f.2.2, InCl S z ∨ ∃ g ∈ pre, g.2.1 = none ∧ z = wobj k g := Iff.rfl

theorem FwdOrd.mono {k : Fin p.n} {S S' : List (Object p.n)} {Fs : List (Forward p.n)}
    (h : FwdOrd k S Fs) (hs : S ⊆ S') : FwdOrd k S' Fs := fun pre f post he hf z hz =>
  (h pre f post he hf z hz).imp_left fun h => h.mono hs

private theorem split_append_singleton {α : Type} {pre post Fs : List α} {f x : α}
    (h : Fs ++ [x] = pre ++ f :: post) :
    (pre = Fs ∧ f = x ∧ post = []) ∨ ∃ post', Fs = pre ++ f :: post' := by
  induction pre generalizing Fs with
  | nil =>
    cases Fs with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      exact Or.inl ⟨rfl, h.1.symm, h.2.symm⟩
    | cons y Fs =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact Or.inr ⟨Fs, by rw [h.1]; rfl⟩
  | cons a pre ih =>
    cases Fs with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      cases pre <;> simp at h
    | cons y Fs =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases ih h.2 with ⟨h1, h2, h3⟩ | ⟨post', hp⟩
      · exact Or.inl ⟨by rw [h1, h.1], h2, h3⟩
      · exact Or.inr ⟨post', by rw [h.1, hp]; rfl⟩

theorem FwdOrd.snoc {k : Fin p.n} {S : List (Object p.n)} {Fs : List (Forward p.n)}
    (h : FwdOrd k S Fs) (x : Forward p.n)
    (hx : x.2.1 = none → ∀ z ∈ x.2.2, InCl S z ∨ ∃ g ∈ Fs, g.2.1 = none ∧ z = wobj k g) :
    FwdOrd k S (Fs ++ [x]) := by
  intro pre f post he hf z hz
  rcases split_append_singleton he with ⟨rfl, rfl, -⟩ | ⟨post', hp⟩
  · exact hx hf z hz
  · exact h pre f post' hp hf z hz

theorem FwdOrd.append_some {k : Fin p.n} {S : List (Object p.n)} {Fs : List (Forward p.n)}
    (h : FwdOrd k S Fs) (G : List (Forward p.n)) (hG : ∀ g ∈ G, g.2.1 ≠ none) :
    FwdOrd k S (Fs ++ G) := by
  induction G using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton G x ih =>
    rw [← List.append_assoc]
    exact (ih fun g hg => hG g (List.mem_append_left _ hg)).snoc x fun hx =>
      absurd hx (hG x (List.mem_append_right _ List.mem_cons_self))

/-- **The wrapper invariant.** With engine log `S`, released list `R`, in-flight forwards `F`
and the wrapper map `W0` at the start of the event. -/
structure WQ (k : Fin p.n) (W0 : List (Nat × Object p.n)) (R S : List (Object p.n))
    (F : List (Forward p.n)) (L : Local ep p) : Prop where
  key : L.key = k
  seen : ∀ z ∈ L.seen, InCl S z
  queue : ∀ e ∈ L.pending ++ L.inbox, InCl S e.1
  base : ∀ e ∈ W0, InCl S e.2
  rel : ∀ c ∈ R, InCl S c
  wrap : ∀ e ∈ L.wrappers, e ∈ W0 ∨ e.2 ∈ R ∨
    ∃ f ∈ F ++ L.forwards, f.2.1 = none ∧ e.2 = wobj k f
  ord : FwdOrd k S (F ++ L.forwards)

variable {k : Fin p.n} {W0 : List (Nat × Object p.n)} {R S : List (Object p.n)}
  {F : List (Forward p.n)}

/-- Steps that keep the key, the wrappers and the forwards, and take seen and queued objects
from the node or from parts of `S`. -/
theorem WQ.keep {L U : Local ep p} (h : WQ k W0 R S F L) (hk : U.key = L.key)
    (hs : ∀ z ∈ U.seen, z ∈ L.seen ∨ InCl S z)
    (hq : ∀ e ∈ U.pending ++ U.inbox, e ∈ L.pending ++ L.inbox ∨ InCl S e.1)
    (hw : U.wrappers = L.wrappers) (hf : U.forwards = L.forwards) : WQ k W0 R S F U where
  key := hk.trans h.key
  seen z hz := (hs z hz).elim (h.seen z) id
  queue e he := (hq e he).elim (h.queue e) id
  base := h.base
  rel := h.rel
  wrap e he := by rw [hf]; exact h.wrap e (hw ▸ he)
  ord := by rw [hf]; exact h.ord

theorem WQ.same {L U : Local ep p} (h : WQ k W0 R S F L) (hk : U.key = L.key)
    (hs : U.seen = L.seen) (hp : U.pending = L.pending) (hi : U.inbox = L.inbox)
    (hw : U.wrappers = L.wrappers) (hf : U.forwards = L.forwards) : WQ k W0 R S F U :=
  h.keep hk (fun z hz => Or.inl (hs ▸ hz)) (fun e he => Or.inl (by rw [hp, hi] at he; exact he))
    hw hf

theorem WQ.monoS {L : Local ep p} {S' : List (Object p.n)} (h : WQ k W0 R S F L)
    (hs : S ⊆ S') : WQ k W0 R S' F L where
  key := h.key
  seen z hz := (h.seen z hz).mono hs
  queue e he := (h.queue e he).mono hs
  base e he := (h.base e he).mono hs
  rel c hc := (h.rel c hc).mono hs
  wrap := h.wrap
  ord := h.ord.mono hs

theorem WQ.monoR {L : Local ep p} {R' : List (Object p.n)} (h : WQ k W0 R S F L)
    (hr : R ⊆ R') (hr' : ∀ c ∈ R', InCl S c) : WQ k W0 R' S F L where
  key := h.key
  seen := h.seen
  queue := h.queue
  base := h.base
  rel := hr'
  wrap e he := (h.wrap e he).imp_right (Or.imp_left fun h => hr h)
  ord := h.ord

private theorem lookup_mem' {α β : Type} [BEq α] :
    ∀ (l : List (α × β)) (a : α) (b : β), l.lookup a = some b → ∃ k, (k, b) ∈ l
  | [], _, _, h => by cases h
  | (k, v) :: l, a, b, h => by
    simp only [List.lookup] at h
    split at h
    · cases h; exact ⟨k, List.mem_cons_self⟩
    · obtain ⟨k', hk⟩ := lookup_mem' l a b h
      exact ⟨k', List.mem_cons_of_mem _ hk⟩

/-- The wrapper and forward queues inside `publish`. -/
private def WPair (k : Fin p.n) (W0 : List (Nat × Object p.n)) (R S : List (Object p.n))
    (F : List (Forward p.n)) (W : List (Nat × Object p.n) × List (Forward p.n)) : Prop :=
  (∀ e ∈ W.1, e ∈ W0 ∨ e.2 ∈ R ∨ ∃ f ∈ F ++ W.2, f.2.1 = none ∧ e.2 = wobj k f) ∧
    FwdOrd k S (F ++ W.2)

private theorem wpair_queueAccepted {L : Local ep p} (hk : L.key = k) {o : Object p.n}
    (ho : InCl S o) (hb : ∀ e ∈ W0, InCl S e.2) (hr : ∀ c ∈ R, InCl S c)
    {W : List (Nat × Object p.n) × List (Forward p.n)} (h : WPair k W0 R S F W)
    (B : Beacon p.n) : WPair k W0 R S F (queueAccepted L o W B) := by
  classical
  obtain ⟨hw, hord⟩ := h
  -- the new entry carries `parts`, each a part of `S` or the wrapper of an earlier forward
  have add : ∀ parts : List (Object p.n), (∀ z ∈ parts, InCl S z ∨
      ∃ g ∈ F ++ W.2, g.2.1 = none ∧ z = wobj k g) →
      WPair k W0 R S F ((B.root, .mk (.signed L.key .localDuty) (.data (.forward L.time)) parts)
        :: W.1, W.2 ++ [(L.time, none, parts)]) := by
    intro parts hp
    refine ⟨fun e he => ?_, ?_⟩
    · rcases List.mem_cons.mp he with rfl | he
      · refine Or.inr (Or.inr ⟨(L.time, none, parts), ?_, rfl, ?_⟩)
        · rw [← List.append_assoc]; exact List.mem_append_right _ List.mem_cons_self
        · rw [hk]; rfl
      · rcases hw e he with h | h | ⟨f, hf, h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · refine Or.inr (Or.inr ⟨f, ?_, h⟩)
          rw [← List.append_assoc]; exact List.mem_append_left _ hf
    · rw [← List.append_assoc]
      exact hord.snoc _ fun _ => hp
  -- a wrapper of the map is a part of `S` or the wrapper of a forward
  have wrapIn : ∀ e ∈ W.1, InCl S e.2 ∨ ∃ g ∈ F ++ W.2, g.2.1 = none ∧ e.2 = wobj k g :=
    fun e he => (hw e he).elim (fun h => Or.inl (hb e h))
      (Or.imp_left fun h => hr _ h)
  unfold queueAccepted
  dsimp only
  split
  · exact ⟨hw, hord⟩
  · rename_i q hq
    refine add _ fun z hz => ?_
    rcases List.mem_append.mp hz with hz | hz
    · -- the parent wrapper
      split at hq
      · cases hq
      · rename_i root _
        split at hq
        · cases hq; cases hz
        · obtain ⟨w, hw', rfl⟩ := Option.map_eq_some_iff.mp hq
          obtain ⟨x, hx⟩ := lookup_mem' _ _ _ hw'
          obtain rfl := List.mem_singleton.mp hz
          exact wrapIn _ hx
    · rw [List.mem_singleton.mp hz]
      exact Or.inl ho

private theorem wpair_foldl {L : Local ep p} (hk : L.key = k) {o : Object p.n}
    (ho : InCl S o) (hb : ∀ e ∈ W0, InCl S e.2) (hr : ∀ c ∈ R, InCl S c)
    (l : List (Beacon p.n)) {W : List (Nat × Object p.n) × List (Forward p.n)}
    (h : WPair k W0 R S F W) : WPair k W0 R S F (l.foldl (queueAccepted L o) W) := by
  induction l generalizing W with
  | nil => exact h
  | cons B l ih => exact ih (wpair_queueAccepted hk ho hb hr h B)

/-- **A publication** pairs every new wrapper with a new block forward. -/
theorem WQ.publish {L : Local ep p} (h : WQ k W0 R S F L) (origin : Option (Object p.n))
    (ho : ∀ o, origin = some o → InCl S o)
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))) :
    WQ k W0 R S F (publish L origin r) := by
  classical
  have hW : WPair k W0 R S F (origin.elim (L.wrappers, L.forwards) fun o =>
      (r.2.filterMap fun c => match c with
        | .fg (.block B true) => some B
        | _ => none).foldl (queueAccepted L o) (L.wrappers, L.forwards)) := by
    cases origin with
    | none => exact ⟨h.wrap, h.ord⟩
    | some o => exact wpair_foldl h.key (ho o rfl) h.base h.rel _ ⟨h.wrap, h.ord⟩
  obtain ⟨hw, hord⟩ := hW
  refine ⟨h.key, h.seen, h.queue, h.base, h.rel, fun e he => ?_, ?_⟩
  · rcases hw e he with h1 | h1 | ⟨f, hf, h2⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · refine Or.inr (Or.inr ⟨f, ?_, h2⟩)
      change f ∈ F ++ (_ ++ _)
      rw [← List.append_assoc]; exact List.mem_append_left _ hf
  · change FwdOrd k S (F ++ (_ ++ _))
    rw [← List.append_assoc]
    refine hord.append_some _ fun g hg => ?_
    obtain ⟨m, -, hm⟩ := List.mem_filterMap.mp hg
    obtain ⟨o', -, rfl⟩ := Option.map_eq_some_iff.mp hm
    simp

theorem WQ.relayCerts {U : Local ep p} (h : WQ k W0 R S F U) (a : List (Object p.n))
    (b : List (Nat × PaymentEvidence p.n)) (c : List (Bid p.n × Nat)) :
    WQ k W0 R S F {U with relay := a, certificates := b, reservations := c} :=
  h.same rfl rfl rfl rfl rfl rfl

theorem WQ.ingest {L : Local ep p} (h : WQ k W0 R S F L) {o : Object p.n} (ho : InCl S o)
    (ds : List (Item p.n × Nat)) : WQ k W0 R S F (Family.ingest L o ds) := by
  classical
  have hL' : WQ k W0 R S F {L with seen := o :: L.seen} :=
    h.keep rfl (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Or.inr ho
      · exact Or.inl hz) (fun e he => Or.inl he) rfl rfl
  unfold Family.ingest
  split; · exact h
  split; · exact h
  split; · exact h
  split
  · refine h.keep rfl (fun z hz => Or.inl hz) (fun e he => ?_) rfl rfl
    rcases List.mem_append.mp he with he | he
    · split at he
      · exact Or.inl (List.mem_append_left _ he)
      · rcases List.mem_append.mp he with he | he
        · exact Or.inl (List.mem_append_left _ he)
        · rw [List.mem_singleton.mp he]; exact Or.inr ho
    · exact Or.inl (List.mem_append_right _ he)
  dsimp only
  split
  · split
    · refine WQ.publish ?_ (some o) (fun o' h' => Option.some.inj h' ▸ ho) _
      exact hL'.same rfl rfl rfl rfl rfl rfl
    · exact hL'
  · split
    · exact hL'.same rfl rfl rfl rfl rfl rfl
    · exact hL'
  · exact hL'
  · split
    · split
      · split
        · refine WQ.relayCerts (WQ.publish ?_ (some o) (fun o' h' => Option.some.inj h' ▸ ho) _)
            _ _ _
          exact hL'.same rfl rfl rfl rfl rfl rfl
        · refine WQ.publish ?_ (some o) (fun o' h' => Option.some.inj h' ▸ ho) _
          exact hL'.same rfl rfl rfl rfl rfl rfl
      · exact hL'
    · exact hL'

theorem WQ.release {L : Local ep p} (h : WQ k W0 R S F L) : WQ k W0 R S F (Family.release L) := by
  unfold Family.release
  dsimp only
  split <;> exact h.same rfl rfl rfl rfl rfl rfl

theorem WQ.retry {L : Local ep p} (h : WQ k W0 R S F L) (n : Nat) :
    WQ k W0 R S F (Family.retry n L) := by
  classical
  induction n generalizing L with
  | zero => exact h
  | succ n ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e he
      have hmem : e ∈ L.pending := List.mem_of_find?_eq_some he
      have h1 : WQ k W0 R S F {L with pending := L.pending.erase e} :=
        h.keep rfl (fun z hz => Or.inl hz) (fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · exact Or.inl (List.mem_append_left _ (List.erase_subset hx))
          · exact Or.inl (List.mem_append_right _ hx)) rfl rfl
      exact ih (h1.ingest (h.queue e (List.mem_append_left _ hmem)) e.2).release

theorem WQ.noteProposals {L : Local ep p} (h : WQ k W0 R S F L) (os : List (Object p.n))
    (ds : List (Item p.n × Nat)) : WQ k W0 R S F (Family.noteProposals L os ds) :=
  h.same rfl rfl rfl rfl rfl rfl

theorem WQ.process {L : Local ep p} (h : WQ k W0 R S F L) {o : Object p.n} (ho : InCl S o)
    (ds : List (Item p.n × Nat)) : WQ k W0 R S F (Family.process L o ds) := by
  unfold Family.process
  refine List.foldlRecOn (motive := WQ k W0 R S F) _ _ (h.noteProposals _ ds) ?_
  intro U hU x hx
  exact ((hU.ingest (ho.part (List.mem_reverse.mp hx)) ds).release).retry _

theorem WQ.recordOwn {L : Local ep p} (h : WQ k W0 R S F L) {c : Object p.n} (hc : InCl S c)
    (ds : List (Item p.n × Nat)) : WQ k W0 R S F (Family.recordOwn L c ds) := by
  have hu := (((h.noteProposals [c] ds).ingest hc ds).release).retry
    (if L.atTick then 0 else
      (Family.release (Family.ingest (Family.noteProposals L [c] ds) c ds)).pending.length)
  unfold Family.recordOwn
  dsimp only
  generalize Family.retry (if L.atTick then 0 else
    (Family.release (Family.ingest (Family.noteProposals L [c] ds) c ds)).pending.length)
    (Family.release (Family.ingest (Family.noteProposals L [c] ds) c ds)) = U at hu ⊢
  split
  · split
    · exact (hu.publish none (fun _ h => by cases h) _).retry _
    · exact hu
  · exact hu

/-- The output of a draining act: the forwards move in flight. -/
theorem WQ.drain {U : Local ep p} (h : WQ k W0 R S [] U) :
    WQ k W0 R S U.forwards {U with outbox := [], forwards := []} where
  key := h.key
  seen := h.seen
  queue := h.queue
  base := h.base
  rel := h.rel
  wrap e he := by simpa using h.wrap e he
  ord := by simpa using h.ord

/-- The candidates of an act split into its own candidates and its drained forwards. -/
noncomputable def actSplit (L : Local ep p) : Duty → List (Candidate p.n) × List (Forward p.n)
  | .receive t =>
    let U := L.inbox.foldl (fun u e => Family.process u e.1 e.2) {L with time := t, inbox := []}
    (U.outbox, U.forwards)
  | .tick t =>
    let U := Family.publish L none (let r := Goldilocks.Node.acCall L.key L.node t .tick;
      (r.1, [r.2]))
    (U.outbox, U.forwards)
  | .release => ((Family.release L).outbox, (Family.release L).forwards)
  | .retry =>
    let U := Family.retry L.pending.length L
    (U.outbox, U.forwards)
  | d => ((act L d).2, [])

theorem actSplit_receive (L : Local ep p) (t : Time) : actSplit L (.receive t) =
    ((L.inbox.foldl (fun u e => Family.process u e.1 e.2)
        {L with time := t, inbox := []}).outbox,
      (L.inbox.foldl (fun u e => Family.process u e.1 e.2)
        {L with time := t, inbox := []}).forwards) := by rfl

theorem actSplit_tick (L : Local ep p) (t : Time) : actSplit L (.tick t) =
    ((Family.publish L none ((Goldilocks.Node.acCall L.key L.node t .tick).1,
        [(Goldilocks.Node.acCall L.key L.node t .tick).2])).outbox,
      (Family.publish L none ((Goldilocks.Node.acCall L.key L.node t .tick).1,
        [(Goldilocks.Node.acCall L.key L.node t .tick).2])).forwards) := by rfl

theorem actSplit_release (L : Local ep p) :
    actSplit L .release = ((Family.release L).outbox, (Family.release L).forwards) := by rfl

theorem actSplit_retry (L : Local ep p) : actSplit L .retry =
    ((Family.retry L.pending.length L).outbox, (Family.retry L.pending.length L).forwards) :=
  by rfl

theorem actSplit_propose (L : Local ep p) (s : Nat) :
    actSplit L (.propose s) = ((act L (.propose s)).2, []) := by rfl

theorem actSplit_offer (L : Local ep p) (s : Nat) :
    actSplit L (.offer s) = ((act L (.offer s)).2, []) := by rfl

theorem actSplit_attest (L : Local ep p) : actSplit L .attest = ((act L .attest).2, []) := by rfl

theorem act_split (L : Local ep p) (d : Duty) :
    (act L d).2 = (actSplit L d).1 ++ (actSplit L d).2.map forwardCandidate := by
  cases d <;> first | rfl | simp [actSplit]

/-- **An act** queues its candidates: the protocol's candidates, then its block and message
forwards, in flight. -/
theorem WQ.act {L : Local ep p} (h : WQ k W0 R S [] L) (d : Duty) :
    WQ k W0 R S (actSplit L d).2 (act L d).1 := by
  classical
  cases d with
  | receive t =>
    let S0 : Local ep p := {L with time := t, inbox := []}
    have h0 : WQ k W0 R S [] S0 := h.keep rfl (fun z hz => Or.inl hz)
      (fun e he => Or.inl (List.mem_append_left _ (by simpa [S0] using he))) rfl rfl
    have hU : WQ k W0 R S [] (L.inbox.foldl (fun u e => Family.process u e.1 e.2) S0) := by
      refine List.foldlRecOn (motive := WQ k W0 R S []) _ _ h0 ?_
      intro U hU e he
      exact hU.process (h.queue e (List.mem_append_right _ he)) e.2
    exact hU.drain
  | tick t => exact (h.publish none (fun _ h => by cases h) _).drain
  | release => exact h.release.drain
  | retry => exact (h.retry _).drain
  | propose s =>
    change WQ k W0 R S [] _
    simp only [Family.act]
    split
    · exact h.same rfl rfl rfl rfl rfl rfl
    · exact h.same rfl rfl rfl rfl rfl rfl
  | offer s =>
    change WQ k W0 R S [] _
    simp only [Family.act]
    split
    · exact h.same rfl rfl rfl rfl rfl rfl
    · exact h
  | attest =>
    change WQ k W0 R S [] _
    simp only [Family.act]
    split
    · exact h
    split
    · exact h.same rfl rfl rfl rfl rfl rfl
    split
    · exact h.same rfl rfl rfl rfl rfl rfl
    · exact h.same rfl rfl rfl rfl rfl rfl

end Consensus.EpbsGoldilocks.Family

end
