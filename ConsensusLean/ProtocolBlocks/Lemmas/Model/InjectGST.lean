module
public import ConsensusLean.Lemmas.Model.Canonical.Inject
import all ConsensusLean.Lemmas.Model.Canonical.Inject

public section

/-! # Eager scheduling with release-derived injections

After the wake and tick phases, each awake honest recipient gets the due releases and
the unsigned objects derived from those releases. Nothing is delivered before GST.
Each batch is determined from a finite prefix, not from the finished execution.
-/

namespace Consensus.Model.Run

variable {V : Type} [Fintype V] [DecidableEq V] {O : OutputSchema} {F : ProtocolFamily O}
  {E : Env V} (base : Run F E)

private def gstDelay (g : Time) (e : Event V (protoOf F E).Object) : Time := max 0 (g - e.time)

omit [DecidableEq V] in
private theorem due_iff (g t : Time) (e : Event V (protoOf F E).Object) :
    e.time + gstDelay g e ≤ t ↔ e.time ≤ t ∧ g ≤ t := by
  dsimp [gstDelay, Time]
  omega

variable (g : Time) (extra : (protoOf F E).Object → List (protoOf F E).Object)

private noncomputable def gstBatch (es : List (Event V (protoOf F E).Object)) (t : Time) :
    List (protoOf F E).Object :=
  (base.duePool (gstDelay g) (base.front es t) t).flatMap extra

private noncomputable def gstInjections (t : Time) (_ : V) : List (protoOf F E).Object :=
  base.gstBatch g extra (past t.toNat) t
where
  past : Nat → List (Event V (protoOf F E).Object)
    | 0 => []
    | n + 1 => past n ++ base.injectLayer (gstDelay g)
      (fun _ _ => base.gstBatch g extra (past n) n) (past n) n

private theorem gstPast_eq (n : Nat) :
    gstInjections.past base g extra n =
      base.injectStages (gstDelay g) (base.gstInjections g extra) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [injectStages_succ, ← ih]
    simp only [gstInjections.past, injectLayer_eq, injectDeliveries, gstInjections,
      Int.toNat_natCast]

/-- The eager execution with unsigned side messages computed from each batch of releases. -/
noncomputable def injectGST : Run F E := base.injectRun (gstDelay g) (base.gstInjections g extra)

private theorem injectGST_events : (base.injectGST g extra).events =
    base.injectStages (gstDelay g) (base.gstInjections g extra) (base.horizon.toNat + 1) := by
  rw [injectGST, withEvents_events, injectEvents_eq]

private theorem injectGST_withEvents :
    base.injectGST g extra = base.withEvents (base.injectGST g extra).events := by
  rw [injectGST_events]; rfl

@[simp] theorem injectGST_point : (base.injectGST g extra).point = base.point :=
  base.withEvents_point _

@[simp] theorem injectGST_key : (base.injectGST g extra).key = base.key :=
  base.withEvents_key _

@[simp] theorem injectGST_sel : (base.injectGST g extra).sel = base.sel :=
  base.withEvents_sel _

theorem injectGST_hash : (base.injectGST g extra).hash = base.hash := by
  rw [base.injectGST_withEvents g extra, withEvents_eq]

theorem injectGST_relay : (base.injectGST g extra).relay = base.relay := by
  rw [base.injectGST_withEvents g extra, withEvents_eq]

/-- Unsigned additions with no signed subobjects do not affect either signing binding. -/
theorem injectGST_valid (h0 : 0 ≤ base.horizon) (hsel : base.SelValid) (hvv : base.VoteVerification)
    (hunsigned : ∀ o d, d ∈ extra o → ∀ c, Obj.Contains d c → c.auth = .none) :
    (base.injectGST g extra).ExecutionValid := by
  have ha : ∀ t v d, d ∈ base.gstInjections g extra t v →
      ∀ c, Obj.Contains d c → c.auth = .none := by
    intro t v d hd c hc
    obtain ⟨o, _, h⟩ := List.mem_flatMap.mp hd
    exact hunsigned o d h c hc
  apply base.injectEvents_valid _ _ h0 hsel hvv (fun _ => le_max_left ..)
  · intro t v d hd c hc u hu
    simp [signerOf, Obj.signer?, ha t v d hd c hc] at hu
  · intro t v d hd c hc k role h
    rw [ha t v d hd c hc] at h
    cases h

private theorem gst_event_layer {n : Nat} {e : Event V (protoOf F E).Object}
    (he : e ∈ base.injectStages (gstDelay g) (base.gstInjections g extra) n) :
    ∃ k < n, e.time = (k : Time) ∧
      e ∈ base.injectLayer (gstDelay g) (base.gstInjections g extra)
        (base.injectStages (gstDelay g) (base.gstInjections g extra) k) (k : Time) := by
  obtain ⟨k, hk, hl⟩ := (base.mem_injectStages _ _ _ _).mp he
  exact ⟨k, hk, base.injectLayer_time _ _ _ _ hl, hl⟩

private theorem mem_batch (k : Nat) (v : V) (d : (protoOf F E).Object) :
    d ∈ base.gstInjections g extra (k : Time) v ↔
      ∃ o ∈ base.duePool (gstDelay g)
        (base.front (base.injectStages (gstDelay g) (base.gstInjections g extra) k) (k : Time))
        (k : Time), d ∈ extra o := by
  rw [gstInjections, Int.toNat_natCast, gstBatch, gstPast_eq, List.mem_flatMap]

/-- The source of a delivery is in its wake/tick prefix or an earlier time layer. -/
theorem injectGST_sourceAt {i : Nat} {w : V} {d : (protoOf F E).Object} {t : Time}
    (hi : (base.injectGST g extra).events[i]? = some (.deliver w d t)) :
    g ≤ t ∧ ∃ j < i, ∃ v o τ, τ ≤ t ∧ (base.injectGST g extra).SendsAt v j τ ∧
      o ∈ (base.injectGST g extra).releasesAt j ∧ (d = o ∨ d ∈ extra o) := by
  rw [base.injectGST_events g extra] at hi
  obtain ⟨k, hk, htk, hl⟩ := base.gst_event_layer g extra (List.mem_of_getElem? hi)
  change t = (k : Time) at htk
  subst t
  rcases (base.mem_injectLayer _ _ _ _ _).mp hl with
      ⟨v, _, _, _, h⟩ | ⟨v, _, _, h⟩ | ⟨v, _, _, a, ha, h⟩
  · cases h
  · cases h
  cases h
  have ho : ∃ o ∈ base.duePool (gstDelay g)
      (base.front (base.injectStages (gstDelay g) (base.gstInjections g extra) k) (k : Time))
      (k : Time), d = o ∨ d ∈ extra o := by
    rcases ha with ha | ha
    · obtain ⟨o, ho, hd⟩ := (base.mem_batch g extra k w d).mp ha
      exact ⟨o, ho, Or.inr hd⟩
    · exact ⟨d, ha, Or.inl rfl⟩
  obtain ⟨o, ho, hdo⟩ := ho
  obtain ⟨j, e, hj, hjt, hrel⟩ := (base.mem_duePool _ _ _ _).mp ho
  obtain ⟨tail, htail⟩ := base.injectFront_prefix (gstDelay g) (base.gstInjections g extra) hk
  have hjl := (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨hle, hg⟩ := (due_iff _ _ _).mp hjt
  have hifront : (base.front (base.injectStages (gstDelay g) (base.gstInjections g extra) k)
      (k : Time)).length ≤ i := by
    by_contra hn
    rw [htail, List.getElem?_append_left (by omega)] at hi
    have hm := List.mem_of_getElem? hi
    rw [front_eq, List.mem_append, List.mem_append] at hm
    rcases hm with (hs | hw) | ht
    · have hlt := (base.injectStages_time _ _ _ hs).2
      exact (lt_irrefl _ hlt).elim
    · obtain ⟨_, _, _, _, he⟩ := (base.mem_wakeEvents _ _).mp hw
      cases he
    · obtain ⟨_, _, _, he⟩ := (base.mem_tickEvents _ _).mp ht
      cases he
  refine ⟨hg, j, hjl.trans_le hifront, e.node, o, e.time, hle, ?_, ?_, hdo⟩
  · have hs : (base.withEvents (base.front (base.injectStages (gstDelay g)
        (base.gstInjections g extra) k) (k : Time))).SendsAt e.node j e.time := by
      have hj' : (base.withEvents (base.front (base.injectStages (gstDelay g)
          (base.gstInjections g extra) k) (k : Time))).events[j]? = some e := by simpa using hj
      cases e with
      | tick => exact Or.inl hj'
      | deliver => exact Or.inr ⟨_, hj'⟩
      | restart => simp [releasesAt, hj] at hrel
    rw [base.injectGST_withEvents g extra, base.injectGST_events g extra, htail]
    exact base.sendsAt_append _ tail hs
  · rw [base.injectGST_withEvents g extra, base.injectGST_events g extra, htail,
      base.releasesAt_append _ _ hjl]
    exact hrel

/-- A delivered object is either a due release or an addition derived from a due release. -/
theorem injectGST_source {w : V} {d : (protoOf F E).Object} {t : Time}
    (hd : (base.injectGST g extra).receives w d t) :
    g ≤ t ∧ ∃ v o τ, τ ≤ t ∧ (base.injectGST g extra).releases v o τ ∧
      (d = o ∨ d ∈ extra o) := by
  obtain ⟨i, hi⟩ := hd
  obtain ⟨hg, j, _, v, o, τ, ht, hs, ho, hd⟩ := base.injectGST_sourceAt g extra hi
  exact ⟨hg, v, o, τ, ht, ⟨j, hs, ho⟩, hd⟩

/-- Every addition to a delivered release is delivered to that recipient at the same time. -/
theorem injectGST_receives_extra {w : V} {o d : (protoOf F E).Object} {t : Time}
    (ho : (base.injectGST g extra).receives w o t) (hd : d ∈ extra o)
    (hnot : ∀ a, o ∉ extra a) : (base.injectGST g extra).receives w d t := by
  obtain ⟨i, hi⟩ := ho
  rw [base.injectGST_events g extra] at hi
  obtain ⟨k, hk, htk, hl⟩ := base.gst_event_layer g extra (List.mem_of_getElem? hi)
  change t = (k : Time) at htk
  subst t
  rcases (base.mem_injectLayer _ _ _ _ _).mp hl with
      ⟨v, _, _, _, h⟩ | ⟨v, _, _, h⟩ | ⟨v, hv, ha, a, hm, h⟩
  · cases h
  · cases h
  cases h
  have hp := hm.resolve_left (fun h => by
    obtain ⟨a, _, ho⟩ := (base.mem_batch g extra k w o).mp h
    exact hnot a ho)
  apply List.mem_iff_getElem?.mp
  rw [base.injectGST_events g extra]
  exact (base.mem_injectStages _ _ _ _).mpr ⟨k, hk, (base.mem_injectLayer _ _ _ _ _).mpr
    (Or.inr (Or.inr ⟨w, hv, ha, d, Or.inl ((base.mem_batch g extra k w d).mpr ⟨o, hp, hd⟩), rfl⟩))⟩

/-- Every release no later than a delivery's root release index is in that layer's
due pool. In particular we can add observations for envelopes inside the root object. -/
theorem injectGST_receives_extra_of_source {w : V} {o d c : (protoOf F E).Object} {t : Time}
    {i : Nat} (hi : (base.injectGST g extra).events[i]? = some (.deliver w o t))
    (hnot : ∀ a, o ∉ extra a) {j : Nat} {e : Event V (protoOf F E).Object}
    (hj : (base.injectGST g extra).events[j]? = some e) (ht : e.time ≤ t)
    (hc : c ∈ (base.injectGST g extra).releasesAt j) (hd : d ∈ extra c)
    (hbefore : ∀ k, o ∈ (base.injectGST g extra).releasesAt k → j ≤ k) :
    (base.injectGST g extra).receives w d t := by
  have hg := (base.injectGST_sourceAt g extra hi).1
  rw [base.injectGST_events g extra] at hi hj
  obtain ⟨k, hk, htk, hl⟩ := base.gst_event_layer g extra (List.mem_of_getElem? hi)
  change t = (k : Time) at htk
  subst t
  rcases (base.mem_injectLayer _ _ _ _ _).mp hl with
      ⟨v, _, _, _, h⟩ | ⟨v, _, _, h⟩ | ⟨v, hv, ha, a, hm, h⟩
  · cases h
  · cases h
  cases h
  have ho := hm.resolve_left (fun h => by
    obtain ⟨a, _, ho⟩ := (base.mem_batch g extra k w o).mp h
    exact hnot a ho)
  obtain ⟨tail, htail⟩ := base.injectFront_prefix (gstDelay g) (base.gstInjections g extra) hk
  let front := base.front (base.injectStages (gstDelay g) (base.gstInjections g extra) k) (k : Time)
  obtain ⟨l, f, hl, _, hrel⟩ := (base.mem_duePool _ _ _ _).mp ho
  have hlf : l < front.length := (List.getElem?_eq_some_iff.mp hl).1
  have hrf : o ∈ (base.injectGST g extra).releasesAt l := by
    rw [base.injectGST_withEvents g extra, base.injectGST_events g extra, htail,
      base.releasesAt_append _ _ hlf]
    exact hrel
  have hj'l : j < front.length := (hbefore l hrf).trans_lt hlf
  rw [htail, List.getElem?_append_left hj'l] at hj
  have hp : c ∈ base.duePool (gstDelay g) front (k : Time) := by
    apply (base.mem_duePool _ _ _ _).mpr
    refine ⟨j, e, hj, (due_iff _ _ _).mpr ⟨ht, hg⟩, ?_⟩
    rw [base.injectGST_withEvents g extra, base.injectGST_events g extra, htail,
      base.releasesAt_append _ _ hj'l] at hc
    exact hc
  apply List.mem_iff_getElem?.mp
  rw [base.injectGST_events g extra]
  exact (base.mem_injectStages _ _ _ _).mpr ⟨k, hk, (base.mem_injectLayer _ _ _ _ _).mpr
    (Or.inr (Or.inr ⟨w, hv, ha, d, Or.inl ((base.mem_batch g extra k w d).mpr ⟨c, hp, hd⟩), rfl⟩))⟩

/-- From GST on, an honest release is served at every awake honest recipient after the
release time. Injections do not change the eager transaction relay. -/
theorem injectGST_eagerFrom (hv : (base.injectGST g extra).ExecutionValid)
    (htx : (base.injectGST g extra).EagerTxDelivery) :
    CommLog.EagerFrom (base.injectGST g extra).point (base.injectGST g extra).log g := by
  refine ⟨?_, fun _ _ _ hd => (base.injectGST_source g extra hd).1, eagerTxDelivery_iff.mp htx⟩
  intro v o t hrel _ w a hmax hah hw haw
  have hta : t < a := (le_max_left t g).trans_lt hmax
  have hga : g ≤ a := ((le_max_right t g).trans_lt hmax).le
  obtain ⟨j, hsend, hj⟩ := hrel
  obtain ⟨e, he, _, het⟩ := hsend.exists_event
  have h0 : 0 ≤ base.horizon := by
    have h : 0 ≤ (base.injectGST g extra).point.horizon := hv.horizon_nonneg
    rwa [base.injectGST_point g extra] at h
  rw [base.injectGST_point g extra] at hah hw haw
  rw [← het] at hta
  exact base.injectEvents_receives (gstDelay g) (base.gstInjections g extra) h0 he hj
    ((due_iff _ _ _).mpr ⟨hta.le, hga⟩) (Or.inl hta) hah hw haw

end Consensus.Model.Run

end
