module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Held
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Economics
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects

public section

/-! # Where the objects a node holds come from

Before event `e`, every part of every object node `v` holds is a part of an object delivered to
`v`, or an object `v` released, at an earlier event (`held_stateBefore`); so is every part of
what `v` releases at `e` (`releasesAt_parts`). A delivered part signed by an honest key was
released by that key (`Unforgeable`), and `v` releases only objects signed by its own key, so
every signed part of a communicated object whose signer is honest at that time was released by
the signer, at that event or earlier (`signed_part_released`). -/

namespace Consensus.EpbsGoldilocks.FGProjection.RunCuts

open Goldilocks Model Consensus.EpbsGoldilocks.Family Calls

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}
  (rho : Model.Run (epbsFamily ep) E)

/-! ## Event times -/

section Times

/-- The time of event `e`; past the last event, the horizon. -/
noncomputable def evTime (e : Nat) : Time :=
  match rho.events[e]? with
  | some ev => ev.time
  | none => rho.horizon

variable {rho} in
omit [DecidableEq V] in
theorem evTime_of {e : Nat} {ev : Event V (Pr ep E).Object} (he : rho.events[e]? = some ev) :
    evTime rho e = ev.time := by
  simp [evTime, he]

variable {rho} in
omit [DecidableEq V] in
theorem evTime_none {e : Nat} (he : rho.events[e]? = none) : evTime rho e = rho.horizon := by
  simp [evTime, he]

theorem evTime_le_horizon (hv : rho.ExecutionValid) (e : Nat) : evTime rho e ≤ rho.horizon := by
  rcases he : rho.events[e]? with _ | ev
  · rw [evTime_none he]
  · rw [evTime_of he]
    exact (hv.in_horizon ev (List.mem_of_getElem? he)).2

theorem evTime_nonneg (hv : rho.ExecutionValid) (e : Nat) : 0 ≤ evTime rho e := by
  rcases he : rho.events[e]? with _ | ev
  · rw [evTime_none he]; exact hv.horizon_nonneg
  · rw [evTime_of he]
    exact (hv.in_horizon ev (List.mem_of_getElem? he)).1

theorem evTime_mono (hv : rho.ExecutionValid) {e e' : Nat} (h : e ≤ e') :
    evTime rho e ≤ evTime rho e' := by
  rcases he' : rho.events[e']? with _ | ev'
  · rw [evTime_none he']; exact evTime_le_horizon rho hv e
  rcases Nat.lt_or_eq_of_le h with h | rfl
  · have hl' := (List.getElem?_eq_some_iff.mp he').1
    obtain ⟨ev, he⟩ : ∃ ev, rho.events[e]? = some ev :=
      ⟨rho.events[e], List.getElem?_eq_getElem (by omega)⟩
    rw [evTime_of he, evTime_of he']
    have hk := List.pairwise_iff_getElem.mp hv.sorted e e' (by omega) hl' h
    rw [(List.getElem?_eq_some_iff.mp he).2, (List.getElem?_eq_some_iff.mp he').2] at hk
    rcases hk with hk | ⟨hk, -⟩
    · exact hk.le
    · exact hk.le
  · exact le_rfl

end Times

/-! ## Held objects -/

/-- `w` is a part of an object delivered to `v`, or an object `v` released, before event `e`. -/
def Src (v : V) (e : Nat) (w : Wire.Object (pubOf E).n) : Prop :=
  (∃ j < e, ∃ O τ, rho.events[j]? = some (.deliver v O τ) ∧ w ∈ O.parts) ∨
    ∃ j < e, ∃ τ, rho.SendsAt v j τ ∧ w ∈ rho.releasesAt j

theorem src_iff {v : V} {e : Nat} {w : Wire.Object (pubOf E).n} : Src rho v e w ↔
    (∃ j < e, ∃ O τ, rho.events[j]? = some (.deliver v O τ) ∧ w ∈ O.parts) ∨
      ∃ j < e, ∃ τ, rho.SendsAt v j τ ∧ w ∈ rho.releasesAt j := Iff.rfl

theorem Src.mono {v : V} {e e' : Nat} (h : e ≤ e') {w : Wire.Object (pubOf E).n}
    (hw : Src rho v e w) : Src rho v e' w := by
  rcases hw with ⟨j, hj, hw⟩ | ⟨j, hj, hw⟩
  · exact Or.inl ⟨j, by omega, hw⟩
  · exact Or.inr ⟨j, by omega, hw⟩

/-- Event `e` of node `ev.node`: the node keeps `Held` and `Src` parts for its engine `seen`, and
what it releases has `Src` parts. -/
theorem held_event {e : Nat} {ev : Event V (Pr ep E).Object} (he : rho.events[e]? = some ev)
    (h : Held (Src rho ev.node e) (rho.stateBefore e ev.node).st)
    (hs : ∀ x ∈ (rho.stateBefore e ev.node).seen, AllParts (Src rho ev.node e) x) :
    Held (Src rho ev.node (e + 1)) (rho.stateBefore (e + 1) ev.node).st ∧
      (∀ x ∈ (rho.stateBefore (e + 1) ev.node).seen, AllParts (Src rho ev.node (e + 1)) x) ∧
      ∀ c ∈ rho.releasesAt e, AllParts (Src rho ev.node (e + 1)) c := by
  have h' : Held (Src rho ev.node (e + 1)) (rho.stateBefore e ev.node).st :=
    h.mono fun w hw => Src.mono rho (Nat.le_succ e) hw
  have hs' : ∀ x ∈ (rho.stateBefore e ev.node).seen, AllParts (Src rho ev.node (e + 1)) x :=
    fun x hx => (hs x hx).mono fun w hw => Src.mono rho (Nat.le_succ e) hw
  rw [Run.stateBefore_succ rho he]
  cases ev with
  | tick u t =>
    simp only [Event.node, Run.step, Function.update_self]
    have hr : rho.releasesAt e = (rho.tick (rho.stateBefore e u) u t).2 := by
      simp only [Run.releasesAt, he]
    rw [hr]
    exact held_tick rho _ u t h' hs' fun c hc =>
      Or.inr ⟨e, Nat.lt_succ_self e, t, Or.inl he, hr ▸ hc⟩
  | deliver u o t =>
    simp only [Event.node, Run.step, Function.update_self]
    have hr : rho.releasesAt e = (rho.deliver (rho.stateBefore e u) u o t).2 := by
      simp only [Run.releasesAt, he]
    rw [hr]
    exact held_deliver rho _ u o t h' hs'
      (allParts_iff.mpr fun w hw => Or.inl ⟨e, Nat.lt_succ_self e, o, t, he, hw⟩)
      fun c hc => Or.inr ⟨e, Nat.lt_succ_self e, t, Or.inr ⟨o, he⟩, hr ▸ hc⟩
  | restart u t =>
    simp only [Event.node, Run.step, Function.update_self]
    have hr : rho.releasesAt e = [] := by simp only [Run.releasesAt, he]
    rw [hr]
    exact ⟨held_restore _ _ _ h', hs', fun c hc => by cases hc⟩

/-- **What a node holds**, with `Src` parts for every object of its engine `seen`. -/
theorem held_seen_stateBefore (e : Nat) (v : V) :
    Held (Src rho v e) (rho.stateBefore e v).st ∧
      ∀ x ∈ (rho.stateBefore e v).seen, AllParts (Src rho v e) x := by
  induction e generalizing v with
  | zero =>
    refine ⟨held_iff.mpr ⟨fun z hz => ?_, fun z hz => ?_, fun x hx => ?_, fun c hc => ?_⟩,
      fun x hx => ?_⟩
    · change z ∈ ([] : List (Wire.Object (pubOf E).n)) at hz; cases hz
    · change z ∈ ([] : List (Wire.Object (pubOf E).n)) at hz; cases hz
    · change x ∈ ([] : List (Wire.Object (pubOf E).n × List (Wire.Item (pubOf E).n × Nat))) ++ []
        at hx
      simp at hx
    · change c ∈ ([] : List (Candidate (pubOf E).n)) at hc; cases hc
    · change x ∈ ([] : List (Wire.Object (pubOf E).n)) at hx; cases hx
  | succ e ih =>
    have mono : ∀ v, Held (Src rho v (e + 1)) (rho.stateBefore e v).st ∧
        ∀ x ∈ (rho.stateBefore e v).seen, AllParts (Src rho v (e + 1)) x := fun v =>
      ⟨(ih v).1.mono fun w hw => Src.mono rho (Nat.le_succ e) hw,
        fun x hx => ((ih v).2 x hx).mono fun w hw => Src.mono rho (Nat.le_succ e) hw⟩
    cases he : rho.events[e]? with
    | none =>
      have hl : rho.events.length ≤ e := List.getElem?_eq_none_iff.mp he
      have hs : rho.stateBefore (e + 1) = rho.stateBefore e := by
        simp only [Run.stateBefore, List.take_of_length_le hl,
          List.take_of_length_le (by omega : rho.events.length ≤ e + 1)]
      rw [hs]
      exact mono v
    | some ev =>
      by_cases hv : v = ev.node
      · subst hv
        obtain ⟨h1, h2, -⟩ := held_event rho he (ih _).1 (ih _).2
        exact ⟨h1, h2⟩
      · rw [Run.stateBefore_succ rho he, step_other rho (rho.stateBefore e) ev hv]
        exact mono v

/-- **What a node holds.** -/
theorem held_stateBefore (e : Nat) (v : V) : Held (Src rho v e) (rho.stateBefore e v).st :=
  (held_seen_stateBefore rho e v).1

/-- **What a node releases.** Every part of an object `v` releases at event `e` is a part of an
object delivered to `v`, or an object `v` released, at `e` or earlier. -/
theorem releasesAt_parts {e : Nat} {v : V} {τ : Time} (hs : rho.SendsAt v e τ)
    {O : Wire.Object (pubOf E).n} (hO : O ∈ rho.releasesAt e) :
    AllParts (Src rho v (e + 1)) O := by
  have hev : ∃ ev, rho.events[e]? = some ev ∧ ev.node = v := by
    rcases hs with h | ⟨o, h⟩
    · exact ⟨_, h, rfl⟩
    · exact ⟨_, h, rfl⟩
  obtain ⟨ev, he, rfl⟩ := hev
  exact (held_event rho he (held_seen_stateBefore rho e ev.node).1
    (held_seen_stateBefore rho e ev.node).2).2.2 O hO

/-- What `v` releases is unsigned or signed by `v`'s own key. -/
theorem releasesAt_signed {j : Nat} {v : V} {τ : Time} (hs : rho.SendsAt v j τ)
    {o : Wire.Object (pubOf E).n} (ho : o ∈ rho.releasesAt j) {k : Fin (Fintype.card V)}
    {r : Role} (ha : o.auth = .signed k r) : rho.key k = v := by
  have hsig : o.signer? = some k := by
    obtain ⟨a, m, cs⟩ := o
    change a = _ at ha
    subst ha
    rfl
  rcases hs with h | ⟨p, h⟩
  · simp only [Run.releasesAt, h] at ho
    rcases rho.tick_signer _ v τ ho with h' | h'
    · cases h'.symm.trans hsig
    · rw [← Option.some.inj (h'.symm.trans hsig)]
      exact rho.key.apply_symm_apply v
  · simp only [Run.releasesAt, h] at ho
    rcases rho.deliver_signer _ v p τ ho with h' | h'
    · cases h'.symm.trans hsig
    · rw [← Option.some.inj (h'.symm.trans hsig)]
      exact rho.key.apply_symm_apply v

omit [DecidableEq V] in
theorem sendsAt_time {j : Nat} {v : V} {τ : Time} (hs : rho.SendsAt v j τ) :
    evTime rho j = τ := by
  rcases hs with h | ⟨p, h⟩
  · exact evTime_of h
  · exact evTime_of h

/-- **Signed parts of communicated objects.** A part, signed by a key honest at the time of the
event that released or received the object, was released by that key, at that event or
earlier. -/
theorem signed_part_released (hv : rho.ExecutionValid) {j : Nat} {w : V} {τ : Time}
    {O : Wire.Object (pubOf E).n}
    (hc : (rho.SendsAt w j τ ∧ O ∈ rho.releasesAt j) ∨
      rho.events[j]? = some (.deliver w O τ))
    {x : Wire.Object (pubOf E).n} (hx : x ∈ O.parts) {k : Fin (Fintype.card V)} {r : Role}
    (ha : x.auth = .signed k r) (hk : rho.key k ∉ rho.faultyAt τ) :
    ∃ j' ≤ j, ∃ τ', rho.SendsAt (rho.key k) j' τ' ∧ x ∈ rho.releasesAt j' := by
  have hsig : rho.signerOf x = some (rho.key k) := by
    obtain ⟨a, m, cs⟩ := x
    change a = _ at ha
    subst ha
    rfl
  -- a part of an object delivered at `j'' ≤ j`
  have deliv : ∀ j'' ≤ j, ∀ O'' τ'', rho.events[j'']? = some (.deliver w O'' τ'') →
      x ∈ O''.parts → ∃ j' ≤ j, ∃ τ', rho.SendsAt (rho.key k) j' τ' ∧ x ∈ rho.releasesAt j' := by
    intro j'' hj'' O'' τ'' he hx''
    have ht : τ'' ≤ τ := by
      have h1 := evTime_mono rho hv hj''
      rw [evTime_of he] at h1
      rcases hc with ⟨hs, -⟩ | h
      · rwa [sendsAt_time rho hs] at h1
      · rwa [evTime_of h] at h1
    obtain ⟨j', t', hj', hs', hr'⟩ := hv.unforgeable j'' w O'' τ'' he x hx'' _ hsig
      (fun hf => hk (rho.faultyAt_mono ht hf))
    exact ⟨j', by omega, t', hs', hr'⟩
  rcases hc with ⟨hs, hO⟩ | hd
  · rcases allParts_iff.mp (releasesAt_parts rho hs hO) x hx with ⟨j'', hj'', O'', τ'', he, hx''⟩ |
      ⟨j'', hj'', τ'', hs'', hr''⟩
    · exact deliv j'' (by omega) O'' τ'' he hx''
    · refine ⟨j'', by omega, τ'', ?_, hr''⟩
      rw [releasesAt_signed rho hs'' hr'' ha]
      exact hs''
  · exact deliv j le_rfl O τ hd hx

/-- **Signed parts of released or received objects.** A part of an object `v` released or
received at `t`, signed by a key honest at `t`, was released by that key. -/
theorem communicated_signed_released (hv : rho.ExecutionValid) {v : V} {t : Time}
    {o : Wire.Object (pubOf E).n} (hc : rho.releases v o t ∨ rho.receives v o t)
    {x : Wire.Object (pubOf E).n} (hx : x ∈ o.parts) {k : Fin (Fintype.card V)} {r : Role}
    (ha : x.auth = .signed k r) (hk : rho.key k ∉ rho.faultyAt t) :
    ∃ t', rho.releases (rho.key k) x t' := by
  rcases hc with ⟨j, hs, ho⟩ | ⟨j, hd⟩
  · obtain ⟨j', -, t', hs', hr'⟩ := signed_part_released rho hv (Or.inl ⟨hs, ho⟩) hx ha hk
    exact ⟨t', j', hs', hr'⟩
  · obtain ⟨j', -, t', hs', hr'⟩ := signed_part_released rho hv (Or.inr hd) hx ha hk
    exact ⟨t', j', hs', hr'⟩

end Consensus.EpbsGoldilocks.FGProjection.RunCuts

namespace Consensus.EpbsGoldilocks.FGProjection

open Model Consensus.EpbsGoldilocks.Family

/-- **HEAD-ballot unforgeability.** A HEAD ballot disclosed by an object released or received at
`t`, whose signer is honest at `t`, was released by its signer: the backing object is one of the
signer's releases. -/
theorem disclosed_head_released {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {v : V} {t : Time}
    {o : Wire.Object (Fintype.card V)} (hc : r.2.releases v o t ∨ r.2.receives v o t)
    {a : HeadVote (Fintype.card V)} (hb : backed o.parts (.head a))
    (hk : r.2.key a.signer ∉ r.2.faultyAt t) :
    ∃ x ∈ o.parts, x.msg = .data (.ac (.head a)) ∧ x.auth = .signed a.signer (.c1 a.slot) ∧
      ∃ t', r.2.releases (r.2.key a.signer) x t' := by
  obtain ⟨x, hx, hm, ha⟩ := hb
  exact ⟨x, hx, hm, ha, RunCuts.communicated_signed_released r.2 hv hc hx ha hk⟩

end Consensus.EpbsGoldilocks.FGProjection

end
