module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Prov
public import ConsensusLean.Lemmas.Model.Canonical.Inject
public import ConsensusLean.Lemmas.Model.View

@[expose] public section

/-! # Healthy kit: validity of a simulated run

For an event list `es` that the symbolic machine handles (`SimOk`) and whose deliveries have a
provenance (`ChkDel`): signatures are unforgeable and credentials sound by closure through the
engine's seen filter; every observed item is the item of a released object, so the hash (the
slot) collides only if two released items of one slot differ (`ItemsOk`). The schedule fields
are the decidable `SchedOk`. -/

namespace Consensus.EpbsGoldilocks.Healthy

variable {hz : Nat}

open Goldilocks Model

variable {es : List Ev}

theorem leaf_contains {o d : PH.Object} (h : Leaf o) (hc : Obj.Contains o d) : d.auth = .none := by
  rw [contains_leaf h.2.1 hc]; exact h.1

theorem hk_unforgeable (h : SimOk w0 es) (hc : ChkDel w0 [] es) : (runH es hz).Unforgeable := by
  intro i w o t hi o' hco u hu _
  let r := runH es hz
  let P : Nat → PH.Object → Prop := fun k d => ∀ u, r.signerOf d = some u →
    ∃ j t', j < k ∧ r.SendsAt u j t' ∧ d ∈ r.releasesAt j
  have hcl := r.closed_of_sources P (fun _ => True)
    (fun hle h u hs => let ⟨j, t', hj, h1, h2⟩ := h u hs; ⟨j, t', by omega, h1, h2⟩)
    (fun _ _ _ _ _ => trivial)
    (by
      rintro k - o ho u hsg
      cases he : r.events[k]? with
      | none => simp [Run.releasesAt, he] at ho
      | some e =>
        cases e with
        | tick v τ =>
          simp only [Run.releasesAt, he] at ho
          rcases r.tick_signerOf _ v τ ho with hn | hv
          · rw [hn] at hsg; cases hsg
          · obtain rfl := Option.some.inj (hsg.symm.trans hv)
            exact ⟨k, τ, Nat.lt_succ_self k, Or.inl he, by simpa only [Run.releasesAt, he] using ho⟩
        | deliver v p τ =>
          simp only [Run.releasesAt, he] at ho
          rcases r.deliver_signerOf _ v p τ ho with hn | hv
          · rw [hn] at hsg; cases hsg
          · obtain rfl := Option.some.inj (hsg.symm.trans hv)
            exact ⟨k, τ, Nat.lt_succ_self k, Or.inr ⟨p, he⟩,
              by simpa only [Run.releasesAt, he] using ho⟩
        | restart v τ => simp [Run.releasesAt, he] at ho)
    (by
      rintro k w' p τ - hk
      rcases deliveries h hc hk with hl | ⟨j, hj, hr⟩
      · left
        intro d hd u hsg
        simp [Run.signerOf, Obj.signer?, leaf_contains hl hd] at hsg
      · exact Or.inr ⟨j, hj, trivial, hr⟩)
  rcases deliveries h hc hi with hl | ⟨j, hj, hr⟩
  · simp [Run.signerOf, Obj.signer?, leaf_contains hl hco] at hu
  · obtain ⟨k, t', hk, hks, hko⟩ := hcl j trivial o hr o' hco u hu
    exact ⟨k, t', by omega, hks, hko⟩

theorem hk_credentials (h : SimOk w0 es) (hc : ChkDel w0 [] es) : (runH es hz).Credentials := by
  let r := runH es hz
  refine ⟨⟨fun q => q.2.2.elim, fun _ _ d => d.elim⟩, fun i w o t hi o' hco k ρ ha _ => ?_⟩
  have hcl := r.closed_of_sources (fun _ d => ∀ k ρ, d.auth = .signed k ρ → k ∈ r.sel ρ)
    (fun _ => True) (fun _ h => h) (fun _ _ _ _ _ => trivial)
    (by
      rintro k - o ho k' ρ' ha'
      cases he : r.events[k]? with
      | none => simp [Run.releasesAt, he] at ho
      | some e =>
        cases e with
        | tick v τ =>
          simp only [Run.releasesAt, he] at ho
          exact r.tick_selected _ v τ ho ha'
        | deliver v p τ =>
          simp only [Run.releasesAt, he] at ho
          exact r.deliver_selected _ v p τ ho ha'
        | restart v τ => simp [Run.releasesAt, he] at ho)
    (by
      rintro k w' p τ - hk
      rcases deliveries h hc hk with hl | ⟨j, hj, hr⟩
      · exact Or.inl fun d hd k' ρ' ha' => by rw [leaf_contains hl hd] at ha'; cases ha'
      · exact Or.inr ⟨j, hj, trivial, hr⟩)
  rcases deliveries h hc hi with hl | ⟨j, -, hr⟩
  · rw [leaf_contains hl hco] at ha; cases ha
  · exact hcl j trivial o hr o' hco k ρ ha

/-! ## Items and the hash -/

theorem mem_relOf_of (h : SimOk w0 es) {j : Nat} {e : Ev} (he : es[j]? = some e) {o : PH.Object}
    (ho : o ∈ (runH es hz).releasesAt j) : (e.node, e.time, o) ∈ relOf w0 es := by
  rw [mem_relOf]
  refine ⟨j, e, he, ?_⟩
  rw [releasesAt_sim h he] at ho
  exact List.mem_map.2 ⟨o, ho, rfl⟩

/-- Released items have distinct slots (each released once). -/
def ItemsOk (R : Rel) : Prop := ((R.filterMap fun y => y.2.2.item?).map (·.slot)).Nodup

theorem ItemsOk.eq {R : Rel} (h : ItemsOk R) {x y : PH.Item}
    (hx : x ∈ R.filterMap fun y => y.2.2.item?) (hy : y ∈ R.filterMap fun y => y.2.2.item?)
    (hs : x.slot = y.slot) : x = y := by
  unfold ItemsOk at h
  generalize R.filterMap (fun y => y.2.2.item?) = L at h hx hy
  induction L with
  | nil => cases hx
  | cons a L ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with hx' | hx' <;> rcases List.mem_cons.1 hy with hy' | hy'
    · rw [hx', hy']
    · subst hx'; exact absurd (hs ▸ List.mem_map_of_mem hy') h.1
    · subst hy'; exact absurd (hs.symm ▸ List.mem_map_of_mem hx') h.1
    · exact ih h.2 hx' hy'

noncomputable instance (R : Rel) : Decidable (ItemsOk R) := by unfold ItemsOk; infer_instance

/-- Every observed item is the item of a released object. -/
theorem observed_item (h : SimOk w0 es) (hc : ChkDel w0 [] es) {x : PH.Item}
    (hx : (runH es hz).ObservedItem x) :
    ∃ j o, o ∈ (runH es hz).releasesAt j ∧ o.item? = some x := by
  let r := runH es hz
  obtain ⟨o, ⟨v, i, -, -, hv⟩, hox⟩ := hx
  obtain ⟨k, o₀, -, hsrc, hco⟩ := r.mem_viewIdx_iff.1 hv
  let P : Nat → PH.Object → Prop := fun _ d => ∀ x, d.item? = some x →
    ∃ j o, o ∈ r.releasesAt j ∧ o.item? = some x
  have hcl := r.closed_of_sources P (fun _ => True) (fun _ h => h) (fun _ _ _ _ _ => trivial)
    (fun k _ o ho x hx => ⟨k, o, ho, hx⟩)
    (by
      rintro k w' p τ - hk
      rcases deliveries h hc hk with hl | ⟨j, hj, hr⟩
      · left
        intro d hd x hx
        rw [contains_leaf hl.2.1 hd, hl.2.2] at hx; cases hx
      · exact Or.inr ⟨j, hj, trivial, hr⟩)
  rcases hsrc with ⟨t, -, hr⟩ | ⟨t, hd⟩
  · exact hcl k trivial o₀ hr o hco x hox
  · rcases deliveries h hc hd with hl | ⟨j, -, hr⟩
    · rw [contains_leaf hl.2.1 hco, hl.2.2] at hox; cases hox
    · exact hcl j trivial o₀ hr o hco x hox

theorem hk_noCollision (h : SimOk w0 es) (hc : ChkDel w0 [] es) (hi : ItemsOk (relOf w0 es)) :
    ¬ (runH es hz).HashCollision := by
  rintro ⟨x, y, hxy, hx, hy, hh⟩
  obtain ⟨j, o, ho, hox⟩ := observed_item h hc hx
  obtain ⟨j', o', ho', hoy⟩ := observed_item h hc hy
  have hje : ∃ e, es[j]? = some e := by
    cases he : es[j]? with
    | none => simp [Run.releasesAt, he] at ho
    | some e => exact ⟨e, rfl⟩
  have hje' : ∃ e, es[j']? = some e := by
    cases he : es[j']? with
    | none => simp [Run.releasesAt, he] at ho'
    | some e => exact ⟨e, rfl⟩
  obtain ⟨e, he⟩ := hje
  obtain ⟨e', he'⟩ := hje'
  have m1 := mem_relOf_of h he ho
  have m2 := mem_relOf_of h he' ho'
  exact hxy (hi.eq (List.mem_filterMap.2 ⟨_, m1, hox⟩) (List.mem_filterMap.2 ⟨_, m2, hoy⟩) hh)

end Consensus.EpbsGoldilocks.Healthy

end
