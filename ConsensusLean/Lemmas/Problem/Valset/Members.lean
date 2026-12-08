module
public import ConsensusLean.Dynamic.Spec.Membership

/-! # Canonical membership: characterising lemmas

Lemmas about `members` and `membersOn` of a committed log (`Dynamic/Spec/Membership.lean`).
The weight of an owner `v` depends only on `v`'s own decoded request occurrences in the applied
set, in log order (`membersOn_apply`, `membersOn_apply_congr`). From that: applied sets agree
with the full log on every owner whose occurrences they contain, appending a handoff, an
undecodable or a replayed transaction changes nothing, and a fresh deposit adds exactly its
amount. The vocabulary is `requestAt` (the decoded request at an index), `ownerRequests` (one
owner's applied requests, in order) and `ownerState` (the per-owner fold, `applyRequest`
restricted to one owner). -/

public section
namespace Consensus.Valset
noncomputable section

variable {n : Nat}

/-! ## Vocabulary -/

/-- The decoded request at index `j` of `L`, if that entry is a well-formed request. -/
def requestAt (n : Nat) (L : CommittedLog) (j : Nat) : Option (Request n) :=
  (L[j]?.bind requestTx).bind (Request.decode n)

theorem requestAt_eq (L : CommittedLog) (j : Nat) :
    requestAt n L j = (L[j]?.bind requestTx).bind (Request.decode n) := by
  rfl

/-- The requests of owner `v` at indices in `A`, in log order. -/
def ownerRequests (n : Nat) (L : CommittedLog) (A : Finset Nat) (v : Fin n) :
    List (Request n) :=
  (List.range L.length).filterMap fun j =>
    if j ∈ A then (requestAt n L j).filter (fun q => decide (q.owner = v)) else none

theorem ownerRequests_eq (L : CommittedLog) (A : Finset Nat) (v : Fin n) :
    ownerRequests n L A v = (List.range L.length).filterMap fun j =>
      if j ∈ A then (requestAt n L j).filter (fun q => decide (q.owner = v)) else none := by
  rfl

/-- One request on one owner's state (weight, used nonces): `applyRequest` read at the
request's owner. A used nonce is a replay; a deposit adds its amount; an exit zeroes. -/
def ownerStep (s : Nat × List Nat) (q : Request n) : Nat × List Nat :=
  if q.nonce ∈ s.2 then s else
    ((match q.kind with
      | .deposit a => s.1 + a
      | .exit => 0), s.2 ++ [q.nonce])

/-- The per-owner fold from the genesis weight `1` and no used nonces. -/
def ownerState (l : List (Request n)) : Nat × List Nat :=
  l.foldl ownerStep (1, [])

private theorem ownerStep_eq (s : Nat × List Nat) (q : Request n) :
    ownerStep s q = if q.nonce ∈ s.2 then s else
      ((match q.kind with
        | .deposit a => s.1 + a
        | .exit => 0), s.2 ++ [q.nonce]) := by
  rfl

private theorem ownerState_eq (l : List (Request n)) :
    ownerState l = l.foldl ownerStep (1, []) := by
  rfl

theorem ownerStep_of_mem {s : Nat × List Nat} {q : Request n} (h : q.nonce ∈ s.2) :
    ownerStep s q = s := by
  rw [ownerStep_eq, ite_eq_left h]

theorem ownerStep_deposit {s : Nat × List Nat} {o : Fin n} {a k : Nat} (h : k ∉ s.2) :
    ownerStep s ⟨o, .deposit a, k⟩ = (s.1 + a, s.2 ++ [k]) := by
  rw [ownerStep_eq, ite_eq_right h]

theorem ownerStep_exit {s : Nat × List Nat} {o : Fin n} {k : Nat} (h : k ∉ s.2) :
    ownerStep s ⟨o, .exit, k⟩ = (0, s.2 ++ [k]) := by
  rw [ownerStep_eq, ite_eq_right h]

@[simp] theorem ownerState_nil : ownerState ([] : List (Request n)) = (1, []) := by
  rfl

theorem ownerState_append_singleton (l : List (Request n)) (q : Request n) :
    ownerState (l ++ [q]) = ownerStep (ownerState l) q := by
  rw [ownerState_eq, ownerState_eq, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem ownerState_append (l l' : List (Request n)) :
    ownerState (l ++ l') = l'.foldl ownerStep (ownerState l) := by
  rw [ownerState_eq, ownerState_eq, List.foldl_append]

private theorem mem_foldl_ownerStep (l : List (Request n)) (s : Nat × List Nat) (k : Nat) :
    k ∈ (l.foldl ownerStep s).2 ↔ k ∈ s.2 ∨ k ∈ l.map (·.nonce) := by
  induction l generalizing s with
  | nil => simp
  | cons q l ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.mem_cons]
    by_cases hq : q.nonce ∈ s.2
    · rw [ownerStep_of_mem hq]
      constructor
      · rintro (h | h) <;> simp [h]
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inl (h ▸ hq)
        · exact Or.inr h
    · have : (ownerStep s q).2 = s.2 ++ [q.nonce] := by
        rw [ownerStep_eq, ite_eq_right hq]
      rw [this, List.mem_append, List.mem_singleton]
      tauto

/-- The used nonces of an owner are the nonces of its requests. -/
theorem mem_ownerState_snd (l : List (Request n)) (k : Nat) :
    k ∈ (ownerState l).2 ↔ k ∈ l.map (·.nonce) := by
  rw [ownerState_eq, mem_foldl_ownerStep]
  simp

/-! ## Indices -/

theorem requestAt_eq_none_of_length_le {L : CommittedLog} {j : Nat} (h : L.length ≤ j) :
    requestAt n L j = none := by
  rw [requestAt_eq, List.getElem?_eq_none h]
  rfl

theorem lt_length_of_requestAt_eq_some {L : CommittedLog} {j : Nat} {q : Request n}
    (h : requestAt n L j = some q) : j < L.length := by
  by_contra hj
  rw [requestAt_eq_none_of_length_le (Nat.le_of_not_lt hj)] at h
  cases h

theorem requestAt_append_left {L : CommittedLog} (M : CommittedLog) {j : Nat}
    (h : j < L.length) : requestAt n (L ++ M) j = requestAt n L j := by
  rw [requestAt_eq, requestAt_eq, List.getElem?_append_left h]

theorem requestAt_append_singleton_request (L : CommittedLog) (x : Tx) (t : Nat) :
    requestAt n (L ++ [.request x t]) L.length = Request.decode n x := by
  rw [requestAt_eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

theorem requestAt_append_singleton_handoff (L : CommittedLog) (t f : Nat) :
    requestAt n (L ++ [.handoff t f]) L.length = none := by
  rw [requestAt_eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

theorem ownerAt_eq_map_requestAt (L : CommittedLog) (j : Nat) :
    ownerAt n L j = (requestAt n L j).map (·.owner) := by
  rw [requestAt_eq]
  unfold ownerAt
  rcases L[j]? with _ | (⟨x, t⟩ | ⟨t, f⟩) <;> rfl

theorem isRequestAt_iff (L : CommittedLog) (j : Nat) :
    IsRequestAt n L j ↔ (requestAt n L j).isSome := by
  rw [IsRequestAt, ownerAt_eq_map_requestAt, Option.isSome_map]

theorem ownerAt_eq_some_iff {L : CommittedLog} {j : Nat} {v : Fin n} :
    ownerAt n L j = some v ↔ ∃ q, requestAt n L j = some q ∧ q.owner = v := by
  rw [ownerAt_eq_map_requestAt, Option.map_eq_some_iff]

theorem mem_ownerRequests {L : CommittedLog} {A : Finset Nat} {v : Fin n} {q : Request n} :
    q ∈ ownerRequests n L A v ↔ ∃ j ∈ A, requestAt n L j = some q ∧ q.owner = v := by
  rw [ownerRequests_eq, List.mem_filterMap]
  constructor
  · rintro ⟨j, -, hj⟩
    by_cases hA : j ∈ A
    · rw [ite_eq_left hA, Option.filter_eq_some_iff] at hj
      exact ⟨j, hA, hj.1, of_decide_eq_true hj.2⟩
    · rw [ite_eq_right hA] at hj
      cases hj
  · rintro ⟨j, hA, hj, hv⟩
    refine ⟨j, List.mem_range.mpr (lt_length_of_requestAt_eq_some hj), ?_⟩
    rw [ite_eq_left hA, Option.filter_eq_some_iff]
    exact ⟨hj, decide_eq_true hv⟩

/-! ## The per-owner fold -/

private theorem filter_owner_pos {q : Request n} {v : Fin n} (h : q.owner = v) :
    (some q).filter (fun q' => decide (q'.owner = v)) = some q :=
  Option.filter_some_pos (decide_eq_true h)

private theorem filter_owner_neg {q : Request n} {v : Fin n} (h : ¬ q.owner = v) :
    (some q).filter (fun q' => decide (q'.owner = v)) = none :=
  Option.filter_some_neg (decide_eq_false h)

private def memState (L : CommittedLog) (A : Finset Nat) : MemberState n :=
  L.zipIdx.foldl (fun s (e, i) => if i ∈ A then memberStep s e else s) (genesis n, [])

private theorem membersOn_eq_memState (L : CommittedLog) (A : Finset Nat) :
    membersOn (n := n) L A = (memState L A).1 := by
  rfl

private theorem memState_append_singleton (L : CommittedLog) (A : Finset Nat) (e : Entry) :
    memState (n := n) (L ++ [e]) A =
      if L.length ∈ A then memberStep (memState L A) e else memState L A := by
  simp only [memState, List.zipIdx_append, List.foldl_append, List.zipIdx_cons,
    List.zipIdx_nil, List.foldl_cons, List.foldl_nil, Nat.zero_add]

private theorem filterMap_singleton' {α β : Type} (f : α → Option β) (a : α) :
    [a].filterMap f = (f a).toList := by
  cases h : f a <;> simp [h]

private theorem ownerRequests_append_singleton (L : CommittedLog) (A : Finset Nat)
    (v : Fin n) (e : Entry) :
    ownerRequests n (L ++ [e]) A v = ownerRequests n L A v ++
      (if L.length ∈ A then
        (requestAt n (L ++ [e]) L.length).filter (fun q => decide (q.owner = v))
      else none).toList := by
  rw [ownerRequests_eq, ownerRequests_eq, List.length_append, List.length_singleton,
    List.range_succ, List.filterMap_append, filterMap_singleton']
  congr 1
  apply List.filterMap_congr
  intro j hj
  rw [requestAt_append_left _ (List.mem_range.mp hj)]

private theorem memState_spec (L : CommittedLog) (A : Finset Nat) (v : Fin n) :
    (memState L A).1 v = (ownerState (ownerRequests n L A v)).1 ∧
      ∀ k, (v, k) ∈ (memState L A).2 ↔ k ∈ (ownerState (ownerRequests n L A v)).2 := by
  induction L using List.reverseRecOn generalizing v with
  | nil =>
    simp [memState, ownerRequests_eq, genesis]
  | append_singleton L e ih =>
    rw [memState_append_singleton, ownerRequests_append_singleton]
    by_cases hA : L.length ∈ A
    · simp only [ite_eq_left hA]
      cases e with
      | handoff t f =>
        rw [requestAt_append_singleton_handoff]
        simpa [memberStep] using ih v
      | request x t =>
        rw [requestAt_append_singleton_request]
        rcases hd : Request.decode n x with _ | q
        · simpa [memberStep, hd] using ih v
        · simp only [memberStep, hd]
          by_cases hv : q.owner = v
          · subst hv
            obtain ⟨h1, h2⟩ := ih q.owner
            rw [filter_owner_pos rfl, Option.toList_some,
              ownerState_append_singleton]
            by_cases hk : (q.owner, q.nonce) ∈ (memState L A).2
            · rw [applyRequest, ite_eq_left hk, ownerStep_of_mem ((h2 _).mp hk)]
              exact ⟨h1, h2⟩
            · rw [applyRequest, ite_eq_right hk, ownerStep_eq, ite_eq_right (mt (h2 _).mpr hk)]
              refine ⟨?_, fun k => ?_⟩
              · cases q.kind <;> simp [h1]
              · simp [h2]
          · obtain ⟨h1, h2⟩ := ih v
            rw [filter_owner_neg hv, Option.toList_none,
              List.append_nil]
            by_cases hk : (q.owner, q.nonce) ∈ (memState L A).2
            · rw [applyRequest, ite_eq_left hk]
              exact ⟨h1, h2⟩
            · rw [applyRequest, ite_eq_right hk]
              refine ⟨?_, fun k => ?_⟩
              · simpa [Function.update_of_ne (Ne.symm hv)] using h1
              · simp [h2, Ne.symm hv]
    · simpa [hA] using ih v

/-- Owner `v`'s canonical weight is the per-owner fold of `v`'s own applied requests, in log
order: it depends on nothing else in the log or the applied set. -/
theorem membersOn_apply (L : CommittedLog) (A : Finset Nat) (v : Fin n) :
    membersOn L A v = (ownerState (ownerRequests n L A v)).1 := by
  rw [membersOn_eq_memState]
  exact (memState_spec L A v).1

theorem members_apply (L : CommittedLog) (v : Fin n) :
    members L v = (ownerState (ownerRequests n L (Finset.range L.length) v)).1 :=
  membersOn_apply L _ v

/-- Two applied sets (possibly over different logs) with the same requests of owner `v`, in
the same order, give `v` the same weight. -/
theorem membersOn_apply_eq_of_ownerRequests_eq {L L' : CommittedLog} {A A' : Finset Nat}
    {v : Fin n} (h : ownerRequests n L A v = ownerRequests n L' A' v) :
    membersOn L A v = membersOn L' A' v := by
  rw [membersOn_apply, membersOn_apply, h]

theorem ownerRequests_congr {L : CommittedLog} {A B : Finset Nat} {v : Fin n}
    (h : ∀ i, ownerAt n L i = some v → (i ∈ A ↔ i ∈ B)) :
    ownerRequests n L A v = ownerRequests n L B v := by
  rw [ownerRequests_eq, ownerRequests_eq]
  apply List.filterMap_congr
  intro j _
  rcases hq : requestAt n L j with _ | q
  · simp
  · by_cases hv : q.owner = v
    · have hj := h j (ownerAt_eq_some_iff.mpr ⟨q, hq, hv⟩)
      by_cases hA : j ∈ A
      · rw [ite_eq_left hA, ite_eq_left (hj.mp hA)]
      · rw [ite_eq_right hA, ite_eq_right (mt hj.mpr hA)]
    · simp only [filter_owner_neg hv, ite_self]

/-- Owner `v`'s weight depends only on which of `v`'s request occurrences are applied. -/
theorem membersOn_apply_congr {L : CommittedLog} {A B : Finset Nat} {v : Fin n}
    (h : ∀ i, ownerAt n L i = some v → (i ∈ A ↔ i ∈ B)) :
    membersOn L A v = membersOn L B v :=
  membersOn_apply_eq_of_ownerRequests_eq (ownerRequests_congr h)

/-- Membership depends only on which request occurrences are applied: indices past the log,
handoffs and undecodable transactions in the applied set are irrelevant. -/
theorem membersOn_congr {L : CommittedLog} {A B : Finset Nat}
    (h : ∀ i, IsRequestAt n L i → (i ∈ A ↔ i ∈ B)) :
    membersOn (n := n) L A = membersOn L B := by
  funext v
  refine membersOn_apply_congr fun i hi => h i ?_
  rw [IsRequestAt, hi]
  rfl

/-! ## Applied sets and the full log -/

/-- A smaller applied set agrees with a larger one on every owner whose applied occurrences
in the larger set are all in the smaller one. -/
theorem membersOn_apply_eq_of_subset {L : CommittedLog} {A B : Finset Nat} {v : Fin n}
    (hAB : A ⊆ B) (h : ∀ i ∈ B, ownerAt n L i = some v → i ∈ A) :
    membersOn L A v = membersOn L B v :=
  membersOn_apply_congr fun i hi => ⟨fun ha => hAB ha, fun hb => h i hb hi⟩

theorem lt_length_of_isRequestAt {L : CommittedLog} {i : Nat} (h : IsRequestAt n L i) :
    i < L.length := by
  rw [isRequestAt_iff, Option.isSome_iff_exists] at h
  obtain ⟨q, hq⟩ := h
  exact lt_length_of_requestAt_eq_some hq

theorem lt_length_of_ownerAt_eq_some {L : CommittedLog} {i : Nat} {v : Fin n}
    (h : ownerAt n L i = some v) : i < L.length := by
  obtain ⟨q, hq, -⟩ := ownerAt_eq_some_iff.mp h
  exact lt_length_of_requestAt_eq_some hq

/-- An applied set agrees with the whole log on every owner all of whose request occurrences
it contains. -/
theorem membersOn_apply_eq_members {L : CommittedLog} {A : Finset Nat} {v : Fin n}
    (h : ∀ i, ownerAt n L i = some v → i ∈ A) :
    membersOn L A v = members L v := by
  refine membersOn_apply_congr fun i hi => ?_
  simp only [Finset.mem_range, lt_length_of_ownerAt_eq_some hi, iff_true]
  exact h i hi

/-- An applied set containing every request occurrence gives the membership of the log. -/
theorem membersOn_eq_members {L : CommittedLog} {A : Finset Nat}
    (h : ∀ i, IsRequestAt n L i → i ∈ A) :
    membersOn (n := n) L A = members L := by
  refine membersOn_congr fun i hi => ?_
  simp only [Finset.mem_range, lt_length_of_isRequestAt hi, iff_true]
  exact h i hi

/-- Extending the log past the applied set changes nothing. -/
theorem membersOn_append_of_forall_lt {L : CommittedLog} (M : CommittedLog) {A : Finset Nat}
    (h : ∀ i ∈ A, i < L.length) :
    membersOn (n := n) (L ++ M) A = membersOn L A := by
  funext v
  refine membersOn_apply_eq_of_ownerRequests_eq ?_
  rw [ownerRequests_eq, ownerRequests_eq, List.length_append, List.range_add,
    List.filterMap_append]
  have hM : (List.map (L.length + ·) (List.range M.length)).filterMap (fun j =>
      if j ∈ A then (requestAt n (L ++ M) j).filter (fun q => decide (q.owner = v))
      else none) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro j hj
    obtain ⟨m, -, rfl⟩ := List.mem_map.mp hj
    rw [ite_eq_right fun hA => by have := h _ hA; omega]
  rw [hM, List.append_nil]
  apply List.filterMap_congr
  intro j hj
  rw [requestAt_append_left _ (List.mem_range.mp hj)]

/-- An entry appended outside the applied set changes nothing. -/
theorem membersOn_append_singleton_of_not_mem {L : CommittedLog} {A : Finset Nat}
    (e : Entry) (h : L.length ∉ A) :
    membersOn (n := n) (L ++ [e]) A = membersOn L A := by
  funext v
  refine membersOn_apply_eq_of_ownerRequests_eq ?_
  rw [ownerRequests_append_singleton, ite_eq_right h, Option.toList_none, List.append_nil]

/-! ## The ignore rules -/

/-- Ownerless and malformed transactions: `x` decodes to no request exactly when its owner
field is `0` (ownerless) or names no key slot. -/
theorem Request.decode_eq_none_iff {x : Tx} :
    Request.decode n x = none ↔ (Nat.unpair x).1 = 0 ∨ n < (Nat.unpair x).1 := by
  rcases hx : Nat.unpair x with ⟨o, rest⟩
  rcases hr : Nat.unpair rest with ⟨k, nonce⟩
  simp only [Request.decode, hx, hr]
  split_ifs with h <;> simp only [true_iff, false_iff] <;> omega

theorem Request.decode_eq_some_iff {x : Tx} {q : Request n} :
    Request.decode n x = some q ↔ (Nat.unpair x).1 = q.owner.val + 1 ∧
      q.kind = (if (Nat.unpair (Nat.unpair x).2).1 = 0 then .exit
        else .deposit ((Nat.unpair (Nat.unpair x).2).1 - 1)) ∧
      q.nonce = (Nat.unpair (Nat.unpair x).2).2 := by
  obtain ⟨⟨o', ho⟩, kind, nonce'⟩ := q
  rcases hx : Nat.unpair x with ⟨o, rest⟩
  rcases hr : Nat.unpair rest with ⟨k, nonce⟩
  simp only [Request.decode, hx, hr]
  by_cases h : 0 < o ∧ o - 1 < n
  · rw [dite_eq_left h]
    simp only [Option.some.injEq, Request.mk.injEq, Fin.mk.injEq]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by omega, h2.symm, h3.symm⟩
  · rw [dite_eq_right h]
    simp only [reduceCtorEq, false_iff]
    rintro ⟨h1, -⟩
    omega

/-- The encoding of an exit by slot `v` with nonce `k`. -/
theorem Request.decode_exit (v : Fin n) (k : Nat) :
    Request.decode n (Nat.pair (v.val + 1) (Nat.pair 0 k)) = some ⟨v, .exit, k⟩ := by
  rw [Request.decode_eq_some_iff]
  simp

/-- The encoding of a deposit of `a` by slot `v` with nonce `k`. -/
theorem Request.decode_deposit (v : Fin n) (a k : Nat) :
    Request.decode n (Nat.pair (v.val + 1) (Nat.pair (a + 1) k)) =
      some ⟨v, .deposit a, k⟩ := by
  rw [Request.decode_eq_some_iff]
  simp

/-- An appended entry that is no request, or a replay of an `(owner, nonce)` key already
applied in `A`, leaves membership unchanged. -/
theorem membersOn_append_singleton_of_ignored {L : CommittedLog} {A : Finset Nat} {e : Entry}
    (h : ∀ q, requestAt n (L ++ [e]) L.length = some q →
      ∃ j ∈ A, ∃ q', requestAt n L j = some q' ∧ q'.owner = q.owner ∧ q'.nonce = q.nonce) :
    membersOn (n := n) (L ++ [e]) A = membersOn L A := by
  funext v
  rw [membersOn_apply, membersOn_apply, ownerRequests_append_singleton]
  by_cases hA : L.length ∈ A
  · rw [ite_eq_left hA]
    rcases hq : requestAt n (L ++ [e]) L.length with _ | q
    · rw [Option.filter_none, Option.toList_none, List.append_nil]
    · by_cases hv : q.owner = v
      · subst hv
        obtain ⟨j, hj, q', hq', ho, hk⟩ := h q hq
        rw [filter_owner_pos rfl, Option.toList_some,
          ownerState_append_singleton, ownerStep_of_mem]
        rw [mem_ownerState_snd, List.mem_map]
        exact ⟨q', mem_ownerRequests.mpr ⟨j, hj, hq', ho⟩, hk⟩
      · rw [filter_owner_neg hv,
          Option.toList_none, List.append_nil]
  · rw [ite_eq_right hA, Option.toList_none, List.append_nil]

theorem membersOn_append_singleton_handoff (L : CommittedLog) (A : Finset Nat) (t f : Nat) :
    membersOn (n := n) (L ++ [.handoff t f]) A = membersOn L A :=
  membersOn_append_singleton_of_ignored fun q hq => by
    rw [requestAt_append_singleton_handoff] at hq
    cases hq

/-- An ownerless or malformed transaction changes nothing. -/
theorem membersOn_append_singleton_of_decode_eq_none {L : CommittedLog} {A : Finset Nat}
    {x : Tx} (t : Nat) (hx : Request.decode n x = none) :
    membersOn (n := n) (L ++ [.request x t]) A = membersOn L A :=
  membersOn_append_singleton_of_ignored fun q hq => by
    rw [requestAt_append_singleton_request, hx] at hq
    cases hq

/-- A replay of an `(owner, nonce)` key already applied changes nothing. -/
theorem membersOn_append_singleton_of_replay {L : CommittedLog} {A : Finset Nat} {x : Tx}
    {q : Request n} (t : Nat) (hx : Request.decode n x = some q)
    (hr : ∃ j ∈ A, ∃ q', requestAt n L j = some q' ∧ q'.owner = q.owner ∧ q'.nonce = q.nonce) :
    membersOn (n := n) (L ++ [.request x t]) A = membersOn L A :=
  membersOn_append_singleton_of_ignored fun q' hq' => by
    rw [requestAt_append_singleton_request, hx] at hq'
    cases hq'
    exact hr

/-! ## Fresh requests -/

private theorem not_mem_ownerState_of_fresh {L : CommittedLog} {A : Finset Nat} {v : Fin n}
    {k : Nat} (h : ∀ j ∈ A, ∀ q, requestAt n L j = some q → q.owner = v → q.nonce ≠ k) :
    k ∉ (ownerState (ownerRequests n L A v)).2 := by
  rw [mem_ownerState_snd, List.mem_map]
  rintro ⟨q, hq, rfl⟩
  obtain ⟨j, hj, hq, hv⟩ := mem_ownerRequests.mp hq
  exact h j hj q hq hv rfl

private theorem membersOn_append_singleton_of_fresh {L : CommittedLog} {A : Finset Nat}
    {x : Tx} {q : Request n} (t : Nat) (hA : L.length ∈ A) (hx : Request.decode n x = some q)
    (w : Fin n) :
    membersOn (L ++ [.request x t]) A w = if q.owner = w then
      (ownerStep (ownerState (ownerRequests n L A w)) q).1 else membersOn L A w := by
  rw [membersOn_apply, membersOn_apply, ownerRequests_append_singleton, ite_eq_left hA,
    requestAt_append_singleton_request, hx]
  by_cases hv : q.owner = w
  · rw [filter_owner_pos hv, ite_eq_left hv, Option.toList_some, ownerState_append_singleton]
  · rw [filter_owner_neg hv, ite_eq_right hv, Option.toList_none,
      List.append_nil]

/-- A fresh deposit in the applied set adds its amount to its owner. -/
theorem membersOn_append_singleton_deposit {L : CommittedLog} {A : Finset Nat} {x : Tx}
    {v : Fin n} {a k : Nat} (t : Nat) (hA : L.length ∈ A)
    (hx : Request.decode n x = some ⟨v, .deposit a, k⟩)
    (hfresh : ∀ j ∈ A, ∀ q, requestAt n L j = some q → q.owner = v → q.nonce ≠ k) :
    membersOn (L ++ [.request x t]) A =
      Function.update (membersOn L A) v (membersOn L A v + a) := by
  funext w
  rw [membersOn_append_singleton_of_fresh t hA hx]
  by_cases hw : v = w
  · subst hw
    rw [ite_eq_left rfl, Function.update_self,
      ownerStep_deposit (not_mem_ownerState_of_fresh hfresh), membersOn_apply]
  · rw [ite_eq_right hw, Function.update_of_ne (Ne.symm hw)]

/-- A fresh exit in the applied set zeroes its owner. -/
theorem membersOn_append_singleton_exit {L : CommittedLog} {A : Finset Nat} {x : Tx}
    {v : Fin n} {k : Nat} (t : Nat) (hA : L.length ∈ A)
    (hx : Request.decode n x = some ⟨v, .exit, k⟩)
    (hfresh : ∀ j ∈ A, ∀ q, requestAt n L j = some q → q.owner = v → q.nonce ≠ k) :
    membersOn (L ++ [.request x t]) A = Function.update (membersOn L A) v 0 := by
  funext w
  rw [membersOn_append_singleton_of_fresh t hA hx]
  by_cases hw : v = w
  · subst hw
    rw [ite_eq_left rfl, Function.update_self, ownerStep_exit (not_mem_ownerState_of_fresh hfresh)]
  · rw [ite_eq_right hw, Function.update_of_ne (Ne.symm hw)]

/-! ## The whole log -/

private theorem members_append_singleton_eq (L : CommittedLog) (e : Entry) :
    members (n := n) (L ++ [e]) = membersOn (L ++ [e]) (Finset.range (L.length + 1)) := by
  rw [members, List.length_append, List.length_singleton]

private theorem membersOn_range_succ (L : CommittedLog) :
    membersOn (n := n) L (Finset.range (L.length + 1)) = members L :=
  membersOn_eq_members fun _ hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_lt (lt_length_of_isRequestAt hi))

private theorem replay_lift {L : CommittedLog} {e : Entry}
    (h : ∀ q, requestAt n (L ++ [e]) L.length = some q →
      ∃ j, ∃ q', requestAt n L j = some q' ∧ q'.owner = q.owner ∧ q'.nonce = q.nonce) :
    ∀ q, requestAt n (L ++ [e]) L.length = some q →
      ∃ j ∈ Finset.range (L.length + 1), ∃ q', requestAt n L j = some q' ∧
        q'.owner = q.owner ∧ q'.nonce = q.nonce := by
  intro q hq
  obtain ⟨j, q', hj, h'⟩ := h q hq
  exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (lt_length_of_requestAt_eq_some hj)),
    q', hj, h'⟩

/-- An appended entry that is no request, or a replay of an `(owner, nonce)` key already in
the log, leaves `members` unchanged. -/
theorem members_append_singleton_of_ignored {L : CommittedLog} {e : Entry}
    (h : ∀ q, requestAt n (L ++ [e]) L.length = some q →
      ∃ j, ∃ q', requestAt n L j = some q' ∧ q'.owner = q.owner ∧ q'.nonce = q.nonce) :
    members (n := n) (L ++ [e]) = members L := by
  rw [members_append_singleton_eq, membersOn_append_singleton_of_ignored (replay_lift h),
    membersOn_range_succ]

theorem members_append_singleton_handoff (L : CommittedLog) (t f : Nat) :
    members (n := n) (L ++ [.handoff t f]) = members L := by
  rw [members_append_singleton_eq, membersOn_append_singleton_handoff, membersOn_range_succ]

theorem members_append_singleton_of_decode_eq_none {L : CommittedLog} {x : Tx} (t : Nat)
    (hx : Request.decode n x = none) :
    members (n := n) (L ++ [.request x t]) = members L := by
  rw [members_append_singleton_eq, membersOn_append_singleton_of_decode_eq_none t hx,
    membersOn_range_succ]

theorem members_append_singleton_of_replay {L : CommittedLog} {x : Tx} {q : Request n}
    (t : Nat) (hx : Request.decode n x = some q)
    (hr : ∃ j, ∃ q', requestAt n L j = some q' ∧ q'.owner = q.owner ∧ q'.nonce = q.nonce) :
    members (n := n) (L ++ [.request x t]) = members L :=
  members_append_singleton_of_ignored fun q' hq' => by
    rw [requestAt_append_singleton_request, hx] at hq'
    cases hq'
    exact hr

theorem members_append_singleton_deposit {L : CommittedLog} {x : Tx} {v : Fin n} {a k : Nat}
    (t : Nat) (hx : Request.decode n x = some ⟨v, .deposit a, k⟩)
    (hfresh : ∀ j q, requestAt n L j = some q → q.owner = v → q.nonce ≠ k) :
    members (L ++ [.request x t]) = Function.update (members L) v (members L v + a) := by
  rw [members_append_singleton_eq, membersOn_append_singleton_deposit t
    (Finset.self_mem_range_succ _) hx fun j _ => hfresh j, membersOn_range_succ]

theorem members_append_singleton_exit {L : CommittedLog} {x : Tx} {v : Fin n} {k : Nat}
    (t : Nat) (hx : Request.decode n x = some ⟨v, .exit, k⟩)
    (hfresh : ∀ j q, requestAt n L j = some q → q.owner = v → q.nonce ≠ k) :
    members (L ++ [.request x t]) = Function.update (members L) v 0 := by
  rw [members_append_singleton_eq, membersOn_append_singleton_exit t
    (Finset.self_mem_range_succ _) hx fun j _ => hfresh j, membersOn_range_succ]

/-! ## One occurrence inside the applied set -/

private theorem filterMap_range_split {α : Type} (F : Nat → Option α) (i N : Nat) :
    (List.range N).filterMap F =
      (List.range N).filterMap (fun j => if j < i then F j else none) ++
      (if i < N then (F i).toList else []) ++
      (List.range N).filterMap (fun j => if i < j then F j else none) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hZ : N ≤ i → (List.range N).filterMap (fun j => if i < j then F j else none) = [] :=
      fun hN => List.filterMap_eq_nil_iff.mpr fun j hj =>
        ite_eq_right (by have := List.mem_range.mp hj; omega)
    simp only [List.range_succ, List.filterMap_append, filterMap_singleton']
    rw [ih]
    rcases Nat.lt_trichotomy N i with h | rfl | h
    · simp [h, hZ h.le, Nat.not_lt.mpr h.le, Nat.not_lt.mpr (Nat.succ_le_of_lt h)]
    · simp [hZ le_rfl]
    · simp [h, Nat.not_lt.mpr h.le, Nat.lt_succ_of_lt h]

/-- Owner `v`'s requests split at index `i` into those before `i`, the one at `i` (if
applied and owned by `v`), and those after. -/
private theorem ownerRequests_split {L : CommittedLog} (A : Finset Nat) (v : Fin n) {i : Nat}
    (hi : i < L.length) :
    ownerRequests n L A v = ownerRequests n L (A.filter (· < i)) v ++
      (if i ∈ A then (requestAt n L i).filter (fun q => decide (q.owner = v)) else none).toList ++
      ownerRequests n L (A.filter (i < ·)) v := by
  rw [ownerRequests_eq, ownerRequests_eq, ownerRequests_eq, filterMap_range_split _ i,
    ite_eq_left hi]
  congr 2
  · refine List.filterMap_congr fun j _ => ?_
    by_cases hj : j < i <;> simp [hj, Finset.mem_filter]
  · funext j
    by_cases hj : i < j <;> simp [hj, Finset.mem_filter]

private theorem filter_erase_lt (A : Finset Nat) (i : Nat) :
    (A.erase i).filter (· < i) = A.filter (· < i) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨by omega, h.1⟩, h.2⟩⟩

private theorem filter_erase_gt (A : Finset Nat) (i : Nat) :
    (A.erase i).filter (i < ·) = A.filter (i < ·) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨by omega, h.1⟩, h.2⟩⟩

/-- Removing an occurrence that is no request from the applied set changes nothing. -/
theorem membersOn_erase_of_not_isRequestAt {L : CommittedLog} {A : Finset Nat} {i : Nat}
    (h : ¬ IsRequestAt n L i) :
    membersOn (n := n) L (A.erase i) = membersOn L A :=
  membersOn_congr fun j hj => by
    have hji : j ≠ i := fun e => h (e ▸ hj)
    rw [Finset.mem_erase, and_iff_right hji]

/-- Removing a replayed occurrence (an earlier applied occurrence carries the same
`(owner, nonce)` key) from the applied set changes nothing. -/
theorem membersOn_erase_of_replay {L : CommittedLog} {A : Finset Nat} {i : Nat}
    {q : Request n} (hi : requestAt n L i = some q)
    (hr : ∃ j ∈ A, j < i ∧ ∃ q', requestAt n L j = some q' ∧ q'.owner = q.owner ∧
      q'.nonce = q.nonce) :
    membersOn (n := n) L (A.erase i) = membersOn L A := by
  have hlt := lt_length_of_requestAt_eq_some hi
  funext v
  rw [membersOn_apply, membersOn_apply, ownerRequests_split _ v hlt, ownerRequests_split A v hlt,
    filter_erase_lt, filter_erase_gt, ite_eq_right (Finset.notMem_erase i A), Option.toList_none,
    List.append_nil]
  by_cases hA : i ∈ A
  · rw [ite_eq_left hA, hi]
    by_cases hv : q.owner = v
    · subst hv
      obtain ⟨j, hj, hji, q', hq', ho, hk⟩ := hr
      rw [filter_owner_pos rfl, Option.toList_some, ownerState_append (_ ++ [_]),
        ownerState_append_singleton, ownerStep_of_mem, ← ownerState_append]
      rw [mem_ownerState_snd, List.mem_map]
      exact ⟨q', mem_ownerRequests.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hji⟩, hq', ho⟩, hk⟩
    · rw [filter_owner_neg hv, Option.toList_none, List.append_nil]
  · rw [ite_eq_right hA, Option.toList_none, List.append_nil]

private theorem foldl_ownerStep_add {a k : Nat} (l : List (Request n)) (s s' : Nat × List Nat)
    (hw : s'.1 = s.1 + a) (hm : ∀ m, m ∈ s'.2 ↔ m ∈ s.2 ∨ m = k)
    (hk : ∀ q ∈ l, q.nonce ≠ k) (hx : ∀ q ∈ l, q.kind ≠ .exit) :
    (l.foldl ownerStep s').1 = (l.foldl ownerStep s).1 + a := by
  induction l generalizing s s' with
  | nil => exact hw
  | cons q l ih =>
    rw [List.foldl_cons, List.foldl_cons]
    have hmq : q.nonce ∈ s'.2 ↔ q.nonce ∈ s.2 := by
      rw [hm, or_iff_left (hk q List.mem_cons_self)]
    refine ih _ _ ?_ ?_ (fun q' h => hk q' (List.mem_cons_of_mem _ h))
      (fun q' h => hx q' (List.mem_cons_of_mem _ h))
    · by_cases hq : q.nonce ∈ s.2
      · rw [ownerStep_of_mem hq, ownerStep_of_mem (hmq.mpr hq)]
        exact hw
      · rw [ownerStep_eq, ownerStep_eq, ite_eq_right hq, ite_eq_right (mt hmq.mp hq)]
        have hne := hx q List.mem_cons_self
        cases hkind : q.kind with
        | exit => exact absurd hkind hne
        | deposit b =>
          simp only []
          omega
    · intro m
      by_cases hq : q.nonce ∈ s.2
      · rw [ownerStep_of_mem hq, ownerStep_of_mem (hmq.mpr hq)]
        exact hm m
      · rw [ownerStep_eq, ownerStep_eq, ite_eq_right hq, ite_eq_right (mt hmq.mp hq)]
        simp only [List.mem_append, List.mem_singleton, hm]
        tauto

/-- A fresh deposit by `v` in the applied set adds exactly its amount to `v`'s weight,
relative to the applied set without it, when no other applied occurrence carries its
`(owner, nonce)` key and no later applied request of `v` is an exit. -/
theorem membersOn_apply_eq_erase_add_deposit {L : CommittedLog} {A : Finset Nat} {i : Nat}
    {v : Fin n} {a k : Nat} (hiA : i ∈ A) (hi : requestAt n L i = some ⟨v, .deposit a, k⟩)
    (hkey : ∀ j ∈ A, j ≠ i → ∀ q, requestAt n L j = some q → q.owner = v → q.nonce ≠ k)
    (hexit : ∀ j ∈ A, i < j → ∀ q, requestAt n L j = some q → q.owner = v →
      q.kind ≠ .exit) :
    membersOn L A v = membersOn L (A.erase i) v + a := by
  have hlt := lt_length_of_requestAt_eq_some hi
  rw [membersOn_apply, membersOn_apply, ownerRequests_split A v hlt,
    ownerRequests_split (A.erase i) v hlt, filter_erase_lt, filter_erase_gt,
    ite_eq_right (Finset.notMem_erase i A), ite_eq_left hiA, hi,
    filter_owner_pos (q := ⟨v, .deposit a, k⟩) rfl, Option.toList_some, Option.toList_none,
    List.append_nil, ownerState_append (_ ++ [_]), ownerState_append_singleton,
    ownerStep_deposit, ownerState_append]
  · refine foldl_ownerStep_add (k := k) _ _ _ rfl (fun m => ?_) (fun q hq => ?_) (fun q hq => ?_)
    · rw [List.mem_append, List.mem_singleton]
    · obtain ⟨j, hj, hq, hv⟩ := mem_ownerRequests.mp hq
      rw [Finset.mem_filter] at hj
      exact hkey j hj.1 (by omega) q hq hv
    · obtain ⟨j, hj, hq, hv⟩ := mem_ownerRequests.mp hq
      rw [Finset.mem_filter] at hj
      exact hexit j hj.1 hj.2 q hq hv
  · refine not_mem_ownerState_of_fresh fun j hj q hq hv => ?_
    rw [Finset.mem_filter] at hj
    exact hkey j hj.1 (by omega) q hq hv

private theorem foldl_ownerStep_zero (l : List (Request n)) (s : Nat × List Nat)
    (hs : s.1 = 0) (hx : ∀ q ∈ l, ∀ a, q.kind ≠ .deposit a) :
    (l.foldl ownerStep s).1 = 0 := by
  induction l generalizing s with
  | nil => exact hs
  | cons q l ih =>
    rw [List.foldl_cons]
    refine ih _ ?_ (fun q' h => hx q' (List.mem_cons_of_mem _ h))
    by_cases hq : q.nonce ∈ s.2
    · rw [ownerStep_of_mem hq]
      exact hs
    · rw [ownerStep_eq, ite_eq_right hq]
      cases hkind : q.kind with
      | exit => rfl
      | deposit b => exact absurd hkind (hx q List.mem_cons_self b)

/-- A fresh exit by `v` in the applied set, with no later applied deposit of `v`, leaves
`v` at weight `0`. -/
theorem membersOn_apply_eq_zero_of_exit {L : CommittedLog} {A : Finset Nat} {i : Nat}
    {v : Fin n} {k : Nat} (hiA : i ∈ A) (hi : requestAt n L i = some ⟨v, .exit, k⟩)
    (hkey : ∀ j ∈ A, j < i → ∀ q, requestAt n L j = some q → q.owner = v → q.nonce ≠ k)
    (hdep : ∀ j ∈ A, i < j → ∀ q, requestAt n L j = some q → q.owner = v →
      ∀ a, q.kind ≠ .deposit a) :
    membersOn L A v = 0 := by
  have hlt := lt_length_of_requestAt_eq_some hi
  rw [membersOn_apply, ownerRequests_split A v hlt, ite_eq_left hiA, hi,
    filter_owner_pos (q := ⟨v, .exit, k⟩) rfl, Option.toList_some,
    ownerState_append (_ ++ [_]), ownerState_append_singleton, ownerStep_exit]
  · refine foldl_ownerStep_zero _ _ rfl fun q hq => ?_
    obtain ⟨j, hj, hq, hv⟩ := mem_ownerRequests.mp hq
    rw [Finset.mem_filter] at hj
    exact hdep j hj.1 hj.2 q hq hv
  · exact not_mem_ownerState_of_fresh fun j hj q hq hv =>
      hkey j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2 q hq hv

end
end Consensus.Valset
end
