module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Held
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Calls

public section

/-! # No second admission of a seen own proposal

`Blocked ok y s L`: every object with `ok` that is an item signed by `y` as proposer of slot
`s` is in the node's `seen`. While a node holds only objects with `ok` parts and `Blocked` holds,
none of its FG calls is a block call on a beacon of proposer `y` and slot `s` (`NoOwn`): such a
call admits an unseen item signed by `y` for `s`. `seen` only grows, so `Blocked` is kept. -/

namespace Consensus.EpbsGoldilocks.FGProjection.Calls

open Goldilocks Model Wire Consensus.EpbsGoldilocks.Family

variable {ep : EpbsParams} {p : Model.Public} {ok : Object p.n → Prop} {y : Fin p.n} {s : Nat}

/-- Every `ok` item signed by `y` as proposer of `s` is seen. -/
def Blocked (ok : Object p.n → Prop) (y : Fin p.n) (s : Nat) (L : Local ep p) : Prop :=
  ∀ w, ok w → ∀ i, w.msg = .item i → w.auth = .signed y (.proposer s) → w ∈ L.seen

/-- No call is a block call on a beacon of proposer `y` and slot `s`. -/
def NoOwn {P : Goldilocks.Params} {ACP : Type} (y : Fin P.n) (s : Nat)
    (ℓs : List (FGLabel P ACP)) : Prop :=
  ∀ B acc, FGLabel.block B acc ∈ ℓs → ¬ (B.proposer = y ∧ B.slot = s)

theorem blocked_iff {L : Local ep p} : Blocked ok y s L ↔
    ∀ w, ok w → ∀ i, w.msg = .item i → w.auth = .signed y (.proposer s) → w ∈ L.seen := Iff.rfl

theorem noOwn_iff {P : Goldilocks.Params} {ACP : Type} {y : Fin P.n} {ℓs : List (FGLabel P ACP)} :
    NoOwn y s ℓs ↔ ∀ B acc, FGLabel.block B acc ∈ ℓs → ¬ (B.proposer = y ∧ B.slot = s) :=
  Iff.rfl

theorem NoOwn.nil {P : Goldilocks.Params} {ACP : Type} {y : Fin P.n} :
    NoOwn (ACP := ACP) y s [] := fun _ _ h => by cases h

theorem NoOwn.append {P : Goldilocks.Params} {ACP : Type} {y : Fin P.n}
    {ℓs ℓs' : List (FGLabel P ACP)} (h : NoOwn y s ℓs) (h' : NoOwn y s ℓs') :
    NoOwn y s (ℓs ++ ℓs') := fun B acc hm => (List.mem_append.mp hm).elim (h B acc) (h' B acc)

theorem NoOwn.ite {P : Goldilocks.Params} {ACP : Type} {y : Fin P.n} {c : Prop} [Decidable c]
    {ℓs ℓs' : List (FGLabel P ACP)} (h : NoOwn y s ℓs) (h' : NoOwn y s ℓs') :
    NoOwn y s (if c then ℓs else ℓs') := by
  split
  · exact h
  · exact h'

theorem Blocked.of {L U : Local ep p} (h : Blocked ok y s L) (hs : L.seen ⊆ U.seen) :
    Blocked ok y s U := fun w hw i hm ha => hs (h w hw i hm ha)

/-! ## `seen` only grows -/

theorem seen_ingest (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    L.seen ⊆ (ingest L o ds).seen := by
  classical
  have hU : L.seen ⊆ (o :: L.seen) := fun _ h => List.mem_cons_of_mem _ h
  have hite : ∀ {c : Prop} [Decidable c] (rl : List (Object p.n))
      (x : List (Nat × PaymentEvidence p.n))
      (z : List (Bid p.n × Nat)) {W : Local ep p}, L.seen ⊆ W.seen →
      L.seen ⊆
        (if c then {W with relay := rl, certificates := x, reservations := z} else W).seen := by
    intro c _ rl x z W hW; split; exacts [hW, hW]
  unfold Family.ingest
  split
  · exact fun _ h => h
  split
  · exact fun _ h => h
  split
  · exact fun _ h => h
  split
  · exact fun _ h => h
  dsimp only
  split
  · split
    · exact hU
    · exact hU
  · split
    · exact hU
    · exact hU
  · exact hU
  · split
    · split
      · exact hite _ _ _ hU
      · exact hU
    · exact hU

theorem seen_release (L : Local ep p) : (release L).seen = L.seen := by
  unfold Family.release
  dsimp only
  split <;> rfl

theorem seen_retry (k : Nat) (L : Local ep p) : L.seen ⊆ (retry k L).seen := by
  classical
  induction k generalizing L with
  | zero => exact fun _ h => h
  | succ k ih =>
    rw [retry]
    split
    · exact fun _ h => h
    · rename_i e _
      intro x hx
      refine ih _ ?_
      rw [seen_release]
      exact seen_ingest {L with pending := L.pending.erase e} e.1 e.2 hx

theorem seen_process (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    L.seen ⊆ (process L o ds).seen := by
  unfold Family.process
  refine List.foldlRecOn (motive := fun (U : Local ep p) => L.seen ⊆ U.seen) _ _
    (fun _ h => h) ?_
  intro U hU x _ w hw
  refine seen_retry _ _ ?_
  rw [seen_release]
  exact seen_ingest U x ds (hU hw)

theorem seen_recordOwn (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    L.seen ⊆ (recordOwn L o ds).seen := by
  classical
  have hU : L.seen ⊆ (retry (if L.atTick then 0 else
      (release (ingest (noteProposals L [o] ds) o ds)).pending.length)
      (release (ingest (noteProposals L [o] ds) o ds))).seen := by
    intro w hw
    refine seen_retry _ _ ?_
    rw [seen_release]
    exact seen_ingest (noteProposals L [o] ds) o ds hw
  have hite : ∀ {c : Prop} [Decidable c] {X Y : Local ep p}, L.seen ⊆ X.seen →
      L.seen ⊆ Y.seen → L.seen ⊆ (if c then X else Y).seen := by
    intro c _ X Y hX hY; split; exacts [hX, hY]
  unfold Family.recordOwn
  dsimp only
  split
  · exact hite (fun w hw => seen_retry _ _ (hU hw)) hU
  · exact hU

theorem seen_act (L : Local ep p) (d : Duty) : L.seen ⊆ (act L d).1.seen := by
  classical
  cases d with
  | retry => exact seen_retry _ _
  | receive t =>
    unfold act
    dsimp only
    refine List.foldlRecOn (motive := fun (U : Local ep p) => L.seen ⊆ U.seen) _ _
      (fun _ h => h) ?_
    intro U hU e _ w hw
    exact seen_process U e.1 e.2 (hU hw)
  | tick t => exact fun _ h => h
  | release => rw [show (act L .release).1.seen = L.seen from seen_release L]
  | propose s => unfold act; dsimp only; split <;> exact fun _ h => h
  | offer s => unfold act; dsimp only; split <;> exact fun _ h => h
  | attest =>
    unfold act; dsimp only
    split
    · exact fun _ h => h
    split
    · exact fun _ h => h
    split <;> exact fun _ h => h

/-- An admitted object, not a forwarding wrapper, neither of a future slot nor deferred, is seen
afterwards. -/
theorem mem_seen_ingest (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat))
    (hw : ¬ Forwarding o) (hf : ¬ futureSlot L o) (hm : ¬ missingDependency L o) :
    o ∈ (ingest L o ds).seen := by
  classical
  by_cases hs : o ∈ L.seen
  · exact seen_ingest L o ds hs
  have hU : o ∈ (o :: L.seen) := List.mem_cons_self
  have hite : ∀ {c : Prop} [Decidable c] (rl : List (Object p.n))
      (x : List (Nat × PaymentEvidence p.n))
      (z : List (Bid p.n × Nat)) {W : Local ep p}, o ∈ W.seen →
      o ∈ (if c then {W with relay := rl, certificates := x, reservations := z} else W).seen := by
    intro c _ rl x z W hW; split; exacts [hW, hW]
  unfold Family.ingest
  rw [ite_eq_right_of_eq_false _ _ (eq_false hw), ite_eq_right_of_eq_false _ _ (eq_false hs),
    ite_eq_right_of_eq_false _ _ (eq_false hf), ite_eq_right_of_eq_false _ _ (eq_false hm)]
  dsimp only
  split
  · split
    · exact hU
    · exact hU
  · split
    · exact hU
    · exact hU
  · exact hU
  · split
    · split
      · exact hite _ _ _ hU
      · exact hU
    · exact hU

theorem mem_seen_recordOwn (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat))
    (hw : ¬ Forwarding o) (hf : ¬ futureSlot (noteProposals L [o] ds) o)
    (hm : ¬ missingDependency (noteProposals L [o] ds) o) : o ∈ (recordOwn L o ds).seen := by
  classical
  have hU : o ∈ (retry (if L.atTick then 0 else
      (release (ingest (noteProposals L [o] ds) o ds)).pending.length)
      (release (ingest (noteProposals L [o] ds) o ds))).seen := by
    refine seen_retry _ _ ?_
    rw [seen_release]
    exact mem_seen_ingest _ o ds hw hf hm
  have hite : ∀ {c : Prop} [Decidable c] {X Y : Local ep p}, o ∈ X.seen → o ∈ Y.seen →
      o ∈ (if c then X else Y).seen := by
    intro c _ X Y hX hY; split; exacts [hX, hY]
  unfold Family.recordOwn
  dsimp only
  split
  · exact hite (seen_retry _ _ hU) hU
  · exact hU

/-! ## Family steps -/

theorem noOwn_ingest (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) (ho : ok o)
    (hB : Blocked ok y s L) : NoOwn (y : Fin (params L).toParams.n) s (ingestCalls L o ds) := by
  intro B acc hm hys
  obtain ⟨hn, i, hi, ha, hsl, -⟩ := ingestCalls_block' L o ds hm
  obtain ⟨hy, hs⟩ := hys
  apply hn
  refine hB o ho i hi (ha.trans ?_)
  rw [← hsl, hs]
  exact congrArg (fun k => Auth.signed k (Role.proposer s)) hy

theorem noOwn_retry (hn : 0 < p.n) (k : Nat) {L : Local ep p} (h : Held ok L)
    (hB : Blocked ok y s L) : NoOwn (y : Fin (clock ep p hn).toParams.n) s (retryCalls hn k L) := by
  classical
  induction k generalizing L with
  | zero => rw [retryCalls_zero]; exact NoOwn.nil
  | succ k ih =>
    rw [retryCalls_succ]
    split
    · exact NoOwn.nil
    · rename_i e he
      let U : Local ep p := {L with pending := L.pending.erase e}
      have hU : Held ok U := h.of (fun _ h => h) (fun _ h => h) (fun f hf => by
        rcases List.mem_append.mp hf with hf | hf
        · exact List.mem_append_left _ (List.mem_of_mem_erase hf)
        · exact List.mem_append_right _ hf) (fun _ h => h)
      have hp : AllParts ok e.1 :=
        (held_iff.mp h).2.2.1 e (List.mem_append_left _ (List.mem_of_find?_eq_some he))
      have hBU : Blocked ok y s U := hB
      refine NoOwn.append (noOwn_ingest U e.1 e.2 hp.self hBU) (ih ?_ ?_)
      · exact held_release (held_ingest hU e.1 e.2 hp)
      · refine hBU.of ?_
        rw [seen_release]
        exact seen_ingest U e.1 e.2

theorem noOwn_process (hn : 0 < p.n) {L : Local ep p} (h : Held ok L) (hB : Blocked ok y s L)
    (o : Object p.n) (ds : List (Item p.n × Nat)) (ho : AllParts ok o) :
    NoOwn (y : Fin (clock ep p hn).toParams.n) s (processCalls hn L o ds) := by
  rw [processCalls_eq]
  suffices H : ∀ (xs : List (Object p.n)) (U : Local ep p), (∀ x ∈ xs, AllParts ok x) →
      Held ok U → Blocked ok y s U → NoOwn (y : Fin (clock ep p hn).toParams.n) s
        (foldCalls hn ds xs U) from
    H _ _ (fun x hx => ho.part (List.mem_reverse.mp hx)) (held_noteProposals h _ _) hB
  intro xs
  induction xs with
  | nil => intro U _ _ _; rw [foldCalls_nil]; exact NoOwn.nil
  | cons x xs ih =>
    intro U hxs hU hBU
    have hx := hxs x List.mem_cons_self
    have hI := held_release (held_ingest hU x ds hx)
    have hBI : Blocked ok y s (release (ingest U x ds)) := hBU.of (by
      rw [seen_release]; exact seen_ingest U x ds)
    rw [foldCalls_cons]
    refine (NoOwn.append (noOwn_ingest U x ds hx.self hBU) (noOwn_retry hn _ hI hBI)).append
      (ih _ (fun z hz => hxs z (List.mem_cons_of_mem _ hz)) (held_retry _ hI)
        (hBI.of (seen_retry _ _)))

theorem noOwn_recordOwn (hn : 0 < p.n) {L : Local ep p} (h : Held ok L) (hB : Blocked ok y s L)
    (o : Object p.n) (ds : List (Item p.n × Nat)) (ho : AllParts ok o) :
    NoOwn (y : Fin (clock ep p hn).toParams.n) s (recordOwnCalls hn L o ds) := by
  classical
  have hR : Held ok (noteProposals L [o] ds) := held_noteProposals h _ _
  have hBR : Blocked ok y s (noteProposals L [o] ds) := hB
  have hI := held_release (held_ingest hR o ds ho)
  have hBI : Blocked ok y s (release (ingest (noteProposals L [o] ds) o ds)) := hBR.of (by
    rw [seen_release]; exact seen_ingest _ o ds)
  rw [recordOwnCalls_eq]
  refine (NoOwn.append (noOwn_ingest _ o ds ho.self hBR) (noOwn_retry hn _ hI hBI)).append ?_
  split
  · exact NoOwn.ite (noOwn_retry hn _ (held_publish (held_retry _ hI) _ _)
      (hBI.of (seen_retry _ _))) NoOwn.nil
  · exact NoOwn.nil

theorem noOwn_act (hn : 0 < p.n) {L : Local ep p} (h : Held ok L) (hB : Blocked ok y s L)
    (d : Duty) : NoOwn (y : Fin (clock ep p hn).toParams.n) s (actCalls hn L d) := by
  cases d with
  | retry => rw [actCalls_retry]; exact noOwn_retry hn _ h hB
  | receive t =>
    rw [actCalls_receive]
    have hS : Held ok {L with time := t, inbox := []} :=
      h.of (fun _ h => h) (fun _ h => h) (fun e he => by
        simp only [List.append_nil] at he
        exact List.mem_append_left _ he) (fun _ h => h)
    suffices H : ∀ es : List (Object p.n × List (Item p.n × Nat)), (∀ e ∈ es, AllParts ok e.1) →
        ∀ U : Local ep p, Held ok U → Blocked ok y s U →
          NoOwn (y : Fin (clock ep p hn).toParams.n) s (inboxCalls hn es U) from
      H _ (fun e he => (held_iff.mp h).2.2.1 e (List.mem_append_right _ he)) _ hS hB
    intro es
    induction es with
    | nil => intro _ U _ _; rw [inboxCalls_nil]; exact NoOwn.nil
    | cons e es ih =>
      intro hes U hU hBU
      have he := hes e List.mem_cons_self
      rw [inboxCalls_cons]
      exact (noOwn_process hn hU hBU e.1 e.2 he).append
        (ih (fun x hx => hes x (List.mem_cons_of_mem _ hx)) _ (held_process hU e.1 e.2 he)
          (hBU.of (seen_process U e.1 e.2)))
  | attest =>
    intro B acc hm
    obtain ⟨src, signed, he⟩ := actCalls_attest_mem hn L hm
    cases he
  | _ =>
    rw [actCalls_eq_nil hn L (fun h => by cases h) (fun h => by cases h) (fun _ h => by cases h)]
    exact NoOwn.nil

end Consensus.EpbsGoldilocks.FGProjection.Calls

end
