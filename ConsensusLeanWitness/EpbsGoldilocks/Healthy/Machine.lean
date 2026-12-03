module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Admit
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Engine

@[expose] public section

/-! # Healthy kit: the symbolic machine

Decidable, kernel-evaluable copies of the node handlers on symbolic states for every object that
is not a new block: `ingestN`, `processN`, `recordOwnN`, `actN`, and the engine's release of own
candidates `releaseAllN`, each with its equation (`ingest_eq`, `processN_eq`, `recordOwn_eq`,
`act_eq`, `releaseAll_eq`). Blocks are admitted by separate lemmas. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

/-! ## Ingest -/

/-- Ingest of an object; a new item is admitted on top of the held chain when `AdmitC` holds. -/
noncomputable def ingestN (S : Sym) (o : Obj) : Sym :=
  if fwdB o.msg then S else
  if o ∈ S.seen then S else
  if futC S o then S else
  match o.msg with
  | .data (.ac m) => if Wire.authentic o m then acMsgS S o m else seeS S o
  | .data (.fg a) => if o.auth = .signed a.val .fg ∧ a.WellFormed then fgAttS S o a else seeS S o
  | .data _ => seeS S o
  | .item i => match o.auth with
    | .signed k (.proposer s) => match transN S i k with
      | some σ => if AdmitC S o i k s σ then admitN S o i k s σ else S
      | none => S
    | _ => S

/-- Whether a message is an item. -/
def isItem {I B : Type} : Model.Msg I B → Bool
  | .item _ => true
  | .data _ => false

/-- A new item signed by a proposer is admitted. -/
def ItemOk (S : Sym) (o : Obj) : Prop :=
  match o.msg, o.auth with
  | .item i, .signed k (.proposer s) => match transN S i k with
    | some σ => AdmitC S o i k s σ
    | none => False
  | _, _ => False

/-- The item, key and slot of a signed proposal object. -/
def itemData (o : Obj) : Option (Wire.Item N × Fin N × Nat) := match o.msg, o.auth with
  | .item i, .signed k (.proposer s) => some (i, k, s)
  | _, _ => none

theorem itemOk_iff (S : Sym) (o : Obj) : ItemOk S o ↔
    ∃ x ∈ itemData o, ∃ σ ∈ transN S x.1 x.2.1, AdmitC S o x.1 x.2.1 x.2.2 σ := by
  unfold ItemOk itemData
  split
  · split <;> simp_all
  · simp

-- Built from `itemOk_iff`, not by `split`: a `split`-made instance would unfold to this module's
-- private splitter, which the kernel of an importing module cannot see.
noncomputable instance (S : Sym) (o : Obj) : Decidable (ItemOk S o) :=
  decidable_of_iff _ (itemOk_iff S o).symm

/-- The object is seen, is not a block, or is a block that is admitted. -/
def IngestOk (S : Sym) (o : Obj) : Prop :=
  fwdB o.msg ∨ o ∈ S.seen ∨ (¬ futC S o ∧ (isItem o.msg = false ∨ ItemOk S o))

noncomputable instance decIngestOk (S : Sym) (o : Obj) : Decidable (IngestOk S o) := by
  unfold IngestOk; infer_instance

noncomputable instance (S : Sym) (o : PH.Object) : Decidable (IngestOk S o) :=
  decIngestOk S o

theorem Sym.Ok.ingestN {S : Sym} (h : S.Ok) (o : Obj) : (ingestN S o).Ok := by
  unfold Healthy.ingestN
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · split
    · exact h
    · exact h.see o
  · split
    · exact h.fgAtt o _
    · exact h.see o
  · exact h.see o
  · split
    · split
      · split
        · rename_i hc; exact hc.frameOk h
        · exact h
      · exact h
    · exact h

theorem ingest_bad (S : Sym) (rc : List (Family.ReleaseCheck N)) {o : Obj}
    (hw : fwdB o.msg = false) (hn : o ∉ S.seen)
    (hfu : ¬ futC S o) (hi : ∀ i, o.msg ≠ .item i)
    (hb : ∀ m, o.msg = .data (.ac m) → ¬ Wire.authentic o m)
    (hf : ∀ a, o.msg = .data (.fg a) → ¬ (o.auth = .signed a.val .fg ∧ a.WellFormed))
    (ds : List (Wire.Item N × Nat)) :
    Family.ingest (S.loc rc) o ds = (seeS S o).loc rc := by
  unfold Family.ingest
  have hmd : ¬ Family.missingDependency (S.loc rc) o := by
    rintro ⟨i, hi', -⟩; exact hi i hi'
  have hf' : ¬ Family.futureSlot (S.loc rc) o := fun h => hfu ((futureSlot_iff S rc o).1 h)
  rw [ite_eq_right (mt (forwarding_iff o).1 (by simp [hw])),
    ite_eq_right (show o ∉ (S.loc rc).seen from hn), ite_eq_right hf', ite_eq_right hmd]
  dsimp only
  split
  · rename_i m hm; exact ite_eq_right (hb m hm)
  · rename_i a hm; exact ite_eq_right (hf a hm)
  · rfl
  · rename_i i hm; exact absurd hm (hi i)

/-- The digest list gives every item its slot. -/
def DigestsOk (ds : List (Wire.Item N × Nat)) (o : Obj) : Prop :=
  ∀ i, o.msg = .item i → ∀ [BEq (Wire.Item N)] [LawfulBEq (Wire.Item N)], ds.lookup i = some i.slot

theorem lookup_map_self {α β : Type} [BEq α] [LawfulBEq α] (f : α → β) :
    ∀ (l : List α) {a : α}, a ∈ l → (l.map fun x => (x, f x)).lookup a = some (f a)
  | [], _, h => absurd h List.not_mem_nil
  | y :: ys, a, h => by
    rw [List.map_cons, List.lookup_cons]
    by_cases hay : a = y
    · subst hay; simp
    · rw [show (a == y) = false from beq_false_of_ne hay]
      exact lookup_map_self f ys ((List.mem_cons.1 h).resolve_left hay)

theorem digestsOk_of_mem {o x : PH.Object} (hx : x ∈ o.parts) :
    DigestsOk (digests (P := PH) hashH o) x := by
  intro i hi _ _
  unfold digests
  have : i ∈ o.parts.filterMap Obj.item? := List.mem_filterMap.mpr ⟨x, hx, by
    obtain ⟨a, m, cs⟩ := x
    change m = .item i at hi
    subst hi; rfl⟩
  exact lookup_map_self _ _ this

theorem self_mem_parts (o : PH.Object) : o ∈ o.parts := by
  obtain ⟨a, m, cs⟩ := o; exact List.mem_cons_self

theorem noteProposals_eq (S : Sym) (rc : List (Family.ReleaseCheck N))
    (os : List Obj) (ds : List (Wire.Item N × Nat)) (hd : ∀ o ∈ os, DigestsOk ds o) :
    Family.noteProposals (S.loc rc) os ds = (noteProposalsS S os).loc rc := by
  unfold Family.noteProposals noteProposalsS Sym.loc
  congr 2
  generalize S.ac.proposalReceipts = init
  induction os generalizing init with
  | nil => rfl
  | cons o os ih =>
    have h := hd o List.mem_cons_self
    have tail := fun x hx => hd x (List.mem_cons_of_mem _ hx)
    obtain ⟨a, m, cs⟩ := o
    cases a with
    | none => exact ih tail _
    | signed k role =>
      cases role <;> cases m <;> try exact ih tail _
      rename_i s i
      have hlookup := @h i rfl (@instBEqOfDecidableEq _ (fun a b =>
        Classical.propDecidable (a = b))) _
      simp only [List.foldl_cons, Model.Obj.auth, Model.Obj.msg]
      erw [hlookup]
      exact ih tail _

theorem ingest_eq {S : Sym} (hS : S.Ok) (rc : List (Family.ReleaseCheck N)) {o : Obj}
    (hi : IngestOk S o) (ds : List (Wire.Item N × Nat)) (hd : DigestsOk ds o) :
    Family.ingest (S.loc rc) o ds = (ingestN S o).loc rc := by
  unfold Healthy.ingestN
  by_cases hw : fwdB o.msg = true
  · rw [ite_eq_left hw]; exact ingest_fwd S rc ((forwarding_iff o).2 hw) ds
  rw [ite_eq_right hw]
  replace hw : fwdB o.msg = false := by simpa using hw
  by_cases hn : o ∈ S.seen
  · rw [ite_eq_left hn]; exact ingest_seen S rc hn ds
  rw [ite_eq_right hn]
  by_cases hf : futC S o
  · rw [ite_eq_left hf]
    unfold Family.ingest
    rw [ite_eq_right (mt (forwarding_iff o).1 (by simp [hw])),
      ite_eq_right (show o ∉ (S.loc rc).seen from hn),
      ite_eq_left ((futureSlot_iff S rc o).2 hf)]
  rw [ite_eq_right hf]
  split
  · rename_i m hm
    have hi' : ∀ i, o.msg ≠ .item i := fun i h => by rw [hm] at h; cases h
    split
    · exact ingest_ac hS rc hn hf hm ‹_› ds
    · exact ingest_bad S rc hw hn hf hi' (fun m' hm' => by rw [hm] at hm'; cases hm'; assumption)
        (fun a hm' => by rw [hm] at hm'; cases hm') ds
  · rename_i a hm
    have hi' : ∀ i, o.msg ≠ .item i := fun i h => by rw [hm] at h; cases h
    split
    · rename_i h; exact ingest_fg S rc hn hm h.1 h.2 ds
    · exact ingest_bad S rc hw hn hf hi' (fun m hm' => by rw [hm] at hm'; cases hm')
        (fun a' hm' => by rw [hm] at hm'; cases hm'; assumption) ds
  · rename_i b hac hfg hm
    exact ingest_relay S rc hw hn hm hac hfg ds
  · rename_i i hm
    have hok : ItemOk S o := by
      rcases hi with h | h | ⟨-, h | h⟩
      · rw [hw] at h; cases h
      · exact absurd h hn
      · rw [hm] at h; cases h
      · exact h
    unfold ItemOk at hok
    rw [hm] at hok
    split
    · rename_i k s ha
      rw [ha] at hok
      dsimp only at hok
      split
      · rename_i σ hσ
        rw [hσ] at hok
        rw [ite_eq_left hok]
        exact ingest_admit hS rc ds hn hf hm ha (hd i hm) hok hσ
      · rename_i hσ; rw [hσ] at hok; exact hok.elim
    · rename_i ha
      split at hok
      · exfalso; apply ha <;> assumption
      · exact hok.elim

/-! ## Process -/

/-- Ingest and release each part in turn; the release checks are returned with the state. -/
noncomputable def foldN (p : Sym × List (Family.ReleaseCheck N)) (xs : List Obj) :
    Sym × List (Family.ReleaseCheck N) :=
  xs.foldl (fun p x => (releaseS (ingestN p.1 x), releaseChecksS (ingestN p.1 x) ++ p.2)) p

/-- Every unseen part in the fold is ingested by `ingestN`. -/
def FoldOk : Sym → List Obj → Prop
  | _, [] => True
  | S, x :: xs => IngestOk S x ∧ FoldOk (releaseS (ingestN S x)) xs

noncomputable instance decFoldOk : ∀ (S : Sym) (xs : List Obj), Decidable (FoldOk S xs)
  | _, [] => isTrue trivial
  | S, x :: xs => by
    unfold FoldOk
    haveI := decFoldOk (releaseS (ingestN S x)) xs
    infer_instance

theorem foldN_eq (ds : List (Wire.Item N × Nat)) : ∀ (xs : List Obj) (S : Sym)
    (rc : List (Family.ReleaseCheck N)), S.Ok → FoldOk S xs → (∀ x ∈ xs, DigestsOk ds x) →
    xs.foldl (fun u x => let v := Family.release (Family.ingest u x ds)
      Family.retry v.pending.length v) (S.loc rc) =
      (foldN (S, rc) xs).1.loc (foldN (S, rc) xs).2 := by
  intro xs
  induction xs with
  | nil => intro S rc _ _ _; rfl
  | cons x xs ih =>
    intro S rc hS hx hd
    rw [List.foldl_cons, part_eq (hS.ingestN x) rc x ds
      (ingest_eq hS rc hx.1 ds (hd x List.mem_cons_self))]
    exact ih _ _ (hS.ingestN x).release hx.2 (fun y hy => hd y (List.mem_cons_of_mem _ hy))

theorem process_eq' {S : Sym} (hS : S.Ok) (rc : List (Family.ReleaseCheck N)) (o : PH.Object)
    (h : FoldOk (noteProposalsS S o.parts) o.parts.reverse) :
    Family.process (S.loc rc) o (digests (P := PH) hashH o) =
      (foldN (noteProposalsS S o.parts, rc) o.parts.reverse).1.loc
        (foldN (noteProposalsS S o.parts, rc) o.parts.reverse).2 := by
  unfold Family.process
  erw [noteProposals_eq S rc o.parts _ (fun _ => digestsOk_of_mem)]
  exact foldN_eq _ _ _ rc hS h (fun _ hx => digestsOk_of_mem (List.mem_reverse.1 hx))

theorem Sym.Ok.foldN : ∀ (xs : List Obj) {S : Sym} (rc : List (Family.ReleaseCheck N)), S.Ok →
    (Healthy.foldN (S, rc) xs).1.Ok := by
  intro xs
  induction xs with
  | nil => intro S rc h; exact h
  | cons x xs ih => intro S rc h; exact ih _ (h.ingestN x).release

/-! ## Recording an own object -/

/-- The builder's own sample of its released payload. -/
noncomputable def obsS (S : Sym) (p : SampleObs) : Sym :=
  let r := tryHeadC spH (optimisticC spH (receiveC spH (eraseState S.ac) S.time (.observation p))
    S.c S.F S.hr S.time) S.c S.F S.hr S.time S.key
  { S with
    ac := r.1
    outbox := S.outbox ++ emitC S.seen r.2
    forwards := S.forwards ++
      fwdC S.seen S.key S.time S.ac r.1 [.observation p] (r.2.map (·.msg)) none }

theorem Sym.Ok.obs {S : Sym} (h : S.Ok) (p : SampleObs) : (obsS S p).Ok := h

instance binds_dec (e : Envelope N) (B : Beacon spH.n) : Decidable (e.Binds B id) := by
  unfold Envelope.Binds; infer_instance

theorem ingestN_key (S : Sym) (o : Obj) : (ingestN S o).key = S.key := by
  unfold Healthy.ingestN
  split
  · rfl
  split
  · rfl
  split
  · rfl
  · split
    · split <;> rfl
    · split <;> rfl
    · rfl
    · split
      · split
        · split <;> rfl
        · rfl
      · rfl

theorem releaseS_key (S : Sym) : (releaseS S).key = S.key := by
  unfold releaseS; split <;> rfl

/-- `recordOwn`, with the release checks it adds. -/
noncomputable def recordOwnN (S : Sym) (o : Obj) : Sym × List (Family.ReleaseCheck N) :=
  let S := noteProposalsS S [o]
  let U := releaseS (ingestN S o)
  let rcd := releaseChecksS (ingestN S o)
  match o.msg with
  | .data (.ac (.envelope e)) =>
    if e.signer.val = S.key.val ∧ Wire.authentic o (.envelope e) ∧
        ∃ x ∈ U.ac.blocks, e.Binds x.1 id then
      (obsS U ⟨e.slot, e.root, e.payload⟩, rcd) else (U, rcd)
  | _ => (U, rcd)

theorem Sym.Ok.recordOwnN {S : Sym} (h : S.Ok) (o : Obj) : (Healthy.recordOwnN S o).1.Ok := by
  have h : (noteProposalsS S [o]).Ok := h
  unfold Healthy.recordOwnN
  dsimp only
  split <;> (try split) <;>
    first | exact (h.ingestN o).release.obs _ | exact (h.ingestN o).release

theorem recordOwn_eq {S₀ : Sym} (hS₀ : S₀.Ok) (rc : List (Family.ReleaseCheck N)) (o : Obj)
    (ds : List (Wire.Item N × Nat)) (hi : IngestOk (noteProposalsS S₀ [o]) o)
    (hd : DigestsOk ds o) : Family.recordOwn (S₀.loc rc) o ds =
      (recordOwnN S₀ o).1.loc ((recordOwnN S₀ o).2 ++ rc) := by
  unfold Family.recordOwn Healthy.recordOwnN
  rw [noteProposals_eq S₀ rc [o] ds (fun x hx => (List.mem_singleton.mp hx).symm ▸ hd)]
  generalize hR : noteProposalsS S₀ [o] = S at hi ⊢
  have hS : S.Ok := hR ▸ hS₀
  have hkey₀ : (S₀.loc rc).key = (S.loc rc).key := hR ▸ rfl
  dsimp only
  erw [hkey₀]
  have hi' := ingest_eq hS rc hi ds hd
  rw [hi', release_eq (hS.ingestN o)]
  have hf : (if (S₀.loc rc).atTick then (0 : Nat) else 0) = 0 := by split <;> rfl
  simp only [loc_pending, List.length_nil, hf, Family.retry.eq_1]
  have hU := (hS.ingestN o).release
  split
  · rename_i e he
    have hiff : (∃ B u, (B, u) ∈ ((releaseS (ingestN S o)).loc
        (releaseChecksS (ingestN S o) ++ rc)).node.ac.blocks ∧ e.Binds B id) ↔
        ∃ x ∈ (releaseS (ingestN S o)).ac.blocks, e.Binds x.1 id :=
      ⟨fun ⟨B, u, h, h'⟩ => ⟨(B, u), h, h'⟩, fun ⟨⟨B, u⟩, h, h'⟩ => ⟨B, u, h, h'⟩⟩
    have hkey : (releaseS (ingestN S o)).key = S.key := (releaseS_key _).trans (ingestN_key S o)
    have hcond : (e.signer = (S.loc rc).key ∧
        Wire.authentic o (.envelope e) ∧ ∃ B u, (B, u) ∈ ((releaseS (ingestN S o)).loc
          (releaseChecksS (ingestN S o) ++ rc)).node.ac.blocks ∧ e.Binds B id) ↔
        (e.signer.val = S.key.val ∧ Wire.authentic o (.envelope e) ∧
          ∃ x ∈ (releaseS (ingestN S o)).ac.blocks, e.Binds x.1 id) := by
      rw [hiff]; exact and_congr_left' Fin.ext_iff
    rw [he]
    dsimp only
    erw [hf, Family.retry.eq_1]
    by_cases hc : e.signer.val = S.key.val ∧ Wire.authentic o (.envelope e) ∧
        ∃ x ∈ (releaseS (ingestN S o)).ac.blocks, e.Binds x.1 id
    · rw [ite_eq_left hc, ite_eq_left (hcond.2 hc)]
      unfold Goldilocks.Node.onMessage Goldilocks.Node.acCall
      dsimp only
      erw [step_message ((releaseS (ingestN S o)).loc (releaseChecksS (ingestN S o) ++ rc))
        hU.rooted (hU.eloc _)]
      erw [publish_ac, transition_ac]
      simp only [loc_pending, List.length_nil, hf, Family.retry.eq_1]
      rfl
    · rw [ite_eq_right hc, ite_eq_right (mt hcond.1 hc)]
  · rename_i hne
    split
    · rename_i e he; exact absurd he (hne e)
    · rfl

end Consensus.EpbsGoldilocks.Healthy

end
