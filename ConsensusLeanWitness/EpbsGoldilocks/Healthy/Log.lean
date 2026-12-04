module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Machine
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.CallLog

@[expose] public section

/-! # Healthy kit: the projected call log

`eventLog` (`Spec/CallLog.lean`) records each component call with the AC states around it. What
the drain reads of a call (`Statements/NetService.lean`) is small: its cut label without the frame,
the messages it emits, the networked messages it makes held, and whether it is the direct
admission of an own proposal. `proj` keeps exactly that (`PE`), and `newHeldC` computes the newly
held messages (`mem_newHeldC`). The kit computes the projected log of each handler on symbolic
states, and each is proved equal to the projection of the instrumented replay. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

/-- An AC call without its frame. -/
abbrev ACall := acH.Call

/-- The projected cut: an FG label, or an AC call with the messages it emits. -/
inductive PCut where
  | fg (ℓ : FGLabel spH.toParams (Header N))
  | ac (c : ACall) (emits : List (Message N))

/-- A projected log entry. -/
structure PE where
  /-- The entry is a call of the direct admission of an own proposal. -/
  own : Bool
  cut : PCut
  /-- The networked messages the call makes held (for an AC cut). -/
  newHeld : List (Message N)

/-! ## Newly held messages -/

/-- The networked messages held in `post` and not in `pre`. -/
def newHeldC (pre post : State N) : List (Message N) :=
  ((post.heads.filter fun x => decide (x.1 ∉ pre.heads.map Prod.fst)).map fun x => .head x.1) ++
  ((post.ptc.filter fun x => decide (x.1 ∉ pre.ptc.map Prod.fst)).map fun x => .ptc x.1) ++
  ((post.offers.filter fun b => decide (b ∉ pre.offers)).map .bid) ++
  ((post.envelopes.filter fun x => decide (x.1 ∉ pre.envelopes.map Prod.fst)).map
    fun x => .envelope x.1)

theorem mem_fst {α β : Type} {l : List (α × β)} {a : α} :
    a ∈ l.map Prod.fst ↔ ∃ t, (a, t) ∈ l := by
  simp only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right]

/-- `holdsMsg` of the kit's AC. -/
def holdsC (A : State N) : Message N → Prop
  | .head v => ∃ t, (v, t) ∈ A.heads
  | .ptc v => ∃ t, (v, t) ∈ A.ptc
  | .envelope p => ∃ t, (p, t) ∈ A.envelopes
  | .observation p => ∃ t, (p, t) ∈ A.observations
  | .bid b => b ∈ A.offers

theorem holdsMsg_iff (A : State N) (m : Message N) : acH.holdsMsg A m ↔ holdsC A m := by
  cases m <;> exact Iff.rfl

theorem mem_newHeldC {pre post : State N} {m : Message N} (hm : Networked m) :
    m ∈ newHeldC pre post ↔ ¬ holdsC pre m ∧ holdsC post m := by
  unfold newHeldC
  simp only [List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
  cases m with
  | head v =>
    simp only [holdsC, ← mem_fst]
    constructor
    · rintro (((⟨x, ⟨hx, hn⟩, he⟩ | ⟨x, -, he⟩) | ⟨x, -, he⟩) | ⟨x, -, he⟩) <;> cases he
      exact ⟨fun h => hn (List.mem_map.1 h), List.mem_map_of_mem hx⟩
    · rintro ⟨hn, ht⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
      exact Or.inl (Or.inl (Or.inl ⟨x, ⟨hx, fun h => hn (List.mem_map.2 h)⟩, rfl⟩))
  | ptc v =>
    simp only [holdsC, ← mem_fst]
    constructor
    · rintro (((⟨x, -, he⟩ | ⟨x, ⟨hx, hn⟩, he⟩) | ⟨x, -, he⟩) | ⟨x, -, he⟩) <;> cases he
      exact ⟨fun h => hn (List.mem_map.1 h), List.mem_map_of_mem hx⟩
    · rintro ⟨hn, ht⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
      exact Or.inl (Or.inl (Or.inr ⟨x, ⟨hx, fun h => hn (List.mem_map.2 h)⟩, rfl⟩))
  | bid b =>
    simp only [holdsC]
    constructor
    · rintro (((⟨x, -, he⟩ | ⟨x, -, he⟩) | ⟨x, ⟨hx, hn⟩, he⟩) | ⟨x, -, he⟩) <;> cases he
      exact ⟨hn, hx⟩
    · rintro ⟨hn, ht⟩
      exact Or.inl (Or.inr ⟨b, ⟨ht, hn⟩, rfl⟩)
  | envelope p =>
    simp only [holdsC, ← mem_fst]
    constructor
    · rintro (((⟨x, -, he⟩ | ⟨x, -, he⟩) | ⟨x, -, he⟩) | ⟨x, ⟨hx, hn⟩, he⟩) <;> cases he
      exact ⟨fun h => hn (List.mem_map.1 h), List.mem_map_of_mem hx⟩
    · rintro ⟨hn, ht⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
      exact Or.inr ⟨x, ⟨hx, fun h => hn (List.mem_map.2 h)⟩, rfl⟩
  | observation p => exact absurd hm (by simp [Networked])

/-! ## The projection -/

/-- Whether an origin is the direct admission of an own proposal. -/
def ownProp : Origin N → Bool
  | .own (some (.propose _)) _ true => true
  | _ => false

/-- The projection of a log entry. -/
noncomputable def proj (e : LogEntry spH) : PE :=
  match e.cut with
  | .fg ℓ => ⟨ownProp e.origin, .fg ℓ, []⟩
  | .ac ℓ => ⟨ownProp e.origin, .ac ℓ.call (ℓ.emits.map (·.msg)), newHeldC e.acPre e.acPost⟩

/-- The projected entry of an AC call from the state `pre`, with its new state and emissions. -/
def peAC (own : Bool) (c : ACall) (pre : State N) (r : State N × List (AC.Em spH)) : PE :=
  ⟨own, .ac c (r.2.map (·.msg)), newHeldC pre r.1⟩

/-! ## Emissions from the outbox

`Family.transition` appends one outbox candidate per emission of each AC cut, so the messages a
handler emits are the AC messages of the outbox suffix it adds (`outMsgs`). The kit reads them
there, from the state it already simulates. -/

/-- The AC message of an outbox candidate. -/
def candMsg (c : Family.Candidate N) : Option (Message N) := match c.1 with
  | .data (.ac m) => some m
  | _ => none

/-- The AC messages `S'` added to `S`'s outbox. -/
def outMsgs (S S' : Sym) : List (Message N) := (S'.outbox.drop S.outbox.length).filterMap candMsg

theorem candMsgs_emits (seen : List Obj) (es : List (AC.Em spH)) :
    (es.map fun e => ((.data (.ac e.msg), seen) : Family.Candidate N)).filterMap candMsg =
      es.map (·.msg) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, List.filterMap_cons_some (show candMsg _ = some e.msg from rfl), ih]
    rfl

theorem outMsgs_of {S S' : Sym} {es : List (AC.Em spH)} {seen : List Obj}
    (h : S'.outbox = S.outbox ++ es.map fun e => ((.data (.ac e.msg), seen) : Family.Candidate N)) :
    outMsgs S S' = es.map (·.msg) := by
  unfold outMsgs; rw [h, List.drop_left, candMsgs_emits]

/-! ## Ingest -/

/-- The projected log of `ingest` on a symbolic state, read from its result `ingestN S o`. -/
noncomputable def ingestNL (own : Bool) (S : Sym) (o : Obj) : List PE :=
  if fwdB o.msg then [] else
  if o ∈ S.seen then [] else
  if futC S o then [] else
  match o.msg with
  | .data (.ac m) => if Wire.authentic o m then
      [⟨own, .ac (.message m) (outMsgs S (ingestN S o)), newHeldC S.ac (ingestN S o).ac⟩]
    else []
  | .data (.fg a) => if o.auth = .signed a.val .fg ∧ a.WellFormed then
      [⟨own, .fg (.attestation a), []⟩] else []
  | .data _ => []
  | .item _ => match itemData o with
    | some x => [⟨own, .fg (.block (beaconN x.1 x.2.1) true), []⟩,
        ⟨own, .ac (.block (beaconN x.1 x.2.1)) (outMsgs S (ingestN S o)),
          newHeldC S.ac (ingestN S o).ac⟩]
    | none => []

/-! ## Ingest: the replay's projected log -/

/-- The AC messages `L'` added to `L`'s outbox. -/
def outMsgsL (L L' : Loc) : List (Message N) := (L'.outbox.drop L.outbox.length).filterMap candMsg

theorem outMsgsL_ac (L L₂ : Loc) (h : L₂.outbox = L.outbox) (st : NodeState acH)
    (ℓ : ACLabel acH) :
    outMsgsL L (Family.transition L₂ (st, [.ac ℓ])) = ℓ.emits.map (·.msg) := by
  dsimp only [outMsgsL, Family.transition]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [h, List.drop_left]
  exact candMsgs_emits _ _

theorem publish_outbox (L : Loc) (origin : Option Obj) (r : NodeState acH × List (Cut acH)) :
    (Family.publish L origin r).outbox = (Family.transition L r).outbox := rfl

theorem publish_node (L : Loc) (origin : Option Obj) (r : NodeState acH × List (Cut acH)) :
    (Family.publish L origin r).node = r.1 := rfl

theorem outMsgsL_publish (L L₂ : Loc) (origin : Option Obj) (r : NodeState acH × List (Cut acH)) :
    outMsgsL L (Family.publish L₂ origin r) = outMsgsL L (Family.transition L₂ r) := rfl

open Classical in
/-- The state `ingest` passes to an authentic AC message: the object seen, and relayed unless
it is a local observation. -/
noncomputable def seenUpd (L : Loc) (o : Obj) (m : Message N) : Loc :=
  {L with seen := o :: L.seen, relay := if ∀ x, m ≠ .observation x then o :: L.relay
    else L.relay}

theorem ingestLog_ac {L : Loc} {o : Obj} {ds : List (Wire.Item N × Nat)} {orig : Origin N}
    (hw : ¬ Wire.Forwarding o) (hs : o ∉ L.seen) (hf : ¬ Family.futureSlot L o)
    (hd : ¬ Family.missingDependency L o)
    {m : Message N} (hm : o.msg = .data (.ac m)) (ha : Wire.authentic o m) :
    CallLog.ingestLog L o ds orig =
      (Family.publish (seenUpd L o m) (some o) (Goldilocks.Node.onMessage L.key L.node L.time m),
        CallLog.entries (seenUpd L o m) orig
          (Goldilocks.Node.onMessage L.key L.node L.time m)) := by
  classical
  unfold CallLog.ingestLog
  simp only [hw, hs, hf, hd, ↓reduceIte]
  split
  · rename_i m' hm'; rw [hm] at hm'; cases hm'; simp only [ha, ↓reduceIte]; rfl
  all_goals first
    | (rename_i h1 h2 hm'; rw [hm] at hm'; cases hm'
       first | exact absurd rfl (h1 _) | exact absurd rfl (h2 _))
    | (rename_i a hm'; rw [hm] at hm'; cases hm')
    | (rename_i hm'; rw [hm] at hm'; cases hm')

theorem ingestLog_fg {L : Loc} {o : Obj} {ds : List (Wire.Item N × Nat)} {orig : Origin N}
    (hw : ¬ Wire.Forwarding o) (hs : o ∉ L.seen) (hf : ¬ Family.futureSlot L o)
    (hd : ¬ Family.missingDependency L o)
    {a : FG.Att N} (hm : o.msg = .data (.fg a)) :
    (CallLog.ingestLog L o ds orig).2.map proj =
      if o.auth = .signed a.val .fg ∧ a.WellFormed then [⟨ownProp orig, .fg (.attestation a), []⟩]
      else [] := by
  classical
  unfold CallLog.ingestLog
  simp only [hw, hs, hf, hd, ↓reduceIte]
  split
  · rename_i m' hm'; rw [hm] at hm'; cases hm'
  · rename_i a' hm'; rw [hm] at hm'; cases hm'
    by_cases ha : o.auth = .signed a.val .fg ∧ a.WellFormed
    · simp only [ha, and_self, ↓reduceIte]; rfl
    · simp only [ha, ↓reduceIte]; rfl
  all_goals first
    | (rename_i h1 h2 hm'; rw [hm] at hm'; cases hm'
       first | exact absurd rfl (h1 _) | exact absurd rfl (h2 _))
    | (rename_i hm'; rw [hm] at hm'; cases hm')
    | (rename_i i hm'; rw [hm] at hm'; cases hm')

theorem ingestLog_none {L : Loc} {o : Obj} {ds : List (Wire.Item N × Nat)} {orig : Origin N}
    (h : Wire.Forwarding o ∨ o ∈ L.seen ∨ Family.futureSlot L o ∨
      Family.missingDependency L o) :
    (CallLog.ingestLog L o ds orig).2 = [] := by
  classical
  unfold CallLog.ingestLog
  by_cases hw : Wire.Forwarding o
  · simp only [hw, ↓reduceIte]
  simp only [hw, ↓reduceIte]
  rcases h with h | h | h | h
  · exact absurd h hw
  · simp only [h, ↓reduceIte]
  · by_cases hs : o ∈ L.seen <;> simp only [hs, h, ↓reduceIte]
  · by_cases hs : o ∈ L.seen <;> by_cases hf : Family.futureSlot L o <;>
      simp only [hs, hf, h, ↓reduceIte]

theorem ingestLog_other {L : Loc} {o : Obj} {ds : List (Wire.Item N × Nat)} {orig : Origin N}
    (hw : ¬ Wire.Forwarding o) (hs : o ∉ L.seen) (hf : ¬ Family.futureSlot L o)
    (hd : ¬ Family.missingDependency L o)
    (h : (∃ m, o.msg = .data (.ac m) ∧ ¬ Wire.authentic o m) ∨
      ∃ b, o.msg = .data b ∧ (∀ m, b ≠ .ac m) ∧ ∀ a, b ≠ .fg a) :
    (CallLog.ingestLog L o ds orig).2 = [] := by
  classical
  unfold CallLog.ingestLog
  simp only [hw, hs, hf, hd, ↓reduceIte]
  rcases h with ⟨m, hm, ha⟩ | hm
  · split
    · rename_i m' hm'; rw [hm] at hm'; cases hm'; (try simp only [ha, ↓reduceIte])
    all_goals first
      | (rename_i a hm'; rw [hm] at hm'; try cases hm')
      | (rename_i hm'; rw [hm] at hm'; try cases hm')
  · obtain ⟨b, hm, hac, hfg⟩ := hm
    split
    · rename_i m' hm'; rw [hm] at hm'; cases hm'; exact absurd rfl (hac m')
    · rename_i a hm'; rw [hm] at hm'; cases hm'; exact absurd rfl (hfg a)
    · rfl
    · rename_i i hm'; rw [hm] at hm'; cases hm'

/-- `on_block` of a block the FG accepts, in a slot not after the current one. -/
theorem onBlock_some {self : Fin N} {st : NodeState acH} {t : Time} {B : Blk} {F : StoreH}
    {T : Time} {fg' : StoreH} (hst : st.fg = F) (ht : t = T)
    (hslot : ¬ spH.toParams.slotOf T < B.slot) (hfg : F.onBlock B = some fg') :
    Goldilocks.Node.onBlock self st t B =
      ((Goldilocks.Node.acCall self {st with fg := fg'} t (.block B)).1,
        [.fg (.block B true),
          (Goldilocks.Node.acCall self {st with fg := fg'} t (.block B)).2]) := by
  subst hst ht
  unfold Goldilocks.Node.onBlock
  simp only [hslot, ↓reduceIte]
  split
  · rename_i h; erw [hfg] at h; cases h
  · rename_i g h; erw [hfg] at h; cases h; rfl

theorem ite_pair {α β : Type} {c : Prop} [Decidable c] (a b : α) (l : β) :
    (if c then (a, l) else (b, l)) = (if c then a else b, l) := by
  cases ‹Decidable c› <;> rfl

theorem outMsgsL_ite {c : Prop} [Decidable c] (L U : Loc) (z x y) :
    outMsgsL L (if c then {U with relay := z, certificates := x, reservations := y} else U) =
      outMsgsL L U := by
  cases ‹Decidable c› <;> rfl

theorem node_ite {c : Prop} [Decidable c] (U : Loc) (z x y) :
    (if c then {U with relay := z, certificates := x, reservations := y} else U).node =
      U.node := by
  cases ‹Decidable c› <;> rfl

open Classical in
/-- The projected replay log of the admission of a new item whose block the FG accepts. -/
theorem ingestLog_item {L : Loc} {o : Obj} {ds : List (Wire.Item N × Nat)} {orig : Origin N}
    (hw : ¬ Wire.Forwarding o) (hs : o ∉ L.seen) (hf : ¬ Family.futureSlot L o)
    (hd : ¬ Family.missingDependency L o)
    {i : Wire.Item N} {k : Fin N} {s d : Nat} (hm : o.msg = .item i)
    (ha : o.auth = .signed k (.proposer s))
    (hl : ∀ [BEq (Wire.Item N)] [LawfulBEq (Wire.Item N)], ds.lookup i = some d)
    (hcond : (L.node.fg.blocks (i.beacon 0 d k).root).isNone ∧ i.slot = s ∧
      i.header.bid.slot = s ∧
      (∃ P, L.node.fg.blocks (Wire.parentRoot 0 i.parent) = some P ∧
        (i.header.parentPayload = none ∨ i.header.parentPayload = some P.acPayload.bid.digest)) ∧
      (∀ a ∈ i.atts, a.WellFormed ∧ ∃ x ∈ o.parts, x.auth = .signed a.val .fg ∧
        x.msg = .data (.fg a)) ∧
      (i.header.bid.builder = k ∨ Family.backed o.parts (.bid i.header.bid)))
    (hslot : ¬ spH.toParams.slotOf L.time < (i.beacon 0 d k).slot) {fg' : StoreH}
    (hfg : L.node.fg.onBlock (i.beacon 0 d k) = some fg') :
    (CallLog.ingestLog L o ds orig).2.map proj =
      [⟨ownProp orig, .fg (.block (i.beacon 0 d k) true), []⟩,
        ⟨ownProp orig, .ac (.block (i.beacon 0 d k))
          (outMsgsL L (CallLog.ingestLog L o ds orig).1),
          newHeldC L.node.ac (CallLog.ingestLog L o ds orig).1.node.ac⟩] := by
  generalize hX : CallLog.ingestLog L o ds orig = X
  obtain ⟨R, log⟩ := X
  dsimp only
  unfold CallLog.ingestLog at hX
  simp only [hw, hs, hf, hd, ↓reduceIte] at hX
  split at hX
  · rename_i m hm'; rw [hm] at hm'; cases hm'
  · rename_i a hm'; rw [hm] at hm'; cases hm'
  · rename_i hm'; rw [hm] at hm'; cases hm'
  rename_i i' hm'
  rw [hm] at hm'
  cases hm'
  split at hX
  · rename_i k' s' d' hau hlk
    rw [ha] at hau; cases hau
    obtain rfl : d = d' := Option.some.inj
      ((@hl (@instBEqOfDecidableEq _ (fun a b => Classical.propDecidable (a = b))) _).symm.trans
        hlk)
    split at hX
    swap
    · rename_i h; exact absurd hcond h
    erw [onBlock_some ?hst ?ht hslot hfg] at hX
    case hst => rfl
    case ht => rfl
    rw [ite_pair] at hX
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hX
    rw [outMsgsL_ite, node_ite, outMsgsL_publish]
    erw [publish_node]
    unfold Goldilocks.Node.acCall
    dsimp only
    simp only [CallLog.entries, List.map_cons, List.map_nil, proj, List.cons.injEq,
      PE.mk.injEq, PCut.ac.injEq, true_and, and_true]
    refine ⟨rfl, ?_⟩
    dsimp only [outMsgsL, Family.transition]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append]
    rw [List.drop_left]
    erw [candMsgs_emits]
    exact ⟨rfl, rfl⟩
  · rename_i hx
    exact (hx k s d ha (@hl (@instBEqOfDecidableEq _ (fun a b => Classical.propDecidable
        (a = b))) _)).elim

open Classical in
/-- The projected replay log of `ingest` is the kit's. -/
theorem ingestLog_kit {S : Sym} (hS : S.Ok) (rc : List (Family.ReleaseCheck N)) {o : Obj}
    (hi : IngestOk S o) (ds : List (Wire.Item N × Nat))
    (hd : DigestsOk ds o) (orig : Origin N) :
    (CallLog.ingestLog (S.loc rc) o ds orig).2.map proj = ingestNL (ownProp orig) S o := by
  unfold ingestNL
  by_cases hw : fwdB o.msg = true
  · rw [ite_eq_left hw, ingestLog_none (Or.inl ((forwarding_iff o).2 hw))]; rfl
  rw [ite_eq_right hw]
  have hw' : ¬ Wire.Forwarding o := fun h => hw ((forwarding_iff o).1 h)
  by_cases hs : o ∈ S.seen
  · rw [ite_eq_left hs, ingestLog_none (Or.inr (Or.inl hs))]; rfl
  rw [ite_eq_right hs]
  by_cases hf : futC S o
  · rw [ite_eq_left hf,
      ingestLog_none (Or.inr (Or.inr (Or.inl ((futureSlot_iff S rc o).2 hf))))]; rfl
  rw [ite_eq_right hf]
  have hf' : ¬ Family.futureSlot (S.loc rc) o := fun h => hf ((futureSlot_iff S rc o).1 h)
  have hs' : o ∉ (S.loc rc).seen := hs
  have hstate := ingest_eq hS rc hi ds hd
  split
  · rename_i m hm
    have hmd : ¬ Family.missingDependency (S.loc rc) o := by
      rintro ⟨i, hi', -⟩; rw [hm] at hi'; cases hi'
    by_cases ha : Wire.authentic o m
    · rw [ite_eq_left ha]
      rw [← CallLog.ingestLog_state _ _ _ orig] at hstate
      rw [ingestLog_ac hw' hs' hf' hmd hm ha] at hstate ⊢
      unfold Goldilocks.Node.onMessage Goldilocks.Node.acCall at hstate ⊢
      dsimp only at hstate ⊢
      simp only [CallLog.entries, List.map_cons, List.map_nil, proj]
      have hac : (ingestN S o).ac = ((ingestN S o).loc rc).node.ac := rfl
      have hout : outMsgs S (ingestN S o) = outMsgsL (S.loc rc) ((ingestN S o).loc rc) := rfl
      rw [hac, hout, ← hstate, outMsgsL_publish,
        outMsgsL_ac (S.loc rc) (seenUpd (S.loc rc) o m) rfl]
      rfl
    · rw [ite_eq_right ha, ingestLog_other hw' hs' hf' hmd (Or.inl ⟨m, hm, ha⟩)]; rfl
  · rename_i a hm
    exact ingestLog_fg hw' hs' hf' (by rintro ⟨i, hi', -⟩; rw [hm] at hi'; cases hi') hm
  · rename_i b hac hfg hm
    rw [ingestLog_other hw' hs' hf' (by rintro ⟨i, hi', -⟩; rw [hm] at hi'; cases hi')
      (Or.inr ⟨b, hm, hac, hfg⟩)]
    rfl
  · rename_i i hm
    have hok : ItemOk S o := by
      rcases hi with h | h | ⟨-, h | h⟩
      · exact absurd h hw
      · exact absurd h hs
      · rw [hm] at h; cases h
      · exact h
    obtain ⟨⟨i', k, s⟩, hx, σ, hσ, hA⟩ := (itemOk_iff S o).1 hok
    rw [Option.mem_def] at hx
    rw [hx]
    have ha : o.auth = .signed k (.proposer s) ∧ i' = i := by
      cases hau : o.auth with
      | none => simp [itemData, hm, hau] at hx
      | signed k' r =>
        cases r <;> simp [itemData, hm, hau] at hx
        obtain ⟨rfl, rfl, rfl⟩ := hx
        exact ⟨rfl, rfl⟩
    obtain ⟨ha, rfl⟩ := ha
    rw [ingestLog_item hw' hs' hf' (hA.notMissing hS rc hm) hm ha (hd i' hm) (hA.cond hS) hA.slot
      (hA.onBlock hS hσ), CallLog.ingestLog_state, hstate]
    rfl

/-! ## Process -/

/-- The projected log of the part fold of `process` on symbolic states. -/
noncomputable def foldNL (own : Bool) : Sym × List (Family.ReleaseCheck N) → List Obj → List PE
  | _, [] => []
  | p, x :: xs => ingestNL own p.1 x ++
      foldNL own (releaseS (ingestN p.1 x), releaseChecksS (ingestN p.1 x) ++ p.2) xs

/-- One part of the replay's `process` fold. -/
noncomputable def partLog (ds : List (Wire.Item N × Nat)) (orig : Origin N) (u : Loc) (x : Obj) :
    Loc × List (LogEntry spH) :=
  let a := CallLog.ingestLog u x ds orig
  let v := Family.release a.1
  let b := CallLog.retryLog v.pending.length v
  (b.1, a.2 ++ b.2)

theorem processLog_eq (L : Loc) (o : Obj) (ds : List (Wire.Item N × Nat)) (orig : Origin N) :
    CallLog.processLog L o ds orig =
      CallLog.foldLog (partLog ds orig) (Family.noteProposals L o.parts ds) o.parts.reverse := rfl

theorem partLog_kit {S : Sym} (hS : S.Ok) (rc : List (Family.ReleaseCheck N)) {x : Obj}
    (hi : IngestOk S x) (ds : List (Wire.Item N × Nat)) (hd : DigestsOk ds x) (orig : Origin N) :
    partLog ds orig (S.loc rc) x = ((releaseS (ingestN S x)).loc
      (releaseChecksS (ingestN S x) ++ rc), (CallLog.ingestLog (S.loc rc) x ds orig).2) := by
  unfold partLog
  dsimp only
  rw [CallLog.ingestLog_state, ingest_eq hS rc hi ds hd, release_eq (hS.ingestN x), loc_pending]
  simp only [List.length_nil, CallLog.retryLog, List.append_nil]

theorem foldLog_kit (ds : List (Wire.Item N × Nat)) (orig : Origin N) : ∀ (xs : List Obj)
    (S : Sym) (rc : List (Family.ReleaseCheck N)) (acc : List (LogEntry spH)), S.Ok →
    FoldOk S xs → (∀ x ∈ xs, DigestsOk ds x) →
    (xs.foldl (fun (r : Loc × List (LogEntry spH)) x =>
      let u := partLog ds orig r.1 x; (u.1, r.2 ++ u.2)) (S.loc rc, acc)).2.map proj =
      acc.map proj ++ foldNL (ownProp orig) (S, rc) xs := by
  intro xs
  induction xs with
  | nil => intro S rc acc _ _ _; simp only [List.foldl_nil, foldNL, List.append_nil]
  | cons x xs ih =>
    intro S rc acc hS hx hd
    rw [List.foldl_cons]
    dsimp only
    rw [partLog_kit hS rc hx.1 ds (hd x List.mem_cons_self) orig]
    dsimp only
    rw [ih _ _ _ (hS.ingestN x).release hx.2 (fun y hy => hd y (List.mem_cons_of_mem _ hy)),
      List.map_append, ingestLog_kit hS rc hx.1 ds (hd x List.mem_cons_self) orig, foldNL,
      List.append_assoc]

/-- The projected replay log of `process` is the kit's. -/
theorem processLog_kit {S : Sym} (hS : S.Ok) (rc : List (Family.ReleaseCheck N)) (o : PH.Object)
    (h : FoldOk (noteProposalsS S o.parts) o.parts.reverse) (orig : Origin N) :
    (CallLog.processLog (S.loc rc) o (digests (P := PH) hashH o) orig).2.map proj =
      foldNL (ownProp orig) (noteProposalsS S o.parts, rc) o.parts.reverse := by
  erw [processLog_eq, noteProposals_eq S rc o.parts _ (fun _ => digestsOk_of_mem)]
  exact (foldLog_kit _ orig _ (noteProposalsS S o.parts) rc [] hS h
    (fun _ hx => digestsOk_of_mem (List.mem_reverse.1 hx))).trans (List.nil_append _)

/-! ## Recording an own object -/

/-- The projected log of `recordOwn` on a symbolic state. The builder's observation of its own
released envelope is a separate call, not a direct admission. -/
noncomputable def recordOwnNL (own : Bool) (S₀ : Sym) (o : Obj) : List PE :=
  let S := noteProposalsS S₀ [o]
  let U := releaseS (ingestN S o)
  ingestNL own S o ++ match o.msg with
  | .data (.ac (.envelope e)) =>
    if e.signer.val = S.key.val ∧ Wire.authentic o (.envelope e) ∧
        ∃ x ∈ U.ac.blocks, e.Binds x.1 id then
      [⟨false, .ac (.message (.observation ⟨e.slot, e.root, e.payload⟩))
        (outMsgs U (obsS U ⟨e.slot, e.root, e.payload⟩)),
        newHeldC U.ac (obsS U ⟨e.slot, e.root, e.payload⟩).ac⟩]
    else []
  | _ => []

theorem ownProp_indirect (d : Option Duty) (o : Obj) : ownProp (.own d o false) = false := by
  cases d with
  | none => rfl
  | some x => cases x <;> rfl

theorem retryLog_nil (k : Nat) (L : Loc) (h : L.pending = []) :
    CallLog.retryLog k L = (L, []) := by
  cases k with
  | zero => rfl
  | succ k => unfold CallLog.retryLog; rw [h]; rfl

open Classical in
/-- The projected replay log of `recordOwn` is the kit's. -/
theorem recordOwnLog_kit {S₀ : Sym} (hS₀ : S₀.Ok) (rc : List (Family.ReleaseCheck N)) (o : Obj)
    (ds : List (Wire.Item N × Nat)) (hi : IngestOk (noteProposalsS S₀ [o]) o)
    (hd : DigestsOk ds o) (d : Option Duty) :
    (CallLog.recordOwnLog (S₀.loc rc) o ds d).2.map proj =
      recordOwnNL (ownProp (.own d o true)) S₀ o := by
  unfold CallLog.recordOwnLog recordOwnNL
  rw [noteProposals_eq S₀ rc [o] ds (fun x hx => (List.mem_singleton.mp hx).symm ▸ hd)]
  generalize hR : noteProposalsS S₀ [o] = S at hi ⊢
  have hS : S.Ok := hR ▸ hS₀
  have hkey₀ : (S₀.loc rc).key = (S.loc rc).key := hR ▸ rfl
  dsimp only
  erw [hkey₀]
  have hlog := ingestLog_kit hS rc hi ds hd (.own d o true)
  rw [CallLog.ingestLog_state, ingest_eq hS rc hi ds hd, release_eq (hS.ingestN o)]
  erw [retryLog_nil _ _ rfl]
  have hU := (hS.ingestN o).release
  split
  · rename_i e he
    have hiff : (∃ B u, (B, u) ∈ ((releaseS (ingestN S o)).loc
        (releaseChecksS (ingestN S o) ++ rc)).node.ac.blocks ∧ e.Binds B id) ↔
        ∃ x ∈ (releaseS (ingestN S o)).ac.blocks, e.Binds x.1 id :=
      ⟨fun ⟨B, u, h, h'⟩ => ⟨(B, u), h, h'⟩, fun ⟨⟨B, u⟩, h, h'⟩ => ⟨B, u, h, h'⟩⟩
    have hcond : (e.signer = (S.loc rc).key ∧
        Wire.authentic o (.envelope e) ∧ ∃ B u, (B, u) ∈ ((releaseS (ingestN S o)).loc
          (releaseChecksS (ingestN S o) ++ rc)).node.ac.blocks ∧ e.Binds B id) ↔
        (e.signer.val = S.key.val ∧ Wire.authentic o (.envelope e) ∧
          ∃ x ∈ (releaseS (ingestN S o)).ac.blocks, e.Binds x.1 id) := by
      rw [hiff]; exact and_congr_left' Fin.ext_iff
    rw [he]
    dsimp only
    by_cases hc : e.signer.val = S.key.val ∧ Wire.authentic o (.envelope e) ∧
        ∃ x ∈ (releaseS (ingestN S o)).ac.blocks, e.Binds x.1 id
    · rw [ite_eq_left hc, ite_eq_left (hcond.2 hc)]
      erw [retryLog_nil _ _ rfl]
      simp only [List.append_nil, List.map_append, hlog]
      congr 1
      unfold Goldilocks.Node.onMessage Goldilocks.Node.acCall
      dsimp only
      erw [step_message ((releaseS (ingestN S o)).loc (releaseChecksS (ingestN S o) ++ rc))
        hU.rooted (hU.eloc _)]
      rw [outMsgs_of (S := releaseS (ingestN S o)) rfl]
      simp only [CallLog.entries, List.map_cons, List.map_nil, proj, ownProp_indirect]
      rfl
    · rw [ite_eq_right hc, ite_eq_right (mt hcond.1 hc)]
      simp only [List.append_nil, hlog]
  · rename_i hne
    split
    · rename_i e he; exact absurd he (hne e)
    · simp only [List.append_nil, hlog]

end Consensus.EpbsGoldilocks.Healthy

end
