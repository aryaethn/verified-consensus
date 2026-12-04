module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FutureSlot
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Sym

@[expose] public section

/-! # Healthy kit: the family handlers on symbolic states

Kernel-evaluable copies of the builder's release step (`releaseS`), the admission of a new AC
message (`acMsgS`) and of a seen object, each with its equation on `Sym.loc`. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

/-! ## Release -/

/-- The release candidates of a symbolic state and their release checks; `some B` is chosen. -/
noncomputable def releaseCands (S : Sym) : List Blk :=
  let s := spH.slot S.time
  (S.ac.blocks.map Prod.fst).filter fun B =>
    B.acPayload.bid.builder == S.key && B.slot == s && B.parent.isSome

noncomputable def releaseKeys (S : Sym) (root : Nat) : Finset (Fin N) :=
  ((headViewC S.ac S.c (spH.slot S.time) ⊤).support.filter (fun v => v.target.root = root)).image
    Ballot.signer

noncomputable def releaseEligible (S : Sym) (B : Blk) : Prop :=
  let s := spH.slot S.time
  if B.proposer = S.key then
    (releaseCands S).reverse.find? (fun B => B.proposer == S.key) = some B else
    (S.offered.lookup B.acPayload.bid).isSome ∧
    (if epH.eager S.key.val then ([] : List (Bid N × Nat)).lookup B.acPayload.bid = some B.root else
      S.time ≤ spH.ts s + pubH.ΔAC + min pubH.ΔAC (epH.builderDelay : Time) ∧
      releaseCount spH.committeeSize ≤ (releaseKeys S B.root).card)

noncomputable instance (S : Sym) (B : Blk) : Decidable (releaseEligible S B) := by
  unfold releaseEligible; dsimp only; split <;> infer_instance

/-- The chosen block, if the builder releases now. -/
noncomputable def releaseChosen (S : Sym) : Option Blk :=
  if S.released.any (·.slot == spH.slot S.time) then none
  else (releaseCands S).find? fun B => decide (releaseEligible S B)

/-- The release checks this step records. -/
noncomputable def releaseChecksS (S : Sym) : List (Family.ReleaseCheck N) :=
  ((releaseCands S).map fun B => (⟨B.root, spH.slot S.time, S.time, releaseKeys S B.root,
    (releaseChosen S).any (·.root == B.root)⟩ : Family.ReleaseCheck N)).reverse

/-- The state after the release step. -/
noncomputable def releaseS (S : Sym) : Sym :=
  match releaseChosen S with
  | none => S
  | some B =>
    let b := B.acPayload.bid
    let data := if B.proposer = S.key then B.input else (S.offered.lookup b).getD B.input
    {S with released := b :: S.released, outbox := S.outbox ++
      [(.data (.ac (.envelope ⟨S.key, spH.slot S.time, B.root, data⟩)), signedOf S.seen)]}

theorem headViewC_erase (A : State spH.n) (l : List Blk) (s : Nat) (cut : Goldilocks.AC.ETime) :
    headViewC A (l.map eraseBlock) s cut = headViewC A l s cut := by
  unfold headViewC
  congr 1
  funext v
  unfold headStampC
  congr 1
  exact propext ⟨fun ⟨B, hB, h⟩ => by
      obtain ⟨B', hB', rfl⟩ := List.mem_map.1 hB; exact ⟨B', hB', h⟩,
    fun ⟨B, hB, h⟩ => ⟨eraseBlock B, List.mem_map_of_mem hB, h⟩⟩

theorem Sym.Ok.frame_loc {S : Sym} (hS : S.Ok) (rc : List (Family.ReleaseCheck N)) :
    Node.frame (S.loc rc).node = chainFrame (S.cc.drop S.fi) S.fg.F S.hr := hS.rawFrame

/-- On a consistent state the head view of the erased frame is that of the raw frame. -/
theorem Sym.Ok.headView_raw {S : Sym} (hS : S.Ok) (A : State spH.n) (s : Nat)
    (cut : Goldilocks.AC.ETime) :
    A.headView (chainFrame S.c S.F S.hr) s cut =
      A.headView (chainFrame (S.cc.drop S.fi) S.fg.F S.hr) s cut := by
  refine (headView_eq A _ _ _ s cut).trans (Eq.trans ?_ (headView_eq A _ _ _ s cut).symm)
  rw [FrameOk.cmap hS, headViewC_erase]

open Classical in
/-- `releaseChosen` as the spec writes it, on the chain frame. -/
noncomputable def releaseChosenK (S : Sym) : Option Blk :=
  let s := spH.slot S.time
  let V := S.ac.headView (chainFrame (S.cc.drop S.fi) S.fg.F S.hr) s ⊤
  let candidates := (S.ac.blocks.map Prod.fst).filter fun B =>
    B.acPayload.bid.builder == S.key && B.slot == s && B.parent.isSome
  let keys := fun root => (V.support.filter (fun v => v.target.root = root)).image Ballot.signer
  let own := candidates.reverse.find? fun B => B.proposer == S.key
  let eligible (B : Blk) := if B.proposer = S.key then own = some B else
      (S.offered.lookup B.acPayload.bid).isSome ∧
      (if epH.eager S.key.val then ([] : List (Bid N × Nat)).lookup B.acPayload.bid = some B.root
      else S.time ≤ spH.ts s + pubH.ΔAC + min pubH.ΔAC (epH.builderDelay : Time) ∧
        releaseCount spH.committeeSize ≤ (keys B.root).card)
  if S.released.any (·.slot == s) then none else candidates.find? fun B => decide (eligible B)

theorem releaseChosenK_eq {S : Sym} (hS : S.Ok) : releaseChosenK S = releaseChosen S := by
  unfold releaseChosenK releaseChosen releaseEligible releaseKeys releaseCands
  dsimp only
  congr 1; congr 1; funext B
  refine decide_eq_decide.mpr (iff_of_eq ?_)
  rw [← hS.headView_raw, headView_eq]
  inst_congr

open Classical in
theorem release_eq {S : Sym} (hS : S.Ok) (rc : List (Family.ReleaseCheck N)) :
    Family.release (S.loc rc) = (releaseS S).loc (releaseChecksS S ++ rc) := by
  unfold Family.release
  rw [hS.frame_loc]
  dsimp only [Sym.loc, params_eq]
  rw [filter_signed]
  unfold releaseS releaseChecksS releaseKeys releaseCands
  rw [← releaseChosenK_eq hS]
  simp only [← headView_eq S.ac S.c S.F S.hr, hS.headView_raw]
  split
  · rename_i h
    have h' : releaseChosenK S = none := by
      refine Eq.trans ?_ h; unfold releaseChosenK; find_congr
    rw [h, h']
    rfl
  · rename_i B h
    have h' : releaseChosenK S = some B := by
      refine Eq.trans ?_ h; unfold releaseChosenK; find_congr
    rw [h, h']
    rfl

/-! ## Ingest -/

/-- The emissions of AC calls as outbox candidates, carrying the signed objects seen. -/
def emitC (seen : List Obj) (es : List (AC.Em spH)) : List (Family.Candidate N) :=
  es.map fun e => (.data (.ac e.msg), signedOf seen)

/-! ## Signed forwarding -/

/-- `holdsMsg` of the ePBS AC, computably. -/
def holdsB (A : State N) : Message N → Bool
  | .head v => A.heads.any fun e => e.1 == v
  | .ptc v => A.ptc.any fun e => e.1 == v
  | .envelope p => A.envelopes.any fun e => e.1 == p
  | .observation p => A.observations.any fun e => e.1 == p
  | .bid b => A.offers.contains b

theorem holdsB_iff (L : Loc) (A : State N) (m : Message N) :
    holdsB A m = true ↔ (epbsAC (Family.params L)).holdsMsg A m := by
  cases m <;> simp only [holdsB, epbsAC, State.holds, List.any_eq_true, beq_iff_eq,
    Prod.exists, List.contains_iff_mem]
  all_goals first
    | exact Iff.rfl
    | exact ⟨fun ⟨a, b, h, e⟩ => e ▸ ⟨b, h⟩, fun ⟨b, h⟩ => ⟨_, b, h, rfl⟩⟩

/-- Whether a message is a sample observation. -/
def isObs : Message N → Bool
  | .observation _ => true
  | _ => false

/-- The messages a handler call presents: the message of a message call. -/
def callMsgs (c : acH.Call) : List (Message N) := match c with
  | .message m => [m]
  | _ => []

/-- The wrappers `Family.publish` queues for fresh pool insertions, computably: own emissions
carry their own signed object, received messages the object they arrived in. -/
def fwdC (seen : List Obj) (key : Fin N) (t : Time) (A A' : State N)
    (call own : List (Message N)) (origin : Option Obj) : List (Family.Forward N) :=
  ((call ++ own).dedup.filter fun m => !isObs m && !holdsB A m && holdsB A' m).filterMap fun m =>
    (if own.contains m then some (.mk (.signed key (Wire.msgRole m)) (.data (.ac m))
      (signedOf seen)) else origin).map fun x => (t, some m, [x])

theorem publish_eq (L : Loc) (origin : Option Obj)
    (r : NodeState acH × List (Cut acH)) :
    Family.publish L origin r = {Family.transition L r with
      wrappers := (Family.publish L origin r).wrappers,
      forwards := (Family.publish L origin r).forwards} := rfl

theorem publish_ac_forwards (L : Loc) (origin : Option Obj) (n : NodeState acH)
    (l : ACLabel acH) :
    (Family.publish L origin (n, [.ac l])).forwards = L.forwards ++ fwdC L.seen L.key L.time
      L.node.ac n.ac (callMsgs l.call) (l.emits.map (·.msg)) origin := by
  unfold Family.publish
  dsimp only
  congr 1
  · cases origin <;> rfl
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  unfold fwdC callMsgs
  rw [filter_signed]
  congr 1
  · funext m
    by_cases h : m ∈ l.emits.map (·.msg)
    · rw [ite_eq_left h, ite_eq_left (List.contains_iff_mem.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (mt List.contains_iff_mem.mp h)]
  · congr 1
    · funext m
      have h1 := holdsB_iff L L.node.ac m
      have h2 := holdsB_iff L n.ac m
      cases hA : holdsB L.node.ac m <;> cases hB : holdsB n.ac m <;> rw [hA] at h1 <;>
        rw [hB] at h2 <;> cases m <;> simp_all [isObs] <;>
        first | (intro x hx; cases hx) | exact ⟨_, rfl⟩
    · congr 1
      · exact Subsingleton.elim _ _
      · rcases l with ⟨c, Φ, es⟩
        cases c <;> rfl

theorem publish_ac (L : Loc) (origin : Option Obj) (n : NodeState acH) (l : ACLabel acH) :
    Family.publish L origin (n, [.ac l]) = {Family.transition L (n, [.ac l]) with
      forwards := L.forwards ++ fwdC L.seen L.key L.time L.node.ac n.ac (callMsgs l.call)
        (l.emits.map (·.msg)) origin} := by
  rw [publish_eq, publish_ac_forwards]
  have hw : (Family.publish L origin (n, [.ac l])).wrappers = L.wrappers := by
    cases origin <;> rfl
  rw [hw]
  rfl

/-- Record a new object in `seen`. -/
def seeS (S : Sym) (o : Obj) : Sym := {S with seen := o :: S.seen}

/-- Queue an accepted object for the unsigned relay. -/
def relayS (S : Sym) (o : Obj) : Sym := {S with relay := o :: S.relay}

/-- Admission of an authentic AC message `m` carried by a new object `o`; a network original is
relayed. -/
noncomputable def acMsgS (S : Sym) (o : Obj) (m : Message N) : Sym :=
  let S := {seeS S o with relay := if isObs m then S.relay else o :: S.relay}
  let r := tryHeadC spH
    (optimisticC spH (receiveC spH (eraseState S.ac) S.time m) S.c S.F S.hr S.time)
    S.c S.F S.hr S.time S.key
  { S with
    ac := r.1
    outbox := S.outbox ++ emitC S.seen r.2
    forwards := S.forwards ++ fwdC S.seen S.key S.time S.ac r.1 [m] (r.2.map (·.msg)) (some o) }

theorem Sym.Ok.see {S : Sym} (h : S.Ok) (o : Obj) : (seeS S o).Ok := h

theorem step_message (L : Loc) {c : List (Beacon spH.n)} {hr : List Nat} {F : Blk} (hc : Rooted c F)
    {Φ : Frame spH.n} (hΦ : eraseFrame Φ = chainFrame c F hr) (k : Fin spH.n) (A : State spH.n)
    (t : Time) (m : Message spH.n) :
    (epbsAC (Family.params L)).step k A Φ t (.message m) =
      tryHeadC spH (optimisticC spH (receiveC spH (eraseState A) t m) c F hr t) c F hr t k := by
  change AC.tryHead spH (AC.optimistic spH (AC.receive spH (eraseState A) t m)
    (eraseFrame Φ) t) (eraseFrame Φ) t k = _
  rw [hΦ, receive_eq, hc.optimistic_eq, hc.tryHead_eq]

theorem transition_ac (S : Sym) (rc : List (Family.ReleaseCheck N)) (Φ : Frame spH.n)
    (c : acH.Call) (A : State spH.n) (es : List (AC.Em spH)) :
    Family.transition (S.loc rc) (({(S.loc rc).node with ac := A} : NodeState acH),
      [.ac ⟨c, Φ, es⟩]) =
        ({S with ac := A, outbox := S.outbox ++ emitC S.seen es} : Sym).loc rc := by
  unfold Family.transition emitC
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [filter_signed]
  rfl

/-- `Family.futureSlot`, computably. -/
noncomputable def futB (S : Sym) (o : Obj) : Bool := match o.msg with
  | .data (.ac (.head v)) => decide (spH.slot S.time < v.slot)
  | .data (.ac (.ptc v)) => decide (spH.slot S.time < v.slot)
  | .item i => decide (spH.slot S.time < i.slot)
  | _ => false

/-- `Family.futureSlot`, decidably. -/
def futC (S : Sym) (o : Obj) : Prop := futB S o = true

noncomputable instance (S : Sym) (o : Obj) : Decidable (futC S o) :=
  inferInstanceAs (Decidable (futB S o = true))

theorem futureSlot_iff (S : Sym) (rc : List (Family.ReleaseCheck N)) (o : Obj) :
    Family.futureSlot (S.loc rc) o ↔ futC S o := by
  unfold Family.futureSlot futC futB
  constructor
  · rintro (⟨v, hv, h⟩ | ⟨v, hv, h⟩ | ⟨i, hv, h⟩) <;> rw [hv] <;> exact decide_eq_true h
  · intro h
    split at h
    · rename_i v hv; exact Or.inl ⟨v, hv, of_decide_eq_true h⟩
    · rename_i v hv; exact Or.inr (Or.inl ⟨v, hv, of_decide_eq_true h⟩)
    · rename_i i hv; exact Or.inr (Or.inr ⟨i, hv, of_decide_eq_true h⟩)
    · exact absurd h Bool.false_ne_true

theorem not_future_of {S : Sym} {rc : List (Family.ReleaseCheck N)} {o : Obj}
    (hh : ∀ v, o.msg ≠ .data (.ac (.head v))) (hp : ∀ v, o.msg ≠ .data (.ac (.ptc v)))
    (hi : ∀ i, o.msg ≠ .item i) : ¬ Family.futureSlot (S.loc rc) o :=
  Family.not_futureSlot_of_msg _ hh hp hi

open Classical in
theorem relayIf_eq (m : Message N) (a b : List Obj) :
    (if ∀ x, m ≠ .observation x then a else b) = if isObs m then b else a := by
  cases m <;> simp [isObs]

theorem ingest_ac {S : Sym} (hS : S.Ok) (rc : List (Family.ReleaseCheck N)) {o : Obj}
    {m : Message spH.n} (hn : o ∉ S.seen) (hf : ¬ futC S o) (hm : o.msg = .data (.ac m))
    (ha : Wire.authentic o m) (ds : List (Wire.Item N × Nat)) :
    Family.ingest (S.loc rc) o ds = (acMsgS S o m).loc rc := by
  have hf' : ¬ Family.futureSlot (S.loc rc) o := fun h => hf ((futureSlot_iff S rc o).1 h)
  unfold Family.ingest
  have hmd : ¬ Family.missingDependency (S.loc rc) o := by
    rintro ⟨i, hi, -⟩; rw [hm] at hi; cases hi
  rw [ite_eq_right (mt (forwarding_iff o).1 (by rw [hm]; exact Bool.false_ne_true)),
    ite_eq_right (show o ∉ (S.loc rc).seen from hn), ite_eq_right hf', ite_eq_right hmd]
  dsimp only
  split
  · rename_i m' hm'
    rw [hm] at hm'
    cases hm'
    rw [ite_eq_left ha]
    unfold Goldilocks.Node.onMessage Goldilocks.Node.acCall
    dsimp only
    erw [step_message (S.loc rc) hS.rooted (hS.eloc rc)]
    erw [relayIf_eq]
    erw [publish_ac,
      transition_ac {seeS S o with relay := if isObs m then S.relay else o :: S.relay} rc _ _ _ _]
    rfl
  all_goals first
    | (rename_i a ha'; rw [hm] at ha'; cases ha'; done)
    | (rename_i ha'; rw [hm] at ha'; cases ha'
       first | done | (exfalso; rename_i h1 h2; first | exact h1 _ rfl | exact h2 _ rfl))

theorem ingest_seen (S : Sym) (rc : List (Family.ReleaseCheck N)) {o : Obj} (h : o ∈ S.seen)
    (ds : List (Wire.Item N × Nat)) : Family.ingest (S.loc rc) o ds = S.loc rc := by
  unfold Family.ingest
  by_cases hw : Wire.Forwarding o
  · exact ite_eq_left hw
  rw [ite_eq_right hw]
  exact ite_eq_left (show o ∈ (S.loc rc).seen from h)

theorem ingest_fwd (S : Sym) (rc : List (Family.ReleaseCheck N)) {o : Obj}
    (hw : Wire.Forwarding o) (ds : List (Wire.Item N × Nat)) :
    Family.ingest (S.loc rc) o ds = S.loc rc := by
  unfold Family.ingest
  exact ite_eq_left hw

theorem ingest_relay (S : Sym) (rc : List (Family.ReleaseCheck N)) {o : Obj}
    (hw : fwdB o.msg = false) (hn : o ∉ S.seen) {b : Wire.Body N} (hm : o.msg = .data b)
    (hac : ∀ m, b ≠ .ac m) (hfg : ∀ a, b ≠ .fg a) (ds : List (Wire.Item N × Nat)) :
    Family.ingest (S.loc rc) o ds = (seeS S o).loc rc := by
  have hf' : ¬ Family.futureSlot (S.loc rc) o := not_future_of
    (fun v h => by rw [hm] at h; cases h; exact hac _ rfl)
    (fun v h => by rw [hm] at h; cases h; exact hac _ rfl)
    (fun i h => by rw [hm] at h; cases h)
  unfold Family.ingest
  have hmd : ¬ Family.missingDependency (S.loc rc) o := by
    rintro ⟨i, hi, -⟩; rw [hm] at hi; cases hi
  rw [ite_eq_right (mt (forwarding_iff o).1 (by rw [hw]; exact Bool.false_ne_true)),
    ite_eq_right (show o ∉ (S.loc rc).seen from hn), ite_eq_right hf', ite_eq_right hmd]
  dsimp only
  split
  · rename_i m' hm'; rw [hm] at hm'; cases hm'; exact absurd rfl (hac m')
  · rename_i a hm'; rw [hm] at hm'; cases hm'; exact absurd rfl (hfg a)
  · rfl
  · rename_i i hm'; rw [hm] at hm'; cases hm'

/-- The store after an attestation has the same frame. -/
theorem toFrame_onAttestation (st : StoreH) (a : FG.Att N) :
    (st.onAttestation a).toFrame = st.toFrame := by
  unfold Store.onAttestation
  split <;> rfl

/-- Admission of a well-formed FG attestation carried by a new object. -/
noncomputable def fgAttS (S : Sym) (o : Obj) (a : FG.Att N) : Sym :=
  {relayS (seeS S o) o with fg := S.fg.onAttestation a}

theorem Sym.Ok.fgAtt {S : Sym} (h : S.Ok) (o : Obj) (a : FG.Att N) : (fgAttS S o a).Ok := by
  change FrameOk (S.fg.onAttestation a) S.c S.F S.hr S.cc S.fi
  unfold Store.onAttestation
  split
  · exact h
  · exact ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩

theorem ingest_fg (S : Sym) (rc : List (Family.ReleaseCheck N)) {o : Obj} {a : FG.Att N}
    (hn : o ∉ S.seen) (hm : o.msg = .data (.fg a)) (ha : o.auth = .signed a.val .fg)
    (hw : a.WellFormed) (ds : List (Wire.Item N × Nat)) :
    Family.ingest (S.loc rc) o ds = (fgAttS S o a).loc rc := by
  have hf' : ¬ Family.futureSlot (S.loc rc) o := not_future_of
    (fun v h => by rw [hm] at h; cases h) (fun v h => by rw [hm] at h; cases h)
    (fun i h => by rw [hm] at h; cases h)
  unfold Family.ingest
  have hmd : ¬ Family.missingDependency (S.loc rc) o := by
    rintro ⟨i, hi, -⟩; rw [hm] at hi; cases hi
  rw [ite_eq_right (mt (forwarding_iff o).1 (by rw [hm]; exact Bool.false_ne_true)),
    ite_eq_right (show o ∉ (S.loc rc).seen from hn), ite_eq_right hf', ite_eq_right hmd]
  dsimp only
  split
  all_goals first
    | (rename_i a' ha'; rw [hm] at ha'; cases ha'
       rw [ite_eq_left ⟨ha, hw⟩]
       unfold Family.transition Goldilocks.Node.onAttestation
       simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
       rfl)
    | (rename_i a' ha'; rw [hm] at ha'; cases ha'; done)
    | (rename_i ha'; rw [hm] at ha'; cases ha'
       first | done | (exfalso; rename_i h1 h2; first | exact h1 _ rfl | exact h2 _ rfl))

/-! ## Retry and process -/

theorem retry_nil (k : Nat) (L : Loc) (h : L.pending = []) : Family.retry k L = L := by
  cases k with
  | zero => rfl
  | succ k => unfold Family.retry; rw [h]; rfl

theorem loc_pending (S : Sym) (rc : List (Family.ReleaseCheck N)) : (S.loc rc).pending = [] := rfl

theorem releaseS_none {S : Sym} (h : releaseChosen S = none) : releaseS S = S := by
  unfold releaseS; rw [h]

theorem Sym.Ok.release {S : Sym} (h : S.Ok) : (releaseS S).Ok := by
  unfold releaseS; split
  · exact h
  · exact h

/-- One part of a delivered object: ingest, then release, with nothing deferred. -/
theorem part_eq {S S' : Sym} (hS' : S'.Ok) (rc : List (Family.ReleaseCheck N)) (x : Obj)
    (ds : List (Wire.Item N × Nat)) (he : Family.ingest (S.loc rc) x ds = S'.loc rc) :
    (let v := Family.release (Family.ingest (S.loc rc) x ds)
     Family.retry v.pending.length v) = (releaseS S').loc (releaseChecksS S' ++ rc) := by
  dsimp only
  rw [he, release_eq hS', loc_pending, retry_nil _ _ (loc_pending _ _)]

/-- `k` copies of the same release checks. -/
def repChecks (k : Nat) (l : List (Family.ReleaseCheck N)) : List (Family.ReleaseCheck N) :=
  (List.replicate k l).flatten

/-! ## Parts, by structural recursion

`o.parts` lists the carried tree unshared. Every honest object carries what its sender has seen,
so that list grows exponentially along a run (a slot-4 proposal of HK carries 32 objects and has
317347 parts). These recursions follow the tree instead: the kernel evaluates them once per shared
subtree, so the kit evaluates them in place of any read of `o.parts`. -/

mutual
/-- Some part of an object passes `p`. -/
def anyPart (p : Obj → Bool) : Obj → Bool
  | .mk a m cs => p (.mk a m cs) || anyParts p cs

/-- Some part of an object of a carried list passes `p`. -/
def anyParts (p : Obj → Bool) : List Obj → Bool
  | [] => false
  | c :: cs => anyPart p c || anyParts p cs
end

mutual
/-- The number of parts of an object. -/
def cntPart : Obj → Nat
  | .mk _ _ cs => cntParts cs + 1

/-- The number of parts of the objects of a carried list. -/
def cntParts : List Obj → Nat
  | [] => 0
  | c :: cs => cntPart c + cntParts cs
end

mutual
theorem anyPart_iff (p : Obj → Bool) :
    ∀ o : Obj, anyPart p o = true ↔ ∃ x ∈ o.parts, p x = true
  | .mk a m cs => by
    rw [anyPart, Bool.or_eq_true, anyParts_iff p cs]
    change _ ↔ ∃ x ∈ Obj.mk a m cs :: Obj.parts.partsList cs, _
    simp only [List.mem_cons, exists_eq_or_imp]

theorem anyParts_iff (p : Obj → Bool) :
    ∀ cs : List Obj, anyParts p cs = true ↔ ∃ x ∈ Obj.parts.partsList cs, p x = true
  | [] => by simp [anyParts, Obj.parts.partsList]
  | c :: cs => by
    rw [anyParts, Bool.or_eq_true, anyPart_iff p c, anyParts_iff p cs]
    change _ ↔ ∃ x ∈ c.parts ++ Obj.parts.partsList cs, _
    simp only [List.mem_append, or_and_right, exists_or]
end

mutual
theorem cntPart_eq : ∀ o : Obj, cntPart o = o.parts.length
  | .mk a m cs => by
    rw [cntPart, cntParts_eq cs]
    rfl

theorem cntParts_eq : ∀ cs : List Obj, cntParts cs = (Obj.parts.partsList cs).length
  | [] => rfl
  | c :: cs => by
    rw [cntParts, cntPart_eq c, cntParts_eq cs]
    exact (List.length_append ..).symm
end

/-- Already seen parts change only the release-check log. -/
theorem fold_seen {S : Sym} (hS : S.Ok) (hr : releaseChosen S = none)
    (ds : List (Wire.Item N × Nat)) : ∀ (xs : List Obj) (rc : List (Family.ReleaseCheck N)),
      (∀ x ∈ xs, x ∈ S.seen) →
      xs.foldl (fun u x => let v := Family.release (Family.ingest u x ds)
        Family.retry v.pending.length v) (S.loc rc) =
        S.loc (repChecks xs.length (releaseChecksS S) ++ rc) := by
  intro xs
  induction xs with
  | nil => intro rc _; rfl
  | cons x xs ih =>
    intro rc hx
    rw [List.foldl_cons, part_eq hS rc x ds (ingest_seen S rc (hx x List.mem_cons_self) ds),
      releaseS_none hr, ih _ (fun y hy => hx y (List.mem_cons_of_mem _ hy))]
    simp only [repChecks, List.length_cons, List.replicate_succ', List.flatten_append,
      List.flatten_singleton, List.append_assoc]

/-- The delivery of an object whose carried parts were all seen before. -/
theorem process_eq {S S' : Sym} (hS : S.Ok) (hS' : S'.Ok) (hr : releaseChosen S = none)
    (rc : List (Family.ReleaseCheck N)) (a : Model.Auth N Role)
    (m : Model.Msg (Wire.Item N) (Wire.Body N)) (cs : List Obj) (ds : List (Wire.Item N × Nat))
    (hNote : Family.noteProposals (S.loc rc) ((.mk a m cs : Obj).parts) ds = S.loc rc)
    (hseen : ∀ x ∈ Model.Obj.parts.partsList cs, x ∈ S.seen)
    (he : Family.ingest (S.loc (repChecks (Model.Obj.parts.partsList cs).length
      (releaseChecksS S) ++ rc)) (.mk a m cs) ds =
      S'.loc (repChecks (Model.Obj.parts.partsList cs).length (releaseChecksS S) ++ rc)) :
    Family.process (S.loc rc) (.mk a m cs) ds = (releaseS S').loc (releaseChecksS S' ++
      repChecks (Model.Obj.parts.partsList cs).length (releaseChecksS S) ++ rc) := by
  unfold Family.process
  rw [hNote, Model.Obj.parts, List.reverse_cons, List.foldl_append,
    fold_seen hS hr ds _ rc (fun x hx => hseen x (List.mem_reverse.1 hx)), List.length_reverse,
    List.foldl_cons, List.foldl_nil, part_eq hS' _ _ ds he, List.append_assoc]

end Consensus.EpbsGoldilocks.Healthy

end
