module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.MsgPublish

public section

/-! # Every honest send or admission is released, signed, in its event

What a node's handlers owe for a send or admission of a networked message (`Owes`: an own
outbox candidate or a forward) is drained by a later duty of the same event and released as an
object signed by the node's key that says the message or carries an object saying it (`Pub`).
An obligation still queued at the end of the event would contradict the empty outbox of every
event cut. -/

namespace Consensus.EpbsGoldilocks.CallLog

open Family Wire

variable {ep : EpbsParams} {V : Type} [Fintype V] {E : Env V}
  (ρ : Model.Run (epbsFamily ep) E) (y : V)

/-- `m` is published in `R`: an object of `R` signed by the node's key, not an FG attestation,
says `m` authentically or carries an object that does. -/
def Pub (R : List (Model.protoOf (epbsFamily ep) E).Object) (m : Message (Model.pubOf E).n) :
    Prop :=
  ∃ O ∈ R, O.signer? = some (ρ.ownKey y) ∧ (∀ a, O.msg ≠ .data (.fg a)) ∧
    ∃ o, (o ∈ O.carried ∨ o = O) ∧ o.msg = .data (.ac m) ∧ authentic o m

theorem pub_iff (R : List (Model.protoOf (epbsFamily ep) E).Object)
    (m : Message (Model.pubOf E).n) : Pub ρ y R m ↔
      ∃ O ∈ R, O.signer? = some (ρ.ownKey y) ∧ (∀ a, O.msg ≠ .data (.fg a)) ∧
        ∃ o, (o ∈ O.carried ∨ o = O) ∧ o.msg = .data (.ac m) ∧ authentic o m := Iff.rfl

variable {ρ y} in
theorem Pub.mono {R R' : List (Model.protoOf (epbsFamily ep) E).Object}
    {m : Message (Model.pubOf E).n} (h : Pub ρ y R m) (hR : R ⊆ R') : Pub ρ y R' m :=
  let ⟨O, hO, rest⟩ := (pub_iff ρ y R m).mp h; (pub_iff ρ y R' m).mpr ⟨O, hR hO, rest⟩

/-- `m` is published in `R`, or still queued as an own outbox candidate of the node. -/
def Track (R : List (Model.protoOf (epbsFamily ep) E).Object) (nd : EngineNode ep E)
    (m : Message (Model.pubOf E).n) : Prop :=
  Pub ρ y R m ∨ OutOK nd.seen m nd.st

theorem track_iff (R : List (Model.protoOf (epbsFamily ep) E).Object) (nd : EngineNode ep E)
    (m : Message (Model.pubOf E).n) :
    Track ρ y R nd m ↔ Pub ρ y R m ∨ OutOK nd.seen m nd.st := Iff.rfl

/-- The node inside an event: what it holds lies in its engine log, it has its own key, its role
flags are its seats, and it holds the local-duty role. -/
def EI (nd : EngineNode ep E) : Prop :=
  MI nd.seen nd.st ∧ nd.st.key = ρ.ownKey y ∧
    (∀ s, nd.st.node.ac.mayHead s = true → ρ.ownKey y ∈ ρ.sel (.c1 s)) ∧
    (∀ s, nd.st.node.ac.mayPtc s = true → ρ.ownKey y ∈ ρ.sel (.ptc s)) ∧
    ρ.ownKey y ∈ ρ.sel .localDuty

theorem eI_iff (nd : EngineNode ep E) : EI ρ y nd ↔
    MI nd.seen nd.st ∧ nd.st.key = ρ.ownKey y ∧
      (∀ s, nd.st.node.ac.mayHead s = true → ρ.ownKey y ∈ ρ.sel (.c1 s)) ∧
      (∀ s, nd.st.node.ac.mayPtc s = true → ρ.ownKey y ∈ ρ.sel (.ptc s)) ∧
      ρ.ownKey y ∈ ρ.sel .localDuty := Iff.rfl

variable {ρ y}

/-- The invariant moves to a state with the same key and role flags. -/
theorem EI.keep {nd nd' : EngineNode ep E} (h : EI ρ y nd) (hm : MI nd'.seen nd'.st)
    (hgk : nd'.st.key = nd.st.key) (hro : roles nd'.st = roles nd.st) : EI ρ y nd' := by
  obtain ⟨-, hk, hh, hp, hl⟩ := (eI_iff ρ y nd).mp h
  replace hro := (roles_eq (nd'.st : Local ep (Model.pubOf E))).symm.trans
    (hro.trans (roles_eq (nd.st : Local ep (Model.pubOf E))))
  refine (eI_iff ρ y nd').mpr ⟨hm, hgk.trans hk, fun s hs => hh s
    ((congrFun (congrArg Prod.fst hro) s).symm.trans hs), fun s hs => hp s
    ((congrFun (congrArg Prod.snd hro) s).symm.trans hs), hl⟩

/-- The invariant moves along a grown state with more seen objects. -/
theorem EI.grows {nd nd' : EngineNode ep E} (h : EI ρ y nd) (hm : MI nd'.seen nd'.st)
    (hg : Grows nd.st nd'.st) : EI ρ y nd' :=
  h.keep hm ((grows_iff _ _).mp hg).2.2.1 ((grows_iff _ _).mp hg).2.2.2

/-- A candidate whose carried objects are parts of the seen objects is released. -/
theorem mem_releaseAll (k) {c : (Model.protoOf (epbsFamily ep) E).Object} :
    ∀ (cs : List (Model.protoOf (epbsFamily ep) E).Object) (nd : EngineNode ep E), c ∈ cs →
      (∀ z ∈ c.carried, InCl nd.seen z) →
      c ∈ (Model.releaseAll _ ρ.hash k nd cs).2 := by
  intro cs
  induction cs with
  | nil => intro _ h; cases h
  | cons c' cs ih =>
    intro nd hc hcl
    unfold Model.releaseAll
    split
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ hc fun z hz =>
          (hcl z hz).mono (List.subset_append_left _ _))
    · rename_i hb
      rcases List.mem_cons.mp hc with rfl | hc
      · refine absurd ?_ hb
        rw [Bool.and_eq_true]
        refine ⟨?_, rfl⟩
        unfold Model.releasable
        rw [List.all_eq_true]
        intro z hz
        obtain ⟨w, hw, hwz⟩ := inCl_iff.mp (hcl z hz)
        exact decide_eq_true (List.mem_flatMap.mpr ⟨w, hw, hwz⟩)
      · exact ih nd hc hcl

/-- **Releasing candidates** keeps the invariant, and every networked message a record's call
emits or newly holds is published, or queued as an own outbox candidate. -/
theorem releaseAllLog_pub (d : Option Duty) {m : Message (Model.pubOf E).n} (hn : Networked m) :
    ∀ (cs : List (Model.protoOf (epbsFamily ep) E).Object) (nd : EngineNode ep E), EI ρ y nd →
      (∀ c ∈ cs, ∀ m', c.msg = .data (.ac m') → c.signer? = some (ρ.ownKey y)) →
      EI ρ y (releaseAllLog ρ y d nd cs).1.1 ∧
        (releaseAllLog ρ y d nd cs).1.1.seen = nd.seen ++ (releaseAllLog ρ y d nd cs).1.2 ∧
        Grows nd.st (releaseAllLog ρ y d nd cs).1.1.st ∧
        ∀ e ∈ (releaseAllLog ρ y d nd cs).2, EmitAdmit e m →
          Track ρ y (releaseAllLog ρ y d nd cs).1.2 (releaseAllLog ρ y d nd cs).1.1 m := by
  intro cs
  induction cs with
  | nil =>
    intro nd h _
    exact ⟨h, (List.append_nil _).symm, Grows.refl _, fun e he => by cases he⟩
  | cons c cs ih =>
    intro nd h hcs
    unfold releaseAllLog
    dsimp only
    by_cases hb : (Model.releasable nd.seen c &&
      (Model.protoOf (epbsFamily ep) E).dependencies.ready (Model.closure nd.seen) c) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
      set S := nd.seen ++ ([c] : List (Model.protoOf (epbsFamily ep) E).Object)
      have hS : MI S nd.st := ((eI_iff ρ y nd).mp h).1.mono (List.subset_append_left _ _)
      have hcS : InCl S c := InCl.of_mem (List.mem_append_right _ List.mem_cons_self)
      obtain ⟨ha1, ha2, ha3⟩ := recordOwnLog_pub (S := S) nd.st c
        (Model.digests (P := Model.protoOf (epbsFamily ep) E) ρ.hash c) d hS hcS
      have h' : EI ρ y ⟨(recordOwnLog nd.st c _ d).1, S⟩ := h.grows ha1 ha2
      obtain ⟨i1, i2, i3, i4⟩ := ih _ h' fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')
      dsimp only at i1 i2 i3 i4 ⊢
      refine ⟨i1, by rw [i2, List.append_assoc]; rfl, ha2.trans i3, fun e he hea => ?_⟩
      rcases List.mem_append.mp he with he | he
      · rcases ha3 e he m hn hea with hO | ⟨hm, hau⟩
        · refine Or.inr ((hO.grows i3).mono ?_)
          rw [i2]; exact List.subset_append_left _ _
        · exact Or.inl ((pub_iff ρ y _ m).mpr ⟨c, List.mem_cons_self, hcs c List.mem_cons_self m hm,
            fun a ha => (by have h2 := ha.symm.trans hm; cases h2), c, Or.inr rfl, hm, hau⟩)
      · exact (i4 e he hea).imp (fun hp => hp.mono (List.subset_cons_self _ _)) id
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
      exact ih nd h fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')

variable (ρ y) in
/-- Every signed candidate is signed by the node's key. -/
theorem signedCandidate_signer (d : Duty) (cands) :
    ∀ c ∈ ρ.signedCandidate y d cands, c.signer? = some (ρ.ownKey y) := by
  intro c hc
  unfold Model.Run.signedCandidate at hc
  split at hc
  · obtain ⟨x, -, hx⟩ := List.mem_filterMap.mp hc
    dsimp only at hx
    split at hx
    · cases hx; rfl
    · cases hx
  · cases hc

variable (ρ y) in
/-- A candidate of a selected duty, of a selected role, is signed. -/
theorem mem_signedCandidate (d : Duty) (cands) {c} (hc : c ∈ cands)
    (hd : ρ.ownKey y ∈ ρ.sel ((Model.protoOf (epbsFamily ep) E).role d))
    (hr : ρ.ownKey y ∈ ρ.sel ((Model.protoOf (epbsFamily ep) E).candidateRole d c.1)) :
    Model.Obj.mk (.signed (ρ.ownKey y) ((Model.protoOf (epbsFamily ep) E).candidateRole d c.1))
      c.1 c.2 ∈ ρ.signedCandidate y d cands := by
  unfold Model.Run.signedCandidate
  rw [ite_eq_left_of_eq_true _ _ (eq_true hd)]
  refine List.mem_filterMap.mpr ⟨c, hc, ?_⟩
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hr)]

/-- **A drained obligation is published** by the duty's release of its signed candidates. -/
theorem drained_pub (d : Duty) (nd : EngineNode ep E) (h : EI ρ y nd) {U : Local ep _}
    (hg : Grows nd.st U) {m : Message (Model.pubOf E).n}
    (hd : ρ.ownKey y ∈ ρ.sel ((Model.protoOf (epbsFamily ep) E).role d))
    (ho : OutOK nd.seen m U ∨ FwdOK nd.seen m U) (nd' : EngineNode ep E)
    (hs : nd'.seen = nd.seen) (dd : Option Duty) :
    Pub ρ y (releaseAllLog ρ y dd nd' (ρ.signedCandidate y d
      (U.outbox ++ U.forwards.map forwardCandidate))).1.2 m := by
  obtain ⟨-, hk, hh, hp, hl⟩ := (eI_iff ρ y nd).mp h
  obtain ⟨-, -, hgk, hro⟩ := (grows_iff _ _).mp hg
  have hro' := (roles_eq U).symm.trans (hro.trans (roles_eq (nd.st : Local ep _)))
  have hkU : U.key = ρ.ownKey y := hgk.trans hk
  rw [releaseAllLog_state]
  rcases ho with ho | ho
  · obtain ⟨⟨ps, hps, hcl⟩, hr⟩ := (outOK_iff _ _ _).mp ho
    have hmem := List.mem_append_left (U.forwards.map forwardCandidate) hps
    have hrole : ρ.ownKey y ∈ ρ.sel (msgRole m) := by
      rcases hr with ⟨a, rfl, -, hm⟩ | ⟨b, rfl, -, hm⟩
      · exact hh a.slot ((congrFun (congrArg Prod.fst hro') a.slot).symm.trans hm)
      · exact hp b.slot ((congrFun (congrArg Prod.snd hro') b.slot).symm.trans hm)
    have hO := mem_signedCandidate ρ y d _ hmem hd hrole
    refine (pub_iff ρ y _ m).mpr ⟨_, mem_releaseAll (ρ := ρ) _ _ nd' hO (fun z hz => by
      rw [hs]; exact hcl z hz), rfl, fun a ha => (by cases ha), _, Or.inr rfl, rfl, ?_⟩
    rcases hr with ⟨a, rfl, ha, -⟩ | ⟨b, rfl, hb, -⟩
    · change Model.Auth.signed _ _ = _; rw [← hkU, ha]; rfl
    · change Model.Auth.signed _ _ = _; rw [← hkU, hb]; rfl
  · obtain ⟨f, hf, hfm, hcl, z, hz, hzm, hza⟩ := (fwdOK_iff _ _ _).mp ho
    have hmem := List.mem_append_right U.outbox (List.mem_map_of_mem (f := forwardCandidate) hf)
    obtain ⟨t, fm, cs⟩ := f
    simp only at hfm hcl hz
    subst hfm
    have hO := mem_signedCandidate ρ y d _ hmem hd hl
    refine (pub_iff ρ y _ m).mpr ⟨_, mem_releaseAll (ρ := ρ) _ _ nd' hO (fun w hw => by
      rw [hs]; exact hcl w hw), rfl, fun a ha => (by cases ha), z, Or.inl hz, hzm, hza⟩

/-- **A duty step** keeps the invariant, publishes every obligation queued before it if it
drains, and publishes or queues every networked message its calls emit or newly hold. -/
theorem dutyStepLog_pub (d : Duty) {m : Message (Model.pubOf E).n} (hn : Networked m)
    (nd : EngineNode ep E) (h : EI ρ y nd) :
    EI ρ y (dutyStepLog ρ y nd d).1.1 ∧
      (dutyStepLog ρ y nd d).1.1.seen = nd.seen ++ (dutyStepLog ρ y nd d).1.2 ∧
      (OutOK nd.seen m nd.st →
        Track ρ y (dutyStepLog ρ y nd d).1.2 (dutyStepLog ρ y nd d).1.1 m) ∧
      ∀ e ∈ (dutyStepLog ρ y nd d).2, EmitAdmit e m →
        Track ρ y (dutyStepLog ρ y nd d).1.2 (dutyStepLog ρ y nd d).1.1 m := by
  unfold dutyStepLog
  dsimp only
  by_cases hd : ρ.ownKey y ∈ ρ.sel ((Model.protoOf (epbsFamily ep) E).role d)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hd)]
    obtain ⟨hMI, hcase⟩ := actLog_pub (S := nd.seen) (nd.st : Local ep _) d
      ((eI_iff ρ y nd).mp h).1
    have hsig := signedCandidate_signer ρ y d (actLog (nd.st : Local ep _) d).1.2
    rcases hcase with ⟨hg, hq⟩ | ⟨U, hU, hg, hdr, hob⟩
    · have h1 : EI ρ y ⟨(actLog (nd.st : Local ep _) d).1.1, nd.seen⟩ := h.grows hMI hg
      obtain ⟨i1, i2, i3, i4⟩ := releaseAllLog_pub (ρ := ρ) (y := y) (some d) hn _ _ h1
        fun c hc _ _ => hsig c hc
      refine ⟨i1, i2, fun hO => Or.inr ((hO.grows (hg.trans i3)).mono ?_), fun e he hea => ?_⟩
      · rw [i2]; exact List.subset_append_left _ _
      · rcases List.mem_append.mp he with he | he
        · exact absurd hea (hq e he m)
        · exact i4 e he hea
    · have hdr' := (drains_iff _ _).mp hdr
      have h1 : EI ρ y ⟨(actLog (nd.st : Local ep _) d).1.1, nd.seen⟩ := by
        refine h.keep hMI ?_ ?_
        · rw [hdr']; exact ((grows_iff _ _).mp hg).2.2.1
        · rw [hdr']
          exact (roles_eq _).trans ((roles_eq U).symm.trans ((grows_iff _ _).mp hg).2.2.2)
      obtain ⟨i1, i2, -, i4⟩ := releaseAllLog_pub (ρ := ρ) (y := y) (some d) hn _ _ h1
        fun c hc _ _ => hsig c hc
      have hpub : OutOK nd.seen m U ∨ FwdOK nd.seen m U →
          Pub ρ y (releaseAllLog ρ y (some d) ⟨(actLog (nd.st : Local ep _) d).1.1, nd.seen⟩
            (ρ.signedCandidate y d (actLog (nd.st : Local ep _) d).1.2)).1.2 m := by
        intro ho
        rw [show (actLog (nd.st : Local ep _) d).1.2 =
          U.outbox ++ U.forwards.map forwardCandidate by rw [hdr']]
        exact drained_pub d nd h hg hd ho ⟨(actLog (nd.st : Local ep _) d).1.1, nd.seen⟩ rfl
          (some d)
      refine ⟨i1, i2, fun hO => Or.inl (hpub (Or.inl (hO.grows hg))), fun e he hea => ?_⟩
      rcases List.mem_append.mp he with he | he
      · exact Or.inl (hpub ((owes_iff _ _ _).mp (hob e he) m hn hea))
      · exact i4 e he hea
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hd)]
    exact ⟨h, (List.append_nil _).symm, fun hO => Or.inr hO, fun e he => by cases he⟩

/-- Published or queued stays so along a later step that publishes what was queued. -/
theorem Track.step {R R' : List (Model.protoOf (epbsFamily ep) E).Object}
    {nd nd' : EngineNode ep E} {m : Message (Model.pubOf E).n} (h : Track ρ y R nd m)
    (hs : OutOK nd.seen m nd.st → Track ρ y R' nd' m) : Track ρ y (R ++ R') nd' m := by
  rcases (track_iff ρ y R nd m).mp h with hp | hO
  · exact (track_iff ρ y _ _ m).mpr (Or.inl (hp.mono (List.subset_append_left _ _)))
  · rcases (track_iff ρ y R' nd' m).mp (hs hO) with hp | hO'
    · exact (track_iff ρ y _ _ m).mpr (Or.inl (hp.mono (List.subset_append_right _ _)))
    · exact (track_iff ρ y _ _ m).mpr (Or.inr hO')

/-- **A run of duties** keeps the invariant, and what was published or queued before it, or by
a call of it, is published or still queued after it. -/
theorem runDutiesLog_pub {m : Message (Model.pubOf E).n} (hn : Networked m)
    (base : List (Model.protoOf (epbsFamily ep) E).Object) (Φ : Prop) (nd0 : EngineNode ep E)
    (ds : List Duty) :
    ∀ (acc : (EngineNode ep E × List (Model.protoOf (epbsFamily ep) E).Object) ×
        List (LogEntry (params nd0.st))),
      EI ρ y acc.1.1 → acc.1.1.seen = base ++ acc.1.2 → (Φ → Track ρ y acc.1.2 acc.1.1 m) →
      (∀ e ∈ acc.2, EmitAdmit e m → Track ρ y acc.1.2 acc.1.1 m) →
      let res := ds.foldl (fun (r : (EngineNode ep E ×
          List (Model.protoOf (epbsFamily ep) E).Object) × List (LogEntry (params nd0.st))) d =>
        let u := (fun (r : EngineNode ep E × List (Model.protoOf (epbsFamily ep) E).Object) d =>
          let u := dutyStepLog ρ y r.1 d
          ((u.1.1, r.2 ++ u.1.2), u.2)) r.1 d
        (u.1, r.2 ++ u.2)) acc
      EI ρ y res.1.1 ∧ res.1.1.seen = base ++ res.1.2 ∧ (Φ → Track ρ y res.1.2 res.1.1 m) ∧
        ∀ e ∈ res.2, EmitAdmit e m → Track ρ y res.1.2 res.1.1 m := by
  induction ds with
  | nil => intro acc h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
  | cons d ds ih =>
    intro acc h1 h2 h3 h4
    obtain ⟨i1, i2, i3, i4⟩ := dutyStepLog_pub (ρ := ρ) (y := y) d hn acc.1.1 h1
    refine ih _ i1 (by rw [i2, h2, List.append_assoc]) (fun hΦ => (h3 hΦ).step i3)
      (fun e he hea => ?_)
    rcases List.mem_append.mp he with he | he
    · exact (h4 e he hea).step i3
    · rcases (track_iff ρ y _ _ m).mp (i4 e he hea) with hp | hO
      · exact (track_iff ρ y _ _ m).mpr (Or.inl (hp.mono (List.subset_append_right _ _)))
      · exact (track_iff ρ y _ _ m).mpr (Or.inr hO)

/-- Gossip candidates say no AC message. -/
theorem gossip_not_ac (st : Local ep (Model.pubOf E)) (t : Time) :
    ∀ c ∈ Model.gossipCandidates (Model.protoOf (epbsFamily ep) E) st t, ∀ m',
      c.msg ≠ .data (.ac m') := by
  intro c hc m' hm
  obtain ⟨mc, hmc, rfl⟩ := List.mem_map.mp hc
  change mc ∈ (if st.relay.isEmpty then [] else [(.data .forwarded, st.relay)]) at hmc
  split at hmc
  · cases hmc
  · obtain rfl := List.mem_singleton.mp hmc
    cases hm

/-- **Duties, then gossip**: every networked message a call of them emits or newly holds is
published, or still queued, at the end. -/
theorem dutiesGossip_pub {m : Message (Model.pubOf E).n} (hn : Networked m)
    (start : EngineNode ep E) (h : EI ρ y start) (ds : List Duty) (t : Time) :
    ∀ e ∈ (runDutiesLog ρ y start ds).2 ++ (releaseAllLog ρ y none (runDutiesLog ρ y start ds).1.1
        (Model.gossipCandidates _ (runDutiesLog ρ y start ds).1.1.st t)).2, EmitAdmit e m →
      Track ρ y ((runDutiesLog ρ y start ds).1.2 ++ (releaseAllLog ρ y none
        (runDutiesLog ρ y start ds).1.1
        (Model.gossipCandidates _ (runDutiesLog ρ y start ds).1.1.st t)).1.2)
        (releaseAllLog ρ y none (runDutiesLog ρ y start ds).1.1
          (Model.gossipCandidates _ (runDutiesLog ρ y start ds).1.1.st t)).1.1 m := by
  obtain ⟨r1, -, -, r4⟩ := runDutiesLog_pub (ρ := ρ) (y := y) hn start.seen False start ds
    ((start, []), []) h (List.append_nil _).symm (fun h => h.elim) (fun e he => by cases he)
  have r1' : EI ρ y (runDutiesLog ρ y start ds).1.1 := r1
  obtain ⟨-, i2, i3, g4⟩ := releaseAllLog_pub (ρ := ρ) (y := y) none hn _ _ r1'
    fun c hc m' hm => absurd hm (gossip_not_ac _ t c hc m')
  intro e he hea
  rcases List.mem_append.mp he with he | he
  · refine Track.step (r4 e he hea) fun hO => ?_
    exact (track_iff ρ y _ _ m).mpr (Or.inr ((hO.grows i3).mono (by
      rw [i2]; exact List.subset_append_left _ _)))
  · rcases (track_iff ρ y _ _ m).mp (g4 e he hea) with hp | hO
    · exact (track_iff ρ y _ _ m).mpr (Or.inl (hp.mono (List.subset_append_right _ _)))
    · exact (track_iff ρ y _ _ m).mpr (Or.inr hO)

/-- **A tick** publishes, or leaves queued, every networked message its calls emit or newly
hold. -/
theorem tickLog_pub {m : Message (Model.pubOf E).n} (hn : Networked m) (nd : EngineNode ep E)
    (t : Time) (h : EI ρ y ⟨(Model.protoOf (epbsFamily ep) E).clock nd.st t
      (Model.mempool ρ.inbox y t), nd.seen⟩) :
    ∀ e ∈ (tickLog ρ nd y t).2, EmitAdmit e m →
      Track ρ y (tickLog ρ nd y t).1.2 (tickLog ρ nd y t).1.1 m := by
  unfold tickLog
  dsimp only
  split
  · exact dutiesGossip_pub hn _ h _ t
  · intro e he; cases he

/-- **A delivery** publishes, or leaves queued, every networked message its calls emit or newly
hold. -/
theorem deliverLog_pub {m : Message (Model.pubOf E).n} (hn : Networked m) (nd : EngineNode ep E)
    (o : (Model.protoOf (epbsFamily ep) E).Object) (t : Time)
    (h : EI ρ y ⟨(Model.protoOf (epbsFamily ep) E).process nd.st o
      (Model.digests (P := Model.protoOf (epbsFamily ep) E) ρ.hash o), nd.seen ++ [o]⟩) :
    ∀ e ∈ (deliverLog ρ nd y o t).2, EmitAdmit e m →
      Track ρ y (deliverLog ρ nd y o t).1.2 (deliverLog ρ nd y o t).1.1 m :=
  dutiesGossip_pub hn _ h _ t

end Consensus.EpbsGoldilocks.CallLog

end
