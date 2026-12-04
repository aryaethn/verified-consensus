module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Tallies

@[expose] public section

/-! # Healthy kit: ticks and deliveries without blocks

`tickN` and `deliverN` compute a node's engine step on a symbolic state, for a tick without a
proposal and for the delivery of an object that carries no new block (`tick_eq`, `deliver_eq`). -/

namespace Consensus.EpbsGoldilocks.Healthy

variable {hz : Nat}

open Goldilocks Model

/-- A symbolic engine node: state, release checks and engine `seen` log. -/
structure Nd where
  S : Sym
  rc : List (Family.ReleaseCheck N)
  E : List PH.Object

noncomputable def Nd.nd (x : Nd) : Model.Node PH := x.S.nd x.rc x.E

/-- A consistent symbolic node: its frame data agree, its seen list is closed, every object it
has seen is a part of something the engine delivered or it released, and its outbox and relay
carry only seen objects. -/
structure Good (x : Nd) : Prop where
  ok : x.S.Ok
  closed : Closed x.S
  inE : ∀ y ∈ x.S.seen, y ∈ closure x.E
  out : OutOk x.S
  fr : FrS x.S

theorem closure_snoc (E : List PH.Object) (c : PH.Object) {y : PH.Object} :
    y ∈ closure (E ++ [c]) ↔ y ∈ closure E ∨ y ∈ c.parts := by
  unfold closure; simp [List.flatMap_append]

/-- Every candidate other than a signed forwarding wrapper carries only objects the node has seen.
A wrapper's carried objects are checked at its release (`ReleaseOk`). -/
def CarriedSeen (S : Sym) (cs : List PH.Object) : Prop :=
  ∀ c ∈ cs, fwdB c.msg = false → ∀ y ∈ c.carried, y ∈ S.seen

theorem fwdB_forwardCandidate (f : Family.Forward N) :
    fwdB (Family.forwardCandidate f).1 = true := by
  obtain ⟨t, _ | m, cs⟩ := f <;> rfl

/-- Recording an own forwarding wrapper leaves the seen list unchanged. -/
theorem recordOwnN_seen_fwd (S : Sym) {o : Obj} (hw : fwdB o.msg = true) :
    (recordOwnN S o).1.seen = S.seen := by
  rw [recordOwnN_seen, ingestN_fwd hw]; rfl

theorem recordOwnN_mono (S : Sym) (o : Obj) : ∀ y ∈ S.seen, y ∈ (recordOwnN S o).1.seen := by
  intro y hy; rw [recordOwnN_seen]; exact ingestN_seen_mono (noteProposalsS S [o]) o y hy

/-! ## Releasing own candidates -/

/-- Release own objects in order; each is recorded and appended to `seen`. The engine's guard
holds since everything they carry is seen (`releaseAll_eq`). -/
noncomputable def releaseAllN : Nd → List PH.Object → Nd × List PH.Object
  | x, [] => (x, [])
  | x, c :: cs =>
    let r := recordOwnN x.S c
    let y := releaseAllN ⟨r.1, r.2 ++ x.rc, x.E ++ [c]⟩ cs
    (y.1, c :: y.2)

/-- Every released candidate is ingested by `ingestN`, and a signed forwarding wrapper carries only
objects the node has seen or released. -/
def ReleaseOk : Nd → List PH.Object → Prop
  | _, [] => True
  | x, c :: cs => (!fwdB c.msg || c.carried.all fun y : Obj =>
      decide (y ∈ x.S.seen) || x.E.any fun e => @decide (e = y) (decObj e y)) = true ∧
      IngestOk (noteProposalsS x.S [c]) c ∧
      ReleaseOk ⟨(recordOwnN x.S c).1, (recordOwnN x.S c).2 ++ x.rc, x.E ++ [c]⟩ cs

noncomputable instance decReleaseOk : ∀ (x : Nd) (cs : List PH.Object), Decidable (ReleaseOk x cs)
  | _, [] => isTrue trivial
  | x, c :: cs => by
    unfold ReleaseOk
    haveI := decReleaseOk ⟨(recordOwnN x.S c).1, (recordOwnN x.S c).2 ++ x.rc, x.E ++ [c]⟩ cs
    infer_instance

theorem releaseAll_eq (k : Key pubH) : ∀ (cs : List PH.Object) (x : Nd), Good x →
    CarriedSeen x.S cs → ReleaseOk x cs →
    releaseAll PH hashH k x.nd cs = ((releaseAllN x cs).1.nd, (releaseAllN x cs).2) ∧
      Good (releaseAllN x cs).1 := by
  intro cs
  induction cs with
  | nil => intro x hx _ _; exact ⟨rfl, hx⟩
  | cons c cs ih =>
    intro x hx hcs hr
    simp only [Model.releaseAll, releaseAllN, ReleaseOk] at hr ⊢
    obtain ⟨hw, hr⟩ := hr
    have hrel : (releasable x.E c && PH.dependencies.ready (closure x.E) c) = true := by
      rw [show PH.dependencies.ready (closure x.E) c = true from rfl, Bool.and_true]
      unfold releasable
      refine List.all_eq_true.2 fun y hy => ?_
      have h1 : y ∈ closure x.E := by
        cases hc : fwdB c.msg
        · exact hx.inE y (hcs c List.mem_cons_self hc y hy)
        · rw [hc, Bool.not_true, Bool.false_or] at hw
          rcases Bool.or_eq_true_iff.1 (List.all_eq_true.1 hw y hy) with h | h
          · exact hx.inE y (of_decide_eq_true (p := (show Obj from y) ∈ x.S.seen) h)
          · obtain ⟨e, he, hey⟩ := List.any_eq_true.1 h
            obtain rfl : e = y := @of_decide_eq_true _ (decObj e y) hey
            unfold closure; exact List.mem_flatMap.2 ⟨e, he, self_mem_parts e⟩
      simpa using h1
    change (if (releasable x.E c && PH.dependencies.ready (closure x.E) c) = true then _ else _) = _
      ∧ _
    rw [ite_eq_left hrel]
    have hrec : PH.recordOwn (x.S.loc x.rc) c (digests (P := PH) hashH c) =
        (recordOwnN x.S c).1.loc ((recordOwnN x.S c).2 ++ x.rc) :=
      recordOwn_eq hx.ok x.rc c (digests (P := PH) hashH c) hr.1
        (digestsOk_of_mem (self_mem_parts c))
    change (let r := releaseAll PH hashH k ⟨PH.recordOwn (x.S.loc x.rc) c (digests hashH c),
      x.E ++ [c]⟩ cs; (r.1, c :: r.2)) = _ ∧ _
    rw [hrec]
    have hcl : Closed (recordOwnN x.S c).1 := by
      cases hc : fwdB c.msg
      · exact closed_recordOwn hx.closed hr.1 (hcs c List.mem_cons_self hc)
      · exact closed_of_seen (recordOwnN_seen_fwd x.S hc) hx.closed
    obtain ⟨h1, h2⟩ := ih ⟨(recordOwnN x.S c).1, (recordOwnN x.S c).2 ++ x.rc, x.E ++ [c]⟩
      ⟨hx.ok.recordOwnN c, hcl, fun y hy => by
        have hy' : y ∈ (ingestN (noteProposalsS x.S [c]) c).seen := (recordOwnN_seen x.S c) ▸ hy
        refine (closure_snoc x.E c).2 ?_
        rcases ingestN_seen_sub _ _ y hy' with rfl | hy'
        · exact Or.inr (self_mem_parts _)
        · exact Or.inl (hx.inE y hy'), hx.out.recordOwnN c, hx.fr.recordOwnN hx.ok c⟩
      (fun c' hc' hw' y hy => recordOwnN_mono x.S c y
        (hcs c' (List.mem_cons_of_mem _ hc') hw' y hy))
      hr.2
    exact ⟨by dsimp only; rw [show (⟨(recordOwnN x.S c).1.loc ((recordOwnN x.S c).2 ++ x.rc),
      x.E ++ [c]⟩ : Model.Node PH) = Nd.nd ⟨_, _, _⟩ from rfl, h1], h2⟩

/-! ## Duties -/

/-- `proposal_attestations` of a symbolic state: by slots when the head is on the held chain. -/
noncomputable def propAttsS (S : Sym) (H : Blk) : List (FG.Att N) :=
  if blkIn H S.cc then propAttsC S.fg S.cc H else S.fg.proposalAttestations H

theorem propAttsS_eq {S : Sym} (hS : S.Ok) (H : Blk) :
    propAttsS S H = S.fg.proposalAttestations H := by
  unfold propAttsS
  by_cases h : blkIn H S.cc
  · exact (ite_eq_left h).trans (propAtts_eq hS.store hS.chain h).symm
  · exact ite_eq_right h

/-- The item a proposer signs. -/
noncomputable def propItem (S : Sym) (s : Nat)
    (d : Goldilocks.DutyHead spH.n (List (FG.Att spH.n)) (Header spH.n)) (h : Header spH.n) :
    Wire.Item N :=
  ⟨Wire.parentRef epH.genesisRoot d.head.root, s, S.ac.input, propAttsS S d.head,
    {h with paymentEvidence := proposalEvidenceC spH (eraseState S.ac) S.c S.time}⟩

/-- The action of a duty: state, new release checks, candidates. -/
noncomputable def actN (S : Sym) : PH.Duty →
    Sym × List (Family.ReleaseCheck N) × List (Model.Msg PH.Item PH.Body × List PH.Object)
  | .tick t =>
    let r := tickC spH (eraseState S.ac) S.c S.F S.hr t S.key
    ({S with ac := r.1, outbox := [], forwards := []}, [], S.outbox ++ emitC S.seen r.2 ++
      (S.forwards ++ fwdC S.seen S.key S.time S.ac r.1 [] (r.2.map (·.msg)) none).map
        Family.forwardCandidate)
  | .receive t => ({S with time := t, outbox := [], forwards := []}, [],
      S.outbox ++ S.forwards.map Family.forwardCandidate)
  | .release => ({releaseS S with outbox := [], forwards := []}, releaseChecksS S,
      (releaseS S).outbox ++ (releaseS S).forwards.map Family.forwardCandidate)
  | .retry => ({S with outbox := [], forwards := []}, [],
      S.outbox ++ S.forwards.map Family.forwardCandidate)
  | .offer s => if epH.bidValue S.key.val ≤ epH.collateral S.key.val then
      ({S with offered := (bidOf S s, S.ac.input) :: S.offered}, [],
        [(.data (.ac (.bid (bidOf S s))), [])]) else (S, [], [])
  | .attest => match sourceC spH (eraseState S.ac) S.c S.F S.hr S.time with
    | none => ({S with ac := eraseState S.ac}, [], [])
    | some B => match S.fg.attest S.record S.key B with
      | none => ({S with ac := eraseState S.ac}, [], [])
      | some (a, record) => ({S with ac := eraseState S.ac, record}, [], [(.data (.fg a), [])])
  | .propose s =>
    let r := proposalC spH (eraseState S.ac) S.c S.F S.hr S.time
    match r.2 with
    | none => ({S with ac := r.1}, [], [])
    | some (d, h) => ({S with ac := r.1}, [], [(.item (propItem S s d h), signedOf S.seen)])

def NotPropose : PH.Duty → Prop
  | .propose _ => False
  | _ => True

instance (d : PH.Duty) : Decidable (NotPropose d) := by
  cases d <;> unfold NotPropose <;> infer_instance

/-- Whether a role is a proposer role. -/
def isProposer : Role → Bool
  | .proposer _ => true
  | _ => false

theorem ne_proposer {r : Role} (h : isProposer r = false) : ∀ s, r ≠ .proposer s := by
  intro s hr; rw [hr] at h; cases h

theorem act_propose {S : Sym} (hS : S.Ok) (rc : List (Family.ReleaseCheck N)) (s : Nat) :
    PH.act (S.loc rc) (.propose s) = ((actN S (.propose s)).1.loc ((actN S (.propose s)).2.1 ++ rc),
      (actN S (.propose s)).2.2) := by
  change Family.act (S.loc rc) (.propose s) = _
  unfold Family.act Goldilocks.Node.acProposal
  dsimp only
  have hp : (epbsAC (Family.params (S.loc rc))).proposal S.ac (Node.frame (S.loc rc).node) S.time =
      proposalC spH (eraseState S.ac) S.c S.F S.hr S.time := by
    change AC.proposal spH (eraseState S.ac) (eraseFrame (Node.frame (S.loc rc).node)) S.time = _
    rw [hS.eloc rc, hS.rooted.proposal_eq]
  have he : AC.proposalEvidence (Family.params (S.loc rc)) (eraseState S.ac)
      (eraseFrame (Node.frame (S.loc rc).node)) S.time =
        proposalEvidenceC spH (eraseState S.ac) S.c S.time := by
    rw [hS.eloc rc]
    exact proposalEvidence_eq _ _
  erw [hp]
  dsimp only [actN]
  split
  · rename_i hn; rw [hn]; rfl
  · rename_i d h hdh
    rw [hdh]
    dsimp only
    erw [he, filter_signed]
    unfold propItem
    rw [propAttsS_eq hS]
    rfl

theorem act_eq {S : Sym} (hS : S.Ok) (rc : List (Family.ReleaseCheck N)) {d : PH.Duty}
    (_hd : True := trivial) :
    PH.act (S.loc rc) d = ((actN S d).1.loc ((actN S d).2.1 ++ rc), (actN S d).2.2) := by
  cases d with
  | tick t => exact act_tick hS rc t
  | receive t => exact act_receive_tick S rc t
  | release => exact act_release hS rc
  | retry => rfl
  | offer s =>
    dsimp only [actN]
    split
    · rename_i h; exact act_offer S rc s h
    · rename_i h; exact act_offer_none S rc s h
  | attest =>
    dsimp only [actN]
    split
    · rename_i h; exact act_attest_none hS rc h
    · rename_i B h
      split
      · rename_i ha; exact act_attest_abstain hS rc h ha
      · rename_i a record ha; exact act_attest_some hS rc h ha
  | propose s => exact act_propose hS rc s

theorem Sym.Ok.actN {S : Sym} (h : S.Ok) (d : PH.Duty) : (Healthy.actN S d).1.Ok := by
  cases d with
  | release => exact h.release
  | offer s => dsimp only [Healthy.actN]; split <;> exact h
  | attest =>
    dsimp only [Healthy.actN]; split
    · exact h
    · split <;> exact h
  | propose s =>
    dsimp only [Healthy.actN]; split <;> exact h
  | _ => exact h

/-! ## Duties -/

/-- The candidates of a duty, signed in their roles. -/
noncomputable def signN (v : VH) (d : PH.Duty)
    (cs : List (Model.Msg PH.Item PH.Body × List PH.Object)) : List PH.Object :=
  cs.map fun c => (.mk (.signed (baseH.ownKey v) (PH.candidateRole d c.1)) c.1 c.2 : PH.Object)

/-- A selected duty followed by the release of its own candidates. -/
noncomputable def dutyN (v : VH) (x : Nd) (d : PH.Duty) : Nd × List PH.Object :=
  releaseAllN ⟨(actN x.S d).1, (actN x.S d).2.1 ++ x.rc, x.E⟩ (signN v d (actN x.S d).2.2)

/-- Run duties in order; a duty whose role does not select the node is skipped. -/
noncomputable def runN (v : VH) : Nd × List PH.Object → List PH.Duty → Nd × List PH.Object
  | p, [] => p
  | p, d :: ds =>
    if baseH.ownKey v ∈ baseH.sel (PH.role d) then
      runN v ((dutyN v p.1 d).1, p.2 ++ (dutyN v p.1 d).2) ds
    else runN v p ds

/-- A selected duty's candidates are all selected and release well. -/
def DutyOk (v : VH) (x : Nd) (d : PH.Duty) : Prop :=
  (∀ c ∈ (actN x.S d).2.2, baseH.ownKey v ∈ baseH.sel (PH.candidateRole d c.1)) ∧
    ReleaseOk ⟨(actN x.S d).1, (actN x.S d).2.1 ++ x.rc, x.E⟩ (signN v d (actN x.S d).2.2)

noncomputable instance (v : VH) (x : Nd) (d : PH.Duty) : Decidable (DutyOk v x d) := by
  unfold DutyOk; infer_instance

def RunOk (v : VH) : Nd × List PH.Object → List PH.Duty → Prop
  | _, [] => True
  | p, d :: ds =>
    if baseH.ownKey v ∈ baseH.sel (PH.role d) then
      DutyOk v p.1 d ∧ RunOk v ((dutyN v p.1 d).1, p.2 ++ (dutyN v p.1 d).2) ds
    else RunOk v p ds

noncomputable instance decRunOk (v : VH) : ∀ (p : Nd × List PH.Object) (ds : List PH.Duty),
    Decidable (RunOk v p ds)
  | _, [] => isTrue trivial
  | p, d :: ds => by
    unfold RunOk
    haveI := decRunOk v ((dutyN v p.1 d).1, p.2 ++ (dutyN v p.1 d).2) ds
    haveI := decRunOk v p ds
    split <;> infer_instance

theorem actN_seen (S : Sym) (d : PH.Duty) : (actN S d).1.seen = S.seen := by
  cases d with
  | release => exact releaseS_seen S
  | offer s => dsimp only [actN]; split <;> rfl
  | attest =>
    dsimp only [actN]; split
    · rfl
    · split <;> rfl
  | propose s => dsimp only [actN]; split <;> rfl
  | _ => rfl

theorem actN_out {S : Sym} (h : OutOk S) (d : PH.Duty) :
    OutOk (actN S d).1 ∧ ∀ c ∈ (actN S d).2.2, fwdB c.1 = false → ∀ y ∈ c.2, y ∈ S.seen := by
  have hnil : ∀ T : Sym, (∀ y ∈ T.relay, y ∈ T.seen) →
      OutOk {T with outbox := [], forwards := []} :=
    fun T hT => ⟨fun _ h => absurd h List.not_mem_nil, hT⟩
  have hfw : ∀ {fs : List (Family.Forward N)} {c}, c ∈ fs.map Family.forwardCandidate →
      fwdB c.1 = false → False := fun hc hw => by
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 hc
    rw [fwdB_forwardCandidate] at hw; cases hw
  cases d with
  | tick t =>
    refine ⟨hnil _ h.2, fun c hc hw y hy => ?_⟩
    rcases List.mem_append.1 hc with hc | hc
    · rcases List.mem_append.1 hc with hc | hc
      · exact h.1 c hc y hy
      · exact emitC_sub _ _ c hc y hy
    · exact (hfw hc hw).elim
  | receive t =>
    refine ⟨hnil _ h.2, fun c hc hw y hy => ?_⟩
    rcases List.mem_append.1 hc with hc | hc
    · exact h.1 c hc y hy
    · exact (hfw hc hw).elim
  | retry =>
    refine ⟨hnil _ h.2, fun c hc hw y hy => ?_⟩
    rcases List.mem_append.1 hc with hc | hc
    · exact h.1 c hc y hy
    · exact (hfw hc hw).elim
  | release =>
    have h1 := h.releaseS
    refine ⟨hnil _ h1.2, fun c hc hw y hy => ?_⟩
    rcases List.mem_append.1 hc with hc | hc
    · rw [← releaseS_seen]; exact h1.1 c hc y hy
    · exact (hfw hc hw).elim
  | offer s =>
    dsimp only [actN]; split
    · refine ⟨⟨h.1, h.2⟩, fun c hc _ y hy => ?_⟩
      rw [List.mem_singleton] at hc; subst hc; exact absurd hy List.not_mem_nil
    · exact ⟨h, fun _ h => absurd h List.not_mem_nil⟩
  | attest =>
    dsimp only [actN]; split
    · exact ⟨h, fun _ h => absurd h List.not_mem_nil⟩
    · split
      · exact ⟨h, fun _ h => absurd h List.not_mem_nil⟩
      · refine ⟨h, fun c hc _ y hy => ?_⟩
        rw [List.mem_singleton] at hc; subst hc; exact absurd hy List.not_mem_nil
  | propose s =>
    dsimp only [actN]; split
    · exact ⟨h, fun _ h => absurd h List.not_mem_nil⟩
    · refine ⟨h, fun c hc _ y hy => ?_⟩
      rw [List.mem_singleton] at hc; subst hc; exact signedOf_sub _ y hy

theorem actN_fr {S : Sym} (h : FrS S) (hS : S.Ok) (d : PH.Duty) : FrS (actN S d).1 := by
  cases d with
  | tick t =>
    have g : Grows S.ac (tickC spH (eraseState S.ac) S.c S.F S.hr t S.key).1
        (chainFrame S.c S.F S.hr) :=
      (Grows.of_eq (U := eraseState S.ac) rfl).trans (grows_tick _ _ _)
    exact TallyFr.grow h g hS.c_infix
  | receive t => dsimp only [actN]; exact h
  | release => dsimp only [actN]; exact h.release
  | retry => exact h
  | offer s => dsimp only [actN]; split <;> exact h
  | attest =>
    dsimp only [actN]; split
    · exact h
    · split <;> exact h
  | propose s =>
    have g : Grows S.ac (proposalC spH (eraseState S.ac) S.c S.F S.hr S.time).1
        (chainFrame S.c S.F S.hr) :=
      (Grows.of_eq (U := eraseState S.ac) rfl).trans (grows_proposal _ _)
    dsimp only [actN]; split
    · exact TallyFr.grow h g hS.c_infix
    · exact TallyFr.grow h g hS.c_infix

theorem signN_carried {S : Sym} {v : VH} {d : PH.Duty}
    {cs : List (Model.Msg PH.Item PH.Body × List PH.Object)}
    (h : ∀ c ∈ cs, fwdB c.1 = false → ∀ y ∈ c.2, y ∈ S.seen) :
    CarriedSeen S (signN v d cs) := by
  intro c hc hw y hy
  obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
  exact h c' hc' hw y hy

theorem dutyStep_N {es : List (Event VH PH.Object)} (v : VH) (x : Nd) (d : PH.Duty) (hx : Good x)
    (hsel : baseH.ownKey v ∈ baseH.sel (PH.role d)) (h : DutyOk v x d) :
    (runH es hz).dutyStep v x.nd d = ((dutyN v x d).1.nd, (dutyN v x d).2) ∧
      Good (dutyN v x d).1 := by
  have hstep := dutyStep_eq (es := es) (hz := hz) (E := x.E) hsel (act_eq hx.ok x.rc (d := d))
  rw [signedCandidate_eq (es := es) (hz := hz) hsel _ h.1] at hstep
  have ho := actN_out hx.out d
  obtain ⟨h1, h2⟩ := releaseAll_eq (baseH.ownKey v) _ ⟨_, _, x.E⟩
    ⟨hx.ok.actN d, closed_of_seen (actN_seen x.S d) hx.closed,
      fun y hy => hx.inE y (by rw [← actN_seen x.S d]; exact hy), ho.1, actN_fr hx.fr hx.ok d⟩
    (signN_carried fun c hc y hy => by rw [actN_seen]; exact ho.2 c hc y hy) h.2
  exact ⟨hstep.trans h1, h2⟩

theorem runDuties_eq {es : List (Event VH PH.Object)} (v : VH) : ∀ (ds : List PH.Duty)
    (p : Nd × List PH.Object), Good p.1 → RunOk v p ds →
    ds.foldl (fun r d => let s := (runH es hz).dutyStep v r.1 d; (s.1, r.2 ++ s.2)) (p.1.nd, p.2) =
      ((runN v p ds).1.nd, (runN v p ds).2) ∧ Good (runN v p ds).1 := by
  intro ds
  induction ds with
  | nil => intro p hp _; exact ⟨rfl, hp⟩
  | cons d ds ih =>
    intro p hp hr
    rw [List.foldl_cons]
    unfold RunOk at hr
    simp only [runN]
    by_cases hsel : baseH.ownKey v ∈ baseH.sel (PH.role d)
    · rw [ite_eq_left hsel] at hr ⊢
      obtain ⟨h1, h2⟩ := dutyStep_N (es := es) (hz := hz) v p.1 d hp hsel hr.1
      change List.foldl _ (((runH es hz).dutyStep v (Nd.nd p.1) d).1,
        p.2 ++ ((runH es hz).dutyStep v (Nd.nd p.1) d).2) ds = _ ∧ _
      rw [h1]
      exact ih ((dutyN v p.1 d).1, p.2 ++ (dutyN v p.1 d).2) h2 hr.2
    · rw [ite_eq_right hsel] at hr ⊢
      have hs := dutyStep_skip (es := es) (hz := hz) (v := v) (S := p.1.S) (rc := p.1.rc)
        (E := p.1.E) hsel
      change List.foldl _ (((runH es hz).dutyStep v (Nd.nd p.1) d).1,
        p.2 ++ ((runH es hz).dutyStep v (Nd.nd p.1) d).2) ds = _ ∧ _
      erw [hs]
      rw [List.append_nil]
      exact ih p hp hr

/-! ## Gossip -/

/-- The gossip candidates of a symbolic state. -/
def gossipN (S : Sym) : List PH.Object :=
  if S.relay.isEmpty then [] else [.mk .none (.data .forwarded) S.relay]

theorem gossip_carried {S : Sym} (h : OutOk S) : CarriedSeen S (gossipN S) := by
  intro c hc _ y hy
  unfold gossipN at hc
  split at hc
  · exact absurd hc List.not_mem_nil
  · rw [List.mem_singleton] at hc; subst hc; exact h.2 y hy

theorem gossipN_eq (y : Nd) (t : Time) : gossipCandidates PH y.nd.st t = gossipN y.S :=
  (gossip_eq _ _ t).trans (by unfold gossipN; split <;> rfl)

/-! ## Ticks -/

/-- A tick without a proposal. -/
noncomputable def tickN (v : VH) (t : Time) (x : Nd) : Nd × List PH.Object :=
  let r := runN v (⟨clockS x.S t, x.rc, x.E⟩, []) (PH.duties t)
  let g := releaseAllN r.1 (gossipN r.1.S)
  (g.1, r.2 ++ g.2)

def TickOk (v : VH) (t : Time) (x : Nd) : Prop :=
  RunOk v (⟨clockS x.S t, x.rc, x.E⟩, []) (PH.duties t) ∧
    ReleaseOk (runN v (⟨clockS x.S t, x.rc, x.E⟩, []) (PH.duties t)).1
      (gossipN (runN v (⟨clockS x.S t, x.rc, x.E⟩, []) (PH.duties t)).1.S)

noncomputable instance (v : VH) (t : Time) (x : Nd) : Decidable (TickOk v t x) := by
  unfold TickOk; infer_instance

theorem tick_eq {es : List (Event VH PH.Object)} {v : VH} {t : Time} {x : Nd} (hx : Good x)
    (h : TickOk v t x) :
    (runH es hz).tick x.nd v t = ((tickN v t x).1.nd, (tickN v t x).2) ∧ Good (tickN v t x).1 := by
  unfold Run.tick
  rw [ite_eq_left (show envH.awake v t = true from rfl)]
  have hc := clock_eq x.S x.rc v t
  change (let r := Run.runDuties (runH es hz) v ⟨PH.clock (x.S.loc x.rc) t
      (mempool (runH es hz).inbox v t), x.E⟩ (PH.duties t)
    let g := releaseAll PH (runH es hz).hash ((runH es hz).ownKey v) r.1
      (gossipCandidates PH r.1.st t)
    (g.1, r.2 ++ g.2)) = _ ∧ _
  rw [show mempool (runH es hz).inbox v t = mempool baseH.inbox v t from rfl, hc]
  obtain ⟨h1, h2⟩ := runDuties_eq (es := es) (hz := hz) v (PH.duties t)
    (⟨clockS x.S t, x.rc, x.E⟩, [])
    ⟨hx.ok.clock t, hx.closed, hx.inE, ⟨hx.out.1, fun _ h => absurd h List.not_mem_nil⟩,
      hx.fr.clock t⟩ h.1
  unfold Run.runDuties
  rw [show ((⟨(clockS x.S t).loc x.rc, x.E⟩ : Model.Node PH), ([] : List PH.Object)) =
    (Nd.nd ⟨clockS x.S t, x.rc, x.E⟩, []) from rfl, h1]
  dsimp only
  rw [show gossipCandidates PH (runN v (⟨clockS x.S t, x.rc, x.E⟩, []) (PH.duties t)).1.nd.st t =
    gossipN (runN v (⟨clockS x.S t, x.rc, x.E⟩, []) (PH.duties t)).1.S from
    (gossip_eq _ _ t).trans (by unfold gossipN; split <;> rfl)]
  obtain ⟨g1, g2⟩ := releaseAll_eq (baseH.ownKey v) _ _ h2 (gossip_carried h2.out) h.2
  exact ⟨by rw [show (runH es hz).hash = hashH from rfl,
    show (runH es hz).ownKey v = baseH.ownKey v from
    rfl, g1]; rfl, g2⟩

/-! ## Deliveries -/

/-- The engine's arrival hook on a symbolic state. -/
noncomputable def pendN (x : Nd) (o : PH.Object) : Loc :=
  {x.S.loc x.rc with relay := [], atTick := false, inbox := [(o, digests (P := PH) hashH o)]}

/-- The state after the receive duty of a delivery. -/
noncomputable def recvN (t : Time) (x : Nd) (o : PH.Object) : Sym × List (Family.ReleaseCheck N) :=
  pf (noteRcS {x.S with relay := [], atTick := false, time := t} (rcPart o), x.rc) o

/-- A delivery of an object carrying no new block. -/
noncomputable def deliverN (v : VH) (t : Time) (x : Nd) (o : PH.Object) : Nd × List PH.Object :=
  let f := recvN t x o
  let objs := (f.1.outbox ++ f.1.forwards.map Family.forwardCandidate).map fun c =>
    (.mk (.signed (baseH.ownKey v) (PH.candidateRole (.receive t) c.1)) c.1 c.2 : PH.Object)
  let a := releaseAllN ⟨{f.1 with outbox := [], forwards := []}, f.2, x.E ++ [o]⟩ objs
  let r := dutyN v a.1 .release
  let g := releaseAllN r.1 (gossipN r.1.S)
  (g.1, a.2 ++ r.2 ++ g.2)

def DeliverOk (v : VH) (t : Time) (x : Nd) (o : PH.Object) : Prop :=
  let f := recvN t x o
  let objs := (f.1.outbox ++ f.1.forwards.map Family.forwardCandidate).map fun c =>
    (.mk (.signed (baseH.ownKey v) (PH.candidateRole (.receive t) c.1)) c.1 c.2 : PH.Object)
  let a := releaseAllN ⟨{f.1 with outbox := [], forwards := []}, f.2, x.E ++ [o]⟩ objs
  let r := dutyN v a.1 .release
  let start := {x.S with relay := [], atTick := false, time := t}
  (Stable start ∧ PfOk (noteRcS start (rcPart o), x.rc) o) ∧
    (∀ c ∈ f.1.outbox ++ f.1.forwards.map Family.forwardCandidate,
      baseH.ownKey v ∈ baseH.sel (PH.candidateRole (.receive t) c.1)) ∧
    ReleaseOk ⟨{f.1 with outbox := [], forwards := []}, f.2, x.E ++ [o]⟩ objs ∧
    DutyOk v a.1 .release ∧
    ReleaseOk r.1 (gossipN r.1.S)

noncomputable instance (v : VH) (t : Time) (x : Nd) (o : PH.Object) :
    Decidable (DeliverOk v t x o) := by
  unfold DeliverOk; dsimp only
  exact @instDecidableAnd _ _ (@instDecidableAnd _ _ (by unfold Stable; infer_instance)
    (decPfOk _ _)) (@instDecidableAnd _ _ (List.decidableBAll _ _)
    (@instDecidableAnd _ _ (decReleaseOk _ _) (@instDecidableAnd _ _
        (by unfold DutyOk; infer_instance)
      (decReleaseOk _ _))))

set_option maxHeartbeats 400000 in
-- The receive output now also lists the queued forwarding wrappers; matching the delivery's
-- duty fold against it takes between 200k and 400k heartbeats.
theorem deliver_eq {es : List (Event VH PH.Object)} {v : VH} {t : Time} {x : Nd} {o : PH.Object}
    (hx : Good x) (h : DeliverOk v t x o) :
    (runH es hz).deliver x.nd v o t = ((deliverN v t x o).1.nd, (deliverN v t x o).2) ∧
      Good (deliverN v t x o).1 := by
  obtain ⟨⟨hst, hpf⟩, hrole, hrel, hrun, hg⟩ := h
  have hS1 : ({x.S with relay := [], atTick := false, time := t} : Sym).Ok := hx.ok
  let R := noteRcS {x.S with relay := [], atTick := false, time := t} (rcPart o)
  obtain ⟨pe, pfo, pinv, -, -⟩ := pf_eq (R, x.rc)
    ⟨hS1, hx.closed, hst⟩ o hpf
  have e := noteProposalsS_parts {x.S with relay := [], atTick := false, time := t} o
  have hp := process_eq' hS1 x.rc o (by erw [e]; exact pfo)
  erw [e] at hp
  erw [pe] at hp
  have hrecv := act_receive (S := {x.S with atTick := false}) (S' := (recvN t x o).1)
    x.rc (recvN t x o).2 t o
    (digests (P := PH) hashH o) hp
  have pof : OutOk (recvN t x o).1 :=
    OutOk.pf _ ⟨hx.out.1, fun _ h => absurd h List.not_mem_nil⟩ o
  have hfo : Good (⟨{(recvN t x o).1 with outbox := [], forwards := []}, (recvN t x o).2,
      x.E ++ [o]⟩ : Nd) :=
    ⟨pinv.ok, pinv.closed, fun y hy => by
      refine (closure_snoc x.E o).2 ?_
      rcases pf_seen _ o y hy with h | h
      · exact Or.inl (hx.inE y h)
      · exact Or.inr h, ⟨fun _ h => absurd h List.not_mem_nil, pof.2⟩,
      (FrS.pf (R, x.rc) hx.fr hx.ok o).1⟩
  unfold Run.deliver Run.runDuties
  change (let r := List.foldl _ ((⟨pendN x o, x.E ++ [o]⟩ : Model.Node PH), [])
            ([.receive t, .release] : List PH.Duty)
    let g := releaseAll PH (runH es hz).hash ((runH es hz).ownKey v) r.1
      (gossipCandidates PH r.1.st t)
    (g.1, r.2 ++ g.2)) = _ ∧ _
  dsimp only
  have e2 : ∀ (f : Model.Node PH × List PH.Object → PH.Duty → Model.Node PH × List PH.Object)
      (a : Model.Node PH × List PH.Object),
      List.foldl f a [Duty.receive t, Duty.release] = f (f a (.receive t)) .release :=
    fun _ _ => rfl
  rw [e2]
  have hsel : baseH.ownKey v ∈ baseH.sel (PH.role (.receive t)) :=
    sel_univ (by intro s h; cases h) _
  have hstep : (runH es hz).dutyStep v ⟨pendN x o, x.E ++ [o]⟩ (.receive t) =
      releaseAll PH hashH (baseH.ownKey v)
        (Sym.nd {(recvN t x o).1 with outbox := [], forwards := []}
        (recvN t x o).2 (x.E ++ [o])) ((runH es hz).signedCandidate v (.receive t)
          ((recvN t x o).1.outbox ++ (recvN t x o).1.forwards.map Family.forwardCandidate)) := by
    unfold Run.dutyStep
    rw [ite_eq_left
      (show (runH es hz).ownKey v ∈ (runH es hz).sel (PH.role (.receive t)) from hsel)]
    change releaseAll PH hashH (baseH.ownKey v) ⟨(PH.act (pendN x o) (.receive t)).1, x.E ++ [o]⟩
      ((runH es hz).signedCandidate v (.receive t) (PH.act (pendN x o) (.receive t)).2) = _
    have hrecv' : PH.act (pendN x o) (.receive t) =
        (({(recvN t x o).1 with outbox := [], forwards := []} : Sym).loc (recvN t x o).2,
          (recvN t x o).1.outbox ++ (recvN t x o).1.forwards.map Family.forwardCandidate) := hrecv
    rw [hrecv']
    rfl
  rw [hstep, signedCandidate_eq (es := es) (hz := hz) hsel _ hrole]
  obtain ⟨a1, a2⟩ := releaseAll_eq (baseH.ownKey v) _
    (⟨{(recvN t x o).1 with outbox := [], forwards := []}, (recvN t x o).2, x.E ++ [o]⟩ : Nd)
    hfo (signN_carried (d := .receive t) fun c hc hw y hy => by
      rcases List.mem_append.1 hc with hc | hc
      · exact pof.1 c hc y hy
      · obtain ⟨⟨t', _ | m', cs'⟩, -, rfl⟩ := List.mem_map.1 hc <;> cases hw) hrel
  erw [a1]
  have hselr : baseH.ownKey v ∈ baseH.sel (PH.role .release) := sel_univ (by intro s h; cases h) _
  obtain ⟨r1, r2⟩ := dutyStep_N (es := es) (hz := hz) v _ .release a2 hselr hrun
  erw [r1]
  dsimp only
  rw [gossipN_eq]
  obtain ⟨g1, g2⟩ := releaseAll_eq (baseH.ownKey v) _ _ r2 (gossip_carried r2.out) hg
  refine ⟨?_, g2⟩
  erw [g1]
  all_goals rfl

end Consensus.EpbsGoldilocks.Healthy

end
