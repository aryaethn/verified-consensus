module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Prefix
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Lemmas.Model.Candidates

public section

namespace Consensus.EpbsGoldilocks

variable {n : Nat}

private theorem stamp_ne_top_source {α : Type} (entries : List (α × Time)) (ok : α → Prop)
    (h : State.stamp entries ok ≠ ⊤) : ∃ e ∈ entries, ok e.1 := by
  classical
  by_contra hn
  apply h
  unfold State.stamp
  refine List.foldlRecOn (motive := fun x => x = ⊤) _ _ rfl ?_
  intro u rfl e he
  exact ite_eq_right (fun ho => (hn ⟨e, he, ho⟩).elim)

/-- A resolved YES has a binding envelope, not merely a matching signed PTC message. -/
theorem ptc_yes_binds {A : State n} {Φ : Frame n} {v : PtcVote n} (hy : v.target.yes = true)
    (hs : A.ptcStamp Φ v < ⊤) : ∃ B ∈ Φ.tree, ∃ P, B.root = v.target.root ∧
      B.acPayload.bid.digest = v.target.digest ∧ A.holds P ∧ P.Binds B id := by
  unfold State.ptcStamp at hs
  simp only [hy, ↓reduceIte] at hs
  obtain ⟨⟨P, t⟩, hP, B, hB, hbind⟩ :=
    stamp_ne_top_source _ _ (ne_of_lt ((le_max_right ..).trans_lt hs))
  exact ⟨B, hB.1, P, hB.2.1, hB.2.2.2, ⟨t, hP⟩, hbind⟩

/-- A direct positive majority cannot come from unresolved or equivocal votes. -/
theorem ptc_yes_of_majority {d : PtcDeclaration n} {B : Beacon n}
    (h : d.participants.card < 2 * d.score (· = ⟨B.root, B.acPayload.bid.digest, true⟩)) :
    ∃ a ∈ d.support, a.target = ⟨B.root, B.acPayload.bid.digest, true⟩ := by
  classical
  have hs : 0 < d.score (· = ⟨B.root, B.acPayload.bid.digest, true⟩) := by omega
  have hn : 0 < (d.participants.filter fun i =>
      let own := d.held.filter fun v => v.signer = i
      if 1 < own.card then false = true else
        ∃ v ∈ own, v ∈ d.support ∧ v.target = ⟨B.root, B.acPayload.bid.digest, true⟩).card := by
    simpa only [Declaration.score] using hs
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hn
  have hpos := (Finset.mem_filter.mp hi).2
  dsimp only at hpos
  split at hpos
  · cases hpos
  · obtain ⟨a, _, ha, he⟩ := hpos
    exact ⟨a, ha, he⟩

/-- A proposal merge retains resolution of support, checking it again for carried entries. -/
theorem ptc_resolved_merge (A : State n) (Φ : Frame n) (s : Nat) (decls : List (PtcDeclaration n))
    (base : PtcDeclaration n) (h : ∀ a ∈ base.support, A.ptcStamp Φ a < ⊤) :
    ∀ a ∈ (base.merge s decls (fun _ => True) (fun v => A.ptcStamp Φ v < ⊤)).support,
      A.ptcStamp Φ a < ⊤ := by
  classical
  unfold Declaration.merge
  refine List.foldlRecOn (motive := fun (d : PtcDeclaration n) =>
    ∀ a ∈ d.support, A.ptcStamp Φ a < ⊤) _ _ h ?_
  intro d hd carried _ a ha
  simp only [Finset.mem_union, Finset.mem_filter] at ha
  exact ha.elim (hd a) And.right

/-- Every PTC support entry in a walk was resolved against the same frame and state. -/
theorem ptc_resolved_views (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (proposer : Bool) :
    ∀ a ∈ (AC.views sp A Φ t proposer).2.support, A.ptcStamp Φ a < ⊤ := by
  classical
  have hr (s : Nat) (cut : Goldilocks.AC.ETime) :
      ∀ a ∈ (A.ptcView Φ s cut).support, A.ptcStamp Φ a < ⊤ := by
    intro a ha
    unfold State.ptcView Pool.read at ha
    exact ((Finset.mem_filter.mp ha).2).trans_le le_top
  unfold AC.views
  dsimp only
  by_cases hz : sp.slot t = 0
  · intro a ha
    simp only [hz, ↓reduceDIte] at ha
    exact (Finset.notMem_empty a ha).elim
  · simp only [hz, ↓reduceDIte]
    cases proposer
    · exact ptc_resolved_merge A Φ _ _ _ (hr _ _)
    · exact hr _ _

/-- Positive PTC tallies require only the locally verified envelope. The bound is strict
in the number of participants, but to infer existence we need only positive support. -/
theorem ptc_binds_of_views (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (proposer : Bool) {B : Beacon sp.n}
    (unique : ∀ C ∈ Φ.tree, C.root = B.root → C = B)
    (h : let d := (AC.views sp A Φ t proposer).2
      d.participants.card < 2 * d.score (· = ⟨B.root, B.acPayload.bid.digest, true⟩)) :
    ∃ P, A.holds P ∧ P.Binds B id := by
  obtain ⟨a, ha, he⟩ := ptc_yes_of_majority (B := B) h
  obtain ⟨C, hC, P, hr, _, hP, hb⟩ :=
    ptc_yes_binds (show a.target.yes = true by rw [he])
      (ptc_resolved_views sp A Φ t proposer a ha)
  have hr' : C.root = B.root := by rw [he] at hr; exact hr
  exact ⟨P, hP, unique C hC hr' ▸ hb⟩

private def PtcBacked {n : Nat} (q : Tally n) (A : State n) : Prop :=
  ∀ p, q.ptc = some p → ∀ B ∈ q.frame.tree,
    p.participants.card < 2*p.score (· = ⟨B.root, B.acPayload.bid.digest, true⟩) →
    ∃ P, A.holds P ∧ P.Binds B id

private theorem PtcBacked.mono {q : Tally n} {A U : State n}
    (h : PtcBacked q A) (mono : A.envelopes ⊆ U.envelopes) : PtcBacked q U := by
  intro p hp B hB hm
  obtain ⟨P, ⟨u, hu⟩, hb⟩ := h p hp B hB hm
  exact ⟨P, ⟨u, mono hu⟩, hb⟩

private def PtcAppend {n : Nat} (A U : State n) (t : Time) (tree : Set (Beacon n)) : Prop :=
  ∃ qs, U.tallies = qs ++ A.tallies ∧
    ∀ q ∈ qs, q.time = t ∧ PtcBacked q U ∧ q.frame.tree ⊆ tree

private theorem PtcAppend.of_eq {A U : State n} {t : Time} {tree : Set (Beacon n)}
    (h : U.tallies = A.tallies) : PtcAppend A U t tree := ⟨[], h, by simp⟩

private theorem PtcAppend.time_eq {A U : State n} {t t' : Time} {tree : Set (Beacon n)}
    (h : PtcAppend A U t tree) (ht : t = t') : PtcAppend A U t' tree := ht ▸ h

private theorem PtcAppend.weaken {A U : State n} {t : Time} {tree tree' : Set (Beacon n)}
    (h : PtcAppend A U t tree) (ht : tree ⊆ tree') : PtcAppend A U t tree' := by
  obtain ⟨qs, he, hs⟩ := h
  exact ⟨qs, he, fun q hq => ⟨(hs q hq).1, (hs q hq).2.1, fun _ h => ht ((hs q hq).2.2 h)⟩⟩

private theorem PtcAppend.trans {A U W : State n} {t : Time} {tree : Set (Beacon n)}
    (h : PtcAppend A U t tree) (h' : PtcAppend U W t tree)
    (hm : U.envelopes ⊆ W.envelopes) : PtcAppend A W t tree := by
  obtain ⟨xs, hx, hx'⟩ := h
  obtain ⟨ys, hy, hy'⟩ := h'
  refine ⟨ys ++ xs, by rw [hy, hx, List.append_assoc], fun q hq => ?_⟩
  rcases List.mem_append.mp hq with hq | hq
  · exact hy' q hq
  · exact ⟨(hx' q hq).1, (hx' q hq).2.1.mono hm, (hx' q hq).2.2⟩

private theorem ptc_walk (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (proposer atPtc : Bool)
    (unique : ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, C.root = B.root → C = B) :
    PtcAppend A (AC.walk sp A Φ t proposer atPtc).1 t Φ.tree := by
  refine ⟨[_], rfl, fun q hq => ?_⟩
  obtain rfl := List.mem_singleton.mp hq
  refine ⟨rfl, fun p hp B hB hm => ?_, fun _ h => h⟩
  obtain rfl := Option.some.inj hp
  exact ptc_binds_of_views sp A Φ t proposer (unique B hB) hm

private theorem ptc_optimistic (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) : PtcAppend A (AC.optimistic sp A Φ t) t Φ.tree := by
  have record (U : State sp.n) (x : Node) : (AC.record sp U Φ x).tallies = U.tallies := by
    unfold AC.record; split <;> rfl
  let a : Tally sp.n := ⟨.optimistic,Φ,t,sp.slot t,A.headView Φ (sp.slot t) ⊤,none,none,none⟩
  unfold AC.optimistic
  dsimp only
  split <;> split_ifs <;> first
    | exact .of_eq (by first | rfl | apply record)
    | refine ⟨[a], ?_, ?_⟩
      · first | rfl | rw [record]; rfl
      · intro q hq
        obtain rfl := List.mem_singleton.mp hq
        refine ⟨rfl, fun p h => ?_, fun _ h => h⟩
        cases h

private theorem ptc_regular (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (s : Nat) : PtcAppend A (AC.regular sp A Φ t s) t Φ.tree := by
  have record (U : State sp.n) (x : Node) : (AC.record sp U Φ x).tallies = U.tallies := by
    unfold AC.record; split <;> rfl
  unfold AC.regular
  dsimp only
  split <;> (try split_ifs) <;>
    refine ⟨[_], by first | rfl | rw [record]; rfl, ?_⟩ <;>
    intro q hq <;> obtain rfl := List.mem_singleton.mp hq <;>
    refine ⟨rfl, fun p h => ?_, fun _ h => h⟩ <;> cases h

private theorem ptc_receive (sp : Goldilocks.AC.ACParams) (A : State sp.n) (t : Time)
    (m : Message sp.n) : (AC.receive sp A t m).tallies = A.tallies := by
  cases m <;> simp only [AC.receive] <;> try (split <;> rfl)

private theorem ptc_tryHead (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (k : Fin sp.n) (uniq : ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, C.root = B.root → C = B) :
    PtcAppend A (AC.tryHead sp A Φ t k).1 t Φ.tree := by
  unfold AC.tryHead
  dsimp only
  split
  · exact .of_eq rfl
  split
  · exact .of_eq rfl
  have hw := ptc_walk sp A Φ t false false uniq
  split
  · exact hw
  · refine PtcAppend.trans (U := AC.receive sp _ t (.head _)) ?_
      (ptc_optimistic sp _ Φ t) (fun _ hx => (optimistic_envelopes ..).symm ▸ hx)
    -- The emitted ballot only updates the tally's `emittedHead` field.
    refine ⟨[_], by rw [ptc_receive]; rfl, ?_⟩
    intro q hq
    obtain rfl := List.mem_singleton.mp hq
    refine ⟨rfl, fun p hp B hB hm => ?_, fun _ h => h⟩
    obtain rfl := Option.some.inj hp
    exact ptc_binds_of_views sp A Φ t false (uniq B hB) hm

private theorem ptc_tick (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (k : Fin sp.n) (uniq : ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, C.root = B.root → C = B) :
    PtcAppend A (AC.tick sp A Φ t k).1 t Φ.tree := by
  unfold AC.tick
  dsimp only
  split
  · exact .of_eq rfl
  split
  · exact ptc_tryHead sp A Φ t k uniq
  split
  · let U := if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)
    have hU : PtcAppend A U t Φ.tree := by
      dsimp only [U]; split
      · exact .of_eq rfl
      · exact ptc_regular ..
    let doPtc := fun (W : State sp.n) =>
      let S := {W with tallies := (AC.walk sp W Φ t false true).1.tallies}
      let v := Message.ptc (payloadBallot k (sp.slot t)
        (AC.walk sp W Φ t false true).2.2.head S.holds S.sampled id)
      {AC.receive sp S t v with sampledSlot := sp.slot t}
    by_cases h : U.mayPtc (sp.slot t) ∧ U.sampledSlot ≠ sp.slot t
    · have h' := h
      dsimp only [U] at h'
      simp only [ite_eq_left h']
      change PtcAppend A (doPtc U) t Φ.tree
      refine PtcAppend.trans (U := U) hU ?_ ?_
      · exact ptc_walk sp U Φ t false true uniq
      · exact fun _ hx => hx
    · have h' := h
      dsimp only [U] at h'
      simpa only [ite_eq_right h'] using hU
  · exact .of_eq rfl

private theorem ptc_proposal (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (uniq : ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, C.root = B.root → C = B) :
    PtcAppend A (AC.proposal sp A Φ t).1 t Φ.tree := by
  unfold AC.proposal
  dsimp only
  split
  · exact .of_eq rfl
  · exact ptc_walk sp A Φ t true false uniq

open Model Family

variable {ep : EpbsParams} {p : Public}

private def heldTree (L : Local ep p) : Set (Beacon p.n) := eraseBlock '' L.node.fg.tree

private theorem frame_subset_held (L : Local ep p) :
    (eraseFrame (Goldilocks.Node.frame L.node)).tree ⊆ heldTree L := by
  rintro _ ⟨B,hB,rfl⟩
  exact ⟨B,hB.1,rfl⟩

private abbrev LocalAppend (L U : Local ep p) (t : Time) :=
  PtcAppend L.node.ac U.node.ac t (heldTree U) ∧ heldTree L ⊆ heldTree U

private theorem localAppend_eq {L U : Local ep p} {t : Time}
    (ht : U.node.ac.tallies = L.node.ac.tallies)
    (hb : U.node.fg.blocks = L.node.fg.blocks) : LocalAppend L U t := by
  refine ⟨.of_eq ht, ?_⟩
  rintro _ ⟨B,hB,rfl⟩
  exact ⟨B, (congrFun hb B.root).trans (show L.node.fg.blocks B.root = some B from hB), rfl⟩

private theorem localAppend_trans {L U W : Local ep p} {t : Time}
    (h : LocalAppend L U t) (h' : LocalAppend U W t)
    (hm : U.node.ac.envelopes ⊆ W.node.ac.envelopes) : LocalAppend L W t :=
  ⟨(h.1.weaken h'.2).trans h'.1 hm, fun _ hx => h'.2 (h.2 hx)⟩

private theorem localAppend_time_eq {L U : Local ep p} {t t' : Time}
    (h : LocalAppend L U t) (ht : t = t') : LocalAppend L U t' := ht ▸ h

private theorem frame_unique (L : Local ep p) :
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, C.root = B.root → C = B := by
  intro Φ B hB C hC hr
  exact erased_frame_root_unique L C hC B hB hr

private theorem ptc_onMessage (L : Local ep p) (m : Message p.n) :
    LocalAppend L (Family.transition L (Goldilocks.Node.onMessage L.key L.node L.time m))
      L.time := by
  let sp := params L
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  let A := AC.receive sp (eraseState L.node.ac) L.time m
  let U := AC.optimistic sp A Φ L.time
  refine ⟨?_, fun _ hx => hx⟩
  change PtcAppend L.node.ac (AC.tryHead sp U Φ L.time L.key).1 L.time (heldTree L)
  apply PtcAppend.weaken (tree := Φ.tree) _ (frame_subset_held L)
  refine PtcAppend.trans (U := U) ?_
    (ptc_tryHead sp U Φ L.time L.key (frame_unique L)) ?_
  · refine PtcAppend.trans (U := A) (.of_eq (ptc_receive ..)) (ptc_optimistic ..) ?_
    exact fun _ hx => (optimistic_envelopes ..).symm ▸ hx
  · exact fun _ hx => (tryHead_envelopes ..).symm ▸ hx

private theorem ptc_onBlock (L : Local ep p) (B : Beacon p.n) :
    LocalAppend L (Family.transition L (Goldilocks.Node.onBlock L.key L.node L.time B)) L.time := by
  classical
  simp only [Goldilocks.Node.onBlock]
  split
  · exact localAppend_eq rfl rfl
  split
  · exact localAppend_eq rfl rfl
  · rename_i fg hfg
    let M := {L with node := {L.node with fg := fg}}
    let Φ := eraseFrame (Goldilocks.Node.frame M.node)
    let A := eraseState L.node.ac
    let C := eraseBlock B
    let U := if ∃ D u, (D,u) ∈ A.blocks ∧ D.root = C.root then A else
      {A with blocks := (C,L.time) :: A.blocks}
    let W := AC.optimistic (params L) U Φ L.time
    change PtcAppend L.node.ac (AC.tryHead (params L) W Φ L.time L.key).1 L.time
      (heldTree M) ∧ heldTree L ⊆ heldTree M
    refine ⟨?_, ?_⟩
    · apply PtcAppend.weaken (tree := Φ.tree) _ (frame_subset_held M)
      refine PtcAppend.trans (U := W) ?_ (ptc_tryHead (params L) W Φ L.time L.key
        (frame_unique M)) ?_
      · refine PtcAppend.trans (U := U) (.of_eq ?_) (ptc_optimistic ..) ?_
        · dsimp only [U]; split <;> rfl
        · exact fun _ hx => (optimistic_envelopes ..).symm ▸ hx
      · exact fun _ hx => (tryHead_envelopes ..).symm ▸ hx
    · rintro _ ⟨C,hC,rfl⟩
      obtain ⟨hn, he⟩ := store_onBlock_blocks hfg
      change L.node.fg.blocks C.root = some C at hC
      have hne : C.root ≠ B.root := by
        intro heq
        rw [heq, hn] at hC
        cases hC
      exact ⟨C, by
        change fg.blocks C.root = some C
        rw [he, Function.update_of_ne hne, hC], rfl⟩

private theorem ptc_ingest (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : LocalAppend L (Family.ingest L o ds) L.time := by
  classical
  unfold Family.ingest
  dsimp only
  split
  · exact localAppend_eq rfl rfl
  split
  · exact localAppend_eq rfl rfl
  split
  · exact localAppend_eq rfl rfl
  split
  next m hm =>
    split
    · exact ptc_onMessage _ m
    · exact localAppend_eq rfl rfl
  next a ha =>
    split
    · refine localAppend_eq rfl ?_
      change (Goldilocks.Store.onAttestation L.node.fg a).blocks = _
      unfold Goldilocks.Store.onAttestation
      split <;> rfl
    · exact localAppend_eq rfl rfl
  next => exact localAppend_eq rfl rfl
  next i hi =>
    split
    next k slot digest hk hd =>
      split
      · let B := i.beacon ep.genesisRoot digest k
        let screened {α : Type} (keep : Ballot p.n α → Prop) (d : Declaration p.n α) :=
          let held := d.held.filter fun v => v.slot + 1 = slot ∧ keep v
          (⟨held, d.support ∩ held⟩ : Declaration p.n α)
        let decl := Function.update L.node.ac.declarations B.root
          (screened (fun _ => True) i.header.heads,
            screened (fun v => Wire.backed o.parts (.ptc v)) i.header.payloads)
        let U : Local ep p := {L with
          seen := o :: L.seen
          relay := if o.auth = .none then L.relay else o :: L.relay,
          node := {L.node with ac := {L.node.ac with declarations := decl}}}
        let W := Family.transition U (Goldilocks.Node.onBlock U.key U.node U.time B)
        have hw : LocalAppend L W L.time := ptc_onBlock U B
        change LocalAppend L (if W.node.fg.blocks B.root = some B then _ else W) L.time
        by_cases hb : W.node.fg.blocks B.root = some B
        · rw [ite_eq_left hb]
          exact hw
        · rw [ite_eq_right hb]
          exact hw
      · exact localAppend_eq rfl rfl
    next => exact localAppend_eq rfl rfl

private theorem ptc_release (L : Local ep p) :
    LocalAppend L (Family.release L) L.time := by
  simp only [Family.release]
  split <;> exact localAppend_eq rfl rfl

private theorem ptc_retry (L : Local ep p) (k : Nat) :
    LocalAppend L (Family.retry k L) L.time := by
  classical
  induction k generalizing L with
  | zero => exact localAppend_eq rfl rfl
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact localAppend_eq rfl rfl
    · rename_i e he
      let I := {L with pending := L.pending.erase e}
      let U := Family.ingest I e.1 e.2
      let W := Family.release U
      have hu := receipts_ingest I e.1 e.2
      have hw := receipts_release U
      exact localAppend_trans (localAppend_trans (ptc_ingest I e.1 e.2)
        (localAppend_time_eq (ptc_release U) hu.1) hw.2.1)
        (localAppend_time_eq (ih W) (hw.1.trans hu.1)) (receipts_retry W k).2.1

private theorem ptc_foldl {α : Type} (L : Local ep p) (xs : List α)
    (f : Local ep p → α → Local ep p)
    (h : ∀ L x, Receipts L (f L x) ∧ LocalAppend L (f L x) L.time) :
    Receipts L (xs.foldl f L) ∧ LocalAppend L (xs.foldl f L) L.time := by
  induction xs generalizing L with
  | nil => exact ⟨.of_eq rfl rfl, localAppend_eq rfl rfl⟩
  | cons x xs ih =>
    obtain ⟨ha, hp⟩ := h L x
    obtain ⟨hb, hq⟩ := ih (f L x)
    exact ⟨ha.trans hb, localAppend_trans hp (localAppend_time_eq hq ha.1) hb.2.1⟩

private theorem ptc_process (L : Local ep p) (o : Wire.Object p.n) (ds) :
    LocalAppend L (Family.process L o ds) L.time := by
  let R := Family.noteProposals L o.parts ds
  have hr : LocalAppend L R L.time := localAppend_eq rfl rfl
  have h := ptc_foldl R o.parts.reverse _ fun U x => by
    let I := Family.ingest U x ds
    let W := Family.release I
    have hi := receipts_ingest U x ds
    have hw := receipts_release I
    have hz := receipts_retry W W.pending.length
    exact ⟨(hi.trans hw).trans hz,
      localAppend_trans (localAppend_trans (ptc_ingest U x ds)
        (localAppend_time_eq (ptc_release I) hi.1) hw.2.1)
        (localAppend_time_eq (ptc_retry W W.pending.length) (hw.1.trans hi.1)) hz.2.1⟩
  exact localAppend_trans hr h.2 h.1.2.1

private theorem ptc_recordOwn (L : Local ep p) (o : Wire.Object p.n) (ds) :
    LocalAppend L (Family.recordOwn L o ds) L.time := by
  let R := Family.noteProposals L [o] ds
  let I := Family.ingest R o ds
  let W := Family.release I
  let U := Family.retry W.pending.length W
  have hI := receipts_ingest R o ds
  have hW := receipts_release I
  have hU := receipts_retry W W.pending.length
  have hUL : U.time = L.time := hU.1.trans (hW.1.trans hI.1)
  have h : LocalAppend L U L.time :=
    localAppend_trans (localAppend_trans (ptc_ingest R o ds)
      (localAppend_time_eq (ptc_release I) hI.1) hW.2.1)
      (localAppend_time_eq (ptc_retry W W.pending.length) (hW.1.trans hI.1)) hU.2.1
  simp only [Family.recordOwn]
  split
  · rename_i e he
    split
    · let m := (fun {n} (e : Envelope n) => (Message.observation ⟨e.slot,e.root,e.payload⟩ :
        Message n)) e
      let Z := Family.transition U (Goldilocks.Node.onMessage U.key U.node U.time m)
      have hZ : Z.time = U.time := rfl
      refine localAppend_trans
        (localAppend_trans h (localAppend_time_eq (ptc_onMessage U m) hUL) ?_)
        (localAppend_time_eq (ptc_retry Z Z.pending.length) (hZ.trans hUL))
        (receipts_retry Z Z.pending.length).2.1
      have hm := onMessage_envelopes U m
      have hr : (AC.receive (params U) (eraseState U.node.ac) U.time m).envelopes =
          U.node.ac.envelopes := by
        simp only [m, AC.receive]
        split <;> rfl
      exact fun _ hx => (hm.trans hr).symm ▸ hx
    · exact h
  · exact h

private theorem ptc_act (L : Local ep p) (d : Duty) (t : Time) (ht : L.time = t)
    (hR : ∀ u, d = .receive u → u = t) (hT : ∀ u, d = .tick u → u = t) :
    LocalAppend L (Family.act L d).1 t := by
  cases d with
  | receive u =>
    obtain rfl := hR u rfl
    exact (ptc_foldl {L with time := u, inbox := []} _ _
      (fun U (o, ds) => ⟨receipts_process U o ds, ptc_process U o ds⟩)).2
  | release => exact localAppend_time_eq (ptc_release L) ht
  | tick u =>
    have h := ptc_tick (params L) (eraseState L.node.ac)
      (eraseFrame (Goldilocks.Node.frame L.node)) u L.key (frame_unique L)
    exact ⟨(h.time_eq (hT u rfl)).weaken (frame_subset_held L), fun _ hx => hx⟩
  | offer s => simp only [Family.act]; split <;> exact localAppend_eq rfl rfl
  | attest =>
    simp only [Family.act]
    have hAC : (Goldilocks.Node.acToFG L.node L.time).1.ac.tallies = L.node.ac.tallies := rfl
    split
    · exact localAppend_eq rfl rfl
    split
    · exact localAppend_eq hAC rfl
    · split <;> exact localAppend_eq hAC rfl
  | propose s =>
    have h := ptc_proposal (params L) (eraseState L.node.ac)
      (eraseFrame (Goldilocks.Node.frame L.node)) L.time (frame_unique L)
    simp only [Family.act]
    split <;> exact ⟨(h.time_eq ht).weaken (frame_subset_held L), fun _ hx => hx⟩

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

omit [DecidableEq V] in
private theorem tick_tick_time {t u : Time}
    (hd : Duty.tick u ∈ (protoOf (epbsFamily ep) E).duties t) : u = t := by
  change Duty.tick u ∈ [Duty.tick t] ++ (if t > 0 ∧ t % (4 * E.ΔAC) = 0 then
    [.propose (t / (4 * E.ΔAC)).toNat] else []) ++
    (if t % (4 * E.ΔAC) = 2 * E.ΔAC then [.offer ((t / (4 * E.ΔAC)).toNat + 1)] else []) ++
    [.receive t, .release, .attest] at hd
  split_ifs at hd <;> simpa using hd

private theorem ptc_step (ρ : Run (epbsFamily ep) E) (hv : ρ.ExecutionValid)
    (v : V) (i : Nat) (hi : i < ρ.events.length) :
    LocalAppend (Reads.atCut ⟨E, ρ⟩ v i) (Reads.atCut ⟨E, ρ⟩ v (i + 1)) (ρ.cutTime (i + 1)) := by
  let e := ρ.events[i]
  have he : ρ.events[i]? = some e := List.getElem?_eq_getElem hi
  have ht : ρ.cutTime (i + 1) = e.time := by simp only [Run.cutTime, he]
  let L := (ρ.stateBefore i v).st
  dsimp only [Reads.atCut]
  rw [ρ.stateBefore_succ he, ht]
  have hact (t : Time) (U : Local ep (pubOf E)) (d : Duty)
      (hu : U.time = t ∧ LocalAppend L U t)
      (hr : ∀ u, d = .receive u → u = t) (hk : ∀ u, d = .tick u → u = t) :
      (Family.act U d).1.time = t ∧ LocalAppend L (Family.act U d).1 t := by
    have ha := receipts_act U d
    have ht' : (match d with | .receive u => ({U with time := u} : Local ep _) | _ => U).time = t :=
      by
      cases d <;> first | exact hu.1 | exact hr _ rfl
    refine ⟨ha.1.trans ht', localAppend_trans hu.2 (ptc_act U d t hu.1 hr hk) ?_⟩
    cases d <;> exact ha.2.1
  have hown (t : Time) (U : Local ep (pubOf E)) (o : Wire.Object (Fintype.card V)) (ds)
      (hu : U.time = t ∧ LocalAppend L U t) :
      (Family.recordOwn U o ds).time = t ∧ LocalAppend L (Family.recordOwn U o ds) t :=
    let h := receipts_recordOwn U o ds
    ⟨h.1.trans hu.1, localAppend_trans hu.2
      (localAppend_time_eq (ptc_recordOwn U o ds) hu.1) h.2.1⟩
  generalize h : e = ev
  cases ev with
  | tick w t =>
    by_cases hw : v = w
    · subst w
      rw [Run.step, Function.update_self]
      exact (ρ.tick_invariant (fun U => U.time = t ∧ LocalAppend L U t) _ _ _
        (fun U d hd hu => hact t U d hu (fun u he => tick_receive_time (he ▸ hd))
          (fun u he => tick_tick_time (he ▸ hd)))
        (fun U o ds _ hu => hown t U o ds hu) ⟨rfl, localAppend_eq rfl rfl⟩).2
    · rw [Run.step, Function.update_of_ne hw]; exact localAppend_eq rfl rfl
  | deliver w o t =>
    by_cases hw : v = w
    · subst w
      rw [Run.step, Function.update_self, ρ.deliver_eq]
      let Q := fun U : Local ep (pubOf E) => U.time = t ∧ LocalAppend L U t
      have hrecv : ρ.ownKey v ∈ ρ.sel Role.localDuty := by
        have h := hv.selValid Role.localDuty
        change ρ.sel Role.localDuty = Finset.univ at h
        rw [h]; exact Finset.mem_univ _
      suffices h : Q (releaseAll (protoOf (epbsFamily ep) E) ρ.hash (ρ.ownKey v) _ _).1.st from h.2
      apply releaseAll_invariant (P := protoOf (epbsFamily ep) E) Q _ _ _ _
        (fun U x ds _ hu => hown t U x ds hu)
      let nd : Model.Node (protoOf (epbsFamily ep) E) :=
        ⟨(protoOf (epbsFamily ep) E).process L o (digests ρ.hash o),
          (ρ.stateBefore i v).seen ++ [o]⟩
      change Q (ρ.runDuties v nd (Duty.receive t :: [Duty.release])).1.st
      have h := ρ.runDuties_cons v nd (Duty.receive t) [Duty.release]
      have hn : Q (ρ.runDuties v (ρ.dutyStep v nd (.receive t)).1 [.release]).1.st := by
        apply ρ.runDuties_invariant Q v [Duty.release]
        · intro U d hd hu
          cases List.mem_singleton.mp hd
          exact hact t U .release hu (fun _ h => by cases h) (fun _ h => by cases h)
        · exact fun U x ds _ hu => hown t U x ds hu
        · refine Eq.mpr (congrArg (fun x => Q x.1.st) (ρ.dutyStep_eq v nd (Duty.receive t))) ?_
          simp only [show (protoOf (epbsFamily ep) E).role (.receive t) = .localDuty from rfl,
            hrecv, ↓reduceIte]
          apply releaseAll_invariant (P := protoOf (epbsFamily ep) E) Q _ _ _ _
            (fun U x ds _ hu => hown t U x ds hu)
          exact ⟨(receipts_act _ (.receive t)).1,
            (ptc_foldl {nd.st with time := t, inbox := []} _ _
              (fun U (o, ds) => ⟨receipts_process U o ds, ptc_process U o ds⟩)).2⟩
      exact h.symm ▸ hn
    · rw [Run.step, Function.update_of_ne hw]; exact localAppend_eq rfl rfl
  | restart w t =>
    by_cases hw : v = w
    · subst w; rw [Run.step, Function.update_self]; exact localAppend_eq rfl rfl
    · rw [Run.step, Function.update_of_ne hw]; exact localAppend_eq rfl rfl

private theorem new_tally (ρ : Run (epbsFamily ep) E) (hv : ρ.ExecutionValid)
    (v : V) {i : Nat} (hi : i < ρ.events.length) {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt ⟨E, ρ⟩ v i) :
    q.time = ρ.cutTime (i+1) ∧ PtcBacked q (Reads.atCut ⟨E, ρ⟩ v (i+1)).node.ac ∧
      q.frame.tree ⊆ heldTree (Reads.atCut ⟨E, ρ⟩ v (i+1)) := by
  obtain ⟨qs, heq, hnew⟩ := (ptc_step ρ hv v i hi).1
  dsimp only [Reads.talliesAt] at hq
  rw [heq, List.length_append, Nat.add_sub_cancel, List.take_append_of_le_length (le_refl _),
    List.take_length] at hq
  exact hnew q (List.mem_reverse.mp hq)

/-- A tally's frame need not survive pruning, but its blocks stay in the local FG store. -/
theorem tally_frame_retained (ρ : Run (epbsFamily ep) E) (hv : ρ.ExecutionValid)
    (v : V) (i : Nat) (hi : i < ρ.events.length) (q : Tally (Fintype.card V))
    (hq : q ∈ Reads.talliesAt ⟨E, ρ⟩ v i) :
    q.time = ρ.cutTime (i+1) ∧
      q.frame.tree ⊆ eraseBlock '' (Reads.atCut ⟨E, ρ⟩ v (i+1)).node.fg.tree :=
  let h := new_tally ρ hv v hi hq
  ⟨h.1, h.2.2⟩

/-- Positive PTC tallies in the covering run certify an actual prior envelope release. -/
theorem injected_ptcOracle (base : Run (epbsFamily ep) E) (g : Time)
    (hv : (base.injectGST g envelopeObservations).ExecutionValid) :
    let r : (epbsSystem ep V).Run := ⟨E, base.injectGST g envelopeObservations⟩
    PtcOracle r (ReleasedPayload r) := by
  intro r v i hi q hq _ p hp B hB _ hm
  let ρ := base.injectGST g envelopeObservations
  obtain ⟨ht, hback, _⟩ := new_tally ρ hv v hi hq
  obtain ⟨P, hP, hb⟩ := hback p hp B hB hm
  obtain ⟨w, t, o, d, hle, hdisc, hc, hmsg⟩ :=
    held_envelope_disclosed_by ρ hv v (Nat.succ_le_of_lt hi) hP
  have ha := (injected_available_of_disclosure base g hv hdisc hc hmsg).mono (hle.trans_eq ht.symm)
  exact Eq.mp (congrArg (fun b => ReleasedPayload (⟨E, ρ⟩ : (epbsSystem ep V).Run) b q.time)
    (payloadId_of_binds hb).symm) ha

end Consensus.EpbsGoldilocks

end
