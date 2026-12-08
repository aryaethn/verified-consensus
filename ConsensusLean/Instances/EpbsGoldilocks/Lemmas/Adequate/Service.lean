module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Schedule
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Truncate

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}

private theorem samples_release {p : Public} (L : Family.Local ep p) :
    (Family.release L).node.ac.observations = L.node.ac.observations := by
  simp only [Family.release]
  split <;> rfl

theorem pending_ingest {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n) (ds) :
    (Family.ingest L o ds).pending ⊆ L.pending ++ [(o, ds)] := by
  classical
  have hl : L.pending ⊆ L.pending ++ [(o, ds)] := fun _ h => List.mem_append_left _ h
  unfold Family.ingest
  dsimp only
  split
  · exact hl
  split
  · exact hl
  split
  · exact hl
  split
  · split
    · exact hl
    · exact List.Subset.refl _
  split
  next => split <;> exact hl
  next => split <;> exact hl
  next => exact hl
  next =>
    split
    next =>
      split
      · generalize hU : Family.publish _ _ _ = U
        have he : U.pending = L.pending := by rw [← hU]; rfl
        split <;> exact he ▸ hl
      · exact hl
    next => exact hl

theorem ingest_inbox {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n) (ds) :
    (Family.ingest L o ds).inbox = L.inbox := by
  classical
  unfold Family.ingest
  dsimp only
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  next => split <;> rfl
  next => split <;> rfl
  next => rfl
  next =>
    split
    next =>
      split
      · generalize hU : Family.publish _ _ _ = U
        have he : U.inbox = L.inbox := by rw [← hU]; rfl
        split <;> exact he
      · rfl
    next => rfl

private theorem samples_retry {p : Public} (k : Nat) (L : Family.Local ep p) :
    L.node.ac.observations ⊆ (Family.retry k L).node.ac.observations := by
  classical
  induction k generalizing L with
  | zero => exact List.Subset.refl _
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact List.Subset.refl _
    · rename_i e _
      let U := {L with pending := L.pending.erase e}
      have h := observations_ingest U e.1 e.2
      apply List.Subset.trans _ (ih _)
      rw [samples_release (Family.ingest U e.1 e.2)]
      exact h

private theorem samples_ingest_release {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n)
    (ds) : L.node.ac.observations ⊆
      (Family.release (Family.ingest L o ds)).node.ac.observations := by
  rw [samples_release]
  exact observations_ingest L o ds

set_option backward.isDefEq.respectTransparency false in
theorem samples_recordOwn {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n) (ds) :
    L.node.ac.observations ⊆ (Family.recordOwn L o ds).node.ac.observations := by
  classical
  let L' := Family.noteProposals L [o] ds
  let U := Family.release (Family.ingest L' o ds)
  let R := Family.retry (if L.atTick then 0 else U.pending.length) U
  have h : L.node.ac.observations ⊆ R.node.ac.observations :=
    List.Subset.trans (samples_ingest_release L' o ds) (samples_retry _ U)
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem proposed_self_digest {p : Public} (L : Family.Local ep p) (s : Nat)
    (i : Wire.Item p.n) (cs : List (Wire.Object p.n))
    (hk : L.node.ac.proposerKey = L.key)
    (hi : (.item i, cs) ∈ (Family.act L (.propose s)).2)
    (hb : i.header.bid.builder = L.key) : i.input = i.header.bid.digest := by
  classical
  let sp := Family.params L
  let A := eraseState L.node.ac
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  let a := AC.proposal sp A Φ L.time
  have hr : (Goldilocks.Node.acProposal L.node L.time).2.2 = a.2 := rfl
  simp only [Family.act, hr] at hi
  have hjoined : AC.joined sp A L.time := by
    by_contra hn
    have he : a.2 = none := by simp only [a, AC.proposal, hn, not_false_eq_true, ↓reduceIte]
    rw [he] at hi
    exact List.not_mem_nil hi
  simp only [a, AC.proposal, hjoined, not_true_eq_false, ↓reduceIte,
    List.mem_singleton, Prod.mk.injEq, Msg.item.injEq] at hi
  obtain ⟨rfl, _⟩ := hi
  let bids := A.offers.filter fun b => b.slot = sp.slot L.time ∧ b.builder ≠ A.proposerKey
  let own : Bid p.n := ⟨sp.slot L.time, A.proposerKey, A.input, 0⟩
  change (bids.head?.getD own).builder = L.key at hb
  change A.input = (bids.head?.getD own).digest
  cases he : bids.head? with
  | none => rfl
  | some b =>
    rw [he] at hb
    have hmem : b ∈ bids := List.mem_of_getElem? (by simpa only [List.head?_eq_getElem?] using he)
    exact ((of_decide_eq_true (List.mem_filter.mp hmem).2).2 (hb.trans hk.symm)).elim

private theorem proposerKey_optimistic (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) : (AC.optimistic sp A Φ t).proposerKey = A.proposerKey := by
  unfold AC.optimistic
  dsimp only
  split <;> split <;> (try rfl) <;> simp only [AC.record] <;> split <;> rfl

private theorem proposerKey_tryHead (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tryHead sp A Φ t k).1.proposerKey = A.proposerKey := by
  unfold AC.tryHead
  dsimp only
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  rw [proposerKey_optimistic]
  unfold AC.receive
  rfl

private theorem proposerKey_message {p : Public} (L : Family.Local ep p) (m : Message p.n) :
    (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac.proposerKey = L.node.ac.proposerKey := by
  change (AC.tryHead _
    (AC.optimistic _ (AC.receive _ (eraseState L.node.ac) _ m) _ _) _ _ _).1.proposerKey = _
  rw (config := {transparency := .default}) [proposerKey_tryHead, proposerKey_optimistic]
  cases m <;> simp only [AC.receive] <;> (first | rfl | split <;> rfl)

private theorem proposerKey_block {p : Public} (L : Family.Local ep p) (B : Beacon p.n) :
    (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac.proposerKey = L.node.ac.proposerKey := by
  classical
  unfold Goldilocks.Node.onBlock
  split <;> try rfl
  split <;> try rfl
  change (AC.tryHead _
    (AC.optimistic _ (if _ then eraseState L.node.ac else _) _ _) _ _ _).1.proposerKey = _
  rw (config := {transparency := .default}) [proposerKey_tryHead, proposerKey_optimistic]
  split <;> rfl

private theorem proposerKey_tick (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tick sp A Φ t k).1.proposerKey = A.proposerKey := by
  have hr (s : Nat) : (AC.regular sp A Φ t s).proposerKey = A.proposerKey := by
    unfold AC.regular
    dsimp only
    split <;> (try rfl)
    split <;> (try rfl)
    unfold AC.record
    split <;> rfl
  unfold AC.tick
  dsimp only
  split <;> try rfl
  split
  · exact proposerKey_tryHead ..
  split <;> try rfl
  split <;> dsimp only [AC.receive] <;> split <;> first | rfl | exact hr _

private def localProposer {p : Public} (L : Family.Local ep p) : Fin p.n := L.node.ac.proposerKey

set_option backward.isDefEq.respectTransparency false in
private theorem proposerKey_ingest {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) :
    localProposer (Family.ingest L o ds) = localProposer L := by
  classical
  unfold Family.ingest
  dsimp only
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split
  next =>
    split
    · exact proposerKey_message ..
    · rfl
  next => split <;> rfl
  next => rfl
  next =>
    rename_i i _
    split
    next =>
      rename_i k s dg _ _
      split
      · let B := i.beacon ep.genesisRoot dg k
        let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let decl := Function.update L.node.ac.declarations B.root
          ⟨held, i.header.heads.support ∩ held⟩
        let W : Family.Local ep p := {L with
          seen := o :: L.seen
          node := {L.node with ac := {L.node.ac with declarations := decl}}}
        generalize hU :
          Family.publish W (some o) (Goldilocks.Node.onBlock W.key W.node W.time B) = U
        have he : localProposer U = localProposer L := by
          rw [← hU]
          exact proposerKey_block W B
        split <;> exact he
      · rfl
    next => rfl

private theorem proposerKey_release {p : Public} (L : Family.Local ep p) :
    localProposer (Family.release L) = localProposer L := by
  simp only [Family.release]
  split <;> rfl

private theorem proposerKey_retry {p : Public} (L : Family.Local ep p) (k : Nat) :
    localProposer (Family.retry k L) = localProposer L := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    simp only [Family.retry]
    split
    · rfl
    · rw [ih, proposerKey_release, proposerKey_ingest]
      rfl

private theorem proposerKey_process {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) :
    localProposer (Family.process L o ds) = localProposer L := by
  unfold Family.process
  have hr : localProposer (Family.noteProposals L o.parts ds) = localProposer L := rfl
  refine List.foldlRecOn (motive := fun U => localProposer U = localProposer L) _ _ hr ?_
  intro U hu x _
  rwa [proposerKey_retry, proposerKey_release, proposerKey_ingest]

private def ProposerKey {p : Public} (L : Family.Local ep p) : Prop :=
  localProposer L = L.key

set_option backward.isDefEq.respectTransparency false in
private theorem ProposerKey.recordOwn {p : Public} {L : Family.Local ep p} (h : ProposerKey L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) :
    ProposerKey (Family.recordOwn L o ds) := by
  have hr : (Family.recordOwn L o ds).key = L.key :=
    congrArg Prod.fst (Family.recordOwn_key_time L o ds)
  unfold ProposerKey
  rw [hr]
  let R := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
  let U := Family.retry (if L.atTick then 0 else R.pending.length) R
  have hR : localProposer U = L.key := by
    unfold U
    rw [proposerKey_retry, proposerKey_release, proposerKey_ingest]
    exact h
  simp only [Family.recordOwn]
  exact hR

set_option backward.isDefEq.respectTransparency false in
private theorem ProposerKey.act {p : Public} {L : Family.Local ep p} (h : ProposerKey L)
    (d : Duty) : ProposerKey (Family.act L d).1 := by
  unfold ProposerKey
  have hk : (Family.act L d).1.key = L.key := congrArg Prod.fst (Family.act_key_time L d)
  rw [hk]
  cases d with
  | receive t =>
    let f := fun (U : Family.Local ep p) (e : Wire.Object p.n × List (Wire.Item p.n × Nat)) =>
      Family.process U e.1 e.2
    change localProposer (L.inbox.foldl f {L with time := t, inbox := []}) = L.key
    exact List.foldlRecOn (motive := fun U => localProposer U = L.key) L.inbox f
      (b := {L with time := t, inbox := []}) (show localProposer L = L.key from h)
      (fun U hU e _ => (proposerKey_process U e.1 e.2).trans hU)
  | release => exact (proposerKey_release L).trans h
  | retry => exact (proposerKey_retry L _).trans h
  | offer s => simp only [Family.act]; split <;> exact h
  | tick t => exact (proposerKey_tick (Family.params L) (eraseState L.node.ac)
      (eraseFrame (Goldilocks.Node.frame L.node)) t L.key).trans h
  | propose =>
    have hp : (Goldilocks.Node.acProposal L.node L.time).1.ac.proposerKey =
        L.node.ac.proposerKey := by
      change (AC.proposal (Family.params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) L.time).1.proposerKey = _
      simp only [AC.proposal]
      split <;> rfl
    simp only [Family.act]
    split <;> exact hp.trans h
  | attest =>
    by_cases hg : ¬ (Family.params L).toParams.IsPublic L.time
    · simpa only [Family.act, ite_eq_left hg] using (show localProposer L = L.key from h)
    · simp only [Family.act, ite_eq_right hg]
      cases (Goldilocks.Node.acToFG L.node L.time).2.2 with
      | none => exact h
      | some B =>
        dsimp only
        cases (Goldilocks.Node.acToFG L.node L.time).1.fg.attest
            (Goldilocks.Node.acToFG L.node L.time).1.record L.key B <;> exact h

theorem proposal_key_at_release {r : (epbsSystem ep V).Run} {i s : Nat}
    (w : V) (hpos : 0 < s) (htick : r.2.events[i]? = some (.tick w (4 * r.1.ΔAC * s)))
    {o : Wire.Object (Fintype.card V)} (ho : o ∈ r.2.releasesAt i)
    {it : Wire.Item (Fintype.card V)} (hm : o.msg = .item it) :
    it.header.bid.builder = r.2.ownKey w → it.input = it.header.bid.digest := by
  let Q : Family.Local ep (pubOf r.1) → Prop := fun L =>
    ProposerKey L ∧ L.key = r.2.ownKey w
  have ha (L) (d) (h : Q L) : Q (Family.act L d).1 :=
    ⟨h.1.act d, (congrArg Prod.fst (Family.act_key_time L d)).trans h.2⟩
  have hr (L) (x) (ds) (h : Q L) : Q (Family.recordOwn L x ds) :=
    ⟨h.1.recordOwn x ds, (congrArg Prod.fst (Family.recordOwn_key_time L x ds)).trans h.2⟩
  have hcut : ∀ j, Q (Reads.atCut r w j) := by
    intro j
    induction j with
    | zero => exact ⟨rfl, rfl⟩
    | succ j ih =>
      unfold Reads.atCut at ih ⊢
      cases he : r.2.events[j]? with
      | none =>
        simpa only [Run.stateBefore, List.take_add_one, he, Option.toList_none, List.append_nil]
          using ih
      | some e =>
        rw [r.2.stateBefore_succ he]
        by_cases hw : e.node = w
        · cases e with
          | tick x t =>
            change x = w at hw
            subst x
            simp only [Run.step, Function.update_self]
            exact r.2.tick_invariant Q _ w t (fun L d _ => ha L d)
              (fun L x ds _ => hr L x ds) ih
          | deliver x o t =>
            change x = w at hw
            subst x
            simp only [Run.step, Function.update_self]
            exact r.2.deliver_invariant Q _ w o t (fun L d _ => ha L d)
              (fun L x ds _ => hr L x ds) ih
          | restart x t =>
            change x = w at hw
            subst x
            simp only [Run.step, Function.update_self]
            exact ih
        · cases e <;> simp only [Event.node] at hw <;>
            simpa only [Run.step, Function.update_of_ne (Ne.symm hw)] using ih
  obtain ⟨L, _, ⟨cs, hc, _⟩, _, _, hL⟩ := released_item_propose hpos htick ho hm
  have h := hL Q ha hr (fun _ _ _ h => h) (hcut i)
  intro hb
  exact proposed_self_digest L s it cs h.1 hc (hb.trans h.2.symm)

/-- Locally offered bytes agree with the digest of the bid that advertised them. -/
def OfferedDigest {p : Public} (L : Family.Local ep p) : Prop :=
  ∀ x ∈ L.offered, x.2 = x.1.digest

theorem offeredDigest_iff {p : Public} (L : Family.Local ep p) :
    OfferedDigest L ↔ ∀ x ∈ L.offered, x.2 = x.1.digest := by rfl

theorem OfferedDigest.lookup {p : Public} {L : Family.Local ep p} (h : OfferedDigest L)
    {b : Bid p.n} {data : Nat} (hb : L.offered.lookup b = some data) : data = b.digest := by
  obtain ⟨xs, ys, hL, _⟩ := List.lookup_eq_some_iff.mp hb
  exact h (b, data) (hL ▸ List.mem_append_right xs List.mem_cons_self)

theorem offered_ingest {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n) (ds) :
    (Family.ingest L o ds).offered = L.offered := by
  unfold Family.ingest
  dsimp only
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split
  next => split <;> rfl
  next => split <;> rfl
  next => rfl
  next =>
    split
    next =>
      split
      · generalize hU : Family.publish _ _ _ = U
        have he : U.offered = L.offered := by rw [← hU]; rfl
        split <;> exact he
      · rfl
    next => rfl

theorem offered_release {p : Public} (L : Family.Local ep p) :
    (Family.release L).offered = L.offered := by
  simp only [Family.release]
  split <;> rfl

private theorem offered_retry {p : Public} (L : Family.Local ep p) (k : Nat) :
    (Family.retry k L).offered = L.offered := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    simp only [Family.retry]
    split
    · rfl
    · rw [ih, offered_release, offered_ingest]

private theorem offered_process {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n) (ds) :
    (Family.process L o ds).offered = L.offered := by
  unfold Family.process
  have hr : (Family.noteProposals L o.parts ds).offered = L.offered := rfl
  refine List.foldlRecOn (motive := fun (U : Family.Local ep p) => U.offered = L.offered) _ _ hr ?_
  intro U hu x _
  rwa [offered_retry, offered_release, offered_ingest]

theorem OfferedDigest.recordOwn {p : Public} {L : Family.Local ep p} (h : OfferedDigest L)
    (o : Wire.Object p.n) (ds) : OfferedDigest (Family.recordOwn L o ds) := by
  let R := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
  have hr : (Family.retry (if L.atTick then 0 else R.pending.length) R).offered = L.offered := by
    rw [offered_retry, offered_release, offered_ingest]
    rfl
  have he : (Family.recordOwn L o ds).offered = L.offered := by
    unfold Family.recordOwn
    dsimp only
    exact hr
  intro x hx
  exact h x (he ▸ hx)

theorem OfferedDigest.act {p : Public} {L : Family.Local ep p} (h : OfferedDigest L)
    (d : Duty) : OfferedDigest (Family.act L d).1 := by
  cases d with
  | receive t =>
    intro x hx
    apply h x
    let f := fun (U : Family.Local ep p) (e : Wire.Object p.n × List (Wire.Item p.n × Nat)) =>
      Family.process U e.1 e.2
    change x ∈ (L.inbox.foldl f {L with time := t, inbox := []}).offered at hx
    have he := List.foldlRecOn (motive := fun U : Family.Local ep p => U.offered = L.offered)
      L.inbox f (b := {L with time := t, inbox := []}) rfl
      (fun U hU (e : Wire.Object p.n × List (Wire.Item p.n × Nat)) _ =>
        (offered_process U e.1 e.2).trans hU)
    exact he ▸ hx
  | release => exact fun x hx => h x (offered_release L ▸ hx)
  | retry => exact fun x hx => h x (offered_retry L _ ▸ hx)
  | offer s =>
    simp only [Family.act]
    split
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact h x hx
    · exact h
  | tick => exact h
  | propose => simp only [Family.act]; split <;> exact h
  | attest =>
    simp only [Family.act]
    split <;> (try exact h); split <;> (try exact h); split <;> exact h

set_option backward.isDefEq.respectTransparency false in
theorem new_queued_envelope_binds {p : Public} (L : Family.Local ep p)
    (P : Envelope p.n) (cs : List (Wire.Object p.n))
    (hself : ∀ B u, (B, u) ∈ L.node.ac.blocks → B.proposer = L.key →
      B.acPayload.bid.builder = L.key → B.parent.isSome = true → B.input = B.acPayload.bid.digest)
    (hoffer : ∀ b data, L.offered.lookup b = some data → data = b.digest)
    (hnew : (.data (.ac (.envelope P)), cs) ∉ L.outbox)
    (hout : (.data (.ac (.envelope P)), cs) ∈ (Family.release L).outbox) :
    P.signer = L.key ∧ ∃ B u, (B, u) ∈ L.node.ac.blocks ∧ P.Binds B id := by
  classical
  simp only [Family.release] at hout
  split at hout
  · exact (hnew hout).elim
  rename_i B hchosen
  rcases List.mem_append.mp hout with hout | hout
  · exact (hnew hout).elim
  have ho := List.mem_singleton.mp hout
  injection ho with hm hc
  injection hm with hb
  injection hb with hp
  injection hp with hp'
  subst P
  split at hchosen
  · contradiction
  have hB := List.mem_filter.mp (List.mem_of_find?_eq_some hchosen)
  obtain ⟨⟨D,u⟩, hD, rfl⟩ := List.mem_map.mp hB.1
  have hf := hB.2
  simp only [Bool.and_eq_true, beq_iff_eq] at hf
  have hk : D.acPayload.bid.builder = L.key := hf.1.1
  refine ⟨rfl, D, u, hD, hk.symm, hf.1.2.symm, rfl, ?_⟩
  simp only [id_eq]
  by_cases hs : D.proposer = L.key
  · rw (config := {transparency := .default}) [ite_eq_left hs]
    exact hself D u hD hs hk hf.2
  · rw (config := {transparency := .default}) [ite_eq_right hs]
    have hel := List.find?_some hchosen
    simp only [decide_eq_true_eq] at hel
    rw (config := {transparency := .default}) [ite_eq_right hs] at hel
    cases hlook : L.offered.lookup D.acPayload.bid with
    | none => simp [hlook] at hel
    | some data => exact hoffer _ data hlook

/-- Observations, including those recorded on own release, persist through restarts. -/
theorem samples_mono (ρ : Run (epbsFamily ep) E) (v : V) {i j : Nat} (hij : i ≤ j) :
    Reads.samples (Reads.atCut ⟨E, ρ⟩ v i).node.ac ⊆
      Reads.samples (Reads.atCut ⟨E, ρ⟩ v j).node.ac := by
  induction j with
  | zero => exact (Nat.eq_zero_of_le_zero hij) ▸ List.Subset.refl _
  | succ j ih =>
    by_cases h : i ≤ j
    · refine List.Subset.trans (ih h) ?_
      simp only [Reads.samples, Reads.atCut]
      cases he : ρ.events[j]? with
      | none =>
        have hlen := List.getElem?_eq_none_iff.mp he
        have htake : ρ.events.take j = ρ.events.take (j + 1) :=
          (List.take_of_length_le hlen).trans
            (List.take_of_length_le (hlen.trans (Nat.le_succ j))).symm
        exact (congrArg (fun es => (es.foldl ρ.step ρ.initWorld v).st.node.ac.observations)
          htake) ▸
          List.Subset.refl _
      | some e =>
        let Q := fun L : Family.Local ep (pubOf E) =>
          (ρ.stateBefore j v).st.node.ac.observations ⊆ L.node.ac.observations
        rw [ρ.stateBefore_succ he]
        cases e with
        | tick w t =>
          by_cases hw : v = w
          · subst w
            rw [Run.step, Function.update_self]
            exact ρ.tick_invariant Q _ _ _
              (fun L d _ h => List.Subset.trans h (observations_act L d))
              (fun L o ds _ h => List.Subset.trans h (samples_recordOwn L o ds))
              (List.Subset.refl _)
          · rw [Run.step, Function.update_of_ne hw]
        | deliver w o t =>
          by_cases hw : v = w
          · subst w
            rw [Run.step, Function.update_self]
            exact ρ.deliver_invariant Q _ _ _ _
              (fun L d _ h => List.Subset.trans h (observations_act L d))
              (fun L o ds _ h => List.Subset.trans h (samples_recordOwn L o ds))
              (List.Subset.refl _)
          · rw [Run.step, Function.update_of_ne hw]
        | restart w t =>
          by_cases hw : v = w
          · subst w
            rw [Run.step, Function.update_self]; exact List.Subset.refl _
          · rw [Run.step, Function.update_of_ne hw]
    · exact (show i = j + 1 by omega) ▸ List.Subset.refl _

end Consensus.EpbsGoldilocks

end
