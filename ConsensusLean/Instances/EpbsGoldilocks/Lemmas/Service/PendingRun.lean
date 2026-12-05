module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Pending
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.CallLog
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Reads
import ConsensusLean.Lemmas.Model.Canonical.Inject
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Carried
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Tick
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.DutyFold

public section

/-! # Queued items are blocked or stale at every cut

A queued block item is *stale* when its parent is stored at a slot no earlier than the item's own
slot: the FG state transition refuses it whatever happens to its payload dependency. At every cut
each queued item misses its dependency or is stale (`pendingOK_atCut`). Deliveries retry after
every write; at a tick the trailing `.retry` duty retries, and the only later writes are the
node's own current-slot envelopes and their samples, which can unblock only children of
current-slot parents, and queued items are never of a later slot. -/

namespace Consensus.EpbsGoldilocks.Family

open Wire

variable {ep : EpbsParams} {p : Model.Public}

/-- A queued item whose parent is stored at a slot no earlier than its own. -/
def Stale (L : Local ep p) (o : Object p.n) : Prop :=
  ∃ i P, o.msg = .item i ∧ L.node.fg.blocks (parentRoot ep.genesisRoot i.parent) = some P ∧
    i.slot ≤ P.slot

theorem stale_iff (L : Local ep p) (o : Object p.n) : Stale L o ↔
    ∃ i P, o.msg = .item i ∧ L.node.fg.blocks (parentRoot ep.genesisRoot i.parent) = some P ∧
      i.slot ≤ P.slot := Iff.rfl

/-- Every queued item misses its dependency or is stale. -/
def PendingOK (L : Local ep p) : Prop :=
  ∀ e ∈ L.pending, missingDependency L e.1 ∨ Stale L e.1

theorem pendingOK_iff (L : Local ep p) : PendingOK L ↔
    ∀ e ∈ L.pending, missingDependency L e.1 ∨ Stale L e.1 := Iff.rfl

/-- Queued items are of a slot no later than the node's clock. -/
def SlotBound (L : Local ep p) : Prop :=
  ∀ e ∈ L.pending, ∀ i, e.1.msg = .item i → i.slot ≤ (params L).slot L.time

theorem slotBound_iff (L : Local ep p) : SlotBound L ↔
    ∀ e ∈ L.pending, ∀ i, e.1.msg = .item i → i.slot ≤ (params L).slot L.time := Iff.rfl

theorem PendingBlocked.pendingOK {L : Local ep p} (h : PendingBlocked L) : PendingOK L :=
  fun e he => Or.inl ((pendingBlocked_iff L).mp h e he)

/-- **Transfer.** From `L` to `U`: the queue shrinks, stored blocks stay and new ones are of slot
`s`, payloads newly ready are of slot `s`, and `L`'s queued items are of slot at most `s`. -/
theorem PendingOK.transfer {L U : Local ep p} (h : PendingOK L) {s : Nat}
    (hs : ∀ e ∈ L.pending, ∀ i, e.1.msg = .item i → i.slot ≤ s)
    (hq : U.pending ⊆ L.pending)
    (hb : ∀ ρ X, L.node.fg.blocks ρ = some X → U.node.fg.blocks ρ = some X)
    (hnew : ∀ ρ X, U.node.fg.blocks ρ = some X → L.node.fg.blocks ρ = some X ∨ X.slot = s)
    (hready : ∀ P : Beacon p.n, ReadyPayload P U.node.ac.holds U.node.ac.sampled id →
      ReadyPayload P L.node.ac.holds L.node.ac.sampled id ∨ P.slot = s) :
    PendingOK U := by
  intro e he
  have heL := hq he
  rcases h e heL with ⟨i, hi, hm⟩ | ⟨i, P, hi, hP, hle⟩
  · have hsl := hs e heL i hi
    cases hU : U.node.fg.blocks (parentRoot ep.genesisRoot i.parent) with
    | none =>
      left
      refine ⟨i, hi, ?_⟩
      rw [hU]
      trivial
    | some X =>
      cases hL : L.node.fg.blocks (parentRoot ep.genesisRoot i.parent) with
      | none =>
        rcases hnew _ X hU with h' | h'
        · rw [hL] at h'; cases h'
        · exact Or.inr ⟨i, X, hi, hU, h' ▸ hsl⟩
      | some X' =>
        have hXX : X = X' := by
          have := hb _ X' hL
          rw [hU] at this
          exact Option.some.inj this
        subst hXX
        rw [hL] at hm
        obtain ⟨hpp, hnr⟩ := hm
        by_cases hr : ReadyPayload X U.node.ac.holds U.node.ac.sampled id
        · rcases hready X hr with h' | h'
          · exact absurd h' hnr
          · exact Or.inr ⟨i, X, hi, hU, h' ▸ hsl⟩
        · left
          refine ⟨i, hi, ?_⟩
          rw [hU]
          exact ⟨hpp, hr⟩
  · exact Or.inr ⟨i, P, hi, hb _ P hP, hle⟩

/-! ## Frames of a handler at a tick -/

private theorem obs_optimistic (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) : (AC.optimistic sp A Φ t).observations = A.observations := by
  have hr (U : State sp.n) (x : Node) : (AC.record sp U Φ x).observations = U.observations := by
    unfold AC.record
    split <;> rfl
  simp only [AC.optimistic]
  split <;> split_ifs <;> first | rfl | rw [hr]

private theorem obs_tryHead (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tryHead sp A Φ t k).1.observations = A.observations := by
  simp only [AC.tryHead]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  · rw [obs_optimistic]
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem onMessage_observations (L : Local ep p) (m : Message p.n) :
    (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac.observations =
      (AC.receive (params L) (eraseState L.node.ac) L.time m).observations := by
  let sp := params L
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  let A := AC.receive sp (eraseState L.node.ac) L.time m
  change (AC.tryHead sp (AC.optimistic sp A Φ L.time) Φ L.time L.key).1.observations = _
  rw [obs_tryHead, obs_optimistic]

theorem onMessage_fg (L : Local ep p) (m : Message p.n) :
    (Goldilocks.Node.onMessage L.key L.node L.time m).1.fg = L.node.fg := rfl

/-- The sample identity of an envelope. -/
def envObs {n : Nat} (e : Envelope n) : SampleObs := ⟨e.slot, e.root, e.payload⟩

/-- From `L` to `U`: stored blocks, the queue and the clock are unchanged, and the only new
envelope and sample, if any, are those of `en`. -/
def EnvFrame (L U : Local ep p) (en : Option (Envelope p.n)) : Prop :=
  (∀ ρ, U.node.fg.blocks ρ = L.node.fg.blocks ρ) ∧ U.pending = L.pending ∧ U.time = L.time ∧
    (∀ x ∈ U.node.ac.envelopes, x ∈ L.node.ac.envelopes ∨ some x.1 = en) ∧
    ∀ x ∈ U.node.ac.observations, x ∈ L.node.ac.observations ∨ ∃ e, en = some e ∧ x.1 = envObs e

theorem envFrame_iff (L U : Local ep p) (en : Option (Envelope p.n)) : EnvFrame L U en ↔
    (∀ ρ, U.node.fg.blocks ρ = L.node.fg.blocks ρ) ∧ U.pending = L.pending ∧ U.time = L.time ∧
      (∀ x ∈ U.node.ac.envelopes, x ∈ L.node.ac.envelopes ∨ some x.1 = en) ∧
      ∀ x ∈ U.node.ac.observations, x ∈ L.node.ac.observations ∨
        ∃ e, en = some e ∧ x.1 = envObs e := Iff.rfl

theorem EnvFrame.of_eq {L U : Local ep p} (hb : ∀ ρ, U.node.fg.blocks ρ = L.node.fg.blocks ρ)
    (hq : U.pending = L.pending) (ht : U.time = L.time)
    (he : U.node.ac.envelopes = L.node.ac.envelopes)
    (ho : U.node.ac.observations = L.node.ac.observations) (en : Option (Envelope p.n)) :
    EnvFrame L U en :=
  ⟨hb, hq, ht, fun _ hx => Or.inl (he ▸ hx), fun _ hx => Or.inl (ho ▸ hx)⟩

theorem EnvFrame.refl (L : Local ep p) (en) : EnvFrame L L en :=
  .of_eq (fun _ => rfl) rfl rfl rfl rfl en

theorem EnvFrame.trans {L M U : Local ep p} {en} (h₁ : EnvFrame L M en) (h₂ : EnvFrame M U en) :
    EnvFrame L U en := by
  refine ⟨fun ρ => (h₂.1 ρ).trans (h₁.1 ρ), h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1,
    fun x hx => ?_, fun x hx => ?_⟩
  · rcases h₂.2.2.2.1 x hx with h | h
    · exact h₁.2.2.2.1 x h
    · exact Or.inr h
  · rcases h₂.2.2.2.2 x hx with h | h
    · exact h₁.2.2.2.2 x h
    · exact Or.inr h

/-- **Readiness under a frame.** A payload newly ready after an `EnvFrame` with envelope `e` is
of `e`'s slot. -/
theorem EnvFrame.ready {L U : Local ep p} {en} (h : EnvFrame L U en) (P : Beacon p.n)
    (hr : ReadyPayload P U.node.ac.holds U.node.ac.sampled id) :
    ReadyPayload P L.node.ac.holds L.node.ac.sampled id ∨ ∃ e, en = some e ∧ P.slot = e.slot := by
  obtain ⟨P', ⟨u, hu⟩, hb, ⟨w, hw⟩⟩ := hr
  rcases h.2.2.2.1 _ hu with hu' | hu'
  · rcases h.2.2.2.2 _ hw with hw' | ⟨e, rfl, he⟩
    · exact Or.inl ⟨P', ⟨u, hu'⟩, hb, ⟨w, hw'⟩⟩
    · refine Or.inr ⟨e, rfl, ?_⟩
      have : P'.slot = e.slot := congrArg PayloadId.slot he
      rw [← this]
      exact hb.2.1.symm
  · obtain ⟨e, rfl⟩ : ∃ e, en = some e := ⟨P', hu'.symm⟩
    refine Or.inr ⟨e, rfl, ?_⟩
    have : P' = e := Option.some.inj hu'
    rw [← this]
    exact hb.2.1.symm

/-- **PendingOK under a frame** whose envelope, if any, is of a slot at least that of every
queued item. -/
theorem PendingOK.envFrame {L U : Local ep p} (h : PendingOK L) {en} (hf : EnvFrame L U en)
    (hs : ∀ e, en = some e → ∀ q ∈ L.pending, ∀ i, q.1.msg = .item i → i.slot ≤ e.slot) :
    PendingOK U := by
  intro q hq
  have hqL : q ∈ L.pending := hf.2.1 ▸ hq
  rcases h q hqL with ⟨i, hi, hm⟩ | ⟨i, P, hi, hP, hle⟩
  · cases hU : U.node.fg.blocks (parentRoot ep.genesisRoot i.parent) with
    | none => exact Or.inl ⟨i, hi, by rw [hU]; trivial⟩
    | some X =>
      have hL : L.node.fg.blocks (parentRoot ep.genesisRoot i.parent) = some X :=
        (hf.1 _).symm.trans hU
      rw [hL] at hm
      obtain ⟨hpp, hnr⟩ := hm
      by_cases hr : ReadyPayload X U.node.ac.holds U.node.ac.sampled id
      · rcases hf.ready X hr with h' | ⟨e, he, hX⟩
        · exact absurd h' hnr
        · exact Or.inr ⟨i, X, hi, hU, hX ▸ hs e he q hqL i hi⟩
      · exact Or.inl ⟨i, hi, by rw [hU]; exact ⟨hpp, hr⟩⟩
  · exact Or.inr ⟨i, P, hi, (hf.1 _).trans hP, hle⟩

/-- **PendingOK depends only on the queue, stored blocks and payload receipts.** -/
theorem PendingOK.congr {L U : Local ep p} (h : PendingOK L) (hq : U.pending = L.pending)
    (hb : ∀ ρ, U.node.fg.blocks ρ = L.node.fg.blocks ρ)
    (he : U.node.ac.envelopes = L.node.ac.envelopes)
    (ho : U.node.ac.observations = L.node.ac.observations) : PendingOK U := by
  have hr : ∀ P : Beacon p.n, ReadyPayload P U.node.ac.holds U.node.ac.sampled id →
      ReadyPayload P L.node.ac.holds L.node.ac.sampled id := by
    intro P ⟨P', ⟨u, hu⟩, hb', ⟨w, hw⟩⟩
    exact ⟨P', ⟨u, he ▸ hu⟩, hb', ⟨w, ho ▸ hw⟩⟩
  intro q hq'
  have hqL : q ∈ L.pending := hq ▸ hq'
  rcases h q hqL with ⟨i, hi, hm⟩ | ⟨i, P, hi, hP, hle⟩
  · cases hU : U.node.fg.blocks (parentRoot ep.genesisRoot i.parent) with
    | none => exact Or.inl ⟨i, hi, by rw [hU]; trivial⟩
    | some X =>
      have hL : L.node.fg.blocks (parentRoot ep.genesisRoot i.parent) = some X :=
        (hb _).symm.trans hU
      rw [hL] at hm
      obtain ⟨hpp, hnr⟩ := hm
      exact Or.inl ⟨i, hi, by rw [hU]; exact ⟨hpp, fun h' => hnr (hr X h')⟩⟩
  · exact Or.inr ⟨i, P, hi, (hb _).trans hP, hle⟩

private theorem receive_frame (sp : Goldilocks.AC.ACParams) (A : State sp.n) (t : Time)
    (m : Message sp.n) (hobs : ∀ x, m ≠ .observation x) (en : Option (Envelope sp.n))
    (hen : ∀ e, m = .envelope e → en = some e) :
    (∀ x ∈ (AC.receive sp A t m).envelopes, x ∈ A.envelopes ∨ some x.1 = en) ∧
      (AC.receive sp A t m).observations = A.observations := by
  classical
  cases m with
  | head v => exact ⟨fun x hx => Or.inl hx, rfl⟩
  | ptc v => exact ⟨fun x hx => Or.inl hx, rfl⟩
  | bid b =>
    refine ⟨fun x hx => Or.inl ?_, ?_⟩ <;> simp only [AC.receive] at * <;> split_ifs at * <;>
      first | exact hx | rfl
  | envelope e =>
    refine ⟨fun x hx => ?_, ?_⟩
    · simp only [AC.receive] at hx
      split_ifs at hx
      · exact Or.inl hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr (hen e rfl).symm
        · exact Or.inl hx
    · simp only [AC.receive]; split_ifs <;> rfl
  | observation x => exact absurd rfl (hobs x)

/-- **Ingesting a non-item, non-observation object** changes at most the envelope `en` it says. -/
theorem ingest_envFrame (L : Local ep p) {o : Object p.n} (ds : List (Item p.n × Nat))
    (hi : ∀ i, o.msg ≠ .item i) (hobs : ∀ x, o.msg ≠ .data (.ac (.observation x)))
    (en : Option (Envelope p.n)) (hen : ∀ e, o.msg = .data (.ac (.envelope e)) → en = some e) :
    EnvFrame L (ingest L o ds) en := by
  classical
  have hnm : ¬ missingDependency L o := by
    rintro ⟨i, h, -⟩
    exact hi i h
  by_cases hw : Forwarding o
  · unfold ingest; simp only [hw, ite_true]; exact .refl L en
  by_cases hs : o ∈ L.seen
  · unfold ingest; simp only [hw, hs, ite_true, ite_false]; exact .refl L en
  by_cases hf : futureSlot L o
  · unfold ingest; simp only [hw, hs, hf, ite_true, ite_false]; exact .refl L en
  unfold ingest
  simp only [hw, hs, hf, hnm, ite_false]
  split
  · rename_i m hm
    split
    · have hr := receive_frame (params L) (eraseState L.node.ac) L.time m
        (fun x h => hobs x (h ▸ hm)) en (fun e h => hen e (h ▸ hm))
      refine ⟨fun _ => rfl, rfl, rfl, fun x hx => ?_, fun x hx => ?_⟩
      · have hx' : x ∈ (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac.envelopes := hx
        rw [onMessage_envelopes] at hx'
        exact hr.1 x hx'
      · have hx' : x ∈ (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac.observations := hx
        rw [onMessage_observations, hr.2] at hx'
        exact Or.inl hx'
    · exact ⟨fun _ => rfl, rfl, rfl, fun x hx => Or.inl hx, fun x hx => Or.inl hx⟩
  · split
    · rename_i a _ _
      refine ⟨fun ρ => ?_, rfl, rfl, fun x hx => Or.inl hx, fun x hx => Or.inl hx⟩
      change (L.node.fg.onAttestation a).blocks ρ = L.node.fg.blocks ρ
      rw [(Goldilocks.Store.onAttestation_fields L.node.fg a).1]
    · exact ⟨fun _ => rfl, rfl, rfl, fun x hx => Or.inl hx, fun x hx => Or.inl hx⟩
  · exact ⟨fun _ => rfl, rfl, rfl, fun x hx => Or.inl hx, fun x hx => Or.inl hx⟩
  · rename_i i hm
    exact absurd hm (hi i)

theorem noteProposals_envFrame (L : Local ep p) (os) (ds : List (Item p.n × Nat)) (en) :
    EnvFrame L (noteProposals L os ds) en :=
  ⟨fun _ => rfl, rfl, rfl, fun _ hx => Or.inl hx, fun _ hx => Or.inl hx⟩

theorem release_envFrame (L : Local ep p) (en) : EnvFrame L (release L) en := by
  have hn : (release L).node = L.node := by unfold release; dsimp only; split <;> rfl
  have ht : (release L).time = L.time := by unfold release; dsimp only; split <;> rfl
  refine ⟨fun ρ => by rw [hn], release_pending L, ht, fun x hx => Or.inl ?_, fun x hx => Or.inl ?_⟩
  · rw [hn] at hx; exact hx
  · rw [hn] at hx; exact hx

/-- **An own non-item record at a tick** (no retry) changes at most the envelope it says and that
envelope's sample. -/
theorem recordOwn_envFrame (L : Local ep p) {o : Object p.n} (ds : List (Item p.n × Nat))
    (hat : L.atTick = true) (hi : ∀ i, o.msg ≠ .item i)
    (hobs : ∀ x, o.msg ≠ .data (.ac (.observation x))) (en : Option (Envelope p.n))
    (hen : ∀ e, o.msg = .data (.ac (.envelope e)) → en = some e) :
    EnvFrame L (recordOwn L o ds) en := by
  classical
  have h₀ : EnvFrame L (release (ingest (noteProposals L [o] ds) o ds)) en :=
    ((noteProposals_envFrame L [o] ds en).trans
      (ingest_envFrame _ ds hi hobs en hen)).trans (release_envFrame _ en)
  have hk : ∀ n : Nat, (if L.atTick = true then 0 else n) = 0 := fun n => by
    simp [hat]
  unfold recordOwn
  simp only [hk]
  generalize release (ingest (noteProposals L [o] ds) o ds) = U at h₀ ⊢
  have hR : retry (if L.atTick = true then 0 else U.pending.length) U = U := by rw [hk]; rfl
  rw [hR]
  dsimp only [retry]
  split
  · rename_i e he
    split_ifs
    · refine h₀.trans ⟨fun _ => rfl, rfl, rfl, fun x hx => ?_, fun x hx => ?_⟩
      · have h := onMessage_envelopes U (.observation ⟨e.slot, e.root, e.payload⟩)
        have hx' := h ▸ hx
        simp only [AC.receive] at hx'
        split_ifs at hx' <;> exact Or.inl hx'
      · have h := onMessage_observations U (.observation ⟨e.slot, e.root, e.payload⟩)
        have hx' := h ▸ hx
        simp only [AC.receive] at hx'
        split_ifs at hx'
        · exact Or.inl hx'
        · rcases List.mem_cons.mp hx' with rfl | hx'
          · exact Or.inr ⟨e, hen e he, rfl⟩
          · exact Or.inl hx'
    · exact h₀
  · exact h₀

/-! ## The outbox at a tick holds votes and current-slot envelopes -/

/-- A HEAD or PTC ballot. -/
def Vote {n : Nat} (m : Message n) : Prop := (∃ v, m = .head v) ∨ ∃ v, m = .ptc v

theorem vote_iff {n : Nat} (m : Message n) : Vote m ↔ (∃ v, m = .head v) ∨ ∃ v, m = .ptc v :=
  Iff.rfl

private theorem tryHead_vote (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (k : Fin sp.n) : ∀ em ∈ (AC.tryHead sp A Φ t k).2, Vote em.msg := by
  classical
  unfold AC.tryHead
  dsimp only
  split
  · exact fun _ he => by cases he
  split
  · exact fun _ he => by cases he
  split
  · exact fun _ he => by cases he
  intro em hem
  obtain rfl := List.mem_singleton.mp hem
  exact Or.inl ⟨_, rfl⟩

private theorem tick_vote (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (k : Fin sp.n) : ∀ em ∈ (AC.tick sp A Φ t k).2, Vote em.msg := by
  classical
  intro em hem
  unfold AC.tick at hem
  dsimp only at hem
  split_ifs at hem
  all_goals first
    | exact tryHead_vote _ _ _ _ _ em hem
    | (cases hem with
        | head => exact Or.inr ⟨_, rfl⟩
        | tail _ h => cases h)
    | cases hem

/-- **Every AC call but a restart emits only ballots.** -/
theorem step_vote (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (i : Fin sp.n) (c : (epbsAC sp).Call) (hc : c ≠ .restart) :
    ∀ em ∈ ((epbsAC sp).step i A Φ t c).2, Vote em.msg := by
  classical
  cases c with
  | tick => exact tick_vote sp _ _ t i
  | proposal => exact fun em hem => nomatch hem
  | toFG => exact fun em hem => nomatch hem
  | message m => exact tryHead_vote sp _ _ t i
  | block B => exact tryHead_vote sp _ _ t i
  | restart => exact absurd rfl hc

/-- The cuts of a handler call emit only ballots. -/
def CutsVote {sp : Goldilocks.AC.ACParams} (cs : List (Goldilocks.Cut (epbsAC sp))) : Prop :=
  ∀ l, .ac l ∈ cs → ∀ em ∈ l.emits, Vote em.msg

theorem cutsVote_iff {sp : Goldilocks.AC.ACParams} (cs : List (Goldilocks.Cut (epbsAC sp))) :
    CutsVote cs ↔ ∀ l, .ac l ∈ cs → ∀ em ∈ l.emits, Vote em.msg := Iff.rfl

theorem cutsVote_acCall {sp : Goldilocks.AC.ACParams} (k : Fin sp.n)
    (st : Goldilocks.NodeState (epbsAC sp)) (t : Time) (c : (epbsAC sp).Call) (hc : c ≠ .restart) :
    CutsVote [(Goldilocks.Node.acCall k st t c).2] := by
  intro l hl em hem
  obtain h := List.mem_singleton.mp hl
  simp only [Goldilocks.Node.acCall, Goldilocks.Cut.ac.injEq] at h
  subst h
  exact step_vote sp _ _ t k c hc em hem

theorem cutsVote_onMessage {sp : Goldilocks.AC.ACParams} (k : Fin sp.n)
    (st : Goldilocks.NodeState (epbsAC sp)) (t : Time) (m : (epbsAC sp).Msg) :
    CutsVote (Goldilocks.Node.onMessage k st t m).2 :=
  cutsVote_acCall k st t (.message m) (by intro h; cases h)

theorem cutsVote_onBlock {sp : Goldilocks.AC.ACParams} (k : Fin sp.n)
    (st : Goldilocks.NodeState (epbsAC sp)) (t : Time) (B) :
    CutsVote (Goldilocks.Node.onBlock k st t B).2 := by
  intro l hl
  unfold Goldilocks.Node.onBlock at hl
  split at hl
  · cases hl
  split at hl
  · simp at hl
  · rcases List.mem_cons.mp hl with h | hl
    · cases h
    · exact cutsVote_acCall k _ t (.block B) (by intro h; cases h) l hl

theorem cutsVote_onAttestation {sp : Goldilocks.AC.ACParams}
    (st : Goldilocks.NodeState (epbsAC sp)) (a) :
    CutsVote (Goldilocks.Node.onAttestation st a).2 := by
  intro l hl
  simp [Goldilocks.Node.onAttestation] at hl

/-- A message that is not a sample, and is of the clock's slot if it is an envelope. -/
def EnvSlot (L : Local ep p) (m : Message p.n) : Prop :=
  (∀ x, m ≠ .observation x) ∧ ∀ e, m = .envelope e → e.slot = (params L).slot L.time

theorem envSlot_iff (L : Local ep p) (m : Message p.n) : EnvSlot L m ↔
    (∀ x, m ≠ .observation x) ∧ ∀ e, m = .envelope e → e.slot = (params L).slot L.time :=
  Iff.rfl

theorem EnvSlot.of_vote {L : Local ep p} {m : Message p.n} (h : Vote m) : EnvSlot L m := by
  refine (envSlot_iff L m).mpr ⟨fun x hx => ?_, fun e he => ?_⟩
  · rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> cases hx
  · rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> cases he

/-- Every outbox entry is an AC message satisfying `EnvSlot`. -/
def OutEnv (L : Local ep p) : Prop :=
  ∀ c ∈ L.outbox, ∃ m, c.1 = .data (.ac m) ∧ EnvSlot L m

theorem outEnv_iff (L : Local ep p) : OutEnv L ↔
    ∀ c ∈ L.outbox, ∃ m, c.1 = .data (.ac m) ∧ EnvSlot L m := Iff.rfl

theorem OutEnv.of_eq {L U : Local ep p} (h : OutEnv L) (ho : U.outbox = L.outbox)
    (ht : U.time = L.time) : OutEnv U := by
  intro c hc
  obtain ⟨m, hm, h₁, h₂⟩ := h c (ho ▸ hc)
  exact ⟨m, hm, h₁, fun e he => ht ▸ h₂ e he⟩

theorem OutEnv.transition {L : Local ep p}
    {r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))}
    (h : OutEnv L) (hr : CutsVote r.2) : OutEnv (transition L r) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact h c hc
  · obtain ⟨cut, hcut, hc⟩ := List.mem_flatMap.mp hc
    cases cut with
    | fg _ => cases hc
    | ac l =>
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      exact ⟨_, rfl, .of_vote (hr l hcut e he)⟩

theorem OutEnv.publish {L : Local ep p} (origin : Option (Object p.n))
    {r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))}
    (h : OutEnv L) (hr : CutsVote r.2) : OutEnv (Family.publish L origin r) :=
  h.transition hr

theorem OutEnv.ingest {L : Local ep p} (h : OutEnv L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : OutEnv (Family.ingest L o ds) := by
  classical
  unfold Family.ingest
  dsimp only
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · exact h.of_eq rfl rfl
  split
  · split
    · exact OutEnv.publish (L := {L with seen := o :: L.seen, relay := _}) _ (h.of_eq rfl rfl)
        (cutsVote_onMessage _ _ _ _)
    · exact h.of_eq rfl rfl
  · split
    · exact OutEnv.transition (L := {L with seen := o :: L.seen, relay := _}) (h.of_eq rfl rfl)
        (cutsVote_onAttestation _ _)
    · exact h.of_eq rfl rfl
  · exact h.of_eq rfl rfl
  · rename_i i _
    split
    · rename_i k s dg _ _
      split
      · let B := i.beacon ep.genesisRoot dg k
        let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let decl := Function.update L.node.ac.declarations B.root
          (⟨held, i.header.heads.support ∩ held⟩ : Declaration p.n Node)
        let U : Local ep p := { L with
          seen := o :: L.seen
          node := {L.node with ac := {L.node.ac with declarations := decl}} }
        let W := Family.publish U (some o) (Goldilocks.Node.onBlock U.key U.node U.time B)
        have hw : OutEnv W := OutEnv.publish (L := U) _ (h.of_eq rfl rfl)
          (cutsVote_onBlock _ _ _ _)
        change OutEnv (if W.node.fg.blocks B.root = some B then _ else W)
        split
        · exact hw.of_eq rfl rfl
        · exact hw
      · exact h.of_eq rfl rfl
    · exact h.of_eq rfl rfl

theorem OutEnv.release {L : Local ep p} (h : OutEnv L) : OutEnv (Family.release L) := by
  unfold Family.release
  dsimp only
  split
  · exact h.of_eq rfl rfl
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h c hc
    · obtain rfl := List.mem_singleton.mp hc
      refine ⟨_, rfl, (envSlot_iff _ _).mpr ⟨?_, ?_⟩⟩
      · intro x hx; cases hx
      · intro e he; cases he; rfl

theorem OutEnv.retry (k : Nat) {L : Local ep p} (h : OutEnv L) :
    OutEnv (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e _
      exact ih ((OutEnv.ingest (L := {L with pending := L.pending.erase e})
        (h.of_eq rfl rfl) _ _).release)

theorem OutEnv.recordOwn {L : Local ep p} (h : OutEnv L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : OutEnv (Family.recordOwn L o ds) := by
  let S := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
  have hu := ((OutEnv.ingest (L := Family.noteProposals L [o] ds) (h.of_eq rfl rfl)
    o ds).release).retry (if L.atTick then 0 else S.pending.length)
  unfold Family.recordOwn
  dsimp only
  split
  · generalize Family.retry (if L.atTick then 0 else S.pending.length) S = U at hu ⊢
    split
    · exact (OutEnv.publish _ hu (cutsVote_onMessage _ _ _ _)).retry _
    · exact hu
  · exact hu

theorem OutEnv.attest {L : Local ep p} (h : OutEnv L) : OutEnv (Family.act L .attest).1 := by
  classical
  by_cases hp : (params L).toParams.IsPublic L.time
  · rw [Family.act_attest_of_public L hp]
    dsimp only
    split
    · exact h.of_eq rfl rfl
    · split
      · exact h.of_eq rfl rfl
      · exact h.of_eq rfl rfl
  · rw [Family.act_attest_of_not_public L hp]
    exact h

/-! ## Queued items are never of a later slot -/

theorem clock_slot_mono {L : Local ep p} {t u : Time} (h : t ≤ u) :
    (params L).slot t ≤ (params L).slot u := by
  change (params L).toParams.slotOf t ≤ (params L).toParams.slotOf u
  unfold Goldilocks.Params.slotOf
  exact Nat.findGreatest_mono (fun _ hs => hs.trans h) (Int.toNat_le_toNat h)

/-- Queued items are of a slot no later than that of time `u`. -/
def SlotBoundAt (L : Local ep p) (u : Time) : Prop :=
  ∀ e ∈ L.pending, ∀ i, e.1.msg = .item i → i.slot ≤ (params L).slot u

theorem slotBoundAt_iff (L : Local ep p) (u : Time) : SlotBoundAt L u ↔
    ∀ e ∈ L.pending, ∀ i, e.1.msg = .item i → i.slot ≤ (params L).slot u := Iff.rfl

theorem slotBound_iff_at (L : Local ep p) : SlotBound L ↔ SlotBoundAt L L.time := Iff.rfl

theorem SlotBoundAt.of_sub {L U : Local ep p} {t : Time} (h : SlotBoundAt L t)
    (hq : U.pending ⊆ L.pending) : SlotBoundAt U t :=
  fun q hq' i hi => h q (hq hq') i hi

theorem SlotBoundAt.receive_start {L : Local ep p} {t : Time} (h : SlotBoundAt L t) :
    SlotBound ({L with time := t, inbox := []} : Local ep p) := h

theorem SlotBound.noteProposals {L : Local ep p} (h : SlotBound L) (os)
    (ds : List (Item p.n × Nat)) : SlotBound (Family.noteProposals L os ds) := h

theorem SlotBound.of_sub {L U : Local ep p} (h : SlotBound L) (hq : U.pending ⊆ L.pending)
    (ht : (params L).slot L.time ≤ (params U).slot U.time) : SlotBound U :=
  fun q hq' i hi => (h q (hq hq') i hi).trans ht

theorem SlotBound.of_eq {L U : Local ep p} (h : SlotBound L) (hq : U.pending = L.pending)
    (ht : U.time = L.time) : SlotBound U :=
  h.of_sub (hq ▸ List.Subset.refl _) (ht ▸ le_rfl)

theorem SlotBound.ingest {L : Local ep p} (h : SlotBound L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : SlotBound (Family.ingest L o ds) := by
  classical
  by_cases hm : missingDependency L o
  · by_cases hw : Forwarding o
    · unfold Family.ingest; simp only [hw, ite_true]; exact h
    by_cases hs : o ∈ L.seen
    · unfold Family.ingest; simp only [hw, hs, ite_true, ite_false]; exact h
    by_cases hf : futureSlot L o
    · unfold Family.ingest; simp only [hw, hs, hf, ite_true, ite_false]; exact h
    unfold Family.ingest
    simp only [hw, hs, hf, hm, ite_true, ite_false]
    intro q hq i hi
    change q ∈ (if (o, ds) ∈ L.pending then L.pending else L.pending ++ [(o, ds)]) at hq
    split at hq
    · exact h q hq i hi
    · rcases List.mem_append.mp hq with hq | hq
      · exact h q hq i hi
      · obtain rfl := List.mem_singleton.mp hq
        exact Nat.le_of_not_lt fun hlt => hf (Or.inr (Or.inr ⟨i, hi, hlt⟩))
  · exact h.of_eq (ingest_pending_of_not_missing L ds hm) (ingest_time L o ds)

theorem SlotBound.release {L : Local ep p} (h : SlotBound L) : SlotBound (Family.release L) :=
  h.of_eq (release_pending L) (release_time L)

theorem SlotBound.retry (k : Nat) {L : Local ep p} (h : SlotBound L) :
    SlotBound (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e _
      have h' : SlotBound {L with pending := L.pending.erase e} :=
        h.of_sub (List.erase_subset) le_rfl
      exact ih (h'.ingest _ _).release

theorem SlotBound.process {L : Local ep p} (h : SlotBound L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : SlotBound (Family.process L o ds) := by
  unfold Family.process
  have h' : SlotBound (Family.noteProposals L o.parts ds) := h
  apply List.foldlRecOn (motive := SlotBound) _ _ h'
  intro U hu x _
  exact (hu.ingest x ds).release.retry _

theorem SlotBound.recordOwn {L : Local ep p} (h : SlotBound L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : SlotBound (Family.recordOwn L o ds) := by
  let S := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
  have hu := ((SlotBound.ingest (L := Family.noteProposals L [o] ds) h o ds).release).retry
    (if L.atTick then 0 else S.pending.length)
  unfold Family.recordOwn
  dsimp only
  split
  · generalize Family.retry (if L.atTick then 0 else S.pending.length) S = U at hu ⊢
    split
    · exact SlotBound.retry _ (L := Family.publish U none _) (hu.of_eq rfl rfl)
    · exact hu
  · exact hu

theorem SlotBound.act_receive {L : Local ep p} {t : Time} (hd : SlotBoundAt L t) :
    SlotBound (Family.act L (.receive t)).1 := by
  have h₀ : SlotBound ({L with time := t, inbox := []} : Local ep p) := hd
  have : SlotBound (L.inbox.foldl (fun u e => Family.process u e.1 e.2)
      ({L with time := t, inbox := []} : Local ep p)) := by
    apply List.foldlRecOn (motive := SlotBound) _ _ h₀
    intro U hU e _
    exact hU.process e.1 e.2
  exact SlotBound.of_eq this rfl rfl

/-- **Every duty keeps `SlotBound`**, given that queued items are not later than `.receive t`. -/
theorem SlotBound.act {L : Local ep p} (h : SlotBound L) (d : Duty)
    (hd : ∀ t, d = .receive t → SlotBoundAt L t) : SlotBound (Family.act L d).1 := by
  classical
  cases d with
  | retry => exact SlotBound.of_eq (L := Family.retry L.pending.length L) (h.retry _) rfl rfl
  | receive t =>
    have h₀ : SlotBound ({L with time := t, inbox := []} : Local ep p) := hd t rfl
    have : SlotBound (L.inbox.foldl (fun u e => Family.process u e.1 e.2)
        ({L with time := t, inbox := []} : Local ep p)) := by
      apply List.foldlRecOn (motive := SlotBound) _ _ h₀
      intro U hU e _
      exact hU.process e.1 e.2
    exact SlotBound.of_eq this rfl rfl
  | tick t => exact h.of_eq rfl rfl
  | release => exact SlotBound.of_eq (L := Family.release L) h.release rfl rfl
  | propose s => simp only [Family.act]; split <;> exact h.of_eq rfl rfl
  | offer s => simp only [Family.act]; split <;> exact h.of_eq rfl rfl
  | attest =>
    by_cases hp : (params L).toParams.IsPublic L.time
    · rw [Family.act_attest_of_public L hp]
      dsimp only
      split
      · exact h.of_eq rfl rfl
      · split
        · exact h.of_eq rfl rfl
        · exact h.of_eq rfl rfl
    · rw [Family.act_attest_of_not_public L hp]
      exact h

/-! ## One handler at a time -/


/-- **An own record at a tick keeps `PendingOK`**, for a non-item, non-sample object whose
envelope, if any, is of the clock's slot. -/
theorem PendingOK.recordOwn {L : Local ep p} (h : PendingOK L) (hb : SlotBound L)
    (hat : L.atTick = true) {o : Object p.n} (ds : List (Item p.n × Nat))
    (hi : ∀ i, o.msg ≠ .item i) (hobs : ∀ x, o.msg ≠ .data (.ac (.observation x)))
    (hen : ∀ e, o.msg = .data (.ac (.envelope e)) → e.slot = (params L).slot L.time) :
    PendingOK (Family.recordOwn L o ds) := by
  classical
  by_cases hx : ∃ e, o.msg = .data (.ac (.envelope e))
  · obtain ⟨e, he⟩ := hx
    refine h.envFrame (recordOwn_envFrame L ds hat hi hobs (some e) fun e' he' => ?_) ?_
    · rw [he] at he'; cases he'; rfl
    · intro e' he' q hq i hqi
      cases he'
      exact (hb q hq i hqi).trans_eq (hen e he).symm
  · refine h.envFrame (recordOwn_envFrame L ds hat hi hobs none fun e he => absurd ⟨e, he⟩ hx) ?_
    intro e he; cases he

theorem SlotBound.recordOwn_eq {L : Local ep p} (h : SlotBound L) (o : Object p.n) (ds) :
    SlotBound (Family.recordOwn L o ds) := h.recordOwn o ds

/-- **Off a tick, an own record leaves only blocked items queued.** -/
theorem recordOwn_blocked (L : Local ep p) (hat : L.atTick = false) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : PendingBlocked (Family.recordOwn L o ds) := by
  classical
  have hr : ∀ X : Local ep p,
      PendingBlocked (retry (if L.atTick = true then 0 else X.pending.length) X) := fun X => by
    simp only [hat, Bool.false_eq_true, ↓reduceIte]; exact retry_blocked _ _ le_rfl
  have hite : ∀ {c : Prop} [Decidable c] {X Y : Local ep p}, PendingBlocked X →
      PendingBlocked Y → PendingBlocked (if c then X else Y) := by
    intro c _ X Y hX hY; split; exacts [hX, hY]
  unfold Family.recordOwn
  dsimp only
  split
  · exact hite (hr _) (hr _)
  · exact hr _

/-- **Processing a delivery leaves only blocked items queued**: its last part is retried. -/
theorem process_blocked (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    PendingBlocked (Family.process L o ds) := by
  unfold Family.process
  have hne : o.parts.reverse ≠ [] := by
    cases o with
    | mk a m cs => simp [Model.Obj.parts]
  rcases List.eq_nil_or_concat o.parts.reverse with h | ⟨xs, x, hx⟩
  · exact absurd h hne
  rw [hx, List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact retry_blocked _ _ le_rfl

theorem OutEnv.act {L : Local ep p} (h : OutEnv L) (d : Duty) : OutEnv (Family.act L d).1 := by
  classical
  cases d with
  | retry => intro _ hc; cases hc
  | receive t => intro _ hc; cases hc
  | tick t => intro _ hc; cases hc
  | release => intro _ hc; cases hc
  | propose s => simp only [Family.act]; split <;> exact h.of_eq rfl rfl
  | offer s => simp only [Family.act]; split <;> exact h.of_eq rfl rfl
  | attest => exact h.attest

theorem act_time (L : Local ep p) (d : Duty) :
    (Family.act L d).1.time = match d with | .receive t => t | _ => L.time :=
  congrArg Prod.snd (act_key_time L d)

theorem act_atTick (L : Local ep p) (d : Duty) : (Family.act L d).1.atTick = L.atTick := by
  cases d with
  | receive t => exact (FGProjection.Calls.act_receive L t).1
  | _ => exact (FGProjection.Calls.keeps_iff.mp
      (FGProjection.Calls.keeps_act L (fun t h => by cases h))).1

theorem recordOwn_time (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    (Family.recordOwn L o ds).time = L.time := congrArg Prod.snd (recordOwn_key_time L o ds)

theorem recordOwn_atTick (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    (Family.recordOwn L o ds).atTick = L.atTick :=
  (FGProjection.Calls.keeps_iff.mp (FGProjection.Calls.keeps_recordOwn L o ds)).1

/-! ## Engine steps -/

section Engine

variable {V : Type} [Fintype V] {E : Env V} (ρ : Model.Run (epbsFamily ep) E)

/-- A property every own record keeps holds after `releaseAll`. -/
theorem releaseAll_pres (Q : Local ep (Model.pubOf E) → Prop) (k) (nd : CallLog.EngineNode ep E)
    (cs : List (Model.protoOf (epbsFamily ep) E).Object) (h : Q nd.st)
    (hs : ∀ c ∈ cs, ∀ L, Q L → Q (Family.recordOwn L c (Model.digests ρ.hash c))) :
    Q (Model.releaseAll _ ρ.hash k nd cs).1.st := by
  induction cs generalizing nd with
  | nil => exact h
  | cons c cs ih =>
    unfold Model.releaseAll
    dsimp only
    split
    · exact ih ⟨Family.recordOwn nd.st c (Model.digests ρ.hash c), nd.seen ++ [c]⟩
        (hs c List.mem_cons_self _ h) (fun c' hc' => hs c' (List.mem_cons_of_mem _ hc'))
    · exact ih nd h (fun c' hc' => hs c' (List.mem_cons_of_mem _ hc'))

/-- A duty step keeps a property its act establishes (when selected) and its records keep. -/
theorem dutyStep_pres (Q : Local ep (Model.pubOf E) → Prop) (y : V) (nd : CallLog.EngineNode ep E)
    (d : Duty) (h : Q nd.st) (hact : Q (Family.act nd.st d).1)
    (hs : ∀ c ∈ ρ.signedCandidate y d (Family.act nd.st d).2, ∀ L, Q L →
      Q (Family.recordOwn L c (Model.digests ρ.hash c))) :
    Q (ρ.dutyStep y nd d).1.st := by
  unfold Model.Run.dutyStep
  dsimp only
  split
  · exact releaseAll_pres ρ Q _ ⟨(Family.act nd.st d).1, nd.seen⟩ _ hact hs
  · exact h

theorem dutyStep_of_selected (Q : Local ep (Model.pubOf E) → Prop) (y : V)
    (nd : CallLog.EngineNode ep E) (d : Duty)
    (hsel : ρ.ownKey y ∈ ρ.sel ((Model.protoOf (epbsFamily ep) E).role d))
    (hact : Q (Family.act nd.st d).1)
    (hs : ∀ c ∈ ρ.signedCandidate y d (Family.act nd.st d).2, ∀ L, Q L →
      Q (Family.recordOwn L c (Model.digests ρ.hash c))) :
    Q (ρ.dutyStep y nd d).1.st := by
  unfold Model.Run.dutyStep
  dsimp only
  simp only [hsel, ↓reduceIte]
  exact releaseAll_pres ρ Q _ ⟨(Family.act nd.st d).1, nd.seen⟩ _ hact hs

theorem runDuties_pres (Q : Local ep (Model.pubOf E) → Prop) (y : V)
    (ds : List (Model.protoOf (epbsFamily ep) E).Duty) (nd : CallLog.EngineNode ep E)
    (h : Q nd.st) (hd : ∀ d ∈ ds, ∀ nd : CallLog.EngineNode ep E, Q nd.st →
      Q (ρ.dutyStep y nd d).1.st) : Q (ρ.runDuties y nd ds).1.st := by
  induction ds generalizing nd with
  | nil => exact h
  | cons d ds ih =>
    rw [Model.Run.runDuties_cons]
    exact ih _ (hd d List.mem_cons_self nd h) (fun d' hd' => hd d' (List.mem_cons_of_mem _ hd'))

theorem SlotBoundAt.clock {L : Local ep (Model.pubOf E)} {t : Time} (h : SlotBoundAt L t) (tx) :
    SlotBound ((Model.protoOf (epbsFamily ep) E).clock L t tx) := by
  exact h

/-- The clock step changes neither stored blocks, payload receipts nor the queue. -/
theorem PendingOK.clock {L : Local ep (Model.pubOf E)} (h : PendingOK L) (t : Time) (tx) :
    PendingOK ((Model.protoOf (epbsFamily ep) E).clock L t tx) :=
  h.congr rfl (fun _ => rfl) rfl rfl

/-- The clock, the tick flag, the queue bound and the outbox shape of a tick. -/
def TickQ (t : Time) (L : Local ep (Model.pubOf E)) : Prop :=
  L.time = t ∧ L.atTick = true ∧ SlotBound L ∧ OutEnv L

theorem tickQ_iff (t : Time) (L : Local ep (Model.pubOf E)) : TickQ t L ↔
    L.time = t ∧ L.atTick = true ∧ SlotBound L ∧ OutEnv L := Iff.rfl

theorem TickQ.recordOwn {t : Time} {L : Local ep (Model.pubOf E)} (h : TickQ t L) (o ds) :
    TickQ t (Family.recordOwn L o ds) :=
  ⟨(recordOwn_time L o ds).trans h.1, (recordOwn_atTick L o ds).trans h.2.1,
    h.2.2.1.recordOwn o ds, h.2.2.2.recordOwn o ds⟩

theorem TickQ.act {t : Time} {L : Local ep (Model.pubOf E)} (h : TickQ t L) (d : Duty)
    (hd : ∀ u, d = .receive u → u = t) : TickQ t (Family.act L d).1 := by
  refine ⟨?_, (act_atTick L d).trans h.2.1, h.2.2.1.act d ?_, h.2.2.2.act d⟩
  · rw [act_time]
    cases d with
    | receive u => exact hd u rfl
    | _ => exact h.1
  · intro u hu
    obtain rfl := hd u hu
    rw [← h.1]
    exact h.2.2.1

/-- The clock, the tick flag, the queue bound and `PendingOK`. -/
def TickOK (t : Time) (L : Local ep (Model.pubOf E)) : Prop :=
  L.time = t ∧ L.atTick = true ∧ SlotBound L ∧ PendingOK L

theorem tickOK_iff (t : Time) (L : Local ep (Model.pubOf E)) : TickOK t L ↔
    L.time = t ∧ L.atTick = true ∧ SlotBound L ∧ PendingOK L := Iff.rfl

/-- A record that cannot unblock a non-stale queued item. -/
def OwnHarmless (t : Time) (o : (Model.protoOf (epbsFamily ep) E).Object) : Prop :=
  (∀ i, o.msg ≠ .item i) ∧ (∀ x, o.msg ≠ .data (.ac (.observation x))) ∧
    ∀ e : Envelope (Model.pubOf E).n, o.msg = .data (.ac (.envelope e)) →
      ∀ L : Local ep (Model.pubOf E), e.slot = (params L).slot t

theorem TickOK.recordOwn {t : Time} {L : Local ep (Model.pubOf E)} (h : TickOK t L)
    {o : (Model.protoOf (epbsFamily ep) E).Object} (ho : OwnHarmless t o) (ds) :
    TickOK t (Family.recordOwn L o ds) := by
  refine ⟨(recordOwn_time L o ds).trans h.1, (recordOwn_atTick L o ds).trans h.2.1,
    h.2.2.1.recordOwn o ds, h.2.2.2.recordOwn h.2.2.1 h.2.1 ds ho.1 ho.2.1 fun e he => ?_⟩
  rw [ho.2.2 e he L, h.1]

theorem duties_receive (t u : Time)
    (hd : Duty.receive u ∈ (Model.protoOf (epbsFamily ep) E).duties t) : u = t := by
  change Duty.receive u ∈ [Duty.tick t] ++ _ ++ _ ++ [Duty.receive t, .release, .attest, .retry]
    at hd
  simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or,
    or_false, Duty.receive.injEq, List.not_mem_nil] at hd
  rcases hd with (h | h) | h
  · split at h <;> simp_all
  · split at h <;> simp_all
  · exact h

theorem duties_split (t : Time) : ∃ mid : List (Model.protoOf (epbsFamily ep) E).Duty,
    (Model.protoOf (epbsFamily ep) E).duties t = (Duty.tick t :: mid) ++ [Duty.retry] :=
  ⟨_, (List.append_assoc _ [Duty.receive t, .release, .attest] [.retry]).symm⟩

theorem gossip_msg (st : Local ep (Model.pubOf E)) (t : Time) :
    ∀ mc ∈ (Model.protoOf (epbsFamily ep) E).gossip st t,
      mc.1 = (Model.Msg.data Body.forwarded : Model.Msg (Item (Model.pubOf E).n)
        (Body (Model.pubOf E).n)) := by
  intro mc h
  change mc ∈ (if st.relay.isEmpty then [] else [((Model.Msg.data Body.forwarded :
    Model.Msg (Item (Model.pubOf E).n) (Body (Model.pubOf E).n)), st.relay)]) at h
  split at h
  · cases h
  · obtain rfl := List.mem_singleton.mp h
    rfl

theorem ownHarmless_iff (t : Time) (o : (Model.protoOf (epbsFamily ep) E).Object) :
    OwnHarmless t o ↔
    (∀ i, o.msg ≠ .item i) ∧ (∀ x, o.msg ≠ .data (.ac (.observation x))) ∧
      ∀ e : Envelope (Model.pubOf E).n, o.msg = .data (.ac (.envelope e)) →
        ∀ L : Local ep (Model.pubOf E), e.slot = (params L).slot t := Iff.rfl

theorem harmless_drain {t : Time} {U : Local ep (Model.pubOf E)} (hU : OutEnv U) (ht : U.time = t)
    {m cs} (hm : (m, cs) ∈ U.outbox ++ U.forwards.map forwardCandidate)
    (c : (Model.protoOf (epbsFamily ep) E).Object) (hc : c.msg = m) : OwnHarmless t c := by
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨m', hm', hx⟩ := hU _ hm
    obtain ⟨hx, hen⟩ := (envSlot_iff _ _).mp hx
    simp only at hm'
    subst hm'
    refine (ownHarmless_iff t c).mpr ⟨fun i h => (by rw [hc] at h; cases h), fun x h => ?_,
      fun e h L => ?_⟩
    · rw [hc] at h; cases h; exact hx x rfl
    · rw [hc] at h; cases h; rw [hen e rfl, ht]
  · obtain ⟨f, -, hf⟩ := List.mem_map.mp hm
    have h₁ := forwardCandidate_ne_item f
    have h₂ := forwardCandidate_ne_ac f
    rw [hf] at h₁ h₂
    simp only at h₁ h₂
    exact (ownHarmless_iff t c).mpr ⟨fun i h => h₁ i (hc ▸ h), fun x h => h₂ _ (hc ▸ h),
      fun e h => absurd (hc ▸ h) (h₂ _)⟩

/-- **A tick ends with every queued item blocked or stale.** The trailing `.retry` duty leaves
only blocked items; afterwards the node records only ballots, forwarding wrappers and its own
envelopes of the current slot, which unblock only stale items. -/
theorem tick_tickOK (nd : CallLog.EngineNode ep E) (y : V) (t : Time)
    (hsel : ρ.ownKey y ∈ ρ.sel .localDuty) (hb : SlotBoundAt nd.st t) (hok : PendingOK nd.st) :
    TickOK t (ρ.tick nd y t).1.st := by
  cases hw : E.awake y t
  · rw [ρ.tick_of_asleep nd y t hw]
    exact (tickOK_iff _ _).mpr ⟨rfl, rfl, hb, hok.clock t _⟩
  rw [ρ.tick_of_awake nd y t hw]
  refine releaseAll_pres ρ (TickOK t) _ _ _ ?_ ?_
  · obtain ⟨mid, hdu⟩ := duties_split (ep := ep) (E := E) t
    have hmid : ∀ d ∈ mid, d ∈ (Model.protoOf (epbsFamily ep) E).duties t := fun d hd => by
      rw [hdu]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hd)
    rw (config := {transparency := .default}) [hdu, Model.Run.runDuties_append_fst]
    generalize hS : (⟨(Model.protoOf (epbsFamily ep) E).clock nd.st t
      (Model.mempool ρ.inbox y t), nd.seen⟩ : CallLog.EngineNode ep E) = S
    have hS0 : S.st.time = t ∧ S.st.atTick = true ∧ SlotBound S.st := by
      subst hS; exact ⟨rfl, rfl, hb⟩
    have h₁ : TickQ t (ρ.dutyStep y S (.tick t)).1.st := by
      refine dutyStep_of_selected ρ (TickQ t) y S _ hsel ?_ (fun c _ L hL => hL.recordOwn _ _)
      exact (tickQ_iff _ _).mpr ⟨(act_time _ _).trans hS0.1, (act_atTick _ _).trans hS0.2.1,
        hS0.2.2.act _ (fun u h => by cases h), fun c hc => by cases hc⟩
    have h₂ : TickQ t (ρ.runDuties y S (.tick t :: mid)).1.st := by
      rw (config := {transparency := .default}) [Model.Run.runDuties_cons]
      refine runDuties_pres ρ (TickQ t) y mid _ h₁ fun d hd nd' hq => ?_
      exact dutyStep_pres ρ (TickQ t) y nd' d hq
        (hq.act d fun u hu => duties_receive t u (hu ▸ hmid d hd))
        (fun c _ L hL => hL.recordOwn _ _)
    rw (config := {transparency := .default}) [Model.Run.runDuties_cons]
    change TickOK t (ρ.dutyStep y (ρ.runDuties y S (.tick t :: mid)).1 .retry).1.st
    generalize (ρ.runDuties y S (.tick t :: mid)).1 = N at h₂ ⊢
    obtain ⟨ht, hat, hsb, hout⟩ := (tickQ_iff _ _).mp h₂
    have hU : OutEnv (retry N.st.pending.length N.st) := hout.retry _
    have hUt : (retry N.st.pending.length N.st).time = t :=
      (retry_seen_sub_time _ _).2.trans ht
    refine dutyStep_of_selected ρ (TickOK t) y N _ hsel ((tickOK_iff _ _).mpr
      ⟨(act_time _ _).trans ht, (act_atTick _ _).trans hat, hsb.act _ (fun u h => by cases h),
      (retry_blocked N.st.pending.length N.st le_rfl).pendingOK.congr rfl (fun _ => rfl) rfl
        rfl⟩) fun c hc L hL => hL.recordOwn ?_ _
    obtain ⟨m, cs, hm, -, -, rfl⟩ := (ρ.mem_signedCandidate).mp hc
    exact harmless_drain hU hUt hm _ rfl
  · intro c hc L hL
    refine hL.recordOwn ?_ _
    obtain ⟨mc, hmc, rfl⟩ := Model.mem_gossipCandidates.mp hc
    have hm := gossip_msg _ t mc hmc
    refine (ownHarmless_iff t _).mpr ⟨fun i h => ?_, fun x h => ?_, fun e h => ?_⟩ <;>
      (change mc.1 = _ at h; rw [hm] at h; cases h)

/-- The clock, the cleared tick flag, the queue bound and `PendingOK`, in a delivery. -/
def DeliverOK (t : Time) (L : Local ep (Model.pubOf E)) : Prop :=
  L.time = t ∧ L.atTick = false ∧ SlotBound L ∧ PendingOK L

theorem deliverOK_iff (t : Time) (L : Local ep (Model.pubOf E)) : DeliverOK t L ↔
    L.time = t ∧ L.atTick = false ∧ SlotBound L ∧ PendingOK L := Iff.rfl

theorem DeliverOK.recordOwn {t : Time} {L : Local ep (Model.pubOf E)} (h : DeliverOK t L)
    (o ds) : DeliverOK t (Family.recordOwn L o ds) :=
  ⟨(recordOwn_time L o ds).trans h.1, (recordOwn_atTick L o ds).trans h.2.1,
    h.2.2.1.recordOwn o ds, (recordOwn_blocked L h.2.1 o ds).pendingOK⟩

/-- **A delivery ends with every queued item blocked or stale**: every write in it retries the
whole queue. -/
theorem deliver_deliverOK (nd : CallLog.EngineNode ep E) (y : V)
    (o : (Model.protoOf (epbsFamily ep) E).Object) (t : Time)
    (hsel : ρ.ownKey y ∈ ρ.sel .localDuty) (hb : SlotBoundAt nd.st t) :
    DeliverOK t (ρ.deliver nd y o t).1.st := by
  rw [ρ.deliver_eq nd y o t]
  refine releaseAll_pres ρ (DeliverOK t) _ _ _ ?_ (fun c _ L hL => hL.recordOwn _ _)
  rw (config := {transparency := .default}) [Model.Run.runDuties_cons, Model.Run.runDuties_cons]
  generalize hS : (⟨(Model.protoOf (epbsFamily ep) E).process nd.st o (Model.digests ρ.hash o),
    nd.seen ++ [o]⟩ : CallLog.EngineNode ep E) = S
  have hSi : S.st.inbox = nd.st.inbox ++ ([(o, Model.digests ρ.hash o)] :
      List (Object (Model.pubOf E).n × List (Item (Model.pubOf E).n × Nat))) := by subst hS; rfl
  have hSa : S.st.atTick = false := by subst hS; rfl
  have hSb : SlotBoundAt S.st t := by subst hS; exact hb
  have h₁ : DeliverOK t (ρ.dutyStep y S (.receive t)).1.st := by
    refine dutyStep_of_selected ρ (DeliverOK t) y S _ hsel ?_ (fun c _ L hL => hL.recordOwn _ _)
    have hU : PendingBlocked (S.st.inbox.foldl (fun u e => Family.process u e.1 e.2)
        ({S.st with time := t, inbox := []} : Local ep (Model.pubOf E))) := by
      rw [hSi, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact process_blocked _ _ _
    exact (deliverOK_iff _ _).mpr ⟨act_time _ _, (act_atTick _ _).trans hSa,
      SlotBound.act_receive hSb,
      hU.pendingOK.congr rfl (fun _ => rfl) rfl rfl⟩
  change DeliverOK t (ρ.dutyStep y (ρ.dutyStep y S (.receive t)).1 .release).1.st
  generalize (ρ.dutyStep y S (.receive t)).1 = N at h₁ ⊢
  obtain ⟨ht, hat, hsb, hok⟩ := (deliverOK_iff _ _).mp h₁
  refine dutyStep_pres ρ (DeliverOK t) y N _ h₁ ((deliverOK_iff _ _).mpr ⟨(act_time _ _).trans ht,
    (act_atTick _ _).trans hat, hsb.act _ (fun u h => by cases h), ?_⟩)
    (fun c _ L hL => hL.recordOwn _ _)
  exact (hok.envFrame (release_envFrame N.st none) fun e he => by cases he).congr rfl
    (fun _ => rfl) rfl rfl

end Engine

section Run

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **At every cut, every queued item misses its dependency or is stale**, and queued items are
of a slot no later than that of any later event. -/
theorem pendingOK_atCut {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) (y : V)
    (k : Nat) : PendingOK (Reads.atCut r y k) ∧
      ∀ j, k ≤ j → ∀ e, r.2.events[j]? = some e → SlotBoundAt (Reads.atCut r y k) e.time := by
  have hsel := localDuty_selected hv y
  induction k generalizing y with
  | zero =>
    exact ⟨fun q hq => (by cases hq), fun j _ e _ q hq => (by cases hq)⟩
  | succ k ih =>
    obtain ⟨ihok, ihb⟩ := ih y (localDuty_selected hv y)
    -- a state at the clock of event `k` bounds the queue for every later event
    have later : ∀ {L : Local ep (Model.pubOf r.1)} {t : Time}, L.time = t → SlotBound L →
        ∀ {e₀}, r.2.events[k]? = some e₀ → e₀.time = t →
        ∀ j, k + 1 ≤ j → ∀ e, r.2.events[j]? = some e → SlotBoundAt L e.time := by
      intro L t ht hb e₀ he₀ het j hj e he q hq i hi
      refine (hb q hq i hi).trans (clock_slot_mono ?_)
      rw [ht, ← het]
      exact r.2.time_le_of_lt hv.sorted (by omega) he he₀
    unfold Reads.atCut at ihok ihb ⊢
    cases he : r.2.events[k]? with
    | none =>
      have hw : r.2.stateBefore (k + 1) = r.2.stateBefore k := by
        simp [Model.Run.stateBefore, List.take_add_one, he]
      rw [hw]
      exact ⟨ihok, fun j hj => ihb j (by omega)⟩
    | some e =>
      rw [r.2.stateBefore_succ he]
      cases e with
      | tick v t =>
        by_cases hy : y = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          have h := tick_tickOK r.2 _ y t hsel (ihb k le_rfl _ he) ihok
          exact ⟨h.2.2.2, later h.1 h.2.2.1 he rfl⟩
        · simpa only [Model.Run.step, Function.update_of_ne hy] using
            (⟨ihok, fun j hj => ihb j (by omega)⟩ : _ ∧ _)
      | deliver v o t =>
        by_cases hy : y = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          have h := deliver_deliverOK r.2 _ y o t hsel (ihb k le_rfl _ he)
          exact ⟨h.2.2.2, later h.1 h.2.2.1 he rfl⟩
        · simpa only [Model.Run.step, Function.update_of_ne hy] using
            (⟨ihok, fun j hj => ihb j (by omega)⟩ : _ ∧ _)
      | restart v t =>
        by_cases hy : y = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          exact ⟨fun q hq => (by cases hq), fun j _ e _ q hq => (by cases hq)⟩
        · simpa only [Model.Run.step, Function.update_of_ne hy] using
            (⟨ihok, fun j hj => ihb j (by omega)⟩ : _ ∧ _)

/-- **A child whose parent is stored at an earlier slot, with its payload ready when the child
binds it, is not queued** at any cut. -/
theorem not_pending_of_ready {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (y : V) (k : Nat) {o : Object (Fintype.card V)} {ds : List (Item (Fintype.card V) × Nat)}
    {i : Item (Fintype.card V)} (hm : o.msg = .item i) {P : Beacon (Fintype.card V)}
    (hP : (Reads.atCut r y k).node.fg.blocks (parentRoot ep.genesisRoot i.parent) = some P)
    (hslot : P.slot < i.slot)
    (hready : i.header.parentPayload = some P.acPayload.bid.digest →
      ReadyPayload P (Reads.atCut r y k).node.ac.holds (Reads.atCut r y k).node.ac.sampled id) :
    (o, ds) ∉ (Reads.atCut r y k).pending := by
  intro hq
  rcases (pendingOK_atCut hv y k).1 _ hq with ⟨i', hi', hmiss⟩ | ⟨i', P', hi', hP', hle⟩
  · rw [hm] at hi'
    cases hi'
    rw [hP] at hmiss
    exact hmiss.2 (hready hmiss.1)
  · rw [hm] at hi'
    cases hi'
    rw [hP] at hP'
    cases hP'
    omega

/-- The clock after a node's tick or delivery is the event's time. -/
theorem atCut_time_of_sends {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {x : V} {j : Nat} {t : Time} (hs : r.2.SendsAt x j t) :
    (Reads.atCut r x (j + 1)).time = t := by
  have hsel := localDuty_selected hv x
  obtain ⟨hok, hb⟩ := pendingOK_atCut hv x j
  unfold Reads.atCut at hok hb ⊢
  rcases hs with he | ⟨o, he⟩
  · rw [r.2.stateBefore_succ he]
    simp only [Model.Run.step, Function.update_self]
    exact (tick_tickOK r.2 _ x t hsel (hb j le_rfl _ he) hok).1
  · rw [r.2.stateBefore_succ he]
    simp only [Model.Run.step, Function.update_self]
    exact (deliver_deliverOK r.2 _ x o t hsel (hb j le_rfl _ he)).1

end Run

end Consensus.EpbsGoldilocks.Family

end
