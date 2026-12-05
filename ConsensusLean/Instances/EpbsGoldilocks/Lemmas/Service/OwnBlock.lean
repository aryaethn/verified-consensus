module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.FG.Delivery
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Transition
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Linarith

public section

/-! # An honest node's own proposal is accepted by its own store

The block call of an own proposal (origin `.own (some (.propose s)) o true`) is logged only by the
propose duty's release of its single candidate, as the first entry of its ingest, right after the
duty's AC proposal call. Its store is the proposal read's store, where the parent is held above
the finalized block (the proposer walk's tip is the finalized block or viable), every block has a
lower slot, and the payload is the store's attestations valid for the parent: `onBlock` accepts. -/

namespace Consensus.EpbsGoldilocks

open Family Wire

namespace CallLog

variable {ep : EpbsParams} {p : Model.Public}

/-- Every entry of a log has a duty, retry or restart origin, or an own origin for `d`. -/
def OwnFor {sp : Goldilocks.AC.ACParams} (d : Option Duty) (log : List (LogEntry sp)) : Prop :=
  ∀ e ∈ log, ∀ d' o b, e.origin = .own d' o b → d' = d

theorem ownFor_iff {sp : Goldilocks.AC.ACParams} (d : Option Duty) (log : List (LogEntry sp)) :
    OwnFor d log ↔ ∀ e ∈ log, ∀ d' o b, e.origin = .own d' o b → d' = d := Iff.rfl

theorem OwnFor.nil {sp : Goldilocks.AC.ACParams} (d : Option Duty) :
    OwnFor (sp := sp) d [] := fun _ h => (by cases h)

theorem OwnFor.append {sp : Goldilocks.AC.ACParams} {d : Option Duty} {l₁ l₂ : List (LogEntry sp)}
    (h₁ : OwnFor d l₁) (h₂ : OwnFor d l₂) : OwnFor d (l₁ ++ l₂) := fun e he =>
  (List.mem_append.mp he).elim (h₁ e) (h₂ e)

theorem OwnFor.ite_snd {α : Type} {sp : Goldilocks.AC.ACParams} {d : Option Duty} {c : Prop}
    [Decidable c] {a b : α × List (LogEntry sp)} (ha : OwnFor d a.2) (hb : OwnFor d b.2) :
    OwnFor d (if c then a else b).2 := by
  split <;> assumption

theorem mem_ite_snd {α β : Type} {c : Prop} [Decidable c] {a b : α × List β} {x : β}
    (h : x ∈ (if c then a else b).2) : x ∈ a.2 ∨ x ∈ b.2 := by
  split at h
  · exact Or.inl h
  · exact Or.inr h

theorem entries_origin (L : Local ep p) (o : Origin p.n) (r) :
    ∀ e ∈ entries L o r, e.origin = o := by
  intro e he
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp he
  rfl

theorem ingestLog_origin (L : Local ep p) (o : Object p.n) (ds) (origin : Origin p.n) :
    ∀ e ∈ (ingestLog L o ds origin).2, e.origin = origin := by
  classical
  intro e he
  unfold ingestLog at he
  repeat' split at he
  all_goals (try simp only [apply_ite Prod.snd] at he)
  all_goals (try split_ifs at he)
  all_goals first
    | exact absurd he List.not_mem_nil
    | (obtain ⟨c, -, rfl⟩ := List.mem_map.mp he; rfl)

theorem ingestLog_ownFor (L : Local ep p) (o : Object p.n) (ds) (origin : Origin p.n)
    (d : Option Duty) (h : ∀ d' o' b, origin = .own d' o' b → d' = d) :
    OwnFor d (ingestLog L o ds origin).2 := fun e he d' o' b ho =>
  h d' o' b ((ingestLog_origin L o ds origin e he).symm.trans ho)

theorem retryLog_ownFor (d : Option Duty) (k : Nat) (L : Local ep p) :
    OwnFor d (retryLog k L).2 := by
  classical
  induction k generalizing L with
  | zero => exact OwnFor.nil d
  | succ k ih =>
    unfold retryLog
    split
    · exact OwnFor.nil d
    · exact (ingestLog_ownFor _ _ _ _ d (fun _ _ _ h => by cases h)).append (ih _)

theorem foldLog_ownFor {α β : Type} {sp : Goldilocks.AC.ACParams} (d : Option Duty)
    (f : β → α → β × List (LogEntry sp)) (hf : ∀ u x, OwnFor d (f u x).2) (start : β)
    (xs : List α) : OwnFor d (foldLog f start xs).2 := by
  unfold foldLog
  suffices ∀ acc : β × List (LogEntry sp), OwnFor d acc.2 →
      OwnFor d (xs.foldl (fun r x => let u := f r.1 x; (u.1, r.2 ++ u.2)) acc).2 from
    this _ (OwnFor.nil d)
  induction xs with
  | nil => exact fun _ h => h
  | cons x xs ih => exact fun acc h => ih _ (h.append (hf acc.1 x))

theorem processLog_ownFor (L : Local ep p) (o : Object p.n) (ds) (origin : Origin p.n)
    (d : Option Duty) (h : ∀ d' o' b, origin = .own d' o' b → d' = d) :
    OwnFor d (processLog L o ds origin).2 :=
  foldLog_ownFor d _ (fun u x => by
    dsimp only
    exact (ingestLog_ownFor _ _ _ _ d h).append (retryLog_ownFor d _ _)) _ _

theorem recordOwnLog_ownFor (L : Local ep p) (o : Object p.n) (ds) (d : Option Duty) :
    OwnFor d (recordOwnLog L o ds d).2 := by
  classical
  unfold recordOwnLog
  dsimp only
  have hown : ∀ d' o' b, (Origin.own d o true : Origin p.n) = .own d' o' b → d' = d :=
    fun _ _ _ h => by cases h; rfl
  have hent : ∀ (L' : Local ep p) r, OwnFor d (entries L' (.own d o false) r) := by
    intro L' r e he d' o' b ho
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp he
    cases ho; rfl
  split
  · refine OwnFor.ite_snd ?_ ?_
    · dsimp only
      refine OwnFor.append (OwnFor.append (OwnFor.append ?_ ?_) ?_) ?_
      · exact ingestLog_ownFor _ _ _ _ d hown
      · exact retryLog_ownFor d _ _
      · exact hent _ _
      · exact retryLog_ownFor d _ _
    · refine OwnFor.append ?_ ?_
      · exact ingestLog_ownFor _ _ _ _ d hown
      · exact retryLog_ownFor d _ _
  · refine OwnFor.append ?_ ?_
    · exact ingestLog_ownFor _ _ _ _ d hown
    · exact retryLog_ownFor d _ _

theorem actLog_ownFor (L : Local ep p) (d : Duty) (d₀ : Option Duty) :
    OwnFor d₀ (actLog L d).2 := by
  classical
  have hent : ∀ (L' : Local ep p) (o : Origin p.n) r, (∀ d' o' b, o ≠ .own d' o' b) →
      OwnFor d₀ (entries L' o r) := by
    intro L' o r ho e he d' o' b he'
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp he
    exact absurd he' (ho d' o' b)
  cases d with
  | retry => exact retryLog_ownFor d₀ _ _
  | receive t =>
    exact foldLog_ownFor (sp := params L) d₀
      (fun (u : Local ep p) (x : Object p.n × List (Item p.n × Nat)) =>
        processLog u x.1 x.2 (.duty (.receive t)))
      (fun u x => processLog_ownFor u x.1 x.2 _ d₀ (fun _ _ _ h => by cases h))
      {L with time := t, inbox := []} L.inbox
  | tick t => exact hent _ _ _ (fun _ _ _ h => by cases h)
  | propose s =>
    simp only [actLog]
    split <;> exact hent _ _ _ (fun _ _ _ h => by cases h)
  | offer s => exact OwnFor.nil d₀
  | release => exact OwnFor.nil d₀
  | attest =>
    simp only [actLog]
    split
    · exact OwnFor.nil d₀
    · split
      · exact hent _ _ _ (fun _ _ _ h => by cases h)
      · split
        · refine (hent _ _ _ (fun _ _ _ h => by cases h)).append ?_
          intro e he d' o' b ho
          rw [List.mem_singleton] at he
          subst he; cases ho
        · refine (hent _ _ _ (fun _ _ _ h => by cases h)).append ?_
          intro e he d' o' b ho
          rw [List.mem_singleton] at he
          subst he; cases ho

open Classical in
/-- **A block call of an ingested item** is a call on the item's block, whose ingest checks
passed against `L`'s store; the store accepts it exactly when the call is accepted, and the call
reads `L`'s AC envelopes and observations. -/
theorem ingestLog_block (L : Local ep p) (o : Object p.n) (ds) (origin : Origin p.n)
    {i : Item p.n} (hm : o.msg = .item i) {e} (he : e ∈ (ingestLog L o ds origin).2)
    {B : Beacon p.n} {acc : Bool} (hc : e.cut = .fg (.block B acc)) :
    ∃ digest k s, ds.lookup i = some digest ∧ o.auth = .signed k (.proposer s) ∧
      B = i.beacon ep.genesisRoot digest k ∧ (L.node.fg.blocks B.root).isNone ∧ i.slot = s ∧
      (∀ a ∈ i.atts, a.WellFormed) ∧
      (∃ P, L.node.fg.blocks (parentRoot ep.genesisRoot i.parent) = some P ∧
        (i.header.parentPayload = none ∨ i.header.parentPayload = some P.acPayload.bid.digest)) ∧
      (acc = false → L.node.fg.onBlock B = none) ∧
      (acc = true → (L.node.fg.onBlock B).isSome) ∧
      e.acPre.envelopes = L.node.ac.envelopes ∧ e.acPre.observations = L.node.ac.observations := by
  classical
  unfold ingestLog at he
  by_cases fwd : Forwarding o
  · simp [fwd] at he
  by_cases seen : o ∈ L.seen
  · simp [fwd, seen] at he
  by_cases fut : futureSlot L o
  · simp [fwd, seen, fut] at he
  by_cases dep : missingDependency L o
  · simp [fwd, seen, fut, dep] at he
  simp only [fwd, seen, fut, dep, ite_false] at he
  split at he
  · rename_i hm'; rw [hm] at hm'; cases hm'
  · rename_i hm'; rw [hm] at hm'; cases hm'
  · rename_i hm'; rw [hm] at hm'; cases hm'
  rename_i i' hm'
  rw [hm] at hm'
  cases hm'
  split at he
  · rename_i k s dg hauth hlook
    split_ifs at he with hcond hU
    all_goals try simp at he
    all_goals
      obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp he
      simp only at hc
      subst hc
      unfold Goldilocks.Node.onBlock at hcm
      split at hcm
      · cases hcm
      split at hcm
      · rename_i hnone
        have hc' := List.mem_singleton.mp hcm
        injection hc' with h; injection h with h h'
        subst h; subst h'
        refine ⟨dg, k, s, hlook, hauth, rfl, hcond.1, hcond.2.1,
          fun a ha => (hcond.2.2.2.2.1 a ha).1, hcond.2.2.2.1, fun _ => hnone, ?_, rfl, rfl⟩
        intro h; exact absurd h Bool.false_ne_true
      · rename_i fg' hsome
        rcases List.mem_cons.mp hcm with h | h
        · injection h with h; injection h with h h'
          subst h; subst h'
          refine ⟨dg, k, s, hlook, hauth, rfl, hcond.1, hcond.2.1,
            fun a ha => (hcond.2.2.2.2.1 a ha).1, hcond.2.2.2.1, ?_, ?_, rfl, rfl⟩
          · intro h; exact absurd h (by decide)
          · intro _; rw [hsome]; rfl
        · simp [Goldilocks.Node.acCall] at h
  · simp at he

/-- A block cut of an ingest is its first entry. -/
theorem ingestLog_block_index (L : Local ep p) (o : Object p.n) (ds) (origin : Origin p.n)
    {q : Nat} {x} (hx : (ingestLog L o ds origin).2[q]? = some x) {B : Beacon p.n} {acc : Bool}
    (hc : x.cut = .fg (.block B acc)) : q = 0 := by
  classical
  have key : ∀ {L' : Local ep p} {r : Goldilocks.NodeState (epbsAC (params L')) ×
      List (Goldilocks.Cut (epbsAC (params L')))},
      (entries L' origin r)[q]? = some x →
      (∀ q' c, r.2[q']? = some c → ∀ B' acc', c = .fg (.block B' acc') → q' = 0) → q = 0 := by
    intro L' r hq hr
    unfold entries at hq
    rw [List.getElem?_map] at hq
    cases hc' : r.2[q]? with
    | none => rw [hc'] at hq; cases hq
    | some c =>
      rw [hc'] at hq
      simp only [Option.map_some, Option.some.injEq] at hq
      subst hq
      exact hr q c hc' B acc hc
  have onBlock_ok : ∀ (key : Fin (params L).n) (nd : Goldilocks.NodeState (epbsAC (params L)))
      (t : Time) (B' : Beacon p.n) q' c,
      (Goldilocks.Node.onBlock key nd t B').2[q']? = some c →
      ∀ B'' acc', c = .fg (.block B'' acc') → q' = 0 := by
    intro key nd t B' q' c h B'' acc' hc'
    subst hc'
    unfold Goldilocks.Node.onBlock at h
    split at h
    · simp at h
    split at h
    · rcases q' with _ | q'
      · rfl
      · simp at h
    · rcases q' with _ | _ | q'
      · rfl
      · simp [Goldilocks.Node.acCall] at h
      · simp at h
  have single_ac : ∀ (L' : Local ep p) (r : Goldilocks.NodeState (epbsAC (params L')) ×
      Goldilocks.Cut (epbsAC (params L'))), (∀ B' acc', r.2 ≠ .fg (.block B' acc')) →
      ∀ q' c, [r.2][q']? = some c → ∀ B' acc', c = .fg (.block B' acc') → q' = 0 := by
    intro L' r hr q' c h B' acc' hc'
    rcases q' with _ | q'
    · rfl
    · simp at h
  unfold ingestLog at hx
  repeat' split at hx
  all_goals (try simp only [apply_ite Prod.snd] at hx)
  all_goals (try split_ifs at hx)
  all_goals first
    | simp at hx
    | exact key hx (onBlock_ok _ _ _ _)
    | (refine key hx (fun q' c h B' acc' hc' => ?_)
       rcases q' with _ | q'
       · rfl
       · first
         | (unfold Goldilocks.Node.onMessage at h; simp at h)
         | (unfold Goldilocks.Node.onAttestation at h; simp at h))

open Classical in
theorem ingestLog_refused (L : Local ep p) (o : Object p.n) (ds) (origin : Origin p.n)
    {i : Item p.n} (hm : o.msg = .item i) {e} (he : e ∈ (ingestLog L o ds origin).2)
    {B : Beacon p.n} (hc : e.cut = .fg (.block B false)) :
    ∃ digest k s, ds.lookup i = some digest ∧ o.auth = .signed k (.proposer s) ∧
      B = i.beacon ep.genesisRoot digest k ∧ (L.node.fg.blocks B.root).isNone ∧ i.slot = s ∧
      (∀ a ∈ i.atts, a.WellFormed) ∧ L.node.fg.onBlock B = none := by
  obtain ⟨dg, k, s, h1, h2, h3, h4, h5, h6, -, h7, -⟩ := ingestLog_block L o ds origin hm he hc
  exact ⟨dg, k, s, h1, h2, h3, h4, h5, h6, h7 rfl⟩

theorem retryLog_origin (k : Nat) (L : Local ep p) :
    ∀ e ∈ (retryLog k L).2, ∃ o, e.origin = .retry o := by
  classical
  induction k generalizing L with
  | zero => intro e he; cases he
  | succ k ih =>
    unfold retryLog
    split
    · intro e he; cases he
    · rename_i x _
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact ⟨_, ingestLog_origin {L with pending := L.pending.erase x} _ _ _ e he⟩
      · exact ih (release (ingestLog {L with pending := L.pending.erase x} x.1 x.2
          (.retry x.1)).1) e he

/-- A direct own entry of recording `o` comes from ingesting `o`. -/
theorem recordOwnLog_direct (L : Local ep p) (o : Object p.n) (ds) (d : Option Duty) {e}
    (he : e ∈ (recordOwnLog L o ds d).2) {d' o'} (ho : e.origin = .own d' o' true) :
    e ∈ (ingestLog (noteProposals L [o] ds) o ds (.own d o true)).2 := by
  classical
  have hr : ∀ k (L' : Local ep p), e ∈ (retryLog k L').2 → False := by
    intro k L' h
    obtain ⟨_, h''⟩ := retryLog_origin k L' e h
    rw [ho] at h''; cases h''
  have he' : e ∈ (ingestLog (noteProposals L [o] ds) o ds (.own d o true)).2 ∨
      (∃ k, ∃ L' : Local ep p, e ∈ (retryLog k L').2) ∨
      ∃ L' : Local ep p, ∃ r, e ∈ entries L' (.own d o false) r := by
    unfold recordOwnLog at he
    dsimp only at he
    split at he
    · rcases mem_ite_snd he with he | he
      · simp only [List.mem_append] at he
        rcases he with ((he | he) | he) | he
        · exact Or.inl he
        · exact Or.inr (Or.inl ⟨_, _, he⟩)
        · exact Or.inr (Or.inr ⟨_, _, he⟩)
        · exact Or.inr (Or.inl ⟨_, _, he⟩)
      · rcases List.mem_append.mp he with he | he
        · exact Or.inl he
        · exact Or.inr (Or.inl ⟨_, _, he⟩)
    · rcases List.mem_append.mp he with he | he
      · exact Or.inl he
      · exact Or.inr (Or.inl ⟨_, _, he⟩)
  rcases he' with h | ⟨k, L', h⟩ | ⟨L', r', h⟩
  · exact h
  · exact (hr k L' h).elim
  · obtain ⟨c, -, rfl⟩ := List.mem_map.mp h
    cases ho

section Engine

variable {V : Type} [Fintype V] {E : Env V} (ρ : Model.Run (epbsFamily ep) E)

theorem releaseAllLog_ownFor (y : V) (d : Option Duty) (nd : EngineNode ep E) (cs) :
    OwnFor d (releaseAllLog ρ y d nd cs).2 := by
  induction cs generalizing nd with
  | nil => exact OwnFor.nil d
  | cons c cs ih =>
    unfold releaseAllLog
    dsimp only
    split
    · exact (recordOwnLog_ownFor _ _ _ d).append (ih _)
    · exact ih nd

theorem dutyStepLog_ownFor (y : V) (nd : EngineNode ep E) (d : Duty) :
    OwnFor (some d) (dutyStepLog ρ y nd d).2 := by
  unfold dutyStepLog
  dsimp only
  split
  · exact (actLog_ownFor _ _ _).append (releaseAllLog_ownFor ρ y _ _ _)
  · exact OwnFor.nil _

theorem releaseAllLog_nil (y : V) (d : Option Duty) (nd : EngineNode ep E) :
    (releaseAllLog ρ y d nd []).2 = [] := rfl

theorem releaseAllLog_single (y : V) (d : Option Duty) (nd : EngineNode ep E) (c) {e}
    (he : e ∈ (releaseAllLog ρ y d nd [c]).2) :
    e ∈ (recordOwnLog nd.st c (Model.digests ρ.hash c) d).2 := by
  unfold releaseAllLog at he
  dsimp only at he
  split at he
  · rcases List.mem_append.mp he with h | h
    · exact h
    · cases h
  · cases he

theorem signedCandidate_single (y : V) (d : Duty) (m cs) :
    ρ.signedCandidate y d [(m, cs)] = [] ∨
      ρ.signedCandidate y d [(m, cs)] = [.mk (.signed (ρ.ownKey y)
        ((Model.protoOf (epbsFamily ep) E).candidateRole d m)) m cs] := by
  unfold Model.Run.signedCandidate
  split_ifs
  · simp only [List.filterMap_cons, List.filterMap_nil]
    split_ifs <;> simp
  · exact Or.inl rfl

theorem releaseAllLog_signed_single (y : V) (d : Option Duty) (nd : EngineNode ep E) (d' : Duty)
    (m cs) {e} (he : e ∈ (releaseAllLog ρ y d nd (ρ.signedCandidate y d' [(m, cs)])).2) :
    e ∈ (recordOwnLog nd.st (.mk (.signed (ρ.ownKey y)
      ((Model.protoOf (epbsFamily ep) E).candidateRole d' m)) m cs)
      (Model.digests ρ.hash (.mk (.signed (ρ.ownKey y)
        ((Model.protoOf (epbsFamily ep) E).candidateRole d' m)) m cs)) d).2 := by
  rcases signedCandidate_single ρ y d' m cs with h0 | h0 <;> rw [h0] at he
  · cases he
  · exact releaseAllLog_single ρ y d nd _ he

theorem releaseAllLog_signed_nil (y : V) (d : Option Duty) (nd : EngineNode ep E) (d' : Duty)
    {e} (he : e ∈ (releaseAllLog ρ y d nd (ρ.signedCandidate y d' [])).2) : False := by
  have h0 : ρ.signedCandidate y d' [] = [] := by
    unfold Model.Run.signedCandidate; split_ifs <;> rfl
  rw [h0] at he; cases he

/-- **A refused direct own call of the propose duty** is the call on the duty's item block,
refused by the store the duty read. -/
theorem dutyStepLog_propose_block (y : V) (nd : EngineNode ep E) (s : Nat) {e}
    (he : e ∈ (dutyStepLog ρ y nd (.propose s)).2) {o}
    (ho : e.origin = .own (some (.propose s)) o true) {B : Beacon (Model.pubOf E).n}
    {acc : Bool} (hc : e.cut = .fg (.block B acc)) :
    ∃ n₁ c₁ choice h, Goldilocks.Node.acProposal nd.st.node nd.st.time =
        (n₁, c₁, some (choice, h)) ∧
      ∃ i : Item (Model.pubOf E).n, ∃ digest k,
        i.parent = parentRef ep.genesisRoot choice.head.root ∧
        i.slot = s ∧ i.atts = nd.st.node.fg.proposalAttestations choice.head ∧
        i.header.parentPayload = h.parentPayload ∧
        B = i.beacon ep.genesisRoot digest k ∧ (nd.st.node.fg.blocks B.root).isNone ∧
        (∀ a ∈ i.atts, a.WellFormed) ∧
        (acc = false → nd.st.node.fg.onBlock B = none) ∧
        (acc = true → (nd.st.node.fg.onBlock B).isSome) ∧
        e.acPre.envelopes = n₁.ac.envelopes ∧ e.acPre.observations = n₁.ac.observations := by
  classical
  have hno : ∀ {l : List (LogEntry (params nd.st))}, (∀ d₀, OwnFor d₀ l) → e ∈ l → False := by
    intro l h hl
    cases h none e hl _ _ _ ho
  unfold dutyStepLog at he
  dsimp only at he
  split at he
  swap
  · cases he
  rcases List.mem_append.mp he with he | he
  · exact (hno (fun d₀ => actLog_ownFor _ _ d₀) he).elim
  simp only [actLog] at he
  generalize hR : Goldilocks.Node.acProposal nd.st.node nd.st.time = R at he
  obtain ⟨n₁, c₁, _ | ⟨choice, h⟩⟩ := R
  · exact (releaseAllLog_signed_nil ρ y _ _ _ he).elim
  dsimp only at he
  have hi := recordOwnLog_direct _ _ _ _ (releaseAllLog_signed_single ρ y _ _ _ _ _ he) ho
  obtain ⟨digest, k, s', -, -, hB, hnone, -, hwf, -, hrf, hacc, henv, hobs⟩ :=
    ingestLog_block _ _ _ _ rfl hi hc
  have hn₁ : n₁.fg = nd.st.node.fg := (congrArg (fun x => x.1.fg) hR).symm
  refine ⟨n₁, c₁, choice, h, rfl, _, digest, k, rfl, rfl, rfl, rfl, hB, ?_, hwf, ?_, ?_,
    henv, hobs⟩
  · rw [← hn₁]; exact hnone
  · intro h; rw [← hn₁]; exact hrf h
  · intro h; rw [← hn₁]; exact hacc h

theorem dutyStepLog_propose_refused (y : V) (nd : EngineNode ep E) (s : Nat) {e}
    (he : e ∈ (dutyStepLog ρ y nd (.propose s)).2) {o}
    (ho : e.origin = .own (some (.propose s)) o true) {B : Beacon (Model.pubOf E).n}
    (hc : e.cut = .fg (.block B false)) :
    ∃ choice h, (Goldilocks.Node.acProposal nd.st.node nd.st.time).2.2 = some (choice, h) ∧
      ∃ i : Item (Model.pubOf E).n, ∃ digest k,
        i.parent = parentRef ep.genesisRoot choice.head.root ∧
        i.slot = s ∧ i.atts = nd.st.node.fg.proposalAttestations choice.head ∧
        B = i.beacon ep.genesisRoot digest k ∧ (nd.st.node.fg.blocks B.root).isNone ∧
        (∀ a ∈ i.atts, a.WellFormed) ∧
        nd.st.node.fg.onBlock B = none := by
  obtain ⟨n₁, c₁, choice, h, hR, i, digest, k, h1, h2, h3, -, h4, h5, h6, h7, -⟩ :=
    dutyStepLog_propose_block ρ y nd s he ho hc
  exact ⟨choice, h, by rw [hR], i, digest, k, h1, h2, h3, h4, h5, h6, h7 rfl⟩

/-- Recording an item object logs its ingest, then retries. -/
theorem recordOwnLog_item (L : Local ep p) (o : Object p.n) (ds) (d : Option Duty)
    {i : Item p.n} (hm : o.msg = .item i) : ∃ k L',
    (recordOwnLog L o ds d).2 = (ingestLog (noteProposals L [o] ds) o ds (.own d o true)).2 ++
      (retryLog k L').2 := by
  unfold recordOwnLog
  dsimp only
  split
  · rename_i h; rw [hm] at h; cases h
  · exact ⟨_, _, rfl⟩

theorem recordOwnLog_block_index {L : Local ep p} {o : Object p.n} {ds} {d : Option Duty}
    {q : Nat} {e} (hq : (recordOwnLog L o ds d).2[q]? = some e) {i : Item p.n}
    (hm : o.msg = .item i) {d' o'} (ho : e.origin = .own d' o' true) {B : Beacon p.n}
    {acc : Bool} (hc : e.cut = .fg (.block B acc)) : q = 0 := by
  obtain ⟨k, L', h2⟩ := recordOwnLog_item L o ds d hm
  rw [h2] at hq
  by_cases hlt : q < (ingestLog (noteProposals L [o] ds) o ds (.own d o true)).2.length
  · rw [List.getElem?_append_left hlt] at hq
    exact ingestLog_block_index _ _ _ _ hq hc
  · rw [List.getElem?_append_right (by omega)] at hq
    obtain ⟨_, hr⟩ := retryLog_origin k L' e (List.mem_of_getElem? hq)
    rw [ho] at hr; cases hr

theorem releaseAllLog_single_eq (y : V) (d : Option Duty) (nd : EngineNode ep E) (c) :
    (releaseAllLog ρ y d nd [c]).2 = (recordOwnLog nd.st c (Model.digests ρ.hash c) d).2 ∨
      (releaseAllLog ρ y d nd [c]).2 = [] := by
  unfold releaseAllLog
  dsimp only
  split
  · exact Or.inl (List.append_nil _)
  · exact Or.inr rfl

theorem releaseAllLog_signed_single_index (y : V) (d : Option Duty) (nd : EngineNode ep E)
    (d' : Duty) (m cs) {q : Nat} {e}
    (he : (releaseAllLog ρ y d nd (ρ.signedCandidate y d' [(m, cs)])).2[q]? = some e) :
    (recordOwnLog nd.st (.mk (.signed (ρ.ownKey y)
      ((Model.protoOf (epbsFamily ep) E).candidateRole d' m)) m cs)
      (Model.digests ρ.hash (.mk (.signed (ρ.ownKey y)
        ((Model.protoOf (epbsFamily ep) E).candidateRole d' m)) m cs)) d).2[q]? = some e := by
  rcases signedCandidate_single ρ y d' m cs with h0 | h0 <;> rw [h0] at he
  · simp [releaseAllLog] at he
  · rcases releaseAllLog_single_eq ρ y d nd _ with h1 | h1 <;> rw [h1] at he
    · exact he
    · simp at he

theorem actLog_propose_log (nd : EngineNode ep E) (s : Nat) :
    (actLog nd.st (.propose s)).2 = entries nd.st (.duty (.propose s))
      ((Goldilocks.Node.acProposal nd.st.node nd.st.time).1,
        [(Goldilocks.Node.acProposal nd.st.node nd.st.time).2.1]) := by
  simp only [actLog]
  split <;> rfl

/-- **The index of the own block entry of a propose duty**: right after the duty's AC proposal
entry, which comes first. -/
theorem dutyStepLog_propose_index (y : V) (nd : EngineNode ep E) (s : Nat) {q : Nat} {e}
    (hq : (dutyStepLog ρ y nd (.propose s)).2[q]? = some e) {o}
    (ho : e.origin = .own (some (.propose s)) o true) {B : Beacon (Model.pubOf E).n}
    {acc : Bool} (hc : e.cut = .fg (.block B acc)) :
    q = 1 ∧ ∃ e₀, (dutyStepLog ρ y nd (.propose s)).2[0]? = some e₀ ∧
      e₀.origin = .duty (.propose s) ∧
      e₀.cut = .ac ⟨.proposal, Goldilocks.Node.frame nd.st.node, []⟩ := by
  classical
  unfold dutyStepLog at hq ⊢
  dsimp only at hq ⊢
  split at hq
  swap
  · simp at hq
  rename_i hsel
  rw [ite_eq_left_of_eq_true _ _ (eq_true hsel)]
  dsimp only at hq ⊢
  rw [actLog_propose_log] at hq ⊢
  have hlen : (entries nd.st (.duty (.propose s))
      ((Goldilocks.Node.acProposal nd.st.node nd.st.time).1,
        [(Goldilocks.Node.acProposal nd.st.node nd.st.time).2.1])).length = 1 := rfl
  refine ⟨?_, _, by rw [List.getElem?_append_left (by omega)]; rfl, rfl, rfl⟩
  rcases q with _ | q
  · rw [List.getElem?_append_left (by omega)] at hq
    simp only [entries, List.map_cons, List.map_nil, List.getElem?_cons_zero,
      Option.some.injEq] at hq
    subst hq; cases ho
  rw [List.getElem?_append_right (by omega), hlen] at hq
  simp only [Nat.add_sub_cancel] at hq
  have hmem := List.mem_of_getElem? hq
  simp only [actLog] at hq hmem
  generalize hR : Goldilocks.Node.acProposal nd.st.node nd.st.time = R at hq hmem
  obtain ⟨n₁, c₁, _ | ⟨choice, h⟩⟩ := R
  · exact (releaseAllLog_signed_nil ρ y _ _ _ hmem).elim
  dsimp only at hq hmem
  have hq' := releaseAllLog_signed_single_index ρ y _ _ _ _ _ hq
  have := recordOwnLog_block_index hq' rfl ho hc
  omega

private theorem foldLog_cons'' {α β γ : Type} (f : β → α → β × List γ)
    (b : β) (x : α) (xs : List α) :
    foldLog f b (x :: xs) =
      let a := f b x
      let z := foldLog f a.1 xs
      (z.1, a.2 ++ z.2) := by
  have aux (b : β) (pre post : List γ) :
      xs.foldl (fun (r : β × List γ) a => let u := f r.1 a; (u.1, r.2 ++ u.2)) (b, pre ++ post) =
        let z := xs.foldl (fun (r : β × List γ) a => let u := f r.1 a; (u.1, r.2 ++ u.2)) (b, post)
        (z.1, pre ++ z.2) := by
    induction xs generalizing b pre post with
    | nil => rfl
    | cons a xs ih => simp only [List.foldl_cons, List.append_assoc, ih]
  simpa only [foldLog, List.foldl_cons, List.nil_append, List.append_nil] using
    aux (f b x).1 (f b x).2 []

/-- The log of running duties `d :: ds` is `d`'s log, then the rest's (as `Healing/Reset/Seed`). -/
theorem runDutiesLog_cons' (y : V) (nd : EngineNode ep E) (d : Duty) (ds : List Duty) :
    (runDutiesLog ρ y nd (d :: ds)).2 =
      (dutyStepLog ρ y nd d).2 ++ (runDutiesLog ρ y (dutyStepLog ρ y nd d).1.1 ds).2 := by
  unfold runDutiesLog
  rw [foldLog_cons'']
  dsimp only
  let f (n : EngineNode ep E × List (Model.protoOf (epbsFamily ep) E).Object) (d : Duty) :
      (EngineNode ep E × List (Model.protoOf (epbsFamily ep) E).Object) ×
        List (LogEntry (params nd.st)) :=
    let a := dutyStepLog ρ y n.1 d
    ((a.1.1, n.2 ++ a.1.2), a.2)
  have h (u : EngineNode ep E) (pre post : List (Model.protoOf (epbsFamily ep) E).Object) :
      (foldLog f (u, pre ++ post) ds).2 = (foldLog f (u, post) ds).2 := by
    induction ds generalizing u pre post with
    | nil => rfl
    | cons d ds ih => simp only [foldLog_cons'', f, List.append_assoc, ih]
  have h2 := h (dutyStepLog ρ y nd d).1.1 (dutyStepLog ρ y nd d).1.2 []
  rw [List.append_nil] at h2
  rw [List.nil_append]
  exact congrArg _ h2

theorem runDutiesLog_cons_mem {y : V} {nd : EngineNode ep E} {d : Duty} {ds : List Duty} {e}
    (he : e ∈ (runDutiesLog ρ y nd (d :: ds)).2) :
    e ∈ (dutyStepLog ρ y nd d).2 ∨ e ∈ (runDutiesLog ρ y (dutyStepLog ρ y nd d).1.1 ds).2 := by
  rw [runDutiesLog_cons'] at he
  exact List.mem_append.mp he

theorem dutyStepLog_own_mem {y : V} {nd : EngineNode ep E} {d : Duty} {e}
    (he : e ∈ (dutyStepLog ρ y nd d).2) {d' o b} (ho : e.origin = .own d' o b) : d' = some d :=
  dutyStepLog_ownFor ρ y nd d e he _ _ _ ho

theorem releaseAllLog_own_mem {y : V} {d : Option Duty} {nd : EngineNode ep E} {cs} {e}
    (he : e ∈ (releaseAllLog ρ y d nd cs).2) {d' o b} (ho : e.origin = .own d' o b) : d' = d :=
  releaseAllLog_ownFor ρ y d nd cs e he _ _ _ ho

/-- Running duties none of which is `d₀` logs no own entry for `d₀`. -/
theorem runDutiesLog_not_own (y : V) (d₀ : Duty) :
    ∀ (ds : List Duty) (nd : EngineNode ep E), d₀ ∉ ds →
      ∀ e ∈ (runDutiesLog ρ y nd ds).2, ∀ o b, e.origin ≠ .own (some d₀) o b := by
  intro ds
  induction ds with
  | nil => intro nd _ e he; cases he
  | cons d ds ih =>
    intro nd hd e he o b ho
    rw [runDutiesLog_cons'] at he
    rcases List.mem_append.mp he with he | he
    · have := dutyStepLog_ownFor ρ y nd d e he _ _ _ ho
      exact hd (Option.some.inj this ▸ List.mem_cons_self)
    · exact ih (dutyStepLog ρ y nd d).1.1 (fun h => hd (List.mem_cons_of_mem _ h)) e he o b ho

theorem runDutiesLog_not_own_mem {y : V} {nd : EngineNode ep E} {ds : List Duty} {e}
    (he : e ∈ (runDutiesLog ρ y nd ds).2) {d₀ : Duty} (hd : d₀ ∉ ds) {o b}
    (ho : e.origin = .own (some d₀) o b) : False :=
  runDutiesLog_not_own ρ y d₀ ds nd hd e he o b ho

end Engine

end CallLog

theorem duties_propose {ep : EpbsParams} {V : Type} [Fintype V] (E : Env V) {t : Time}
    (ht0 : t > 0) (htm : t % (4 * E.ΔAC) = 0) :
    ∃ rest, (Model.protoOf (epbsFamily ep) E).duties t =
      .tick t :: .propose (t / (4 * E.ΔAC)).toNat :: rest ∧
      ∀ s, Duty.propose s ∉ rest := by
  refine ⟨(if t % (4 * E.ΔAC) = 2 * E.ΔAC then [.offer ((t / (4 * E.ΔAC)).toNat + 1)]
      else []) ++ [.receive t, .release, .attest, .retry], ?_, ?_⟩
  · unfold Model.protoOf epbsFamily
    dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨ht0, htm⟩)]; rfl
  · intro s h
    rcases List.mem_append.mp h with h | h
    · split_ifs at h
      · rcases h with _ | ⟨_, h⟩
        cases h
      · cases h
    · rcases h with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, h⟩⟩⟩⟩
      cases h

section Event

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **A direct own entry of a propose duty** is logged at a slot-start tick, inside the propose
duty run on the node after the tick duty. -/
theorem eventLog_own_propose {y : V} {k : Nat} {e} (he : e ∈ eventLog r y k) {s o}
    (ho : e.origin = .own (some (.propose s)) o true) :
    ∃ t, r.2.events[k]? = some (.tick y t) ∧ t > 0 ∧ t % (4 * r.1.ΔAC) = 0 ∧
      s = (t / (4 * r.1.ΔAC)).toNat ∧
      let nd := r.2.stateBefore k y
      let start : CallLog.EngineNode ep r.1 :=
        ⟨(Model.protoOf (epbsFamily ep) r.1).clock nd.st t (Model.mempool r.2.inbox y t), nd.seen⟩
      e ∈ (CallLog.dutyStepLog r.2 y (CallLog.dutyStepLog r.2 y start (.tick t)).1.1
        (.propose s)).2 := by
  classical
  unfold eventLog at he
  split at he
  · rename_i v t hev
    split_ifs at he with hyv
    · subst hyv
      unfold CallLog.tickLog at he
      dsimp only at he
      split_ifs at he with haw
      · rcases List.mem_append.mp he with he | he
        · rcases CallLog.runDutiesLog_cons_mem r.2 he with he | he
          · cases CallLog.dutyStepLog_own_mem r.2 he ho
          · split_ifs at he with hp hq
            all_goals first
              | (refine (CallLog.runDutiesLog_not_own_mem r.2 he ?_ ho).elim; simp; done)
              | rcases CallLog.runDutiesLog_cons_mem r.2 he with he | he
                · obtain ⟨rfl⟩ := Option.some.inj (CallLog.dutyStepLog_own_mem r.2 he ho)
                  exact ⟨t, hev, hp.1, hp.2, rfl, he⟩
                · exact (CallLog.runDutiesLog_not_own_mem r.2 he (by simp) ho).elim
        · cases CallLog.releaseAllLog_own_mem r.2 he ho
      · cases he
    · cases he
  · rename_i v o' t hev
    split_ifs at he with hyv
    · subst hyv
      unfold CallLog.deliverLog at he
      dsimp only at he
      rcases List.mem_append.mp he with he | he
      · refine (CallLog.runDutiesLog_not_own_mem r.2 he ?_ ho).elim
        simp [Model.protoOf, epbsFamily]
      · cases CallLog.releaseAllLog_own_mem r.2 he ho
    · cases he
  · rename_i v t hev
    split_ifs at he with hyv
    · subst hyv
      unfold CallLog.restartLog at he
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp he
      cases ho
    · cases he
  · cases he

/-- **The own block entry of a proposal, against its proposal read.** A direct own entry of a
propose duty that is a block call is logged at a slot-start tick `t`; with `L` the proposal read
(`proposalRead`), the AC proposal returned a head and header, the block is the item built from them
(parent the head's root, payload the store's attestations for the head, the header's parent
payload), new in `L`'s store, which accepts it exactly when the call is accepted; and the call reads
the proposal's post-state envelopes and observations. -/
theorem own_propose_block_entry {y : V} {k : Nat} {e} (he : e ∈ eventLog r y k) {s o}
    (ho : e.origin = .own (some (.propose s)) o true) {B : Beacon (Fintype.card V)}
    {acc : Bool} (hc : e.cut = .fg (.block B acc)) :
    ∃ t, r.2.events[k]? = some (.tick y t) ∧ t > 0 ∧ t % (4 * r.1.ΔAC) = 0 ∧
      s = (t / (4 * r.1.ΔAC)).toNat ∧
      let L := proposalRead ep r k y t
      ∃ n₁ c₁ choice h, Goldilocks.Node.acProposal L.node L.time =
          (n₁, c₁, some (choice, h)) ∧
        ∃ i : Item (Fintype.card V), ∃ digest key,
          i.parent = parentRef ep.genesisRoot choice.head.root ∧
          i.slot = s ∧ i.atts = L.node.fg.proposalAttestations choice.head ∧
          i.header.parentPayload = h.parentPayload ∧
          B = i.beacon ep.genesisRoot digest key ∧ (L.node.fg.blocks B.root).isNone ∧
          (∀ a ∈ i.atts, a.WellFormed) ∧
          (acc = false → L.node.fg.onBlock B = none) ∧
          (acc = true → (L.node.fg.onBlock B).isSome) ∧
          e.acPre.envelopes = n₁.ac.envelopes ∧ e.acPre.observations = n₁.ac.observations := by
  obtain ⟨t, hev, ht0, htm, hs, he'⟩ := eventLog_own_propose he ho
  have hL : (CallLog.dutyStepLog r.2 y ⟨(Model.protoOf (epbsFamily ep) r.1).clock
      (r.2.stateBefore k y).st t (Model.mempool r.2.inbox y t), (r.2.stateBefore k y).seen⟩
      (.tick t)).1.1.st = proposalRead ep r k y t := by
    rw [CallLog.dutyStepLog_state]; rfl
  refine ⟨t, hev, ht0, htm, hs, ?_⟩
  have := CallLog.dutyStepLog_propose_block r.2 y _ s he' ho hc
  rw [hL] at this
  exact this

/-- **The index form of the own block entry of a proposal**: the store replayed to the entry is
the proposal read's store, and the entry right before it is the propose duty's AC proposal call,
on that store's frame. -/
theorem own_propose_index {y : V} {k p : Nat} {e} (hp : (eventLog r y k)[p]? = some e) {s o}
    (ho : e.origin = .own (some (.propose s)) o true) {B : Beacon (Fintype.card V)}
    {acc : Bool} (hc : e.cut = .fg (.block B acc)) :
    fgBeforeCall r y k p = (proposalRead ep r k y (evtTime r k)).node.fg ∧
      ∃ pp eₚ ℓ, pp + 1 = p ∧ (eventLog r y k)[pp]? = some eₚ ∧
        eₚ.origin = .duty (.propose s) ∧ eₚ.cut = .ac ℓ ∧ ℓ.call = .proposal ∧
        ℓ.frame = (proposalRead ep r k y (evtTime r k)).node.fg.toFrame := by
  classical
  obtain ⟨t, hev, ht0, htm, hs, -⟩ := eventLog_own_propose (List.mem_of_getElem? hp) ho
  have hte : evtTime r k = t := by
    simp [evtTime, Model.Run.cutTime, hev, Model.Event.time]
  rw [hte]
  obtain ⟨rest, hd, hnr⟩ := duties_propose (ep := ep) r.1 ht0 htm
  rw [← hs] at hd
  have haw : r.1.awake y t = true := by
    by_contra haw
    have : eventLog r y k = [] := by
      unfold eventLog; rw [hev]; simp [CallLog.tickLog, haw]
    rw [this] at hp; simp at hp
  let start : CallLog.EngineNode ep r.1 :=
    ⟨(Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore k y).st t
      (Model.mempool r.2.inbox y t), (r.2.stateBefore k y).seen⟩
  let A := CallLog.dutyStepLog r.2 y start (.tick t)
  let P := CallLog.dutyStepLog r.2 y A.1.1 (.propose s)
  obtain ⟨g, hgo, hg⟩ : ∃ g : List (LogEntry (params (r.2.stateBefore k y).st)),
      (∀ x ∈ g, ∀ o b, x.origin ≠ .own (some (.propose s)) o b) ∧ eventLog r y k =
      (CallLog.runDutiesLog r.2 y start ((Model.protoOf (epbsFamily ep) r.1).duties t)).2 ++ g := by
    unfold eventLog
    rw [hev]
    simp only [ite_true]
    unfold CallLog.tickLog
    simp only [haw, ite_true]
    refine ⟨_, ?_, rfl⟩
    intro x hx o b hxo
    exact absurd (CallLog.releaseAllLog_own_mem r.2 hx hxo) (by simp)
  have hR : (CallLog.runDutiesLog r.2 y start ((Model.protoOf (epbsFamily ep) r.1).duties t)).2 =
      A.2 ++ (P.2 ++ (CallLog.runDutiesLog r.2 y P.1.1 rest).2) := by
    rw [hd]
    exact (CallLog.runDutiesLog_cons' r.2 y start _ _).trans
      (congrArg (A.2 ++ ·) (CallLog.runDutiesLog_cons' r.2 y A.1.1 _ _))
  rw [hR] at hg
  have hRo : ∀ x ∈ (CallLog.runDutiesLog r.2 y P.1.1 rest).2, ∀ o b,
      x.origin ≠ .own (some (.propose s)) o b :=
    fun x hx o b hxo => CallLog.runDutiesLog_not_own_mem r.2 hx (hnr s) hxo
  rw [hg] at hp
  -- the entry is in the propose duty's log, at its index 1
  have hpA : A.2.length ≤ p := by
    by_contra hlt
    rw [List.append_assoc, List.getElem?_append_left (by omega)] at hp
    cases CallLog.dutyStepLog_own_mem r.2 (List.mem_of_getElem? hp) ho
  have hpP : (P.2 ++ ((CallLog.runDutiesLog r.2 y P.1.1 rest).2 ++ g))[p - A.2.length]? =
      some e := by
    rw [List.append_assoc, List.getElem?_append_right hpA, List.append_assoc] at hp
    exact hp
  have hqP : P.2[p - A.2.length]? = some e := by
    by_cases hlt : p - A.2.length < P.2.length
    · rwa [List.getElem?_append_left hlt] at hpP
    · rw [List.getElem?_append_right (by omega)] at hpP
      rcases List.mem_append.mp (List.mem_of_getElem? hpP) with hx | hx
      · exact (hRo e hx o true ho).elim
      · exact (hgo e hx o true ho).elim
  obtain ⟨hq1, e₀, he₀, he₀o, he₀c⟩ := CallLog.dutyStepLog_propose_index r.2 y A.1.1 s hqP ho hc
  have hL : A.1.1.st = proposalRead ep r k y t := by
    change (CallLog.dutyStepLog r.2 y start (.tick t)).1.1.st = _
    rw [CallLog.dutyStepLog_state]; rfl
  obtain ⟨Pt, hPt⟩ : ∃ Pt, P.2 = e₀ :: Pt := by
    cases hP : P.2 with
    | nil => rw [hP] at he₀; cases he₀
    | cons x Pt => rw [hP] at he₀; cases he₀; exact ⟨Pt, rfl⟩
  refine ⟨?_, A.2.length, e₀, _, by omega, ?_, he₀o, he₀c, rfl, ?_⟩
  · have hp' : p = A.2.length + 1 := by omega
    have hrep := dutyStepLog_replay r.2 y start (.tick t)
    rw [← hL]
    unfold fgBeforeCall
    rw [hg, hp', hPt, List.append_assoc, List.take_append,
      List.take_of_length_le (by omega), Nat.add_sub_cancel_left, List.foldl_append]
    simp only [List.cons_append, List.take_succ_cons, List.take_zero, List.foldl_cons,
      List.foldl_nil, he₀c]
    convert hrep using 2
    case e'_4 => rfl
    funext st x
    rcases x with ⟨o', c, pre, post⟩
    cases c with
    | ac ℓ => rfl
    | fg l =>
      cases l with
      | block B accepted => cases accepted <;> rfl
      | attest B a => rfl
      | attestation a => rfl
  · rw [hg, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
      List.append_assoc, List.getElem?_append_left (by rw [hPt]; simp)]
    exact he₀
  · change Goldilocks.Node.frame A.1.1.st.node = _
    rw [hL]; rfl

end Event

section Store

open Goldilocks

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}

/-- A stored block's chain-state slot is at most its slot (as `Compose/Reach.lean`). -/
private theorem σ_slot_le {fg : Store P ACP} (hr : fg.Reachable acp₀) {H : NodeBlock P ACP}
    (hH : H ∈ fg.tree) : (fg.σ H.root).s ≤ H.slot := by
  obtain ⟨c, -, -, hlast, hcs⟩ := Store.chain_state_of_chain P _ _ _ hr H hH
  rcases hlast with ⟨rfl, -⟩ | hlast
  · have h := (show P.fg.chainState [] = some (FG.ChainState.init P.fg) from rfl).symm.trans hcs
    rw [← Option.some.inj h]
    exact Nat.zero_le _
  · obtain ⟨c', rfl⟩ := List.getLast?_eq_some_iff.1 hlast
    have e : ∀ l : List (NodeBlock P ACP), (List.map Block.fgView l : List (FG.FGBlock P.fg.n)) =
        l.map (fun B => (Block.fgView B : FG.FGBlock P.n)) := fun l => rfl
    rw [e, List.map_append, List.map_singleton] at hcs
    obtain ⟨σ₀, -, hσ⟩ :=
      Option.bind_eq_some_iff.1 ((FG.FGParams.chainState_append P.fg _ _).symm.trans hcs)
    exact (P.fg.stateTransition_L_s hσ).2.1.le

/-- **A proposal-shaped block is accepted**: a new block whose parent is stored above the
finalized tip at a lower slot, carrying attestations well formed and valid for the parent's
state. -/
theorem onBlock_isSome_of_proposal {st : Store P ACP} (hr : st.Reachable acp₀)
    {B Pr : NodeBlock P ACP} (hPr : Pr ∈ st.tree) (hpar : B.parent = some Pr.root)
    (hFPr : st.Anc st.F Pr) (hslot : Pr.slot < B.slot) (hnew : st.blocks B.root = none)
    (hatts : ∀ a ∈ B.fgPayload, a.WellFormed ∧ (st.σ Pr.root).validAtt a) :
    (st.onBlock B).isSome := by
  have hst : (st.σ Pr.root).s < B.slot := lt_of_le_of_lt (σ_slot_le hr hPr) hslot
  obtain ⟨σ', hσ'⟩ : ∃ σ', P.fg.stateTransition (st.σ Pr.root) B.fgView = some σ' :=
    ⟨_, P.fg.stateTransition_eq_some.2 ⟨⟨hst, hatts⟩, rfl⟩⟩
  have hheld : (st.blocks Pr.root).isSome := by
    have : st.blocks Pr.root = some Pr := hPr
    rw [this]; rfl
  obtain ⟨dst, h⟩ := Store.onBlock_of_transition hpar hnew hheld hσ'
    (Store.anc_insert_of_parent hPr hFPr hpar)
  rw [h]; rfl

end Store

section Own

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

open Goldilocks in
/-- **An honest node's own block call is never refused.** The call is the propose duty's item
block, on the store the duty read at a slot start: its parent is the proposal head, held above
the finalized tip; every held block has a lower slot; its payload is the store's attestations
valid for the parent; and the ingest found it new. So `onBlock` accepts. -/
theorem own_call_not_refused (hv : (epbsSystem ep V).Valid r) {y : V} {k : Nat} {e}
    (he : e ∈ eventLog r y k) {s o} (ho : e.origin = .own (some (.propose s)) o true)
    {B : Beacon (Fintype.card V)} (hc : e.cut = .fg (.block B false)) : False := by
  classical
  obtain ⟨t, hev, ht0, htm, hs, he'⟩ := eventLog_own_propose he ho
  obtain ⟨choice, h, hprop, i, digest, key, hpar, hislot, hatts, hB, hnone, hwf, hon⟩ :=
    CallLog.dutyStepLog_propose_refused r.2 y _ s he' ho hc
  -- the slot and the proposal read
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hm : t % (4 * r.1.ΔAC) = 0 := htm
  have hs' : s = (t / (4 * r.1.ΔAC)).toNat := hs
  have h4 : (0 : Int) < 4 * r.1.ΔAC := by linarith
  have hq : (0 : Int) < t / (4 * r.1.ΔAC) :=
    Int.ediv_pos_of_pos_of_dvd ht0 h4.le (Int.dvd_of_emod_eq_zero hm)
  have hs'' : (s : Int) = t / (4 * r.1.ΔAC) := by rw [hs']; exact Int.toNat_of_nonneg hq.le
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have ht : t = 4 * r.1.ΔAC * ((s' + 1 : Nat) : Int) := by
    have h1 : t / (4 * r.1.ΔAC) * (4 * r.1.ΔAC) = t :=
      Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hm)
    rw [hs'']; linarith
  have hL : (CallLog.dutyStepLog r.2 y ⟨(Model.protoOf (epbsFamily ep) r.1).clock
      (r.2.stateBefore k y).st t (Model.mempool r.2.inbox y t), (r.2.stateBefore k y).seen⟩
      (.tick t)).1.1.st = proposalRead ep r k y t := by
    rw [CallLog.dutyStepLog_state]; rfl
  obtain ⟨hLS, hNC⟩ := Family.lockSlot_proposalRead r hv (s := s') ht hev
  rw [← hL] at hLS hNC
  clear hL he' he
  generalize (CallLog.dutyStepLog r.2 y ⟨(Model.protoOf (epbsFamily ep) r.1).clock
      (r.2.stateBefore k y).st t (Model.mempool r.2.inbox y t), (r.2.stateBefore k y).seen⟩
      (.tick t)).1.1.st = L at hprop hatts hnone hwf hon hLS hNC
  obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp hNC
  obtain ⟨hT, -⟩ := AC.lockSlot_iff.mp hLS
  -- the proposal head is a stored block above the finalized tip
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  have hinj : ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, B.root = C.root → B = C := by
    rintro _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩ he
    have hB' : L.node.fg.blocks B.root = some B := hB.1
    have hC' : L.node.fg.blocks C.root = some C := hC.1
    change B.root = C.root at he
    rw [he, hC'] at hB'
    rw [Option.some.inj hB']
  have hprop' : (AC.proposal (params L) (eraseState L.node.ac) Φ L.time).2 =
      some (choice, h) := hprop
  obtain ⟨-, -, hhead, -⟩ := AC.proposal_parent_ready (params L) _ _ _ hinj (Prod.ext rfl hprop')
  obtain ⟨Pr, hPr, hFPr, hPe⟩ : ∃ Pr ∈ L.node.fg.tree, L.node.fg.Anc L.node.fg.F Pr ∧
      eraseBlock Pr = choice.head := by
    rcases hhead with ⟨Pr, hPr, h⟩ | he
    · exact ⟨Pr, hPr.1, hPr.2, h⟩
    · exact ⟨L.node.fg.F, (Store.cache_invariants _ _ _ _ hr).1, .refl, he.symm⟩
  have hPr_root : Pr.root = choice.head.root := by rw [← hPe]; rfl
  -- the refused block is accepted
  have hpar' : B.parent = some Pr.root := by
    rw [hB, hPr_root]
    change some (parentRoot ep.genesisRoot i.parent) = _
    rw [hpar, FGProjection.Calls.parentRoot_parentRef]
  have hslot' : Pr.slot < B.slot := by
    have := hT Pr hPr
    rw [hB]; change Pr.slot < i.slot; omega
  have hatts' : ∀ a ∈ B.fgPayload, a.WellFormed ∧ (L.node.fg.σ Pr.root).validAtt a := by
    intro a ha
    rw [hB] at ha
    change a ∈ i.atts at ha
    refine ⟨hwf a ha, ?_⟩
    rw [hatts] at ha
    have := (List.mem_filter.mp ha).2
    simp only [decide_eq_true_eq] at this
    rw [hPr_root]; exact this.1
  have hsome := onBlock_isSome_of_proposal hr hPr hpar' hFPr hslot'
    (Option.isNone_iff_eq_none.mp hnone) hatts'
  rw [hon] at hsome
  cases hsome

/-- **An honest node's own block is accepted at its call**: `OwnBlockAt` is `AcceptAt`. -/
theorem ownBlockAt_accepted (hv : (epbsSystem ep V).Valid r) {y : V} {k : Nat}
    {B : Beacon (Fintype.card V)} (h : OwnBlockAt r y k B) : AcceptAt r y k B := by
  obtain ⟨hk, e, he, o, i, s, acc, ho, -, -, hc⟩ := h
  cases acc with
  | true => exact ⟨hk, e, he, hc⟩
  | false => exact (own_call_not_refused hv he ho hc).elim

end Own

end Consensus.EpbsGoldilocks

end
