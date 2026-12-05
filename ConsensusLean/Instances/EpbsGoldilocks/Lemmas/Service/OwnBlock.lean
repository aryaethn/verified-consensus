module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.FG.Delivery
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Transition
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability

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
    | (dsimp only at he; obtain ⟨c, -, rfl⟩ := List.mem_map.mp he; rfl)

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
/-- **A refused block call of an ingested item** is a call on the item's block, whose ingest
checks passed against `L`'s store, which refuses it. -/
theorem ingestLog_refused (L : Local ep p) (o : Object p.n) (ds) (origin : Origin p.n)
    {i : Item p.n} (hm : o.msg = .item i) {e} (he : e ∈ (ingestLog L o ds origin).2)
    {B : Beacon p.n} (hc : e.cut = .fg (.block B false)) :
    ∃ digest k s, ds.lookup i = some digest ∧ o.auth = .signed k (.proposer s) ∧
      B = i.beacon ep.genesisRoot digest k ∧ (L.node.fg.blocks B.root).isNone ∧ i.slot = s ∧
      (∀ a ∈ i.atts, a.WellFormed) ∧ L.node.fg.onBlock B = none := by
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
        obtain rfl : B = i.beacon ep.genesisRoot dg k := by
          have := List.mem_singleton.mp hcm
          injection this with h; injection h with h
        exact ⟨dg, k, s, hlook, hauth, rfl, hcond.1, hcond.2.1,
          fun a ha => (hcond.2.2.2.2.1 a ha).1, hnone⟩
      · rcases List.mem_cons.mp hcm with h | h
        · injection h with h; injection h with _ h; cases h
        · simp [Goldilocks.Node.acCall] at h
  · simp at he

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
theorem dutyStepLog_propose_refused (y : V) (nd : EngineNode ep E) (s : Nat) {e}
    (he : e ∈ (dutyStepLog ρ y nd (.propose s)).2) {o}
    (ho : e.origin = .own (some (.propose s)) o true) {B : Beacon (Model.pubOf E).n}
    (hc : e.cut = .fg (.block B false)) :
    ∃ choice h, (Goldilocks.Node.acProposal nd.st.node nd.st.time).2.2 = some (choice, h) ∧
      ∃ i : Item (Model.pubOf E).n, ∃ digest k, i.parent = parentRef ep.genesisRoot choice.head.root ∧
        i.slot = s ∧ i.atts = nd.st.node.fg.proposalAttestations choice.head ∧
        B = i.beacon ep.genesisRoot digest k ∧ (nd.st.node.fg.blocks B.root).isNone ∧
        (∀ a ∈ i.atts, a.WellFormed) ∧
        nd.st.node.fg.onBlock B = none := by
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
  obtain ⟨digest, k, s', -, -, hB, hnone, -, hwf, hon⟩ := ingestLog_refused _ _ _ _ rfl hi hc
  have hn₁ : n₁.fg = nd.st.node.fg := (congrArg (fun x => x.1.fg) hR).symm
  refine ⟨choice, h, rfl, _, digest, k, rfl, rfl, rfl, hB, ?_, hwf, ?_⟩
  · rw [← hn₁]; exact hnone
  · rw [← hn₁]; exact hon

end Engine

end CallLog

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

end Consensus.EpbsGoldilocks

end
