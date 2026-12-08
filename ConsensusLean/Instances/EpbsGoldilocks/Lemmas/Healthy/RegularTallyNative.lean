module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTally
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.CallLog
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

public section

namespace Consensus.EpbsGoldilocks

open Family CallLog

private def NoTick {sp : Goldilocks.AC.ACParams} (es : List (LogEntry sp)) : Prop :=
  ∀ e ∈ es, match e.cut with
  | .ac ℓ => ℓ.call ≠ .tick
  | .fg _ => e.acPost.tallies = e.acPre.tallies

private theorem NoTick.nil {sp : Goldilocks.AC.ACParams} : NoTick ([] : List (LogEntry sp)) :=
  fun _ h => nomatch h

private theorem NoTick.append {sp : Goldilocks.AC.ACParams} {a b : List (LogEntry sp)}
    (ha : NoTick a) (hb : NoTick b) : NoTick (a ++ b) :=
  fun e he => (List.mem_append.mp he).elim (ha e) (hb e)

private theorem entries_noTick {ep : EpbsParams} {p : Model.Public} (L : Local ep p) (o)
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L))))
    (h : ∀ ℓ, .ac ℓ ∈ r.2 → ℓ.call ≠ .tick) : NoTick (entries L o r) := by
  intro e he
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
  cases c with
  | ac ℓ => exact h ℓ hc
  | fg _ => rfl

private theorem message_noTick {ep : EpbsParams} {p : Model.Public} (L : Local ep p) o m :
    NoTick (entries L o (Goldilocks.Node.onMessage L.key L.node L.time m)) := by
  apply entries_noTick
  simp [Goldilocks.Node.onMessage, Goldilocks.Node.acCall]

private theorem ingest_noTick {ep : EpbsParams} {p : Model.Public} (L : Local ep p) o ds src :
    NoTick (ingestLog L o ds src).2 := by
  classical
  unfold ingestLog
  dsimp only
  split
  · exact NoTick.nil
  split
  · exact NoTick.nil
  split
  · exact NoTick.nil
  split
  · exact NoTick.nil
  split
  · split
    · exact message_noTick _ _ _
    · exact NoTick.nil
  · split
    · apply entries_noTick
      simp [Goldilocks.Node.onAttestation]
    · exact NoTick.nil
  · exact NoTick.nil
  · split
    · split
      · simp only [apply_ite Prod.snd, ite_self]
        apply entries_noTick
        unfold Goldilocks.Node.onBlock
        split
        · simp
        split <;> simp [Goldilocks.Node.acCall]
      · exact NoTick.nil
    all_goals exact NoTick.nil

private theorem retry_noTick {ep : EpbsParams} {p : Model.Public} (k : Nat) (L : Local ep p) :
    NoTick (retryLog k L).2 := by
  induction k generalizing L with
  | zero => exact NoTick.nil
  | succ k ih =>
    unfold retryLog
    split
    · exact NoTick.nil
    · exact (ingest_noTick _ _ _ _).append (ih _)

private theorem fold_noTick {sp : Goldilocks.AC.ACParams} {α β : Type}
    (f : β → α → β × List (LogEntry sp)) (xs : List α) (b : β)
    (h : ∀ u a, a ∈ xs → NoTick (f u a).2) : NoTick (foldLog f b xs).2 := by
  suffices ∀ (u : β) es, NoTick es →
      NoTick (xs.foldl (fun (r : β × List (LogEntry sp)) x =>
        let a := f r.1 x; (a.1, r.2 ++ a.2)) (u, es)).2 from this b [] NoTick.nil
  induction xs with
  | nil => exact fun _ _ he => he
  | cons a xs ih =>
    intro u es he
    exact ih (fun u' x hx => h u' x (List.mem_cons_of_mem _ hx)) _ _
      (he.append (h u a List.mem_cons_self))

private theorem process_noTick {ep : EpbsParams} {p : Model.Public} (L : Local ep p) o ds src :
    NoTick (processLog L o ds src).2 := by
  apply fold_noTick
  exact fun _ _ _ => (ingest_noTick _ _ _ _).append (retry_noTick _ _)

private theorem own_noTick {ep : EpbsParams} {p : Model.Public} (L : Local ep p) o ds d :
    NoTick (recordOwnLog L o ds d).2 := by
  classical
  let a := ingestLog (noteProposals L [o] ds) o ds (.own d o true)
  let R := release a.1
  let b := retryLog (if L.atTick then 0 else R.pending.length) R
  have hbase : NoTick (a.2 ++ b.2) := (ingest_noTick _ _ _ _).append (retry_noTick _ _)
  intro e he
  unfold recordOwnLog at he
  dsimp only at he
  generalize Model.Obj.msg o = msg at he
  rcases msg with i | b
  · exact hbase e he
  rcases b with m | a | _
  · cases m <;> try exact hbase e he
    rename_i P
    let msg : Message p.n := .observation ⟨P.slot, P.root, P.payload⟩
    let U := publish b.1 none (Goldilocks.Node.onMessage b.1.key b.1.node b.1.time msg)
    rw [apply_ite Prod.snd] at he
    by_cases h : P.signer = L.key ∧ Wire.authentic o (.envelope P) ∧
        ∃ B u, (B, u) ∈ b.1.node.ac.blocks ∧ P.Binds B id
    · rw [ite_eq_left h] at he
      exact ((hbase.append (message_noTick b.1 (.own d o false) msg)).append
        (retry_noTick (if L.atTick then 0 else U.pending.length) U)) e he
    · rw [ite_eq_right h] at he
      exact hbase e he
  all_goals exact hbase e he

set_option maxHeartbeats 800000 in
-- Elaborating the duty cases reduces the dependent log projections for receive and attest.
private theorem act_noTick {ep : EpbsParams} {p : Model.Public} (L : Local ep p) (d : Duty)
    (hd : ∀ t, d ≠ .tick t) : NoTick (actLog L d).2 := by
  classical
  cases d with
  | tick t => exact (hd t rfl).elim
  | retry => exact retry_noTick _ _
  | receive t =>
    simp only [actLog]
    apply fold_noTick
    exact fun _ _ _ => process_noTick _ _ _ _
  | offer | release => exact NoTick.nil
  | propose s =>
    simp only [actLog]
    split <;> apply entries_noTick <;> simp [Goldilocks.Node.acProposal]
  | attest =>
    simp only [actLog]
    split
    · exact NoTick.nil
    have h : NoTick (entries L (.duty .attest) ((Goldilocks.Node.acToFG L.node L.time).1,
        [(Goldilocks.Node.acToFG L.node L.time).2.1])) := by
      apply entries_noTick
      simp [Goldilocks.Node.acToFG]
    split
    · exact h
    split <;> refine h.append ?_ <;> intro e he <;> simp at he <;> subst e <;> rfl

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  {r : (epbsSystem ep V).Run}

set_option linter.unusedSectionVars false in
private theorem release_noTick (y : V) (d) (nd : EngineNode ep r.1) cs :
    NoTick (releaseAllLog r.2 y d nd cs).2 := by
  induction cs generalizing nd with
  | nil => exact NoTick.nil
  | cons c cs ih =>
    unfold releaseAllLog
    dsimp only
    split
    · exact (own_noTick _ _ _ _).append (ih _)
    · exact ih _

private theorem duty_noTick (y : V) (nd : EngineNode ep r.1) (d : Duty)
    (hd : ∀ t, d ≠ .tick t) : NoTick (dutyStepLog r.2 y nd d).2 := by
  unfold dutyStepLog
  dsimp only
  split
  · exact (act_noTick _ _ hd).append (release_noTick _ _ _ _)
  · exact NoTick.nil

private theorem duties_noTick (y : V) (nd : EngineNode ep r.1) (ds : List Duty)
    (hd : ∀ d ∈ ds, ∀ t, d ≠ .tick t) : NoTick (runDutiesLog r.2 y nd ds).2 :=
  fold_noTick _ _ _ fun u d hm => duty_noTick y u.1 d (hd d hm)

private theorem fold_prefix {α β γ : Type} (f : β → α → β × List γ)
    (xs : List α) (b : β) (es : List γ) :
    (xs.foldl (fun (u : β × List γ) x => let a := f u.1 x; (a.1, u.2 ++ a.2)) (b, es)).2 =
      es ++ (foldLog f b xs).2 := by
  induction xs generalizing b es with
  | nil => simp [foldLog]
  | cons a xs ih =>
    simp only [foldLog, List.foldl_cons, List.nil_append]
    rw [ih (f b a).1 (es ++ (f b a).2), ih (f b a).1 (f b a).2, List.append_assoc]

set_option linter.unusedSectionVars false in
private theorem duties_cons (y : V) (nd : EngineNode ep r.1) (d : Duty) (ds : List Duty) :
    (runDutiesLog r.2 y nd (d :: ds)).2 = (dutyStepLog r.2 y nd d).2 ++
      (runDutiesLog r.2 y (dutyStepLog r.2 y nd d).1.1 ds).2 := by
  let C := EngineNode ep r.1 × List (Model.protoOf (epbsFamily ep) r.1).Object
  let f (u : C) (d : Duty) : C × List (LogEntry (params nd.st)) :=
    let a := dutyStepLog r.2 y u.1 d
    ((a.1.1, u.2 ++ a.1.2), a.2)
  change (foldLog f (nd, []) (d :: ds)).2 = _
  have aux (b c : List (Model.protoOf (epbsFamily ep) r.1).Object) (w : EngineNode ep r.1) es :
      (ds.foldl (fun u x => let a := f u.1 x; (a.1, u.2 ++ a.2)) ((w, b), es)).2 =
      (ds.foldl (fun u x => let a := f u.1 x; (a.1, u.2 ++ a.2)) ((w, c), es)).2 := by
    induction ds generalizing b c w es with
    | nil => rfl
    | cons x xs ih => exact ih _ _ _ _
  let a := dutyStepLog r.2 y nd d
  calc
    _ = (ds.foldl (fun u x => let a := f u.1 x; (a.1, u.2 ++ a.2)) ((a.1.1, a.1.2), a.2)).2 := by
      simp only [foldLog, List.foldl_cons, f, List.nil_append, a]
    _ = (ds.foldl (fun u x => let a := f u.1 x; (a.1, u.2 ++ a.2)) ((a.1.1, []), a.2)).2 :=
      aux _ _ _ _
    _ = _ := fold_prefix f ds _ _

set_option maxHeartbeats 2000000 in
-- Splitting the event log requires reducing dependent projections through the engine folds.
private theorem native_entry {y : V} {i : Nat} {e : LogEntry (params (Reads.atCut r y i))}
    (he : e ∈ eventLog r y i) :
    (match e.cut with
    | .ac ℓ => ℓ.call = .tick → ∃ t, r.2.events[i]? = some (.tick y t) ∧
        e.acPre = {(Reads.atCut r y i).node.ac with
          input := Blocks.encodeTxs (Model.mempool r.2.inbox y t)} ∧
        ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y i).node
    | .fg _ => e.acPost.tallies = e.acPre.tallies) := by
  classical
  have other {es : List (LogEntry (params (Reads.atCut r y i)))} (h : NoTick es) (he : e ∈ es) :
      (match e.cut with
      | .ac ℓ => ℓ.call = .tick → ∃ t, r.2.events[i]? = some (.tick y t) ∧
          e.acPre = {(Reads.atCut r y i).node.ac with
            input := Blocks.encodeTxs (Model.mempool r.2.inbox y t)} ∧
          ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y i).node
      | .fg _ => e.acPost.tallies = e.acPre.tallies) := by
    have hn := h e he
    cases hc : e.cut <;> rw [hc] at hn
    · exact hn
    · exact fun ht => (hn ht).elim
  unfold eventLog at he
  split at he
  · rename_i v t hev
    split at he
    · rename_i hy
      subst v
      let nd := r.2.stateBefore i y
      let P := Model.protoOf (epbsFamily ep) r.1
      let start : EngineNode ep r.1 := ⟨P.clock nd.st t (Model.mempool r.2.inbox y t), nd.seen⟩
      let ds := (P.duties t).tail
      have hds : P.duties t = .tick t :: ds := rfl
      have htail : ∀ d ∈ ds, ∀ u, d ≠ .tick u := by
        intro d hd u hu
        subst d
        change .tick u ∈ ((if t > 0 ∧ t % (4 * r.1.ΔAC) = 0 then
          [.propose (t / (4 * r.1.ΔAC)).toNat] else []) ++
          (if t % (4 * r.1.ΔAC) = 2 * r.1.ΔAC then
            [.offer ((t / (4 * r.1.ΔAC)).toNat + 1)] else []) ++
          [.receive t, .release, .attest, .retry] : List Duty) at hd
        split_ifs at hd <;> simp at hd
      unfold tickLog at he
      dsimp only at he
      split at he
      · rcases List.mem_append.mp he with he | he
        · change e ∈ (runDutiesLog r.2 y start (P.duties t)).2 at he
          rw [hds] at he
          have hd := duties_cons (r := r) y start (.tick t) ds
          rw (config := {transparency := .default}) [hd] at he
          rcases List.mem_append.mp he with he | he
          · unfold dutyStepLog at he
            dsimp only at he
            split at he
            · rcases List.mem_append.mp he with he | he
              · have hsingle : (actLog start.st (.tick t)).2 = [_] := rfl
                rw [hsingle, List.mem_singleton] at he
                subst e
                intro _
                exact ⟨t, hev, rfl, rfl⟩
              · refine other ?_ he
                exact release_noTick (r := r) _ _ _ _
            · cases he
          · refine other ?_ he
            exact duties_noTick (r := r) _ _ _ htail
        · refine other ?_ he
          exact release_noTick (r := r) _ _ _ _
      · cases he
    · cases he
  · rename_i v o t hdel
    split at he
    · unfold deliverLog at he
      dsimp only at he
      rcases List.mem_append.mp he with he | he
      · have hd : ∀ d ∈ (Model.protoOf (epbsFamily ep) r.1).deliverDuties t,
            ∀ u, d ≠ .tick u := by
          intro d hd u hu
          subst d
          change .tick u ∈ ([.receive t, .release] : List Duty) at hd
          simp at hd
        refine other ?_ he
        exact duties_noTick (r := r) _ _ _ hd
      · refine other ?_ he
        exact release_noTick (r := r) _ _ _ _
    · cases he
  · split at he
    · refine other ?_ he
      exact entries_noTick _ _ _ (by simp [Goldilocks.Node.restart, Goldilocks.Node.acCall])
    · cases he
  · cases he

private def Shape {sp : Goldilocks.AC.ACParams} (es : List (LogEntry sp)) : Prop :=
  ∃ tl, NoTick tl ∧ (es = tl ∨ ∃ x, es = x :: tl)

private theorem Shape.of {sp : Goldilocks.AC.ACParams} {es : List (LogEntry sp)}
    (h : NoTick es) : Shape es :=
  ⟨es, h, .inl rfl⟩

private theorem Shape.append {sp : Goldilocks.AC.ACParams} {a b : List (LogEntry sp)}
    (ha : Shape a) (hb : NoTick b) : Shape (a ++ b) := by
  obtain ⟨tl, h, hs | ⟨x, hs⟩⟩ := ha
  · exact ⟨tl ++ b, h.append hb, .inl (by rw [hs])⟩
  · exact ⟨tl ++ b, h.append hb, .inr ⟨x, by rw [hs, List.cons_append]⟩⟩

/-- An event log is a tick-free list, possibly after one leading entry (the tick duty's). -/
private theorem eventLog_shape (y : V) (i : Nat) : Shape (eventLog r y i) := by
  classical
  unfold eventLog
  split
  · rename_i v t hev
    split
    · rename_i hy
      subst v
      let nd := r.2.stateBefore i y
      let P := Model.protoOf (epbsFamily ep) r.1
      let start : EngineNode ep r.1 := ⟨P.clock nd.st t (Model.mempool r.2.inbox y t), nd.seen⟩
      let ds := (P.duties t).tail
      have hds : P.duties t = .tick t :: ds := rfl
      have htail : ∀ d ∈ ds, ∀ u, d ≠ .tick u := by
        intro d hd u hu
        subst d
        change .tick u ∈ ((if t > 0 ∧ t % (4 * r.1.ΔAC) = 0 then
          [.propose (t / (4 * r.1.ΔAC)).toNat] else []) ++
          (if t % (4 * r.1.ΔAC) = 2 * r.1.ΔAC then
            [.offer ((t / (4 * r.1.ΔAC)).toNat + 1)] else []) ++
          [.receive t, .release, .attest, .retry] : List Duty) at hd
        split_ifs at hd <;> simp at hd
      unfold tickLog
      dsimp only
      split
      · refine Shape.append ?_ (release_noTick (r := r) _ _ _ _)
        change Shape (runDutiesLog r.2 y start (P.duties t)).2
        rw [hds]
        rw (config := {transparency := .default}) [duties_cons (r := r) y start (.tick t) ds]
        refine Shape.append ?_ (duties_noTick (r := r) _ _ _ htail)
        unfold dutyStepLog
        dsimp only
        split
        · refine Shape.append ?_ (release_noTick (r := r) _ _ _ _)
          have hsingle : (actLog start.st (.tick t)).2 = [_] := rfl
          rw [hsingle]
          exact ⟨[], NoTick.nil, .inr ⟨_, rfl⟩⟩
        · exact Shape.of NoTick.nil
      · exact Shape.of NoTick.nil
    · exact Shape.of NoTick.nil
  · rename_i v o t hdel
    split
    · unfold deliverLog
      dsimp only
      have hd : ∀ d ∈ (Model.protoOf (epbsFamily ep) r.1).deliverDuties t,
          ∀ u, d ≠ .tick u := by
        intro d hd u hu
        subst d
        change .tick u ∈ ([.receive t, .release] : List Duty) at hd
        simp at hd
      exact Shape.of ((duties_noTick (r := r) _ _ _ hd).append (release_noTick (r := r) _ _ _ _))
    · exact Shape.of NoTick.nil
  · split
    · exact Shape.of
        (entries_noTick _ _ _ (by simp [Goldilocks.Node.restart, Goldilocks.Node.acCall]))
    · exact Shape.of NoTick.nil
  · exact Shape.of NoTick.nil

/-- **The native logged tick sits at index 0.** An AC tick entry of an event's log is the
log's first entry, and the event is that validator's tick. -/
theorem eventLog_tick_index {y : V} {j p : Nat} {e : LogEntry (params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (params (Reads.atCut r y j)))}
    (hp : (eventLog r y j)[p]? = some e) (hc : e.cut = .ac ℓ) (ht : ℓ.call = .tick) :
    p = 0 ∧ ∃ t, r.2.events[j]? = some (.tick y t) := by
  have hn := native_entry (List.mem_of_getElem? hp)
  rw [hc] at hn
  refine ⟨?_, (hn ht).imp fun _ h => h.1⟩
  have notick {tl : List (LogEntry (params (Reads.atCut r y j)))} (h : NoTick tl)
      (hm : e ∈ tl) : False := by
    have h' := h e hm
    rw [hc] at h'
    exact h' ht
  obtain ⟨tl, htl, hs | ⟨x, hs⟩⟩ := eventLog_shape (r := r) y j
  · rw [hs] at hp
    exact (notick htl (List.mem_of_getElem? hp)).elim
  · rw [hs] at hp
    cases p with
    | zero => rfl
    | succ p =>
      rw [List.getElem?_cons_succ] at hp
      exact (notick htl (List.mem_of_getElem? hp)).elim

/-- **A logged tick call is the event's native tick**: the event is a tick of `y`, the call's
pre-state is the node's AC state at the cut with the tick's input, and its frame is the node's
frame at the cut. -/
theorem tick_entry_native {y : V} {i : Nat} {e : LogEntry (params (Reads.atCut r y i))}
    (he : e ∈ eventLog r y i) {ℓ : Goldilocks.ACLabel (epbsAC (params (Reads.atCut r y i)))}
    (hc : e.cut = .ac ℓ) (ht : ℓ.call = .tick) :
    ∃ t, r.2.events[i]? = some (.tick y t) ∧
      e.acPre = {(Reads.atCut r y i).node.ac with
        input := Blocks.encodeTxs (Model.mempool r.2.inbox y t)} ∧
      ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y i).node := by
  have hn := native_entry he
  rw [hc] at hn
  exact hn ht

/-- An awake selected tick starts with its native AC tick entry. -/
theorem eventLog_starts_with_tick {y : V} {j : Nat} {t : Time}
    (he : r.2.events[j]? = some (.tick y t)) (haw : r.1.awake y t)
    (hsel : r.2.ownKey y ∈ r.2.sel .localDuty) :
    ∃ e ℓ, (eventLog r y j)[0]? = some e ∧ e.cut = .ac ℓ ∧ ℓ.call = .tick := by
  classical
  let nd := r.2.stateBefore j y
  let P := Model.protoOf (epbsFamily ep) r.1
  let start : EngineNode ep r.1 := ⟨P.clock nd.st t (Model.mempool r.2.inbox y t), nd.seen⟩
  unfold eventLog
  rw [he]
  simp only [eq_self, ite_true, tickLog, ite_eq_left haw]
  change ∃ e ℓ, ((runDutiesLog r.2 y start (.tick t :: (P.duties t).tail)).2 ++ _)[0]? =
    some e ∧ e.cut = .ac ℓ ∧ ℓ.call = .tick
  have h := duties_cons (r := r) y start (.tick t) (P.duties t).tail
  rw (config := {transparency := .default}) [h]
  unfold dutyStepLog
  rw [ite_eq_left (show r.2.ownKey y ∈ r.2.sel (P.role (.tick t)) from hsel)]
  exact ⟨_, _, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
-- Specializing the logged AC step and normalizing both PTC branches exceed the default budget.
/-- Every regular tally is the single regular tally from the event's native tick.
The named premises are the indexed tally trace and exact AC replay interfaces. -/
theorem regularTally_native {y : V} {i : Nat} {q : Tally (Fintype.card V)}
    (indexedTallies : q ∈ Reads.talliesAt r y i ↔
      ∃ (p : Nat) (e : LogEntry (params (Reads.atCut r y i))),
        (eventLog r y i)[p]? = some e ∧
        q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length))
    (replayAC : ∀ {e : LogEntry (params (Reads.atCut r y i))}, e ∈ eventLog r y i →
      ∀ {ℓ : Goldilocks.ACLabel (epbsAC (params (Reads.atCut r y i)))}, e.cut = .ac ℓ →
      ∃ self, (epbsAC (params (Reads.atCut r y i))).step self e.acPre ℓ.frame
        (evtTime r i) ℓ.call = (e.acPost, ℓ.emits))
    (hq : q ∈ Reads.talliesAt r y i) (hkind : q.kind = .regular) :
    let L := Reads.atCut r y i
    let sp := params L
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    ∃ t s, r.2.events[i]? = some (.tick y t) ∧ AC.joined sp A t ∧
      sp.slot t = s + 1 ∧ t = sp.ts (sp.slot t) + 2 * sp.Δ ∧
      q = ⟨.regular, Φ, t, s,
        {A.headView Φ s ⊤ with support :=
          (A.headView Φ s (Goldilocks.AC.ETime.of (sp.ts s + 2 * sp.Δ))).support},
        none, none, none⟩ := by
  classical
  intro L sp A Φ
  obtain ⟨_, e, he, hm⟩ := indexedTallies.mp hq
  have hlog := List.mem_of_getElem? he
  have hn := native_entry hlog
  cases hc : e.cut with
  | fg _ =>
    rw [hc] at hn
    change e.acPost.tallies = e.acPre.tallies at hn
    rw [hn, Nat.sub_self, List.take_zero] at hm
    cases hm
  | ac ℓ =>
    obtain ⟨k, replay⟩ := replayAC hlog hc
    by_cases hr : ℓ.call = .restart
    · rw [hr] at replay
      have h := (congrArg (fun z => z.1.tallies) replay).symm
      change e.acPost.tallies = e.acPre.tallies at h
      rw [h, Nat.sub_self, List.take_zero] at hm
      cases hm
    obtain ⟨qs, hqs, hreg⟩ := AC.regular_step e.acPre ℓ.frame (evtTime r i) k ℓ.call hr
    have hqs' : e.acPost.tallies = qs ++ e.acPre.tallies :=
      (congrArg (fun z => z.1.tallies) replay).symm.trans hqs
    rw [hqs', List.length_append, Nat.add_sub_cancel, List.take_left] at hm
    obtain ⟨htick, htime, hreg⟩ := hreg q hm hkind
    rw [hc] at hn
    obtain ⟨t, ht, hpre, hframe⟩ := hn htick
    have hstamp : evtTime r i = t := by simp [evtTime, Model.Run.cutTime, ht, Model.Event.time]
    have hslotTime : t = sp.ts (q.slot + 1 : Nat) + 2 * sp.Δ :=
      hstamp.symm.trans (htime.symm.trans (AC.regTally_iff.mp hreg).1)
    have hjoin : AC.joined sp A t := by
      have h := (AC.regTally_iff.mp hreg).2.1
      rw [htime, hstamp, hpre] at h
      exact h
    have hΔ := sp.toParams.hΔ
    have hlo : sp.ts (q.slot + 1 : Nat) ≤ t := by
      rw [hslotTime]
      exact le_add_of_nonneg_right (Int.mul_nonneg (by decide) hΔ.le)
    have hhi : t < sp.ts (q.slot + 1 + 1 : Nat) := by
      rw [hslotTime]
      simp only [Goldilocks.AC.ACParams.ts, Nat.cast_add, Nat.cast_one]
      linarith only [hΔ]
    have hs := ProtocolBlocks.slot_of_mem sp (q.slot + 1) hlo hhi
    have htphase : t = sp.ts (sp.slot t) + 2 * sp.Δ := by rw [hs]; exact hslotTime
    refine ⟨t, q.slot, ht, hjoin, hs, htphase, ?_⟩
    let X := eraseState e.acPre
    have hXj : AC.joined sp X t := by rw [show X = eraseState e.acPre from rfl, hpre]; exact hjoin
    let B := AC.regular sp X Φ t q.slot
    let Q : Tally sp.n := ⟨.regular, Φ, t, q.slot,
      {X.headView Φ q.slot ⊤ with support :=
        (X.headView Φ q.slot (Goldilocks.AC.ETime.of (sp.ts q.slot + 2 * sp.Δ))).support},
      none, none, none⟩
    suffices h : q = Q by
      refine h.trans ?_
      dsimp only [Q, X]
      rw [hpre]
      rfl
    have hB : B.tallies = Q :: X.tallies := by
      dsimp only [B]
      unfold AC.regular
      dsimp only
      split
      · rfl
      · simp only [AC.record]
        split_ifs <;> rfl
    have tickQs : (AC.tick sp X Φ t k).1.tallies = qs ++ X.tallies := by
      rw [htick, hstamp, hframe] at hqs
      exact hqs
    have hhead : t ≠ sp.ts (sp.slot t) + sp.Δ := by
      intro he
      linarith only [htphase, he, hΔ]
    unfold AC.tick at tickQs
    rw [ite_eq_right (not_not_intro hXj), ite_eq_right hhead, ite_eq_left htphase, hs] at tickQs
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at tickQs
    split at tickQs
    · have ⟨w, hw, hkindw⟩ : ∃ w, (AC.walk sp B Φ t false true).1.tallies =
          w :: B.tallies ∧ w.kind = .voter := ⟨_, rfl, rfl⟩
      change (AC.walk sp B Φ t false true).1.tallies = _ at tickQs
      rw [hw, hB] at tickQs
      have hprefix : qs = [w, Q] := List.append_cancel_right (by exact tickQs.symm)
      rw [hprefix] at hm
      rcases List.mem_cons.mp hm with rfl | hm
      · rw [hkindw] at hkind
        cases hkind
      · exact List.mem_singleton.mp hm
    · change B.tallies = _ at tickQs
      rw [hB] at tickQs
      have hprefix : qs = [Q] := List.append_cancel_right (by exact tickQs.symm)
      exact List.mem_singleton.mp (hprefix ▸ hm)

end Consensus.EpbsGoldilocks

end
