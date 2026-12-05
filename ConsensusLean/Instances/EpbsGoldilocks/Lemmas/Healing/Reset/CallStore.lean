module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Tree
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.ChainRows
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.UpdateFinality
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Window

public section

/-! # FG store replay and row carriage at actual calls -/

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run} {g : Time}

private theorem hmax_le_of_onBlock {P : Goldilocks.Params} {A : Type}
    {st st' : Goldilocks.Store P A} {B : Goldilocks.NodeBlock P A}
    (h : st.onBlock B = some st') : st.hmax ≤ st'.hmax := by
  obtain ⟨parent, σ, _, _, _, _, _, rfl⟩ := Goldilocks.Store.onBlock_eq_some h
  let inserted : Goldilocks.Store P A := { st with
    blocks := Function.update st.blocks B.root (some B)
    σ := Function.update st.σ B.root σ }
  change st.hmax ≤ ((inserted.updateFinality σ).addAtts B.fgPayload).hmax
  obtain ⟨atts, he⟩ := Goldilocks.Store.addAtts_eq (inserted.updateFinality σ) B.fgPayload
  rw [he]
  change st.hmax ≤ (inserted.updateFinality σ).hmax
  rw [(Goldilocks.Store.updateFinality_spec inserted σ).2.2.2.1]
  exact le_max_left _ _

private theorem hmax_le_of_onAttestation {P : Goldilocks.Params} {A : Type}
    (st : Goldilocks.Store P A) (a : Goldilocks.FG.Att P.n) :
    st.hmax ≤ (st.onAttestation a).hmax := by
  obtain ⟨atts, h⟩ := st.onAttestation_eq a
  rw [h]

private theorem hj_le_of_onBlock {P : Goldilocks.Params} {A : Type}
    {st st' : Goldilocks.Store P A} {B : Goldilocks.NodeBlock P A}
    (h : st.onBlock B = some st') : st.hj ≤ st'.hj := by
  obtain ⟨parent, σ, _, _, _, _, _, rfl⟩ := Goldilocks.Store.onBlock_eq_some h
  let inserted : Goldilocks.Store P A := { st with
    blocks := Function.update st.blocks B.root (some B)
    σ := Function.update st.σ B.root σ }
  change st.hj ≤ ((inserted.updateFinality σ).addAtts B.fgPayload).hj
  obtain ⟨atts, he⟩ := Goldilocks.Store.addAtts_eq (inserted.updateFinality σ) B.fgPayload
  rw [he]
  exact ProtocolBlocks.updateFinality_hj_le inserted σ

private theorem hj_le_of_onAttestation {P : Goldilocks.Params} {A : Type}
    (st : Goldilocks.Store P A) (a : Goldilocks.FG.Att P.n) :
    st.hj ≤ (st.onAttestation a).hj := by
  obtain ⟨atts, h⟩ := st.onAttestation_eq a
  rw [h]

section Log

open Goldilocks Family Wire

variable {p : Model.Public}

private noncomputable def replayStep {sp : Goldilocks.AC.ACParams}
    (fg : Store sp.toParams (epbsAC sp).Payload) (e : LogEntry sp) :=
  match e.cut with
  | .fg (.block B true) => (fg.onBlock B).getD fg
  | .fg (.attestation a) => fg.onAttestation a
  | _ => fg

private noncomputable def checkedStep {sp : Goldilocks.AC.ACParams}
    (fg : Store sp.toParams (epbsAC sp).Payload) (e : LogEntry sp) :
    Option (Store sp.toParams (epbsAC sp).Payload) :=
  match e.cut with
  | .fg (.block B true) => fg.onBlock B
  | _ => some (replayStep fg e)

private theorem foldlM_checked_eq {sp : Goldilocks.AC.ACParams}
    (log : List (LogEntry sp)) (fg post : Store sp.toParams (epbsAC sp).Payload)
    (h : log.foldlM checkedStep fg = some post) : log.foldl replayStep fg = post := by
  induction log generalizing fg with
  | nil => exact Option.some.inj h
  | cons e es ih =>
    rw [List.foldlM_cons] at h
    cases hc : checkedStep fg e with
    | none => simp [hc] at h
    | some next =>
      have hn : replayStep fg e = next := by
        unfold checkedStep at hc
        split at hc
        · rename_i B he
          simp [replayStep, he, hc]
        · exact Option.some.inj hc
      rw [List.foldl_cons, hn]
      exact ih next (by simpa [hc] using h)

private theorem replayStep_height {sp : Goldilocks.AC.ACParams}
    (fg : Store sp.toParams (epbsAC sp).Payload) (e : LogEntry sp) :
    fg.hmax ≤ (replayStep fg e).hmax := by
  unfold replayStep
  split
  · rename_i B _
    cases hb : fg.onBlock B with
    | none => exact le_rfl
    | some st => exact hmax_le_of_onBlock hb
  · exact hmax_le_of_onAttestation _ _
  · exact le_rfl

private theorem replay_height {sp : Goldilocks.AC.ACParams}
    (fg : Store sp.toParams (epbsAC sp).Payload) (log : List (LogEntry sp)) :
    fg.hmax ≤ (log.foldl replayStep fg).hmax := by
  induction log generalizing fg with
  | nil => exact le_rfl
  | cons e log ih => exact (replayStep_height fg e).trans (ih (replayStep fg e))

private theorem replayStep_hj {sp : Goldilocks.AC.ACParams}
    (fg : Store sp.toParams (epbsAC sp).Payload) (e : LogEntry sp) :
    fg.hj ≤ (replayStep fg e).hj := by
  unfold replayStep
  split
  · rename_i B _
    cases hb : fg.onBlock B with
    | none => exact le_rfl
    | some st => exact hj_le_of_onBlock hb
  · exact hj_le_of_onAttestation _ _
  · exact le_rfl

private theorem replay_hj {sp : Goldilocks.AC.ACParams}
    (fg : Store sp.toParams (epbsAC sp).Payload) (log : List (LogEntry sp)) :
    fg.hj ≤ (log.foldl replayStep fg).hj := by
  induction log generalizing fg with
  | nil => exact le_rfl
  | cons e log ih => exact (replayStep_hj fg e).trans (ih (replayStep fg e))

private theorem mem_replay_atts {sp : Goldilocks.AC.ACParams}
    (fg : Store sp.toParams (epbsAC sp).Payload) (log : List (LogEntry sp)) {a : FG.Att sp.n}
    (ha : a ∈ fg.atts) : a ∈ (log.foldl replayStep fg).atts := by
  induction log generalizing fg with
  | nil => exact ha
  | cons e log ih =>
    apply ih
    unfold replayStep
    split
    · rename_i B _
      cases hb : fg.onBlock B with
      | none => exact ha
      | some post =>
        obtain ⟨parent, σ, _, _, _, _, _, rfl⟩ := Store.onBlock_eq_some hb
        apply Store.mem_addAtts
        left
        rwa [(Store.updateFinality_spec _ _).2.2.1]
    · exact Store.mem_onAttestation (Or.inl ha)
    · exact ha

private def RowsBacked (L : Local ep p) : Prop :=
  ∀ X ∈ L.node.fg.tree, ∀ a ∈ X.fgPayload,
    ∃ o ∈ L.seen, ∃ w ∈ o.parts, w.auth = .signed a.val .fg ∧ w.msg = .data (.fg a)

private theorem RowsBacked.of {L U : Local ep p} (h : RowsBacked L)
    (ht : U.node.fg.tree ⊆ L.node.fg.tree) (hs : L.seen ⊆ U.seen) : RowsBacked U := by
  intro X hX a ha
  obtain ⟨o, ho, hw⟩ := h X (ht hX) a ha
  exact ⟨o, hs ho, hw⟩

/-- Every AC call of the fragment reads the frame of the store replayed to its index. -/
private def ACFramed {sp : Goldilocks.AC.ACParams} (fg₀ : Store sp.toParams (epbsAC sp).Payload)
    (log : List (LogEntry sp)) : Prop :=
  ∀ q e ℓ, log[q]? = some e → e.cut = .ac ℓ →
    ℓ.frame = ((log.take q).foldl replayStep fg₀).toFrame

private theorem acFramed_of_none {sp : Goldilocks.AC.ACParams}
    {fg₀ : Store sp.toParams (epbsAC sp).Payload} {log : List (LogEntry sp)}
    (h : ∀ e ∈ log, ∀ ℓ, e.cut ≠ .ac ℓ) : ACFramed fg₀ log :=
  fun _ e ℓ he hc => absurd hc (h e (List.mem_of_getElem? he) ℓ)

private theorem acFramed_head {sp : Goldilocks.AC.ACParams}
    {fg₀ : Store sp.toParams (epbsAC sp).Payload} {e : LogEntry sp} {rest : List (LogEntry sp)}
    (h₀ : ∀ ℓ, e.cut = .ac ℓ → ℓ.frame = fg₀.toFrame) (hrest : ∀ e' ∈ rest, ∀ ℓ, e'.cut ≠ .ac ℓ) :
    ACFramed fg₀ (e :: rest) := by
  intro q e' ℓ he hc
  cases q with
  | zero =>
    obtain rfl := Option.some.inj he
    exact h₀ ℓ hc
  | succ q => exact absurd hc (hrest e' (List.mem_of_getElem? he) ℓ)

/-- A logged fragment replays the FG store and, from a reachable store, bounds
every signature by the store at the end of the fragment. Its signed entries are still
held there with the same chain states. -/
private structure ShareFrame (L U : Local ep p) (log : List (LogEntry (params L))) : Prop where
  replay : log.foldl replayStep L.node.fg = U.node.fg
  reach : L.node.fg.Reachable (epbsAC (params L)).genesisPayload →
    U.node.fg.Reachable (epbsAC (params L)).genesisPayload
  held : ∀ X ∈ L.node.fg.tree, X ∈ U.node.fg.tree ∧ U.node.fg.σ X.root = L.node.fg.σ X.root
  backed : RowsBacked L → RowsBacked U
  sign : L.node.fg.Reachable (epbsAC (params L)).genesisPayload →
    ∀ e ∈ log, ∀ B a, e.cut = .fg (.attest B (some a)) →
      ∃ X ∈ U.node.fg.tree, X.root = a.T ∧ (U.node.fg.σ X.root).h = a.h
  tree : ∀ B, B ∈ U.node.fg.tree ↔
    B ∈ L.node.fg.tree ∨ ∃ e ∈ log, e.cut = .fg (.block B true)
  checked : log.foldlM checkedStep L.node.fg = some U.node.fg
  blocks : ∀ q e B acc, log[q]? = some e → e.cut = .fg (.block B acc) →
    (acc = false → ((log.take q).foldl replayStep L.node.fg).onBlock B = none) ∧
      ∃ pr, B.parent = some pr ∧ (((log.take q).foldl replayStep L.node.fg).blocks pr).isSome
  acFrame : ACFramed L.node.fg log

/-- Closes `ACFramed` for a fragment of one AC call on the start node, possibly followed by
non-AC cuts. -/
local macro "acf" : tactic => `(tactic| (
  intro q e ℓ he hc
  rcases q with _ | _ | q <;>
    simp only [CallLog.entries, CallLog.actLog, CallLog.restartLog, Node.onMessage, Node.acCall,
      Node.acProposal, Node.acToFG, Node.restart, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
      Option.some.injEq, reduceCtorEq] at he <;>
    subst he <;>
    simp only [Cut.ac.injEq, reduceCtorEq] at hc <;>
    subst hc <;>
    simp [Node.frame]))

private theorem blocks_of_none {L : Local ep p} {log : List (LogEntry (params L))}
    (h : ∀ e ∈ log, ∀ B acc, e.cut ≠ .fg (.block B acc)) :
    ∀ q e B acc, log[q]? = some e → e.cut = .fg (.block B acc) →
      (acc = false → ((log.take q).foldl replayStep L.node.fg).onBlock B = none) ∧
        ∃ pr, B.parent = some pr ∧ (((log.take q).foldl replayStep L.node.fg).blocks pr).isSome :=
  fun _ e B acc he hc => absurd hc (h e (List.mem_of_getElem? he) B acc)

private theorem ShareFrame.empty {L U : Local ep p} (h : L.node.fg = U.node.fg)
    (hs : L.seen ⊆ U.seen := by exact fun _ hm => hm) :
    ShareFrame L U [] := by
  exact ⟨h, fun hr => h ▸ hr,
    fun X hX => ⟨h ▸ hX, congrArg (fun st => st.σ X.root) h.symm⟩,
    fun hb => hb.of (fun _ hx => h.symm ▸ hx) hs, by simp, by simp [h], by simp [h], by simp,
    acFramed_of_none (by simp)⟩

private theorem ShareFrame.append {L U W : Local ep p} {pre : List (LogEntry (params L))}
    {post : List (LogEntry (params U))} (h : ShareFrame L U pre) (k : ShareFrame U W post) :
    ShareFrame L W (pre ++ post) := by
  refine ⟨by rw [List.foldl_append, h.replay, k.replay],
    fun hr => k.reach (h.reach hr), ?_, k.backed ∘ h.backed, ?_, ?_, by
      rw [List.foldlM_append, h.checked]; exact k.checked, ?_, ?_⟩
  · intro X hX
    obtain ⟨hU, hσ⟩ := h.held X hX
    obtain ⟨hW, hσ'⟩ := k.held X hU
    exact ⟨hW, hσ'.trans hσ⟩
  · intro hr e he B a ha
    rcases List.mem_append.mp he with he | he
    · obtain ⟨X, hX, hT, hh⟩ := h.sign hr e he B a ha
      obtain ⟨hX', hσ⟩ := k.held X hX
      exact ⟨X, hX', hT, (congrArg FG.ChainState.h hσ).trans hh⟩
    · exact k.sign (h.reach hr) e he B a ha
  · intro B
    rw [k.tree, h.tree]
    simp only [List.mem_append, or_and_right, exists_or, or_assoc]
  · intro q e B acc he hc
    by_cases hq : q < pre.length
    · rw [List.getElem?_append_left hq] at he
      rw [List.take_append_of_le_length hq.le]
      exact h.blocks q e B acc he hc
    · rw [not_lt] at hq
      rw [List.getElem?_append_right hq] at he
      rw [List.take_append, List.take_of_length_le hq, List.foldl_append, h.replay]
      exact k.blocks (q - pre.length) e B acc he hc
  · intro q e ℓ he hc
    by_cases hq : q < pre.length
    · rw [List.getElem?_append_left hq] at he
      rw [List.take_append_of_le_length hq.le]
      exact h.acFrame q e ℓ he hc
    · rw [not_lt] at hq
      rw [List.getElem?_append_right hq] at he
      rw [List.take_append, List.take_of_length_le hq, List.foldl_append, h.replay]
      exact k.acFrame (q - pre.length) e ℓ he hc

/-- The frame reads only the FG store and the seen objects of its end state. -/
private theorem ShareFrame.congr {L U W : Local ep p} {log : List (LogEntry (params L))}
    (h : ShareFrame L U log) (hn : W.node = U.node) (hs : W.seen = U.seen) :
    ShareFrame L W log := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := h
  refine ⟨hn ▸ h₁, hn ▸ h₂, hn ▸ h₃, fun hb => ?_, hn ▸ h₅, hn ▸ h₆, hn ▸ h₇, h₈, h₉⟩
  intro X hX a ha
  rw [hn] at hX
  rw [hs]
  exact h₄ hb X hX a ha

private theorem ShareFrame.block (L M : Local ep p) (hfg : M.node.fg = L.node.fg)
    (B : Beacon p.n) (origin : Origin p.n) (hs : L.seen ⊆ M.seen)
    (hB : ∀ a ∈ B.fgPayload,
      ∃ o ∈ M.seen, ∃ w ∈ o.parts, w.auth = .signed a.val .fg ∧ w.msg = .data (.fg a))
    (hpar : ∃ pr, B.parent = some pr ∧ (L.node.fg.blocks pr).isSome) :
    let result := Node.onBlock M.key M.node M.time B
    ShareFrame L (transition M result) (CallLog.entries M origin result) := by
  unfold Node.onBlock
  split
  · exact ShareFrame.empty hfg.symm hs
  · split
    · rename_i hnone
      refine ⟨?_, ?_, ?_, fun h => h.of (fun _ hx => hfg ▸ hx) hs, by simp [CallLog.entries], ?_, by
        simp [CallLog.entries, checkedStep, replayStep, hfg, transition], ?_,
        acFramed_of_none (by simp [CallLog.entries])⟩
      · exact hfg.symm
      · intro hr
        exact hfg.symm ▸ hr
      · intro X hX
        change X ∈ M.node.fg.tree ∧ M.node.fg.σ X.root = L.node.fg.σ X.root
        rw [hfg]
        exact ⟨hX, rfl⟩
      · intro X
        simp [CallLog.entries, ← hfg]
        exact ⟨Or.inl, fun h => h.elim id (by intro he; cases he)⟩
      · intro q e B' acc he hc
        match q, he with
        | 0, he =>
          simp only [CallLog.entries, List.map_cons, List.map_nil, List.getElem?_cons_zero,
            Option.some.injEq] at he
          subst he
          simp only [Cut.fg.injEq] at hc
          injection hc with hc1 hc2
          subst hc1
          exact ⟨fun _ => by simpa [← hfg] using hnone, by simpa using hpar⟩
    · rename_i st hst
      refine ⟨?_, ?_, ?_, ?_, by simp [CallLog.entries, Node.acCall], ?_, by
        simp [CallLog.entries, Node.acCall, checkedStep, replayStep, ← hfg, hst, transition], ?_,
        ?_⟩
      · simp [CallLog.entries, Node.acCall, replayStep, ← hfg, hst, transition]
      · intro hr
        change st.Reachable (epbsAC (params L)).genesisPayload
        rw [← hfg] at hr
        exact hr.tail (Or.inl ⟨B, hst⟩)
      · intro X hX
        change st.blocks X.root = some X ∧ st.σ X.root = L.node.fg.σ X.root
        obtain ⟨_, _, hfree, _, _, _, hb, hσ, _⟩ := Store.onBlock_fields hst
        change L.node.fg.blocks X.root = some X at hX
        rw [← hfg] at hX ⊢
        have hne : X.root ≠ B.root := by
          intro he
          rw [he, hfree] at hX
          cases hX
        rw [hb, hσ, Function.update_of_ne hne, Function.update_of_ne hne]
        exact ⟨hX, rfl⟩
      · intro h X hX a ha
        change st.blocks X.root = some X at hX
        obtain ⟨_, _, _, _, _, _, hb, _, _⟩ := Store.onBlock_fields hst
        rw [hb, Function.update_apply] at hX
        split at hX
        · cases Option.some.inj hX
          exact hB a ha
        · obtain ⟨o, ho, hw⟩ := h X (hfg ▸ hX) a ha
          exact ⟨o, hs ho, hw⟩
      · intro X
        obtain ⟨_, _, hfree, _, _, _, hb, _, _⟩ := Store.onBlock_fields hst
        change st.blocks X.root = some X ↔ _
        rw [hb]
        by_cases he : X.root = B.root
        · rw [he, Function.update_self]
          simp [← hfg, CallLog.entries, Node.acCall, Store.tree, he, hfree]
          exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩
        · rw [Function.update_of_ne he]
          have hn : X ≠ B := fun h => he (congrArg Block.root h)
          simp [← hfg, CallLog.entries, Node.acCall, Store.tree]
          intro h
          cases h
          exact (hn rfl).elim
      · intro q e B' acc he hc
        match q, he with
        | 0, he =>
          simp only [CallLog.entries, List.map_cons, List.getElem?_cons_zero,
            Option.some.injEq] at he
          subst he
          simp only [Cut.fg.injEq] at hc
          injection hc with hc1 hc2
          subst hc1 hc2
          exact ⟨fun h => absurd h (by decide), by simpa using hpar⟩
        | 1, he =>
          simp only [CallLog.entries, List.map_cons, List.map_nil, List.getElem?_cons_succ,
            List.getElem?_cons_zero, Option.some.injEq] at he
          subst he
          simp [Node.acCall] at hc
      · intro q e ℓ he hc
        match q, he with
        | 0, he =>
          simp only [CallLog.entries, List.map_cons, List.getElem?_cons_zero,
            Option.some.injEq] at he
          subst he
          simp at hc
        | 1, he =>
          simp only [CallLog.entries, List.map_cons, List.map_nil, List.getElem?_cons_succ,
            List.getElem?_cons_zero, Option.some.injEq] at he
          subst he
          simp only [Node.acCall, Cut.ac.injEq] at hc
          subst hc
          simp [CallLog.entries, replayStep, ← hfg, hst, Node.frame]

private theorem ShareFrame.ingest (L : Local ep p) (o : Wire.Object p.n) (ds) (origin) :
    ShareFrame L (CallLog.ingestLog L o ds origin).1 (CallLog.ingestLog L o ds origin).2 := by
  classical
  unfold CallLog.ingestLog
  split
  · exact ShareFrame.empty rfl
  split
  · exact ShareFrame.empty rfl
  split
  · exact ShareFrame.empty rfl
  split
  · exact ShareFrame.empty rfl
  dsimp only
  split
  · split
    · refine ShareFrame.congr (U := transition _ (Node.onMessage _ _ _ _)) ?_ rfl rfl
      refine ⟨rfl, id, fun _ hX => ⟨hX, rfl⟩,
        fun h => h.of (fun _ hx => hx) (fun _ hm => List.mem_cons_of_mem _ hm), ?_, ?_, by
          simp [CallLog.entries, Node.onMessage, Node.acCall, checkedStep, replayStep, transition],
        blocks_of_none (by simp [CallLog.entries, Node.onMessage, Node.acCall]),
        by acf⟩
      · simp [CallLog.entries, Node.onMessage, Node.acCall]
      · simp [CallLog.entries, Node.onMessage, Node.acCall]
        intro B
        rfl
    · exact ShareFrame.empty rfl (fun _ hm => List.mem_cons_of_mem _ hm)
  · split
    · rename_i a _ _
      refine ⟨rfl, fun hr => hr.tail (Or.inr ⟨a, rfl⟩),
        ?_, ?_, ?_, ?_, rfl, blocks_of_none (by simp [CallLog.entries, Node.onAttestation]),
        acFramed_of_none (by simp [CallLog.entries, Node.onAttestation])⟩
      · intro X hX
        change (L.node.fg.onAttestation a).blocks X.root = some X ∧ _
        obtain ⟨hb, hσ, _⟩ := Store.onAttestation_fields L.node.fg a
        exact ⟨hb.symm ▸ hX, congrFun hσ X.root⟩
      · intro h
        refine h.of (fun X hX => ?_) (fun _ hm => List.mem_cons_of_mem _ hm)
        change (L.node.fg.onAttestation a).blocks X.root = some X at hX
        rw [(Store.onAttestation_fields L.node.fg a).1] at hX
        exact hX
      · simp [CallLog.entries, Node.onAttestation]
      · intro B
        simp [CallLog.entries, Node.onAttestation]
        change (L.node.fg.onAttestation a).blocks B.root = some B ↔ L.node.fg.blocks B.root = some B
        rw [(Store.onAttestation_fields L.node.fg a).1]
    · exact ShareFrame.empty rfl (fun _ hm => List.mem_cons_of_mem _ hm)
  · exact ShareFrame.empty rfl (fun _ hm => List.mem_cons_of_mem _ hm)
  · split <;> try exact ShareFrame.empty rfl (fun _ hm => List.mem_cons_of_mem _ hm)
    split
    · rename_i i hmsg _ _ k s digest ha hd hbind
      let B := i.beacon ep.genesisRoot digest k
      let held := i.header.heads.held.filter fun v => v.slot + 1 = s
      let decl := Function.update L.node.ac.declarations B.root
        ⟨held, i.header.heads.support ∩ held⟩
      let M : Local ep p := {L with
        seen := o :: L.seen
        node := {L.node with ac := {L.node.ac with declarations := decl}}}
      let result := Node.onBlock M.key M.node M.time B
      let U := publish M (some o) result
      have h := (ShareFrame.block L M rfl B origin (fun _ hm => List.mem_cons_of_mem _ hm)
        (fun a ha => by
          obtain ⟨_, w, hw, hwa, hwm⟩ := hbind.2.2.2.2.1 a ha
          exact ⟨o, List.mem_cons_self, w, hw, hwa, hwm⟩)
        (by
          obtain ⟨P, hP, -⟩ := hbind.2.2.2.1
          exact ⟨_, rfl, by rw [hP]; rfl⟩)).congr (W := U) rfl rfl
      change ShareFrame L U (CallLog.entries M origin result) at h
      by_cases hc : U.node.fg.blocks B.root = some B
      · repeat erw [ite_eq_left hc]
        exact ⟨h.replay, h.reach, h.held, h.backed, h.sign, h.tree, h.checked, h.blocks, h.acFrame⟩
      · repeat erw [ite_eq_right hc]
        exact h
    · exact ShareFrame.empty rfl (fun _ hm => List.mem_cons_of_mem _ hm)

private theorem ShareFrame.release (L : Local ep p) : ShareFrame L (Family.release L) [] := by
  apply ShareFrame.empty
  · unfold Family.release
    dsimp only
    split <;> rfl
  · unfold Family.release
    dsimp only
    intro o ho
    split
    · exact ho
    · split <;> exact ho

private theorem ShareFrame.retry (k : Nat) (L : Local ep p) :
    ShareFrame L (CallLog.retryLog k L).1 (CallLog.retryLog k L).2 := by
  classical
  induction k generalizing L with
  | zero => exact ShareFrame.empty rfl
  | succ k ih =>
    unfold CallLog.retryLog
    split
    · exact ShareFrame.empty rfl
    · rename_i e he
      let M := {L with pending := L.pending.erase e}
      let a := CallLog.ingestLog M e.1 e.2 (.retry e.1)
      have h := (ShareFrame.empty (L := L) (U := M) rfl).append
        (ShareFrame.ingest M e.1 e.2 (.retry e.1))
      have h' := (ShareFrame.release a.1).append (ih (Family.release a.1))
      simpa only [List.nil_append] using h.append h'

private theorem ShareFrame.fold {α β : Type} (state : β → Local ep p) (b : β)
    (f : β → α → β × List (LogEntry (params (state b))))
    (hf : ∀ b a, ShareFrame (state b) (state (f b a).1) (f b a).2)
    (xs : List α) :
    ShareFrame (state b) (state (CallLog.foldLog f b xs).1) (CallLog.foldLog f b xs).2 := by
  let step := fun (u : β × _) a => let v := f u.1 a; (v.1, u.2 ++ v.2)
  suffices ∀ u, ShareFrame (state b) (state u.1) u.2 →
      ShareFrame (state b) (state (xs.foldl step u).1) (xs.foldl step u).2 from
    this (b, []) (ShareFrame.empty rfl)
  induction xs with
  | nil => intro u hu; exact hu
  | cons a xs ih =>
    intro u hu
    rw [List.foldl_cons]
    exact ih (step u a) (hu.append (hf u.1 a))

private theorem ShareFrame.process (L : Local ep p) (o : Wire.Object p.n) (ds) (origin) :
    ShareFrame L (CallLog.processLog L o ds origin).1 (CallLog.processLog L o ds origin).2 := by
  unfold CallLog.processLog
  let M := Family.noteProposals L o.parts ds
  let f := fun (U : Local ep p) (x : Wire.Object p.n) =>
    let a := CallLog.ingestLog U x ds origin
    let b := Family.release a.1
    let c := CallLog.retryLog b.pending.length b
    (c.1, a.2 ++ c.2)
  have hf U x : ShareFrame U (f U x).1 (f U x).2 := by
    let a := CallLog.ingestLog U x ds origin
    let b := Family.release a.1
    simpa only [List.nil_append] using (ShareFrame.ingest U x ds origin).append
      ((ShareFrame.release a.1).append (ShareFrame.retry b.pending.length b))
  have h := ShareFrame.fold id M f hf o.parts.reverse
  exact ⟨h.replay, h.reach, h.held, h.backed, h.sign, h.tree, h.checked, h.blocks, h.acFrame⟩

private theorem ShareFrame.recordOwn (L : Local ep p) (o : Wire.Object p.n) (ds) (d) :
    ShareFrame L (CallLog.recordOwnLog L o ds d).1 (CallLog.recordOwnLog L o ds d).2 := by
  classical
  let M := Family.noteProposals L [o] ds
  let a := CallLog.ingestLog M o ds (.own d o true)
  let b := Family.release a.1
  let c := CallLog.retryLog (if L.atTick then 0 else b.pending.length) b
  have h : ShareFrame L c.1 (a.2 ++ c.2) := by
    have retry := ShareFrame.retry (if L.atTick then 0 else b.pending.length) b
    simpa only [List.nil_append] using ((ShareFrame.empty (L := L) (U := M) rfl).append
      (ShareFrame.ingest M o ds (.own d o true))).append ((ShareFrame.release a.1).append retry)
  unfold CallLog.recordOwnLog
  dsimp only
  split <;> try exact h
  rename_i e _
  by_cases he : e.signer = L.key ∧ authentic o (.envelope e) ∧
      (∃ B u, (B,u) ∈ c.1.node.ac.blocks ∧ e.Binds B id)
  · repeat erw [ite_eq_left he]
    let result := Node.onMessage c.1.key c.1.node c.1.time (.observation ⟨e.slot,e.root,e.payload⟩)
    let U := publish c.1 none result
    have hs : ShareFrame c.1 U (CallLog.entries c.1 (.own d o false) result) :=
      ShareFrame.congr (U := transition c.1 result) ⟨rfl, id, fun _ hX => ⟨hX, rfl⟩, id,
        by simp [result, CallLog.entries, Node.onMessage, Node.acCall],
        by
          simp [result, CallLog.entries, Node.onMessage, Node.acCall]
          intro B
          rfl, by
            simp [result, CallLog.entries, Node.onMessage, Node.acCall, checkedStep, replayStep]
            rfl, blocks_of_none (by simp [result, CallLog.entries, Node.onMessage,
              Node.acCall]), by dsimp only [result]; acf⟩ rfl rfl
    simpa only [List.append_assoc] using (h.append hs).append
      (ShareFrame.retry (if L.atTick then 0 else U.pending.length) U)
  · repeat erw [ite_eq_right he]
    exact h

private theorem ShareFrame.act (L : Local ep p) (d : Duty) :
    ShareFrame L (CallLog.actLog L d).1.1 (CallLog.actLog L d).2 := by
  classical
  cases d with
  | retry =>
    unfold CallLog.actLog
    simpa only [List.append_nil] using
      (ShareFrame.retry L.pending.length L).append
        (ShareFrame.empty
          (U := {(CallLog.retryLog L.pending.length L).1 with outbox := [], forwards := []}) rfl)
  | receive t =>
    unfold CallLog.actLog
    let M := {L with time := t, inbox := []}
    let f := fun (U : Local ep p) (x : Wire.Object p.n × List (Item p.n × Nat)) =>
      CallLog.processLog U x.1 x.2 (.duty (.receive t))
    have h := (ShareFrame.empty (L := L) (U := M) rfl).append
      (ShareFrame.fold id M f (fun U x => ShareFrame.process U x.1 x.2 _) L.inbox)
    refine ⟨h.replay, h.reach, h.held, h.backed, ?_, ?_, h.checked, ?_, ?_⟩
    · intro hr e hm B a ha
      exact h.sign hr e (List.mem_append_right [] hm) B a ha
    · intro B
      have hB := h.tree B
      rw [List.nil_append] at hB
      exact hB
    · intro q e B acc he hc
      simpa using h.blocks q e B acc (by simpa using he) hc
    · intro q e ℓ he hc
      simpa using h.acFrame q e ℓ (by simpa using he) hc
  | tick t =>
    let c := Node.acCall L.key L.node t .tick
    refine ShareFrame.congr (U := transition L (c.1, [c.2])) ⟨rfl, id, fun _ hX => ⟨hX, rfl⟩, id,
      by simp [CallLog.actLog, CallLog.entries, Node.acCall],
      by
        simp [CallLog.actLog, CallLog.entries, Node.acCall]
        intro B
        rfl, by
          simp [CallLog.actLog, CallLog.entries, Node.acCall, checkedStep, replayStep,
            transition, c],
        blocks_of_none (by simp [CallLog.actLog, CallLog.entries, Node.acCall]),
        by acf⟩ rfl rfl
  | release =>
    have h := ShareFrame.release L
    exact ⟨h.replay, h.reach, h.held, h.backed, by simp [CallLog.actLog], h.tree, h.checked,
      h.blocks, h.acFrame⟩
  | offer s =>
    simp only [CallLog.actLog, Family.act]
    by_cases h : ep.bidValue L.key.val ≤ ep.collateral L.key.val
    · erw [ite_eq_left h]
      exact ShareFrame.empty rfl
    · erw [ite_eq_right h]
      exact ShareFrame.empty rfl
  | propose s =>
    unfold CallLog.actLog
    dsimp only
    split <;> exact ⟨rfl, id, fun _ hX => ⟨hX, rfl⟩, id,
      by simp [CallLog.entries, Node.acProposal], by simp [CallLog.entries, Node.acProposal], by
        simp [CallLog.entries, Node.acProposal, checkedStep, replayStep],
      blocks_of_none (by simp [CallLog.entries, Node.acProposal]), by acf⟩
  | attest =>
    unfold CallLog.actLog
    by_cases hp : ¬ (params L).toParams.IsPublic L.time
    · repeat erw [ite_eq_left hp]
      exact ShareFrame.empty rfl
    · repeat erw [ite_eq_right hp]
      dsimp only
      split
      · exact ⟨rfl, id, fun _ hX => ⟨hX, rfl⟩, id, by simp [CallLog.entries, Node.acToFG],
          by simp [CallLog.entries, Node.acToFG], by
            simp [CallLog.entries, Node.acToFG, checkedStep, replayStep],
            blocks_of_none (by simp [CallLog.entries, Node.acToFG]), by acf⟩
      · have hf : (Node.acToFG L.node L.time).1.fg = L.node.fg := rfl
        have hk : (Node.acToFG L.node L.time).1.record = L.node.record := rfl
        simp only [hf, hk]
        split
        · rename_i hn
          refine ⟨by simp [CallLog.entries, Node.acToFG, replayStep, hn],
            id, fun _ hX => ⟨hX, rfl⟩, id, ?_,
            by simp [CallLog.entries, Node.acToFG, hn], by
              simp [CallLog.entries, Node.acToFG, checkedStep, replayStep, hn],
            blocks_of_none (by simp [CallLog.entries, Node.acToFG]), by acf⟩
          simp [CallLog.entries, Node.acToFG, hn]
        · rename_i a R he
          refine ⟨by simp [CallLog.entries, Node.acToFG, replayStep, he],
            id, fun _ hX => ⟨hX, rfl⟩, id, ?_,
            by simp [CallLog.entries, Node.acToFG, he], by
              simp [CallLog.entries, Node.acToFG, checkedStep, replayStep, he],
            blocks_of_none (by simp [CallLog.entries, Node.acToFG]), by acf⟩
          intro hr e hm B' a' ha
          simp [CallLog.entries, Node.acToFG, he] at hm
          rcases hm with rfl | rfl
          · cases ha
          · simp only [Cut.fg.injEq, FGLabel.attest.injEq, Option.some.injEq] at ha
            obtain ⟨_, rfl⟩ := ha
            exact ProtocolBlocks.exists_entry_of_createAtt hr he

private theorem actLog_attest_report_pair (L : Local ep p) {E : Beacon p.n}
    (h : (Node.acToFG L.node L.time).2.2 = some E)
    (hp : (params L).toParams.IsPublic L.time) :
    ∃ e e' opt, (CallLog.actLog L .attest).2 = [e, e'] ∧
      e.cut = (Node.acToFG L.node L.time).2.1 ∧ e'.cut = .fg (.attest E opt) := by
  classical
  unfold CallLog.actLog
  rw [ite_eq_right (not_not_intro hp)]
  dsimp only
  rw [h]
  split
  · rename_i hn
    cases hn
  · rename_i E' hE
    cases Option.some.inj hE
    split <;> (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try rfl)

/-- When the public attest duty appears in the event log, its successful AC report
is immediately followed by the FG attempt on the exact returned (erased) beacon.
The option distinguishes a signature from a refusal. -/
theorem report_pair_at_attest_duty {y i} {L : Local ep (Model.pubOf r.1)}
    {pre post : List (LogEntry (params L))} {E : Beacon (Fintype.card V)}
    (hlog : eventLog r y i = pre ++ (CallLog.actLog L .attest).2 ++ post)
    (hE : (Node.acToFG L.node L.time).2.2 = some E)
    (hp : (params L).toParams.IsPublic L.time) :
    ∃ e e' opt, (eventLog r y i)[pre.length]? = some e ∧
      (eventLog r y i)[pre.length + 1]? = some e' ∧
      e.cut = (Node.acToFG L.node L.time).2.1 ∧ e'.cut = .fg (.attest E opt) := by
  obtain ⟨e, e', opt, h, hreport, hattest⟩ := actLog_attest_report_pair L hE hp
  refine ⟨e, e', opt, ?_, ?_, hreport, hattest⟩ <;>
    rw [hlog, h, List.append_assoc, List.getElem?_append_right (by omega)] <;> simp

open Model

section Engine

variable {W : Type} [Fintype W] {E : Env W} (ρ : Model.Run (epbsFamily ep) E)

private theorem ShareFrame.releaseAll (y : W) (d) (nd : CallLog.EngineNode ep E) (cs) :
    ShareFrame nd.st (CallLog.releaseAllLog ρ y d nd cs).1.1.st
      (CallLog.releaseAllLog ρ y d nd cs).2 := by
  induction cs generalizing nd with
  | nil => exact ShareFrame.empty rfl
  | cons c cs ih =>
    unfold CallLog.releaseAllLog
    dsimp only
    split
    · let a := CallLog.recordOwnLog nd.st c (digests (P := protoOf (epbsFamily ep) E) ρ.hash c) d
      exact (ShareFrame.recordOwn nd.st c _ d).append (ih ⟨a.1, nd.seen ++ [c]⟩)
    · exact ih nd

private theorem ShareFrame.dutyStep (y : W) (nd : CallLog.EngineNode ep E) (d : Duty) :
    ShareFrame nd.st (CallLog.dutyStepLog ρ y nd d).1.1.st
      (CallLog.dutyStepLog ρ y nd d).2 := by
  unfold CallLog.dutyStepLog
  dsimp only
  split
  · let a := CallLog.actLog nd.st d
    exact (ShareFrame.act nd.st d).append
      (ShareFrame.releaseAll ρ y (some d) ⟨a.1.1, nd.seen⟩ (ρ.signedCandidate y d a.1.2))
  · exact ShareFrame.empty rfl

private theorem ShareFrame.runDuties (y : W) (nd : CallLog.EngineNode ep E) (ds : List Duty) :
    ShareFrame nd.st (CallLog.runDutiesLog ρ y nd ds).1.1.st
      (CallLog.runDutiesLog ρ y nd ds).2 := by
  unfold CallLog.runDutiesLog
  let f (u : CallLog.EngineNode ep E × List (protoOf (epbsFamily ep) E).Object) d :=
    let a := CallLog.dutyStepLog ρ y u.1 d
    ((a.1.1, u.2 ++ a.1.2), a.2)
  exact ShareFrame.fold (fun u => u.1.st) (nd, []) f (fun u d => ShareFrame.dutyStep ρ y u.1 d) ds

private theorem ShareFrame.tick (y : W) (nd : CallLog.EngineNode ep E) (t : Time) :
    ShareFrame nd.st (CallLog.tickLog ρ nd y t).1.1.st (CallLog.tickLog ρ nd y t).2 := by
  unfold CallLog.tickLog
  dsimp only
  split
  · let P := protoOf (epbsFamily ep) E
    let start : CallLog.EngineNode ep E := ⟨P.clock nd.st t (mempool ρ.inbox y t), nd.seen⟩
    let a := CallLog.runDutiesLog ρ y start (P.duties t)
    have h := (ShareFrame.runDuties ρ y start (P.duties t)).append
      (ShareFrame.releaseAll ρ y none a.1.1 (gossipCandidates P a.1.1.st t))
    exact ⟨h.replay, h.reach, h.held, h.backed, h.sign, h.tree, h.checked, h.blocks, h.acFrame⟩
  · exact ShareFrame.empty rfl

private theorem ShareFrame.deliver (y : W) (nd : CallLog.EngineNode ep E)
    (o : (protoOf (epbsFamily ep) E).Object) (t : Time) :
    ShareFrame nd.st (CallLog.deliverLog ρ nd y o t).1.1.st (CallLog.deliverLog ρ nd y o t).2 := by
  let P := protoOf (epbsFamily ep) E
  let start : CallLog.EngineNode ep E := ⟨P.process nd.st o (digests ρ.hash o), nd.seen ++ [o]⟩
  let a := CallLog.runDutiesLog ρ y start (P.deliverDuties t)
  have h := (ShareFrame.runDuties ρ y start (P.deliverDuties t)).append
    (ShareFrame.releaseAll ρ y none a.1.1 (gossipCandidates P a.1.1.st t))
  exact ⟨h.replay, h.reach, h.held, h.backed, h.sign, h.tree, h.checked, h.blocks, h.acFrame⟩

/-- The logged calls of one duty step replay its FG store, with the store fold of
`fgBeforeCall`. -/
theorem dutyStepLog_replay (y : W) (nd : CallLog.EngineNode ep E) (d : Duty) :
    (CallLog.dutyStepLog ρ y nd d).2.foldl (fun fg e => match e.cut with
      | .fg (.block B true) => (fg.onBlock B).getD fg
      | .fg (.attestation a) => fg.onAttestation a
      | _ => fg) nd.st.node.fg = (CallLog.dutyStepLog ρ y nd d).1.1.st.node.fg := by
  rw [← (ShareFrame.dutyStep ρ y nd d).replay]
  congr 1
  funext st e
  cases h : e.cut with
  | ac ℓ => simp [replayStep, h]
  | fg l =>
    cases l with
    | block B accepted => cases accepted <;> simp [replayStep, h]
    | attest B a => simp [replayStep, h]
    | attestation a => simp [replayStep, h]

/-- The logged calls of a duty sequence replay its FG store, with the store fold of
`fgBeforeCall`. -/
theorem runDutiesLog_replay (y : W) (nd : CallLog.EngineNode ep E) (ds : List Duty) :
    (CallLog.runDutiesLog ρ y nd ds).2.foldl (fun fg e => match e.cut with
      | .fg (.block B true) => (fg.onBlock B).getD fg
      | .fg (.attestation a) => fg.onAttestation a
      | _ => fg) nd.st.node.fg = (CallLog.runDutiesLog ρ y nd ds).1.1.st.node.fg := by
  rw [← (ShareFrame.runDuties ρ y nd ds).replay]
  congr 1
  funext st e
  cases h : e.cut with
  | ac ℓ => simp [replayStep, h]
  | fg l =>
    cases l with
    | block B accepted => cases accepted <;> simp [replayStep, h]
    | attest B a => simp [replayStep, h]
    | attestation a => simp [replayStep, h]

end Engine

private theorem ShareFrame.event (y : V) (i : Nat) :
    ShareFrame (Reads.atCut r y i) (Reads.atCut r y (i+1)) (eventLog r y i) := by
  unfold Reads.atCut eventLog
  cases he : r.2.events[i]? with
  | none =>
    have h : r.2.stateBefore (i+1) y = r.2.stateBefore i y := by
      simp only [Run.stateBefore, List.take_add_one, he, Option.toList_none, List.append_nil]
    rw [h]
    exact ShareFrame.empty rfl
  | some e =>
    rw [r.2.stateBefore_succ he]
    by_cases hw : e.node = y
    · cases e with
      | tick w t =>
        change w = y at hw
        subst w
        simp only [Run.step, Function.update_self, ite_true]
        rw [← CallLog.tickLog_state]
        exact ShareFrame.tick r.2 y _ t
      | deliver w o t =>
        change w = y at hw
        subst w
        simp only [Run.step, Function.update_self, ite_true]
        rw [← CallLog.deliverLog_state]
        exact ShareFrame.deliver r.2 y _ o t
      | restart w t =>
        change w = y at hw
        subst w
        simp only [Run.step, Function.update_self, ite_true]
        exact ⟨rfl, id, fun _ hX => ⟨hX, rfl⟩, id,
          by simp [CallLog.restartLog, CallLog.entries, Node.restart, Node.acCall],
          by
            simp [CallLog.restartLog, CallLog.entries, Node.restart, Node.acCall]
            intro B
            rfl, by
              simp [CallLog.restartLog, CallLog.entries, Node.restart, Node.acCall, checkedStep,
                replayStep]
              rfl, blocks_of_none (by simp [CallLog.restartLog, CallLog.entries, Node.restart,
                Node.acCall]), by acf⟩
    · cases e <;> simp only [Event.node] at hw <;>
        simpa only [Run.step, Function.update_of_ne (Ne.symm hw), Ne.symm hw, ite_false] using
          (ShareFrame.empty (L := (r.2.stateBefore i y).st) rfl)

theorem reachable_atCut (y : V) (i : Nat) :
    (Reads.atCut r y i).node.fg.Reachable (epbsAC (params (Reads.atCut r y i))).genesisPayload := by
  induction i with
  | zero => exact Relation.ReflTransGen.refl
  | succ i ih => exact (ShareFrame.event (r := r) y i).reach ih

private theorem rowsBacked_atCut (y : V) (i : Nat) : RowsBacked (Reads.atCut r y i) := by
  induction i with
  | zero =>
    intro X hX a ha
    have hg : X = (params (Reads.atCut r y 0)).toParams.genesisBlock
        (epbsAC (params (Reads.atCut r y 0))).genesisPayload := by
      change (if X.root = ep.genesisRoot then some _ else none) = some X at hX
      split at hX
      · exact (Option.some.inj hX).symm
      · cases hX
    subst X
    cases ha
  | succ i ih => exact (ShareFrame.event (r := r) y i).backed ih

private theorem fgBeforeCall_eq_replay (y : V) (i p : Nat) :
    fgBeforeCall r y i p = ((eventLog r y i).take p).foldl replayStep
      (Reads.atCut r y i).node.fg := by
  unfold fgBeforeCall
  congr 1
  funext st e
  cases h : e.cut with
  | ac ℓ => simp [replayStep, h]
  | fg l =>
    cases l with
    | block B accepted => cases accepted <;> simp [replayStep, h]
    | attest B a => simp [replayStep, h]
    | attestation a => simp [replayStep, h]

/-- Replaying an event's full call log reaches the next cut's FG store. -/
theorem CallReplayFull (y : V) (i : Nat) :
    fgBeforeCall r y i (eventLog r y i).length = (Reads.atCut r y (i + 1)).node.fg := by
  rw [fgBeforeCall_eq_replay, List.take_length]
  exact (ShareFrame.event (r := r) y i).replay

/-- **Every logged AC call reads the replayed frame**: its label's frame is the frame of the FG
store replayed to its log index. -/
theorem acCall_frame_eq_replay {y : V} {i q : Nat} {e : LogEntry (params (Reads.atCut r y i))}
    {ℓ : ACLabel (epbsAC (params (Reads.atCut r y i)))} (he : (eventLog r y i)[q]? = some e)
    (hc : e.cut = .ac ℓ) : ℓ.frame = (fgBeforeCall r y i q).toFrame := by
  rw [fgBeforeCall_eq_replay]
  exact (ShareFrame.event (r := r) y i).acFrame q e ℓ he hc

/-- A logged refused block call is refused by the store before it: the FG store replayed to
its log index does not accept the block. -/
theorem fgBeforeCall_of_refused_block {y i p e B} (he : (eventLog r y i)[p]? = some e)
    (hb : e.cut = .fg (.block B false)) : (fgBeforeCall r y i p).onBlock B = none := by
  rw [fgBeforeCall_eq_replay]
  exact ((ShareFrame.event (r := r) y i).blocks p e B false he hb).1 rfl

/-- A logged block call has its parent stored in the FG store replayed to its log index: every
block call comes from an item whose parent the receiving store already holds. -/
theorem fgBeforeCall_parent_of_blockCall {y i p e B acc} (he : (eventLog r y i)[p]? = some e)
    (hb : e.cut = .fg (.block B acc)) :
    ∃ pr, B.parent = some pr ∧ ((fgBeforeCall r y i p).blocks pr).isSome := by
  rw [fgBeforeCall_eq_replay]
  exact ((ShareFrame.event (r := r) y i).blocks p e B acc he hb).2

/-- The accepted-block cut, not the AC proposal or wire release, is the store write. -/
theorem fgBeforeCall_of_accepted_block {y i p e B} (he : (eventLog r y i)[p]? = some e)
    (hb : e.cut = .fg (.block B true)) :
    (fgBeforeCall r y i p).onBlock B = some (fgBeforeCall r y i (p+1)) := by
  have hp := List.getElem?_eq_some_iff.mp he
  have hfull := (ShareFrame.event (r := r) y i).checked
  rw [← List.take_append_drop (p+1) (eventLog r y i), List.foldlM_append] at hfull
  cases hpost : ((eventLog r y i).take (p+1)).foldlM checkedStep (Reads.atCut r y i).node.fg with
  | none => simp [hpost] at hfull
  | some post =>
    have hpost' := hpost
    rw [List.take_succ_eq_append_getElem hp.1, List.foldlM_append, hp.2] at hpost'
    cases hpre : ((eventLog r y i).take p).foldlM checkedStep (Reads.atCut r y i).node.fg with
    | none => simp [hpre] at hpost'
    | some pre =>
      simp [hpre, checkedStep, hb] at hpost'
      rw [fgBeforeCall_eq_replay, fgBeforeCall_eq_replay,
        foldlM_checked_eq _ _ _ hpre, foldlM_checked_eq _ _ _ hpost]
      exact hpost'

private theorem mem_atts_fgBeforeCall_of_le {y i k p a} (hk : k ≤ p)
    (ha : a ∈ (fgBeforeCall r y i k).atts) : a ∈ (fgBeforeCall r y i p).atts := by
  rw [fgBeforeCall_eq_replay] at ha ⊢
  have hl := List.take_append_drop k ((eventLog r y i).take p)
  rw [List.take_take, min_eq_left hk] at hl
  rw [← hl, List.foldl_append]
  exact mem_replay_atts _ _ ha

private theorem mem_atts_fgBeforeCall_of_attestation {y i k e a}
    (he : (eventLog r y i)[k]? = some e) (hcut : e.cut = .fg (.attestation a)) :
    a ∈ (fgBeforeCall r y i (k+1)).atts := by
  have hp := List.getElem?_eq_some_iff.mp he
  rw [fgBeforeCall_eq_replay, List.take_succ_eq_append_getElem hp.1, List.foldl_append, hp.2]
  simp only [List.foldl_cons, List.foldl_nil, replayStep, hcut]
  exact Store.mem_onAttestation (Or.inr rfl)

private theorem mem_atts_atCut_of_call {y i p a}
    (ha : a ∈ (fgBeforeCall r y i p).atts) :
    a ∈ (Reads.atCut r y (i+1)).node.fg.atts := by
  rw [fgBeforeCall_eq_replay] at ha
  have hr := (ShareFrame.event (r := r) y i).replay
  rw [← List.take_append_drop p (eventLog r y i), List.foldl_append] at hr
  exact hr ▸ mem_replay_atts _ _ ha

private theorem mem_atts_fgBeforeCall_of_earlier {y j k i p a} (h : Earlier j k i p)
    (ha : a ∈ (fgBeforeCall r y j (k + 1)).atts) : a ∈ (fgBeforeCall r y i p).atts := by
  rcases h with h | ⟨rfl, h⟩
  · have hcarry : ∀ l, j+1 ≤ l → a ∈ (Reads.atCut r y l).node.fg.atts := by
      intro l hl
      induction hl with
      | refl => exact mem_atts_atCut_of_call ha
      | @step l _ ih =>
        rw [← (ShareFrame.event (r := r) y l).replay]
        exact mem_replay_atts _ _ ih
    rw [fgBeforeCall_eq_replay]
    exact mem_replay_atts _ _ (hcarry i h)
  · exact mem_atts_fgBeforeCall_of_le h ha

/-- A row processed at an earlier event is in the pool of every call of a later event. -/
theorem mem_atts_of_processed {y k i p a} (hk : k < i) (h : ProcessAttAt r y k a) :
    a ∈ (fgBeforeCall r y i p).atts := by
  rcases h with ⟨_, e, he, hc⟩ | ⟨C, ⟨_, e, he, hc⟩, hrow⟩
  · obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp he
    exact mem_atts_fgBeforeCall_of_earlier (Or.inl hk) (mem_atts_fgBeforeCall_of_attestation hq hc)
  · obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp he
    refine mem_atts_fgBeforeCall_of_earlier (k := q) (Or.inl hk) ?_
    obtain ⟨parent, σ, _, _, _, _, _, hpost⟩ :=
      Goldilocks.Store.onBlock_eq_some (fgBeforeCall_of_accepted_block hq hc)
    rw [hpost]
    exact Goldilocks.Store.mem_addAtts (Or.inr hrow)

private theorem replay_reach_held {sp : Goldilocks.AC.ACParams} {genesis : (epbsAC sp).Payload}
    (fg : Store sp.toParams (epbsAC sp).Payload) (log : List (LogEntry sp)) :
    (fg.Reachable genesis → (log.foldl replayStep fg).Reachable genesis) ∧
    fg.tree ⊆ (log.foldl replayStep fg).tree := by
  induction log generalizing fg with
  | nil => exact ⟨id, fun _ h => h⟩
  | cons e log ih =>
    obtain ⟨hr, ht⟩ := ih (replayStep fg e)
    refine ⟨fun h => hr ?_, fun B h => ht ?_⟩ <;> unfold replayStep
    · split
      · rename_i C _
        cases he : fg.onBlock C with
        | none => exact h
        | some post => exact h.tail (Or.inl ⟨C, he⟩)
      · exact h.tail (Or.inr ⟨_, rfl⟩)
      · exact h
    · split
      · rename_i C _
        cases he : fg.onBlock C with
        | none => exact h
        | some post =>
          obtain ⟨_, _, hfree, _, _, _, hb, _, _⟩ := Store.onBlock_fields he
          change post.blocks B.root = some B
          change fg.blocks B.root = some B at h
          have hn : B.root ≠ C.root := by
            intro heq
            rw [heq, hfree] at h
            cases h
          rw [hb, Function.update_of_ne hn]
          exact h
      · rename_i a _
        change (fg.onAttestation a).blocks B.root = some B
        rw [(Store.onAttestation_fields fg a).1]
        exact h
      · exact h

theorem reachable_fgBeforeCall (y : V) (i p : Nat) :
    (fgBeforeCall r y i p).Reachable (epbsAC (params (Reads.atCut r y i))).genesisPayload := by
  rw [fgBeforeCall_eq_replay]
  exact (replay_reach_held _ _).1 (reachable_atCut y i)

theorem fgBeforeCall_tree_bounds (y : V) (i p : Nat) :
    (Reads.atCut r y i).node.fg.tree ⊆ (fgBeforeCall r y i p).tree ∧
      (fgBeforeCall r y i p).tree ⊆ (Reads.atCut r y (i+1)).node.fg.tree := by
  rw [fgBeforeCall_eq_replay]
  have hr := (ShareFrame.event (r := r) y i).replay
  rw [← List.take_append_drop p (eventLog r y i), List.foldl_append] at hr
  let genesis := (epbsAC (params (Reads.atCut r y i))).genesisPayload
  exact ⟨(replay_reach_held _ _ (genesis := genesis)).2,
    hr ▸ (replay_reach_held _ _ (genesis := genesis)).2⟩

/-- A prefix of the actual call log lies between the engine event's endpoint heights. -/
theorem hmax_bounds_fgBeforeCall (y : V) (i p : Nat) :
    (Reads.atCut r y i).node.fg.hmax ≤ (fgBeforeCall r y i p).hmax ∧
      (fgBeforeCall r y i p).hmax ≤ (Reads.atCut r y (i+1)).node.fg.hmax := by
  let log := eventLog r y i
  let fg := (Reads.atCut r y i).node.fg
  rw [fgBeforeCall_eq_replay]
  change fg.hmax ≤ ((log.take p).foldl replayStep fg).hmax ∧
    ((log.take p).foldl replayStep fg).hmax ≤ (Reads.atCut r y (i+1)).node.fg.hmax
  refine ⟨replay_height fg _, ?_⟩
  have hr : log.foldl replayStep fg = (Reads.atCut r y (i+1)).node.fg :=
    (ShareFrame.event (r := r) y i).replay
  rw [← List.take_append_drop p log, List.foldl_append] at hr
  rw [← hr]
  exact replay_height _ _

/-- A prefix of the actual call log lies between the engine event's endpoint justified
heights. -/
theorem hj_bounds_fgBeforeCall (y : V) (i p : Nat) :
    (Reads.atCut r y i).node.fg.hj ≤ (fgBeforeCall r y i p).hj ∧
      (fgBeforeCall r y i p).hj ≤ (Reads.atCut r y (i+1)).node.fg.hj := by
  let log := eventLog r y i
  let fg := (Reads.atCut r y i).node.fg
  rw [fgBeforeCall_eq_replay]
  change fg.hj ≤ ((log.take p).foldl replayStep fg).hj ∧
    ((log.take p).foldl replayStep fg).hj ≤ (Reads.atCut r y (i+1)).node.fg.hj
  refine ⟨replay_hj fg _, ?_⟩
  have hr : log.foldl replayStep fg = (Reads.atCut r y (i+1)).node.fg :=
    (ShareFrame.event (r := r) y i).replay
  rw [← List.take_append_drop p log, List.foldl_append] at hr
  rw [← hr]
  exact replay_hj _ _

/-- The justified height is monotone across engine cuts. -/
theorem hj_mono_atCut (y : V) : Monotone fun i => (Reads.atCut r y i).node.fg.hj :=
  monotone_nat_of_le_succ (fun i => by
    simpa [fgBeforeCall] using (hj_bounds_fgBeforeCall y i 0).2)

/-- The justified height of a store before a call is at most that of every store before a
call of a later event. -/
theorem hj_le_fgBeforeCall_of_lt (y : V) {k j : Nat} (hkj : k < j) (q p : Nat) :
    (fgBeforeCall r y k q).hj ≤ (fgBeforeCall r y j p).hj :=
  (hj_bounds_fgBeforeCall y k q).2.trans
    ((hj_mono_atCut y (Nat.succ_le_of_lt hkj)).trans (hj_bounds_fgBeforeCall y j p).1)

/-- FG height is monotone across engine cuts, even with multiple calls per event. -/
theorem hmax_mono_atCut (y : V) : Monotone fun i => (Reads.atCut r y i).node.fg.hmax :=
  monotone_nat_of_le_succ (fun i => by
    simpa [fgBeforeCall] using (hmax_bounds_fgBeforeCall y i 0).2)

theorem held_atCut_mono (y : V) {i j : Nat} (h : i ≤ j) {B}
    (hB : B ∈ (Reads.atCut r y i).node.fg.tree) : B ∈ (Reads.atCut r y j).node.fg.tree := by
  induction h with
  | refl => exact hB
  | @step k _ ih => exact ((ShareFrame.event (r := r) y k).held B ih).1

theorem isCall_of_log_index {y i p} (hp : p < (eventLog r y i).length) : IsCall r y i := by
  refine ⟨?_, fun he => by simp [he] at hp⟩
  by_contra! hh
  have he := List.getElem?_eq_none hh
  simp [eventLog, he] at hp

/-- A successful block call leaves the accepted block held at the next event cut. -/
theorem accepted_mem_post {y i B} (h : AcceptAt r y i B) :
    B ∈ (Reads.atCut r y (i + 1)).node.fg.tree :=
  ((ShareFrame.event (r := r) y i).tree B).mpr (Or.inr h.2)

open Goldilocks in
/-- At an accepting event, the actual child inherits a high parent or crosses a mature
parent's height with a quorum carried by the child and its parent chain. -/
theorem accepted_height_of_parent_or_rows {y i B Pr H} (ha : AcceptAt r y i B)
    (hpar : B.parent = some Pr.root) :
    let st := (Reads.atCut r y (i + 1)).node.fg
    let gp := (params (Reads.atCut r y (i + 1))).toParams.fg
    Pr ∈ st.tree →
    (H + 2 ≤ (st.σ Pr.root).h ∨
      (H + 1 ≤ (st.σ Pr.root).h ∧ (st.σ Pr.root).ThSlot + gp.δt ≤ B.slot ∧
        ∃ S : Finset (Fin (Fintype.card V)), gp.q ≤ S.card ∧
          ∀ v ∈ S, ∃ a : FG.Att (Fintype.card V), a.val = v ∧ a.h = (st.σ Pr.root).h ∧
            a.T = (st.σ Pr.root).Th ∧ (a ∈ B.fgPayload ∨ st.OnChain Pr a))) →
    H + 2 ≤ (st.σ B.root).h := by
  intro st gp hPr hheight
  have hr := reachable_atCut (r := r) y (i + 1)
  have hB := accepted_mem_post ha
  rcases hheight with hhigh | ⟨hlow, hmature, S, hS, hrows⟩
  · exact hhigh.trans (Healing.h_le_of_store_anc hr (.single ⟨hPr, hB, hpar⟩))
  · have hc := ProtocolBlocks.cross_of_rows hr hB hPr hpar S hS hrows hmature
    change (st.σ B.root).h = (st.σ Pr.root).h + 1 at hc
    omega

theorem held_atCut_source (y : V) (i : Nat) {B}
    (hB : B ∈ (Reads.atCut r y i).node.fg.tree) :
    B = (params (Reads.atCut r y i)).toParams.genesisBlock
      (epbsAC (params (Reads.atCut r y i))).genesisPayload ∨ ∃ k < i, AcceptAt r y k B := by
  induction i with
  | zero =>
    left
    change (if B.root = ep.genesisRoot then some _ else none) = some B at hB
    split at hB
    · exact (Option.some.inj hB).symm
    · cases hB
  | succ i ih =>
    rcases ((ShareFrame.event (r := r) y i).tree B).mp hB with hb | ⟨e, he, hc⟩
    · rcases ih hb with hg | ⟨k, hk, ha⟩
      · exact Or.inl hg
      · exact Or.inr ⟨k, by omega, ha⟩
    · have hi : i < r.2.events.length := by
        by_contra! h
        have hn := List.getElem?_eq_none_iff.mpr h
        simp [eventLog, hn] at he
      exact Or.inr ⟨i, Nat.lt_succ_self _, hi, e, he, hc⟩

/-- The signing event leaves the signed FG entry held, with the height it signed. -/
theorem signAt_entry_post {y i att} (hs : SignAt r y i att) :
    let st := (Reads.atCut r y (i + 1)).node.fg
    ∃ B ∈ st.tree, B.root = att.T ∧ (st.σ B.root).h = att.h := by
  obtain ⟨B, _, e, he, hc⟩ := hs
  exact (ShareFrame.event (r := r) y i).sign (reachable_atCut (r := r) y i) e he B att hc

/-- A logged signature is bounded by the FG height after its enclosing event. -/
theorem signAt_height_le_post {y i att} (hs : SignAt r y i att) :
    att.h ≤ (Reads.atCut r y (i+1)).node.fg.hmax := by
  obtain ⟨B, hB, _, hh⟩ := signAt_entry_post hs
  rw [← hh]
  exact (Store.cache_invariants _ _ _ _ (reachable_atCut (r := r) y (i+1))).2.2.2.2.1 B hB

end Log

open FGProjection.RunCuts in
theorem signed_release_of_held_row (hv : (epbsSystem ep V).Valid r) {y i B row}
    (hB : B ∈ (Reads.atCut r y (i + 1)).node.fg.tree) (ha : row ∈ B.fgPayload)
    (hh : r.2.point.HonestAt (r.2.key row.val) r.2.horizon) :
    ∃ j ≤ i, ∃ (t : Time) (o : Wire.Object (Fintype.card V)),
      r.2.SendsAt (r.2.key row.val) j t ∧ o ∈ r.2.releasesAt j ∧ o.msg = .data (.fg row) := by
  obtain ⟨O, hO, o, ho, hoauth, homsg⟩ := rowsBacked_atCut y (i + 1) B hB row ha
  have hparts := (FGProjection.Calls.held_iff.mp (held_stateBefore r.2 (i + 1) y)).1 O hO
  have hheld := (hparts.part ho).self
  rw [src_iff] at hheld
  have findRelease {j t O} (hji : j < i + 1)
      (hc : (r.2.SendsAt y j t ∧ O ∈ r.2.releasesAt j) ∨
        r.2.events[j]? = some (.deliver y O t)) (ho' : o ∈ O.parts) :
      ∃ k ≤ i, ∃ s o', r.2.SendsAt (r.2.key row.val) k s ∧
        o' ∈ r.2.releasesAt k ∧ o'.msg = .data (.fg row) := by
    have ht : evTime r.2 j = t := by
      rcases hc with ⟨hs, -⟩ | he
      · exact sendsAt_time r.2 hs
      · exact evTime_of he
    have hth : t ≤ r.2.horizon := ht ▸ evTime_le_horizon r.2 hv j
    obtain ⟨k, hkj, s, hsend, hrel⟩ := signed_part_released r.2 hv hc ho' hoauth
      (fun hf => hh (r.2.faultyAt_mono hth hf))
    exact ⟨k, by omega, s, o, hsend, hrel, homsg⟩
  rcases hheld with ⟨j, hj, C, t, he, ho'⟩ | ⟨j, hj, t, hsend, hrelease⟩
  · exact findRelease hj (Or.inr he) ho'
  · exact findRelease hj (Or.inl ⟨hsend, hrelease⟩) (Model.Obj.Contains.refl o)

open Goldilocks in
/-- The actual proposal carries a valid pooled row unless the selected parent's
chain already carries it. Pool membership here is at the proposal read, not receipt. -/
theorem proposal_places_progress_row {y i p Pr row} {X : Beacon (Fintype.card V)}
    (hpayload : X.fgPayload = (fgBeforeCall r y i p).proposalAttestations Pr)
    (hpool : row ∈ (fgBeforeCall r y i p).atts)
    (hvalid : ((fgBeforeCall r y i p).σ Pr.root).validAtt row) :
    row ∈ X.fgPayload ∨ (fgBeforeCall r y i p).OnChain Pr row := by
  classical
  by_cases h : (fgBeforeCall r y i p).OnChain Pr row
  · exact Or.inr h
  left
  rw [hpayload]
  exact List.mem_filter.mpr ⟨hpool, decide_eq_true ⟨hvalid, h⟩⟩

open Goldilocks in
/-- A row processed strictly before the proposal is retained for payload selection,
including between calls in the same engine event. -/
theorem proposal_places_progress_row_of_earlier {y j k i p e Pr row} {X : Beacon (Fintype.card V)}
    (hk : Earlier j k i p) (he : (eventLog r y j)[k]? = some e)
    (hprocessed : e.cut = .fg (.attestation row) ∨ ∃ C, e.cut = .fg (.block C true) ∧
      row ∈ C.fgPayload)
    (hpayload : X.fgPayload = (fgBeforeCall r y i p).proposalAttestations Pr)
    (hvalid : ((fgBeforeCall r y i p).σ Pr.root).validAtt row) :
    row ∈ X.fgPayload ∨ (fgBeforeCall r y i p).OnChain Pr row := by
  apply proposal_places_progress_row hpayload _ hvalid
  apply mem_atts_fgBeforeCall_of_earlier hk
  rcases hprocessed with h | ⟨C, hcut, hrow⟩
  · exact mem_atts_fgBeforeCall_of_attestation he h
  have hp := fgBeforeCall_of_accepted_block he hcut
  obtain ⟨parent, σ, _, _, _, _, _, hpost⟩ := Store.onBlock_eq_some hp
  rw [hpost]
  exact Store.mem_addAtts (Or.inr hrow)

open Goldilocks in
/-- Signed-row service yields an earlier processing cut, not just receipt.
Strictness of its deadline rules out mistaking the proposal event for the witness. -/
theorem proposal_places_served_row {z : Time} (hnet : NetService r g z)
    {x y j i p Pr row} {X : Beacon (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r j)) (hs : SignAt r x j row)
    (hy : r.2.point.HonestAt y (evtTime r i)) (hi : IsCall r y i) (hiz : evtTime r i ≤ z)
    (hd : deadline r y i (max (evtTime r j) g) r.1.ΔFG ≤ evtTime r i)
    (hpayload : X.fgPayload = (fgBeforeCall r y i p).proposalAttestations Pr)
    (hvalid : ((fgBeforeCall r y i p).σ Pr.root).validAtt row) :
    row ∈ X.fgPayload ∨ (fgBeforeCall r y i p).OnChain Pr row := by
  obtain ⟨k, hki, hproc, htime⟩ := hnet.signedRow x j row hx hs y i hy hi hiz hd
  have hlt : k < i := lt_of_le_of_ne hki fun h => (h ▸ htime).not_ge hd
  rcases hproc with ⟨_, e, he, hc⟩ | ⟨C, ⟨_, e, he, hc⟩, hrow⟩
  · obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp he
    exact proposal_places_progress_row_of_earlier (Or.inl hlt) hq (Or.inl hc) hpayload hvalid
  · obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp he
    exact proposal_places_progress_row_of_earlier (Or.inl hlt) hq
      (Or.inr ⟨C, hc, hrow⟩) hpayload hvalid

open Goldilocks in
/-- The accepted block carries its own rows and inherits the rows on its actual
parent chain. This is measured in the exact post-acceptance store. -/
theorem onChain_of_accepted_block {y i p e B Pr row}
    (he : (eventLog r y i)[p]? = some e) (hcut : e.cut = .fg (.block B true))
    (hPr : Pr ∈ (fgBeforeCall r y i p).tree) (hparent : B.parent = some Pr.root)
    (hrow : row ∈ B.fgPayload ∨ (fgBeforeCall r y i p).OnChain Pr row) :
    (fgBeforeCall r y i (p+1)).OnChain B row := by
  obtain ⟨parent, σ, hfree, _, _, _, hblocks, _, _⟩ :=
    Store.onBlock_fields (fgBeforeCall_of_accepted_block he hcut)
  have hB : B ∈ (fgBeforeCall r y i (p+1)).tree := by
    change (fgBeforeCall r y i (p+1)).blocks B.root = some B
    rw [hblocks, Function.update_self]
  have hmono : (fgBeforeCall r y i p).tree ⊆ (fgBeforeCall r y i (p+1)).tree := by
    intro C hC
    change (fgBeforeCall r y i p).blocks C.root = some C at hC
    change (fgBeforeCall r y i (p+1)).blocks C.root = some C
    have hn : C.root ≠ B.root := by
      intro h
      rw [h, hfree] at hC
      cases hC
    rwa [hblocks, Function.update_of_ne hn]
  rcases hrow with hrow | ⟨C, hC, hAnc, hrow⟩
  · exact ⟨B, hB, Relation.ReflTransGen.refl, hrow⟩
  exact ⟨C, hmono hC, Relation.ReflTransGen.tail (hAnc.mono hmono) ⟨hmono hPr, hB, hparent⟩, hrow⟩

end Consensus.EpbsGoldilocks

end
