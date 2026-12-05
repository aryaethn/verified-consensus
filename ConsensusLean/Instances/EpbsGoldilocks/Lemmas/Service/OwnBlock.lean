module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WalkStable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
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

end CallLog

section Walk

open Goldilocks

variable (sp : Goldilocks.AC.ACParams)

/-- A walk tip is its start beacon or a beacon whose PENDING node is in the domain
(as `AC/ParentSplit.lean`). -/
private theorem headWalk_tip_reached' {n : Nat} (Φ : Frame n) (a : Node) (s : Nat)
    (heads votes : Declaration n Node) (ptc : Beacon n → PtcCount n) (dom : Node → Prop)
    (signed : Envelope n → Prop) (fuel : Nat) (B : Beacon n) (initial : Status)
    (hB : B ∈ Φ.tree) :
    let H := headWalk Φ a s heads ptc votes dom signed id fuel B initial
    ∃ C ∈ Φ.tree, C.root = H.root ∧ (C = B ∨ dom ⟨C.root, .pending⟩) := by
  classical
  induction fuel generalizing B initial with
  | zero =>
      rw [headWalk]
      exact ⟨B, hB, rfl, Or.inl rfl⟩
  | succ k ih =>
      rw [headWalk]
      dsimp only
      generalize (if initial = .pending then
        chooseStatus Φ a s B heads (ptc B) dom signed id votes else initial) = st
      split
      · rename_i h
        obtain ⟨C, hC, hr, hs⟩ := ih h.choose .pending h.choose_spec.1.1
        refine ⟨C, hC, hr, Or.inr ?_⟩
        rcases hs with rfl | hs
        · exact h.choose_spec.1.2.1
        · exact hs
      · exact ⟨B, hB, rfl, Or.inl rfl⟩

/-- The start beacon of an anchor is the finalized tip or in the viable tree (as
`AC/ParentSplit.lean`). -/
private theorem anchor_beacon_viable' (U : State sp.n) (Φ : Frame sp.n) (t : Time)
    (hroot : Set.InjOn Goldilocks.Block.root Φ.tree) (hF : Φ.F ∈ Φ.tree) :
    AC.beacon sp Φ (AC.anchor sp U Φ t) = Φ.F ∨
      AC.beacon sp Φ (AC.anchor sp U Φ t) ∈ Φ.viableTree Φ.tree := by
  rcases AC.anchor_cases (sp := sp) (A := U) (Φ := Φ) (t := t) with he | ⟨l, hl, he⟩
  · rw [he]
    exact Or.inl (beacon_of_root sp hroot hF rfl)
  · obtain ⟨_, _, _, _, _, _, _, ⟨B₀, hB₀, hr, -⟩, -⟩ := AC.mem_live hl
    rw [← he, beacon_of_root sp hroot hB₀.1 hr]
    exact Or.inr hB₀

private theorem head_viable_of (A : State sp.n) (Φ : Frame sp.n)
    (hroot : Set.InjOn Goldilocks.Block.root Φ.tree) (hF : Φ.F ∈ Φ.tree) (a : Node) (s : Nat)
    (heads : Declaration sp.n Node) (ptc : Beacon sp.n → PtcCount sp.n)
    (votes : Declaration sp.n Node) (dom : Node → Prop) (signed : Envelope sp.n → Prop)
    (fuel : Nat) (initial : Status) (hdom : ∀ x, dom x → AC.domain sp A Φ Φ.tree x)
    (ha : AC.beacon sp Φ a = Φ.F ∨ AC.beacon sp Φ a ∈ Φ.viableTree Φ.tree) :
    AC.beacon sp Φ (headWalk Φ a s heads ptc votes dom signed id fuel (AC.beacon sp Φ a)
        initial) = Φ.F ∨
      AC.beacon sp Φ (headWalk Φ a s heads ptc votes dom signed id fuel (AC.beacon sp Φ a)
        initial) ∈ Φ.viableTree Φ.tree := by
  obtain ⟨C, hC, hr, hcase⟩ := headWalk_tip_reached' Φ a s heads votes ptc dom signed fuel
    (AC.beacon sp Φ a) initial (AC.beacon_mem_of_F hF a)
  rw [beacon_of_root sp hroot hC hr]
  rcases hcase with rfl | hd
  · exact ha
  · obtain ⟨B, hB, hBr, -⟩ := hdom _ hd
    obtain rfl : B = C := hroot hB.1 hC hBr
    exact Or.inr hB

/-- **The proposer walk's head is the finalized tip or viable**, hence above the finalized
tip. -/
theorem proposer_walk_head_viable (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (hroot : Set.InjOn Goldilocks.Block.root Φ.tree) (hF : Φ.F ∈ Φ.tree) :
    (AC.walk sp A Φ t true).2.2.head = Φ.F ∨
      (AC.walk sp A Φ t true).2.2.head ∈ Φ.viableTree Φ.tree := by
  classical
  unfold AC.walk
  dsimp only
  refine head_viable_of sp A Φ hroot hF _ _ _ _ _ _ _ _ _ ?_
    (anchor_beacon_viable' sp _ Φ t hroot hF)
  intro x hx
  simp only [true_or, ite_true] at hx
  exact hx.1

end Walk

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
