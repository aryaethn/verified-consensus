module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.HeadViability.Main
public import ConsensusLean.ProtocolBlocks.Proofs.ComposeAnyAC.Main
public import ConsensusLean.ProtocolBlocks.Lemmas.Growing.Compose.FGProjection

public section

/-! # The ePBS AC contract and shared composition results -/

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {sp : Goldilocks.AC.ACParams} {Φ : Frame sp.n}

private theorem beacon_of_root (hΦ : FrameOK Φ) {B : Beacon sp.n} (hB : B ∈ Φ.tree)
    {x : Node} (hx : B.root = x.root) : AC.beacon sp Φ x = B := by
  classical
  unfold AC.beacon
  split
  · rename_i h
    exact hΦ.coherent.1 h.choose_spec.1 hB (h.choose_spec.2.trans hx.symm)
  · rename_i h
    exact (h ⟨B, hB, hx⟩).elim

private theorem beacon_anc (hΦ : FrameOK Φ) {x y : Node} (h : Extends Φ x y) :
    Φ.Anc (AC.beacon sp Φ x) (AC.beacon sp Φ y) := by
  induction h with
  | refl => exact .refl
  | @tail a b _ he ih =>
    obtain ⟨B, hB, hroot, he⟩ := he
    rw [beacon_of_root hΦ hB hroot] at ih
    rcases he with ⟨_, hsame, _⟩ | ⟨_, C, hC, hroot', hbind⟩
    · rwa [beacon_of_root hΦ hB hsame.symm]
    · rw [beacon_of_root hΦ hC hroot']
      exact ih.tail ⟨hB, hC, hbind.1⟩

private theorem deepest_mem {p : Node → Prop} {x : Node} (h : Confirmation.deepest Φ p = some x) :
    p x := by
  classical
  unfold Confirmation.deepest at h
  split at h
  · rename_i hex
    cases h
    exact hex.choose_spec.1
  · contradiction

/-- Eligible FG sources are projected viable-domain candidates of the refined tree. -/
private theorem reqSource_from_epbs (sp : Goldilocks.AC.ACParams) (s₀ : State sp.n) :
    ({ epbsAC sp with initial := s₀ } : NodeAC sp.toParams).ReqSource := by
  classical
  intro self U _ A Φ _ hr t _ C hc
  change (if AC.joined sp (eraseState A) t then
    (Confirmation.deepest (eraseFrame Φ) fun x =>
      AC.domain sp (eraseState A) (eraseFrame Φ) (eraseFrame Φ).tree x ∧
        ∃ l ∈ AC.live sp (eraseState A) (eraseFrame Φ) t,
          l.fast ∧ sp.slot t ≤ l.slot + 2 ∧ Extends (eraseFrame Φ) x l.target).map
            (AC.beacon sp (eraseFrame Φ)) else none) = some C at hc
  rw [eraseFrame_of_reachable (sp := sp) (s₀ := s₀) hr] at hc
  split at hc
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hc
    obtain ⟨B, hB, hroot, _⟩ := (deepest_mem hx).1
    rw [beacon_of_root (frameOK_of_reachable (sp := sp) (s₀ := s₀) hr) hB.1 hroot]
    exact hB
  · contradiction

/-- The projected refined confirmed tip is an ancestor of the projected refined head, in
the original consensus frame. -/
private theorem reqOutputs_from_epbs (sp : Goldilocks.AC.ACParams) (s₀ : State sp.n) :
    ({ epbsAC sp with initial := s₀ } : NodeAC sp.toParams).ReqOutputs := by
  classical
  intro self U _ A Φ _ hr t _
  change (let Ψ := eraseFrame Φ; let S := eraseState A
    let head := AC.beacon sp Ψ (AC.outputHead sp S Ψ t)
    let confirmed := AC.beacon sp Ψ (AC.refinedTip sp S Ψ t)
    Φ.Anc Φ.F head ∧ Φ.Anc Φ.F confirmed ∧ Φ.Anc confirmed head)
  have hΦ := frameOK_of_reachable (sp := sp) (s₀ := s₀) hr
  rw [eraseFrame_of_reachable (sp := sp) (s₀ := s₀) hr]
  refine ⟨hΦ.rooted.2 _ (beacon_mem hΦ _), hΦ.rooted.2 _ (beacon_mem hΦ _), ?_⟩
  let H := AC.outputHead sp (eraseState A) Φ t
  let good := fun x => Extends Φ ⟨Φ.F.root, .pending⟩ x ∧
    Extends Φ x (eraseState A).latestConfirmed ∧ Extends Φ x H
  unfold AC.refinedTip
  change Φ.Anc (AC.beacon sp Φ ((Confirmation.deepest Φ good).getD ⟨Φ.F.root, .pending⟩))
    (AC.beacon sp Φ H)
  cases h : Confirmation.deepest Φ good with
  | none =>
    rw [Option.getD_none, beacon_of_root hΦ hΦ.rooted.1 rfl]
    exact hΦ.rooted.2 _ (beacon_mem hΦ _)
  | some x => exact beacon_anc hΦ (deepest_mem h).2.2

private theorem slot_at_start (sp : Goldilocks.AC.ACParams) (s : Nat) :
    sp.slot (sp.toParams.slotTime s) = s := by
  change Nat.findGreatest (fun j => sp.toParams.slotTime j ≤ sp.toParams.slotTime s)
    (sp.toParams.slotTime s).toNat = s
  rw [Nat.findGreatest_eq_iff]
  refine ⟨?_, fun _ => le_rfl, fun _ hs _ h => (sp.toParams.slotTime_strictMono hs).not_ge h⟩
  have hs : ∀ i : Nat, (i : Int) ≤ (sp.toParams.slotTime i : Int) := by
    intro i
    induction i with
    | zero => rw [sp.toParams.slotTime_zero]; rfl
    | succ i ih =>
      have h : (sp.toParams.slotTime i : Int) < (sp.toParams.slotTime (i + 1) : Int) :=
        sp.toParams.slotTime_strictMono (Nat.lt_succ_self i)
      change ((i + 1 : Nat) : Int) ≤ (sp.toParams.slotTime (i + 1) : Int)
      rw [Int.natCast_add, Int.cast_ofNat_Int]
      exact Int.add_one_le_of_lt (ih.trans_lt h)
  exact (Int.le_toNat ((Int.natCast_nonneg s).trans (hs s))).2 (hs s)

/-- A proposal carries a slot-matched bid and no payment evidence in its consensus header. -/
private theorem reqPayload_from_epbs (sp : Goldilocks.AC.ACParams) (s₀ : State sp.n) :
    ({ epbsAC sp with initial := s₀ } : NodeAC sp.toParams).ReqPayload := by
  classical
  intro _ _ _ A Φ _ _ s _ d p h B hs hp
  change (AC.proposal sp (eraseState A) (eraseFrame Φ) (sp.toParams.slotTime s)).2 = _ at h
  unfold AC.proposal at h
  split at h
  · contradiction
  dsimp only at h
  rw [slot_at_start] at h
  cases h
  change B.slot = B.acPayload.bid.slot ∧ B.acPayload.paymentEvidence = []
  rw [hs, hp]
  refine ⟨?_, rfl⟩
  dsimp only
  generalize he : ((eraseState A).offers.filter fun b =>
    b.slot = s ∧ b.builder ≠ (eraseState A).proposerKey).head? = o
  cases o with
  | none => rfl
  | some b => exact ((List.mem_filter.mp (List.mem_of_head? he)).2 |> of_decide_eq_true).1.symm

/-- Eligible FG sources at the default start. -/
theorem reqSource_epbsAC (sp : Goldilocks.AC.ACParams) : (epbsAC sp).ReqSource :=
  reqSource_from_epbs sp (epbsAC sp).initial

/-- Nested outputs at the default start. -/
theorem reqOutputs_epbsAC (sp : Goldilocks.AC.ACParams) : (epbsAC sp).ReqOutputs :=
  reqOutputs_from_epbs sp (epbsAC sp).initial

/-- Well-formed proposal payloads at the default start. -/
theorem reqPayload_epbsAC (sp : Goldilocks.AC.ACParams) : (epbsAC sp).ReqPayload :=
  reqPayload_from_epbs sp (epbsAC sp).initial

/-- The requirements hold from any ePBS AC state, including personalized initial states and
the AC state after a restart. Frame cleanliness follows from the initial frame and call law,
not from a restriction on the AC start or its carried locks. -/
theorem requirements_from_epbs (sp : Goldilocks.AC.ACParams) (s₀ : State sp.n) :
    ({ epbsAC sp with initial := s₀ } : NodeAC sp.toParams).Requirements (epbsHeadViability sp) :=
  ⟨reqHeads_from_epbs sp s₀, reqSource_from_epbs sp s₀, reqOutputs_from_epbs sp s₀,
    reqPayload_from_epbs sp s₀⟩

/-- The ePBS AC satisfies the shared interface requirements with status-aware head viability. -/
theorem requirements_epbsAC (sp : Goldilocks.AC.ACParams) :
    (epbsAC sp).Requirements (epbsHeadViability sp) :=
  requirements_from_epbs sp (epbsAC sp).initial

/-- The growing FG projection for ePBS runs at the default AC start. -/
theorem fg_projection_epbsAC (sp : Goldilocks.AC.ACParams)
    (dg : Digest (List (FG.Att sp.n)) (Header sp.n)) (H : Time → Set (Fin sp.n))
    (sg : Message sp.n → Fin sp.n) (tr : RunTrace (epbsAC sp)) (proposer : Nat → Fin sp.n)
    (hg : (sp.toParams.genesisBlock (epbsAC sp).genesisPayload).RootOk dg)
    (h : Growing.LocalRun proposer dg H sg tr (fun _ => (epbsAC sp).initial))
    (hnc : Compose.NoCollRun dg tr) :
    Growing.FGLocalRun (epbsAC sp).genesisPayload H (tr.HonestBlocksAt H) tr.projFG :=
  Compose.Growing.fg_projection_from_viability sp.toParams (epbsAC sp) dg H sg tr proposer
    (ini := fun _ => (epbsAC sp).initial) (V := epbsHeadViability sp)
    (fun _ => requirements_epbsAC sp) hg h hnc

theorem compose_interface_epbsAC (sp : Goldilocks.AC.ACParams) :
    Compose.InterfaceStatements (epbsAC sp) (epbsHeadViability sp) :=
  ProtocolBlocks.Compose.compose_interface_statements _ _ (epbsAC sp) (epbsHeadViability sp)

theorem compose_node_epbsAC (sp : Goldilocks.AC.ACParams) (proposer : Nat → Fin sp.n)
    (dg : Digest (List (FG.Att sp.n)) (Header sp.n)) (self : Fin sp.n) :
    Compose.NodeStatements (A := epbsAC sp) proposer dg self (epbsHeadViability sp) :=
  ProtocolBlocks.Compose.compose_node_statements _ (epbsAC sp) proposer dg self
    (epbsHeadViability sp)

end Consensus.EpbsGoldilocks

end
