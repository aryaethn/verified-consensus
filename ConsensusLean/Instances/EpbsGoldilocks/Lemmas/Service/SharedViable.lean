module
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Geo
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.HeldSafety
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreCache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.NoEarlyCopyRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import Mathlib.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum

/-! # Viability of a shared block passes from a later store to an earlier one

Two honest FG stores `st₁` (earlier, e.g. the proposer's at the slot start) and `st₂` (later,
e.g. a deadline caster's), when every block of `st₁` above the justified height of `st₂` is in
`st₂` (block relay: such a block extends `st₂`'s finalized block, by FG safety). Then `st₂`'s
top height and justified height are at least `st₁`'s, equal justified heights name the same
justification, and a block of both frames viable in `st₂` is viable in `st₁`
(`isViable_of_relay`). -/

public section

namespace Consensus.EpbsGoldilocks

open Consensus.Goldilocks

section Stores

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}

/-- **A shared block viable in the later store is viable in the earlier one.** With the
earlier store's blocks above the later store's justified height relayed into it, the later
store's `h_max` and `h_j` are at least the earlier's, and at equal `h_j` both name the same
justification (FG safety), so each viability clause at the later store gives one at the
earlier. -/
theorem isViable_of_relay {st₁ st₂ : Store P ACP} (hR₁ : st₁.Reachable acp₀)
    (hR₂ : st₂.Reachable acp₀) {U : Set (NodeBlock P ACP)} (hU : Coherent U)
    (hsub₁ : st₁.tree ⊆ U) (hsub₂ : st₂.tree ⊆ U) {V : Set (Fin P.n)}
    (hV : Vᶜ.ncard < 2 * P.fg.q - P.n)
    -- Safety: attestations on blocks of `U` with a signer in `V` are not slashable.
    (hsafe : ∀ a b, (∃ Y ∈ U, a ∈ Y.fgPayload) → (∃ Y ∈ U, b ∈ Y.fgPayload) →
      a.val ∈ V → ¬ FG.slashable a b)
    (hrelay : ∀ Y ∈ st₁.tree, st₂.hj < (st₁.σ Y.root).h → Y ∈ st₂.tree)
    {X : NodeBlock P ACP} (hX : X ∈ st₁.toFrame.tree) (hXv : X ∈ st₂.toFrame.viableHeads) :
    X ∈ st₁.toFrame.viableHeads := by
  rw [Store.toFrame_tree] at hX
  rw [Store.toFrame_viableHeads] at hXv ⊢
  obtain ⟨hX₁, hFX⟩ := hX
  obtain ⟨hX₂, -, hv⟩ := hXv
  have hσ {Y : NodeBlock P ACP} (h₁ : Y ∈ st₁.tree) (h₂ : Y ∈ st₂.tree) :
      st₁.σ Y.root = st₂.σ Y.root :=
    ProtocolBlocks.σ_eq_of_mem hR₁ hR₂ hU.1 hsub₁ hsub₂ h₁ h₂
  have hs₁₂ : ∀ a b, (∃ Y ∈ st₁.tree, a ∈ Y.fgPayload) → (∃ Y ∈ st₂.tree, b ∈ Y.fgPayload) →
      a.val ∈ V → ¬ FG.slashable a b := fun a b ⟨Y, hY, ha⟩ ⟨Y', hY', hb⟩ =>
    hsafe a b ⟨Y, hsub₁ hY, ha⟩ ⟨Y', hsub₂ hY', hb⟩
  have hs₂₁ : ∀ a b, (∃ Y ∈ st₂.tree, a ∈ Y.fgPayload) → (∃ Y ∈ st₁.tree, b ∈ Y.fgPayload) →
      a.val ∈ V → ¬ FG.slashable a b := fun a b ⟨Y, hY, ha⟩ ⟨Y', hY', hb⟩ =>
    hsafe a b ⟨Y, hsub₂ hY, ha⟩ ⟨Y', hsub₁ hY', hb⟩
  obtain ⟨-, hJ₁, -, ⟨B₁, hB₁, hB₁J, hB₁hj⟩, -, ⟨Z, hZ, hZh⟩, -⟩ :=
    Store.cache_invariants _ _ _ _ hR₁
  obtain ⟨-, -, -, -, hge₂, -, -⟩ := Store.cache_invariants _ _ _ _ hR₂
  have hjm₁ := ProtocolBlocks.hj_lt_hmax_of_reachable hR₁
  have hjm₂ := ProtocolBlocks.hj_lt_hmax_of_reachable hR₂
  -- the later store's top height is at least the earlier's
  have hM : st₁.hmax ≤ st₂.hmax := by
    by_contra hlt
    push Not at hlt
    have hZ₂ := hrelay Z hZ (by omega)
    have h := hge₂ Z hZ₂
    rw [← hσ hZ hZ₂] at h
    omega
  -- and so is its justified height
  have hJm : st₁.hj ≤ st₂.hj := by
    by_contra hlt
    push Not at hlt
    rcases ProtocolBlocks.J_self_entry hR₁ with ⟨-, h0⟩ | ⟨hJh, -⟩
    · omega
    have hJ₂ := hrelay _ hJ₁ (by omega)
    have hB₁lt := ProtocolBlocks.hj_lt_h hR₁ hB₁
    have hB₂ := hrelay _ hB₁ (by omega)
    have hFJ : st₂.Anc st₂.F st₁.J := ProtocolBlocks.anc_of_anc_universe hR₂ hU hsub₂
      ((ProtocolBlocks.F_anc_of_hj_lt_of_safe hR₂ hR₁ hU hsub₂ hsub₁ hV hs₂₁ hJ₁
        (by omega)).mono hsub₁) hJ₂
    have h := (ProtocolBlocks.jMax_iff st₂).mp (ProtocolBlocks.jMax_of_reachable hR₂) B₁ hB₂
      st₁.J hJ₂ (by rw [← hσ hB₁ hB₂, hB₁J]) hFJ
    rw [← hσ hB₁ hB₂] at h
    omega
  refine ⟨hX₁, hFX, ?_⟩
  rw [Store.isViable_iff] at hv ⊢
  rw [← hσ hX₁ hX₂] at hv
  by_cases hm : st₁.hmax ≤ (st₁.σ X.root).h
  · exact Or.inl hm
  have hmeq : st₁.hmax = st₂.hmax := by omega
  refine Or.inr ⟨by omega, ?_⟩
  by_cases hj : st₁.hj + 1 < st₁.hmax
  · exact Or.inl hj
  right
  have hjeq : st₁.hj = st₂.hj := by omega
  have hJ : st₁.J = st₂.J :=
    ProtocolBlocks.J_eq_of_cache_hj_eq_of_safe hR₁ hR₂ hU hsub₁ hsub₂ hV hs₁₂ hjeq
  rcases hv with hv | ⟨-, hv | hv⟩
  · omega
  · omega
  · rw [hJ]
    exact ProtocolBlocks.anc_of_anc_universe hR₁ hU hsub₁ (hv.mono hsub₂) hX₁

end Stores

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- A block of a node's store equals its erasure: the store holds the retained AC headers. -/
private theorem erase_of_tree {y : V} {i : Nat} {X : Beacon (Fintype.card V)}
    (hX : X ∈ (Reads.atCut r y i).node.fg.tree) : eraseBlock X = X := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ((Family.store_header_retained r y i X).mp hX)
  have h := ((Family.headers_iff _).mp (Family.headers_atCut r y i) e he).2.1
  obtain ⟨⟨_, _, _, _, _, _, ⟨_, _, _, ev⟩⟩, _⟩ := e
  change ev = [] at h
  subst h
  rfl

/-- **Shared viability at a deadline cast** (item 5a of the deadline replay inputs). At an
honest deadline cast `q` of the slot `k + 1` of an honest proposal `B`, a block of the
proposer's frame viable in the caster's frame is viable in the proposer's: every block of the
proposer's store above the caster's justified height extends the caster's finalized block
(FG safety) and is relayed to the caster before the cast (`netService_block_of_valid`), so
`isViable_of_relay` applies to the two stores. -/
theorem sharedViable_of_cast {g : Time} (hH : HealthyRun r g) {i k : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hk : B.slot = k + 1)
    (hgB : max g 0 + 4 * r.1.ΔAC ≤ slotStart r B.slot)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key B.proposer) i)
    (hpk : p.kind = .proposer)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hh : q.emittedHead = some h)
    (ht : q.time = slotStart r B.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time) :
    ∀ X ∈ p.frame.tree, X.slot ≤ k → X ∈ q.frame.viableHeads → X ∈ p.frame.viableHeads := by
  classical
  intro X hXp _ hXq
  obtain ⟨hclean, ⟨avail, hadm⟩, hHl⟩ := hH
  have hv := hclean.1
  have hnc := hclean.2
  have hcoh : Coherent (HonestBlocks r) := FGProjection.RunCuts.held_coherent r hv hnc
    fun _ ⟨y', i', _, _, _, _, _, h'⟩ => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨y', i', h'⟩
  set v := r.2.key B.proposer with hvdef
  set P := (Reads.atCut r v i).node.fg with hPdef
  -- the proposer's frame is the erased frame of its store at the proposal's cut
  have hpf : p.frame = eraseFrame P.toFrame := by
    obtain ⟨-, hfr, -, -, -, -⟩ := proposed_read_walk r hk hB.1 hp hpk
    rw [hfr]
    change eraseFrame (proposalRead ep r i v (slotStart r (k + 1))).node.fg.toFrame = _
    rw [proposalRead_fg_eq_atCut r v i k]
  -- the caster's frame is the erased frame of its call store
  obtain ⟨c, e, ℓ, hce, -, -, hqf⟩ := cast_call_store hv hq hh
  set S := fgBeforeCall r y j c with hSdef
  have hcl : c < (eventLog r y j).length := (List.getElem?_eq_some_iff.mp hce).1
  have hcall : IsCall r y j := isCall_of_log_index hcl
  have hjl : j < r.2.events.length := hcall.1
  have hev := hB.1.1
  have hti : evtTime r i = 4 * r.1.ΔAC * (B.slot : Int) := evtTime_of_getElem hev
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hvh : r.2.point.HonestAt v (evtTime r i) := honestAt_of_le (by
    rw [hti]; change _ ≤ 4 * r.1.ΔAC * (B.slot : Int) + r.1.ΔAC; linarith [r.1.ΔAC_pos]) hB.2
  obtain ⟨ev, hevj, hevt⟩ := cast_event r hv hq hh
  have htq : evtTime r j = q.time := (evtTime_of_getElem hevj).trans hevt
  have hyj : r.2.point.HonestAt y (evtTime r j) := htq ▸ hy
  have hSsub : S.tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv hjl hyj
  have hPsub : P.tree ⊆ HonestBlocks r := fun _ hX =>
    ⟨v, i, evtTime r i, hil.le, evtTime_nonneg hv i,
      fun k' hk' => evtTime_mono hv hk'.le hil, hvh, hX⟩
  have hrP := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)).1
  have hrS := reachable_fgBeforeCall (r := r) y j c
  set L := (Reads.atCut r y j).node.fg with hLdef
  have hrL := reachable_atCut (r := r) y j
  have hLsub : L.tree ⊆ HonestBlocks r := fun _ hX =>
    hSsub ((fgBeforeCall_tree_bounds (r := r) y j c).1 hX)
  -- FG safety among honest blocks
  have hV := horizon_faults_below_intersection hHl.2.1.1
  have hsafe : ∀ a b, (∃ Y ∈ HonestBlocks r, a ∈ Y.fgPayload) →
      (∃ Y ∈ HonestBlocks r, b ∈ Y.fgPayload) →
      a.val ∈ {k | r.2.point.HonestAt (r.2.key k) r.2.horizon} → ¬ FG.slashable a b :=
    fun _ _ ha hb hk => FGProjection.RunCuts.held_atts_not_slashable r hv
      (S := HonestBlocks r) (fun _ hZ => by
        obtain ⟨y', i', _, _, _, _, _, h'⟩ := hZ
        exact FGProjection.RunCuts.mem_heldBlocks.mpr ⟨y', i', h'⟩) ha hb hk
  -- relay: a proposer block above the caster's justified height is in the call store
  have hrelay : ∀ Y ∈ P.tree, S.hj < (P.σ Y.root).h → Y ∈ S.tree := by
    intro Y hY hYh
    have hLj := (hj_bounds_fgBeforeCall (r := r) y j c).1
    have hAnc : Goldilocks.Anc (HonestBlocks r) L.F Y :=
      (ProtocolBlocks.F_anc_of_hj_lt_of_safe hrL hrP hcoh hLsub hPsub hV
        (fun a b ⟨Z, hZ, ha⟩ ⟨Z', hZ', hb⟩ => hsafe a b ⟨Z, hLsub hZ, ha⟩ ⟨Z', hPsub hZ', hb⟩)
        hY (lt_of_le_of_lt hLj hYh)).mono hPsub
    apply (fgBeforeCall_tree_bounds (r := r) y j c).1
    rcases Family.tree_first v hY with h0 | ⟨e, he, h1, h2⟩
    · have h0' : (Reads.atCut r y 0).node.fg.blocks Y.root = some Y := h0
      exact Family.fg_blocks_mono hv y (Nat.zero_le j) h0'
    · have hacc := (Family.new_block hv v h1 h2).1
      have hzh : evtTime r j ≤ r.2.horizon := by
        rw [evtTime_of_getElem hevj]; exact (hv.in_horizon _ (List.mem_of_getElem? hevj)).2
      have hτ0 := evtTime_nonneg hv e
      have hga : max g 0 ≤ max (evtTime r e) g :=
        max_le (le_max_right _ _) (hτ0.trans (le_max_left _ _))
      have hei := evtTime_mono hv he.le hil
      have hdl : deadline r y j (max (evtTime r e) g) r.1.ΔAC ≤ evtTime r j := by
        rw [deadline_eq_of_healthy hv hHl y j hga, htq, ht]
        change max g 0 + 4 * r.1.ΔAC ≤ 4 * r.1.ΔAC * (B.slot : Int) at hgB
        change _ ≤ 4 * r.1.ΔAC * (B.slot : Int) + r.1.ΔAC
        rw [hti] at hei
        rcases le_total (evtTime r e) g with h3 | h3
        · rw [max_eq_right h3]; linarith [le_max_left g 0, r.1.ΔAC_pos]
        · rw [max_eq_left h3]; linarith [r.1.ΔAC_pos]
      obtain ⟨k'', hk''j, hacc', hlt'⟩ := netService_block_of_valid hv hnc hadm hHl hzh
        v e Y (honestAt_of_le hei hvh) (Or.inl hacc) y j hyj hcall le_rfl hdl hAnc
      have hk''lt : k'' < j := lt_of_evtTime_lt hv (lt_of_le_of_lt hk''j hjl) (by
        rw [deadline_eq_of_healthy hv hHl y k'' hga] at hlt'
        rw [deadline_eq_of_healthy hv hHl y j hga] at hdl
        linarith)
      exact store_tree_mono_le hk''lt hjl.le (Family.accept_tree hv hacc')
  -- transfer through the stores
  rw [hpf] at hXp ⊢
  rw [hqf] at hXq
  obtain ⟨X0, hX0, rfl⟩ := hXp
  obtain ⟨X1, hX1, hX1e⟩ := hXq
  have hX0P := hX0.1
  have hX1S := hX1.1
  have hX1P : X1 = X0 :=
    ((erase_of_tree ((fgBeforeCall_tree_bounds (r := r) y j c).2 hX1S)).symm.trans hX1e).trans
      (erase_of_tree hX0P)
  subst hX1P
  exact ⟨X1, isViable_of_relay hrP hrS hcoh hPsub hSsub hV hsafe hrelay hX0 hX1, rfl⟩

end Consensus.EpbsGoldilocks

end
