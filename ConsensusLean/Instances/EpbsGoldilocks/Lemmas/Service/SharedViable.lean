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
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ProposalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint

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

/-- **The parent of an honestly targeted top block is a viable head.** With fewer than `q`
faulty validators, if every honest attestation of a held block above height `H` names a block
comparable with `Q`, no held descendant of `Q` has a later slot than `Q`, and `Q`'s parent `R`
is held above the finalized tip at height at least `H + 1`, then `R` is a viable head. The top
height's entry is honestly targeted, so on `Q`'s line; it is not `Q` (a block of the top height
would descend from `Q`), so `h_max ≤ h(R) + 1`; a justification at `h(R)` is honestly targeted,
and it is not `Q` (`Q` would be the entry of `R`'s height), so it is below `R`. -/
theorem parent_mem_viableHeads_of_line {st : Store P ACP} (hr : st.Reachable acp₀)
    {Hs : Set (Fin P.n)} (hq : Hsᶜ.ncard < P.fg.q) (H : Nat) {Q R : NodeBlock P ACP}
    (hT : ∀ Y ∈ st.tree, ∀ a ∈ Y.fgPayload, a.val ∈ Hs → H < a.h →
      ∀ E ∈ st.tree, E.root = a.T → st.Anc E Q ∨ st.Anc Q E)
    (hR : R ∈ st.tree) (hQ : Q ∈ st.tree) (hpar : Q.parent = some R.root)
    (hF : st.Anc st.F R) (hh : H + 1 ≤ (st.σ R.root).h)
    (hslot : ∀ Y ∈ st.tree, st.Anc Q Y → Y.slot ≤ Q.slot) : R ∈ st.toFrame.viableHeads := by
  have hcoh := (Store.accepted_tree P ACP acp₀ _ hr).2.1
  have hRQ : ParentIn st.tree R Q := ⟨hR, hQ, hpar⟩
  have hRQs : R.slot < Q.slot := hcoh.2 R hR Q hQ hpar
  obtain ⟨-, hJt, -, -, -, ⟨X, hX, hXh⟩, -⟩ := Store.cache_invariants _ _ _ _ hr
  -- nothing held descends strictly from `Q`
  have hnoDesc {Y : NodeBlock P ACP} (hY : Y ∈ st.tree) (h : st.Anc Q Y) : Y = Q := by
    by_contra hne
    have := (Goldilocks.Anc.slot_le hcoh h).2 (Ne.symm hne)
    have := hslot Y hY h
    omega
  -- a block on `Q`'s line is `Q` or below `R`
  have hline {E : NodeBlock P ACP} (hE : E ∈ st.tree) (h : st.Anc E Q ∨ st.Anc Q E) :
      E = Q ∨ st.Anc E R := by
    rcases h with h | h
    · rcases h.cases_tail with he | ⟨Z, hEZ, hZQ⟩
      · exact Or.inl he.symm
      · obtain rfl : Z = R := hcoh.1 hZQ.1 hR (Option.some.inj (hZQ.2.2.symm.trans hpar))
        exact Or.inr hEZ
    · exact Or.inl (hnoDesc hE h)
  have hRQh := Goldilocks.Healing.h_le_of_store_anc hr (Relation.ReflTransGen.single hRQ)
  -- the top height is at most one above `R`'s
  have hmax : st.hmax ≤ (st.σ R.root).h + 1 := by
    by_contra hn
    push Not at hn
    obtain ⟨Z, -, hZX, hZh, Y, hY, a, ha, haH, hah, haT⟩ :=
      ProtocolBlocks.entry_att_of_lt hr hq hX (st.hmax - 1) (by omega) (by omega)
    obtain ⟨E, hE, hEX, hEh, hET⟩ :=
      Store.entry_at_height P ACP hr hX (h := st.hmax - 1) (by omega) (by omega)
    have hZT : (st.σ Z.root).Th = E.root := by
      rcases Goldilocks.Anc.total hcoh hZX hEX with h | h
      · exact (Goldilocks.Healing.Th_eq_of_anc hr h (hZh.trans hEh.symm).symm).symm.trans hET
      · exact (Goldilocks.Healing.Th_eq_of_anc hr h (hZh.trans hEh.symm)).trans hET
    rcases hline hE (hT Y hY a ha haH (by omega) E hE (hZT ▸ haT).symm) with rfl | hER
    · have := hnoDesc hX hEX
      subst this
      omega
    · have := Goldilocks.Healing.h_le_of_store_anc hr hER
      omega
  refine ⟨hR, hF, ?_⟩
  rw [Store.isViable_iff]
  by_cases hm : st.hmax ≤ (st.σ R.root).h
  · exact Or.inl hm
  have hjm := ProtocolBlocks.hj_lt_hmax_of_reachable hr
  refine Or.inr ⟨by omega, ?_⟩
  by_cases hj : st.hj + 1 < st.hmax
  · exact Or.inl hj
  right
  -- the justification is at `R`'s height, honestly targeted, and not `Q`
  obtain ⟨Y, hY, a, ha, haH, haHa, haT⟩ := ProtocolBlocks.J_honest_att hr hq (H := H) (by omega)
  rcases hline hJt (hT Y hY a ha haH haHa st.J hJt haT.symm) with hJQ | hJR
  · exfalso
    rcases ProtocolBlocks.J_self_entry hr with ⟨-, h0⟩ | ⟨hJh, hJT⟩
    · omega
    rw [hJQ] at hJh hJT
    obtain ⟨E, hE, hER, hEh, hET⟩ :=
      Store.entry_at_height P ACP hr hR (h := (st.σ R.root).h) (by omega) le_rfl
    have h1 := Goldilocks.Healing.Th_eq_of_anc hr (Relation.ReflTransGen.single hRQ) (by omega)
    have h2 := Goldilocks.Healing.Th_eq_of_anc hr hER hEh.symm
    obtain rfl : E = Q := hcoh.1 hE hQ (by rw [← hET, ← h2, ← h1, hJT])
    have := (Goldilocks.Anc.slot_le hcoh hER).1
    omega
  · exact hJR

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

/-- **The proposal's parent is a viable head of the deadline caster's frame** (item 5b of the
deadline replay inputs). At an honest deadline cast `q` of the slot of a proposal `B` in the
caster's frame, if every honest attestation above height `H` in a block the caster holds after
the cast names a block comparable with `B`, then `B`'s parent `R`, held at height at least
`H + 1`, is a viable head (`parent_mem_viableHeads_of_line`; the frame holds no later slot). -/
theorem parentViable_of_cast {g : Time} (hH : HealthyRun r g) {B : Beacon (Fintype.card V)}
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hh : q.emittedHead = some h) (hs : h.slot = B.slot)
    (hy : r.2.point.HonestAt y q.time) (hBq : B ∈ q.frame.tree) (H : Nat)
    (hT : ∀ Y ∈ (Reads.atCut r y (j + 1)).node.fg.tree, ∀ a ∈ Y.fgPayload,
      r.2.point.HonestAt (r.2.key a.val) r.2.horizon → H < a.h →
      ∀ E ∈ (Reads.atCut r y (j + 1)).node.fg.tree, E.root = a.T →
        Goldilocks.Anc (HonestBlocks r) E B ∨ Goldilocks.Anc (HonestBlocks r) B E) :
    ∀ R ∈ q.frame.tree, B.parent = some R.root →
      H + 1 ≤ ((Reads.atCut r y (j + 1)).node.fg.σ R.root).h → R ∈ q.frame.viableHeads := by
  intro R hRq hpar hRh
  obtain ⟨hclean, -, hHl⟩ := hH
  have hv := hclean.1
  have hcoh : Coherent (HonestBlocks r) := FGProjection.RunCuts.held_coherent r hv hclean.2
    fun _ ⟨y', i', _, _, _, _, _, h'⟩ => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨y', i', h'⟩
  obtain ⟨c, e, ℓ, hce, -, -, hqf⟩ := cast_call_store hv hq hh
  set S := fgBeforeCall r y j c with hSdef
  set U := (Reads.atCut r y (j + 1)).node.fg with hUdef
  have hcl : c < (eventLog r y j).length := (List.getElem?_eq_some_iff.mp hce).1
  have hjl : j < r.2.events.length := (isCall_of_log_index hcl).1
  obtain ⟨ev, hevj, hevt⟩ := cast_event r hv hq hh
  have htq : evtTime r j = q.time := (evtTime_of_getElem hevj).trans hevt
  have hyj : r.2.point.HonestAt y (evtTime r j) := htq ▸ hy
  have hSU : S.tree ⊆ U.tree := (fgBeforeCall_tree_bounds (r := r) y j c).2
  have hSsub : S.tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv hjl hyj
  have hUsub : U.tree ⊆ HonestBlocks r := fun _ hX =>
    ⟨y, j + 1, evtTime r j, hjl, evtTime_nonneg hv j,
      fun k' hk' => evtTime_mono hv (Nat.lt_succ_iff.mp hk') hjl, hyj, hX⟩
  have hrS := reachable_fgBeforeCall (r := r) y j c
  have hrU := reachable_atCut (r := r) y (j + 1)
  have hV := horizon_faults_below_intersection hHl.2.1.1
  rw [hqf] at hRq hBq ⊢
  obtain ⟨R0, hR0, hR0e⟩ := hRq
  obtain ⟨B0, hB0, hB0e⟩ := hBq
  obtain rfl : R0 = R := (erase_of_tree (hSU hR0.1)).symm.trans hR0e
  obtain rfl : B0 = B := (erase_of_tree (hSU hB0.1)).symm.trans hB0e
  refine ⟨R0, parent_mem_viableHeads_of_line hrS (Hs := {k | r.2.point.HonestAt (r.2.key k)
    r.2.horizon}) (lt_of_lt_of_le hV (by change _ ≤ (2 * Fintype.card V + 2) / 3; omega)) H
    (fun Y hY a ha haH haHa E hE haT => ?_) hR0.1 hB0.1 hpar hR0.2 ?_ ?_,
    erase_of_tree (hSU hR0.1)⟩
  · rcases hT Y (hSU hY) a ha haH haHa E (hSU hE) haT with hEB | hBE
    · exact Or.inl (ProtocolBlocks.anc_of_anc_universe hrS hcoh hSsub hEB hB0.1)
    · exact Or.inr (ProtocolBlocks.anc_of_anc_universe hrS hcoh hSsub hBE hE)
  · rwa [ProtocolBlocks.σ_eq_of_mem hrS hrU hcoh.1 hSsub hUsub hR0.1 (hSU hR0.1)]
  · intro Y hY hBY
    have hYq : Y ∈ q.frame.tree := by
      rw [hqf]
      exact ⟨Y, ⟨hY, hB0.2.trans hBY⟩, erase_of_tree (hSU hY)⟩
    exact (cast_frame_slot_le hv hq hh Y hYq).trans_eq hs

/-- **Honest high attestations at a store name blocks comparable with `B`, given the source
locks' lines.** An honest attestation above `H` held at cut `j + 1` was released at an event
`k < j` (`held_att_released_before`) and is sourced by a lock of `Q` held at `k + 1`
(`AttSourcedByLock`; in a drained run `attSourcedByLock_of_drained` with the high joint locks and
`H = resetHeight g`); when every such lock's target is root-comparable with `B`, its target is
comparable with `B` (`close_signed_target_comparable`). -/
theorem attTargets_comparable_of_lockLines [Nonempty V] (hclean : CleanRun r)
    {Q : Lock → Nat → Prop} {H : Nat} (hA : AttSourcedByLock r Q H)
    {B : Beacon (Fintype.card V)} (hB : B ∈ HonestBlocks r) {y : V} {j : Nat}
    (hU : (Reads.atCut r y (j + 1)).node.fg.tree ⊆ HonestBlocks r)
    (hlines : ∀ k < j, ∀ l, Q l (k + 1) → RootsComparable r l.target.root B.root) :
    ∀ Y ∈ (Reads.atCut r y (j + 1)).node.fg.tree, ∀ a ∈ Y.fgPayload,
      r.2.point.HonestAt (r.2.key a.val) r.2.horizon → H < a.h →
      ∀ E ∈ (Reads.atCut r y (j + 1)).node.fg.tree, E.root = a.T →
        Goldilocks.Anc (HonestBlocks r) E B ∨ Goldilocks.Anc (HonestBlocks r) B E := by
  intro Y hY a ha hk hah E hE hEr
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ‹Nonempty V›
  obtain ⟨k, hkj, t, o, hs, ho, hm⟩ := held_att_released_before hclean.1 hn hY ha hk
  rcases close_signed_target_comparable hclean hA hB hs ho hk hm hah
    (hlines k hkj) E (hU hE) hEr with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- **Item 5b from the source locks' lines**: `parentViable_of_cast` with its attestation premise
from `attTargets_comparable_of_lockLines`. In a drained run take `Q` the high joint locks and
`H = resetHeight g` (`attSourcedByLock_of_drained`). -/
theorem parentViable_of_cast_lockLines [Nonempty V] {g : Time} (hH : HealthyRun r g)
    {Q : Lock → Nat → Prop} {H : Nat} (hA : AttSourcedByLock r Q H)
    {B : Beacon (Fintype.card V)} (hBH : B ∈ HonestBlocks r)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hh : q.emittedHead = some h) (hs : h.slot = B.slot)
    (hy : r.2.point.HonestAt y q.time) (hBq : B ∈ q.frame.tree)
    (hlines : ∀ k < j, ∀ l, Q l (k + 1) → RootsComparable r l.target.root B.root) :
    ∀ R ∈ q.frame.tree, B.parent = some R.root →
      H + 1 ≤ ((Reads.atCut r y (j + 1)).node.fg.σ R.root).h → R ∈ q.frame.viableHeads := by
  have hv := hH.1.1
  obtain ⟨ev, hevj, hevt⟩ := cast_event r hv hq hh
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hevj).1
  have hyj : r.2.point.HonestAt y (evtTime r j) := (evtTime_of_getElem hevj).trans hevt ▸ hy
  have hU : (Reads.atCut r y (j + 1)).node.fg.tree ⊆ HonestBlocks r := fun _ hX =>
    ⟨y, j + 1, evtTime r j, hjl, evtTime_nonneg hv j,
      fun k' hk' => evtTime_mono hv (Nat.lt_succ_iff.mp hk') hjl, hyj, hX⟩
  exact parentViable_of_cast hH hq hh hs hy hBq H
    (attTargets_comparable_of_lockLines hH.1 hA hBH hU hlines)

/-- **Named input: the parent of a post-drain honest proposal is high.** For an honest proposal
`B` of a slot after `u`, served through its first delay, its honest parent `R` has height above
the reset height in every honest store holding it. -/
def ProposalParentHigh (r : (epbsSystem ep V).Run) (g : Time) (u : Nat) (z : Time) : Prop :=
  ∀ i B, HonestProposal r i B → u + 1 ≤ B.slot → slotStart r B.slot + r.1.ΔAC ≤ z →
    ∀ R ∈ HonestBlocks r, B.parent = some R.root →
    ∀ v k, R ∈ (Reads.atCut r v k).node.fg.tree →
      resetHeight r g + 1 ≤ ((Reads.atCut r v k).node.fg.σ R.root).h

theorem proposalParentHigh_iff {g : Time} {u : Nat} {z : Time} :
    ProposalParentHigh r g u z ↔ ∀ i B, HonestProposal r i B → u + 1 ≤ B.slot →
      slotStart r B.slot + r.1.ΔAC ≤ z → ∀ R ∈ HonestBlocks r, B.parent = some R.root →
      ∀ v k, R ∈ (Reads.atCut r v k).node.fg.tree →
        resetHeight r g + 1 ≤ ((Reads.atCut r v k).node.fg.σ R.root).h := Iff.rfl

/-- **Item 5b at a post-drain deadline cast**: `parentViable_of_cast_lockLines` with
`H = resetHeight g` and the parent's height from `ProposalParentHigh`. -/
theorem parentViable_of_cast_parentHigh [Nonempty V] {g : Time} (hH : HealthyRun r g)
    {Q : Lock → Nat → Prop} (hA : AttSourcedByLock r Q (resetHeight r g)) {u : Nat} {z : Time}
    (hPH : ProposalParentHigh r g u z) {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : HonestProposal r i B) (hBH : B ∈ HonestBlocks r) (hu : u + 1 ≤ B.slot)
    (hz : slotStart r B.slot + r.1.ΔAC ≤ z)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hh : q.emittedHead = some h) (hs : h.slot = B.slot)
    (hy : r.2.point.HonestAt y q.time) (hBq : B ∈ q.frame.tree)
    (hlines : ∀ k < j, ∀ l, Q l (k + 1) → RootsComparable r l.target.root B.root) :
    ∀ R ∈ q.frame.tree, B.parent = some R.root → R ∈ q.frame.viableHeads := by
  intro R hRq hpar
  have hv := hH.1.1
  obtain ⟨ev, hevj, hevt⟩ := cast_event r hv hq hh
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hevj).1
  have hcut : r.2.cutTime (j + 1) = q.time := by
    simpa only [Model.Run.cutTime, hevj] using hevt
  obtain ⟨R0, hR0, rfl⟩ := (tally_frame_retained r.2 hv y j hjl q hq).2 hRq
  rw [erase_of_tree hR0] at hRq hpar ⊢
  exact parentViable_of_cast_lockLines hH hA hBH hq hh hs hy hBq hlines R0 hRq hpar
    (hPH i B hB hu hz R0 (store_subset_honestBlocks hv hjl (hcut ▸ hy) hR0) hpar y (j + 1) hR0)

/-- **A block above a high honest block is high in every honest store holding it.** If `A` is an
honest block at a root held above height `H` at some honest cut (`HighAt`) and `A` is below `R`
among the honest blocks, `R` has height at least `H + 1` in an honest store holding it (chain
states agree across honest stores, and heights grow along ancestry). -/
theorem height_of_highAnchor (hclean : CleanRun r) {H : Nat} {y : V} {m : Nat}
    (hm : m ≤ r.2.events.length) (hy : r.2.point.HonestAt y (r.2.cutTime m))
    {A R : Beacon (Fintype.card V)} (hA : A ∈ HonestBlocks r) (hH : HighAt r H A.root)
    (hAR : Goldilocks.Anc (HonestBlocks r) A R) (hR : R ∈ (Reads.atCut r y m).node.fg.tree) :
    H + 1 ≤ ((Reads.atCut r y m).node.fg.σ R.root).h := by
  have hv := hclean.1
  have hcoh : Coherent (HonestBlocks r) := FGProjection.RunCuts.held_coherent r hv hclean.2
    fun _ ⟨y', i', _, _, _, _, _, h'⟩ => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨y', i', h'⟩
  obtain ⟨x, i, hi, hx, X, hX, hXr, hXh⟩ := highAt_iff.mp hH
  have hXsub := store_subset_honestBlocks hv hi hx
  have hUsub := store_subset_honestBlocks hv hm hy
  obtain rfl : X = A := hcoh.1 (hXsub hX) hA hXr
  have hrU := reachable_atCut (r := r) y m
  have hrX := reachable_atCut (r := r) x i
  have hARU := ProtocolBlocks.anc_of_anc_universe hrU hcoh hUsub hAR hR
  have hAU : X ∈ (Reads.atCut r y m).node.fg.tree := by
    rcases Relation.ReflTransGen.cases_head hARU with h | ⟨Z, hXZ, -⟩
    · exact h ▸ hR
    · exact hXZ.1
  have hσ := ProtocolBlocks.σ_eq_of_mem hrX hrU hcoh.1 hXsub hUsub hX hAU
  have hle := Goldilocks.Healing.h_le_of_store_anc hrU hARU
  rw [hσ] at hXh
  omega

/-- **Item 5b from the source locks' lines and a high anchor below the parent**:
`parentViable_of_cast_lockLines` with the parent's height from `height_of_highAnchor`. -/
theorem parentViable_of_cast_highAnchor [Nonempty V] {g : Time} (hH : HealthyRun r g)
    {Q : Lock → Nat → Prop} {H : Nat} (hA : AttSourcedByLock r Q H)
    {B : Beacon (Fintype.card V)} (hBH : B ∈ HonestBlocks r)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hh : q.emittedHead = some h) (hs : h.slot = B.slot)
    (hy : r.2.point.HonestAt y q.time) (hBq : B ∈ q.frame.tree)
    (hlines : ∀ k < j, ∀ l, Q l (k + 1) → RootsComparable r l.target.root B.root) :
    ∀ R ∈ q.frame.tree, B.parent = some R.root →
      (∃ A ∈ HonestBlocks r, HighAt r H A.root ∧ Goldilocks.Anc (HonestBlocks r) A R) →
        R ∈ q.frame.viableHeads := by
  intro R hRq hpar ⟨A, hAH, hAh, hAR⟩
  have hv := hH.1.1
  obtain ⟨ev, hevj, hevt⟩ := cast_event r hv hq hh
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hevj).1
  have hcut : r.2.cutTime (j + 1) = q.time := by
    simpa only [Model.Run.cutTime, hevj] using hevt
  obtain ⟨R0, hR0, rfl⟩ := (tally_frame_retained r.2 hv y j hjl q hq).2 hRq
  rw [erase_of_tree hR0] at hRq hpar hAR ⊢
  exact parentViable_of_cast_lockLines hH hA hBH hq hh hs hy hBq hlines R0 hRq hpar
    (height_of_highAnchor hH.1 hjl (hcut ▸ hy) hAH hAh hAR hR0)

/-- **Item 5b in a frame window**: the proposal's parent is a viable head of an honest deadline
cast's frame when both the proposal and the cast are in a `FrameWindow`. The parent is the
proposer's walk head, viable in the proposer's store (`proposal_read_walk_parent_viable`), and
viability of a block of both stores transfers across the window
(`isViable_transfer_of_frameWindow`). -/
theorem parentViable_of_cast_frameWindow (hclean : CleanRun r) {lo hi : Time} {M : Nat}
    {top : Prop} {J : Beacon (Fintype.card V)} (hW : FrameWindow r lo hi M top J) {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B) (hs : 0 < B.slot)
    (hfault : (r.2.point.faultyAt (evtTime r i)).card <
      2 * (Family.params (Reads.atCut r (r.2.key B.proposer) i)).toParams.fg.q - Fintype.card V)
    (hvy : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i))
    (hil : lo ≤ evtTime r i) (hih : evtTime r i ≤ hi)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hh : q.emittedHead = some h)
    (hy : r.2.point.HonestAt y q.time) (hjl : lo ≤ q.time) (hjh : q.time ≤ hi) :
    ∀ R ∈ q.frame.tree, B.parent = some R.root → R ∈ q.frame.viableHeads := by
  intro R hRq hpar
  have hv := hclean.1
  have hcoh : Coherent (HonestBlocks r) := FGProjection.RunCuts.held_coherent r hv hclean.2
    fun _ ⟨y', i', _, _, _, _, _, h'⟩ => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨y', i', h'⟩
  set v := r.2.key B.proposer with hvdef
  obtain ⟨k, hk⟩ : ∃ k, B.slot = k + 1 := ⟨B.slot - 1, by omega⟩
  obtain ⟨-, -, p, hp, hpk, -⟩ := proposed_parent_status r hB hs
  obtain ⟨-, -, -, -, hparW, -⟩ := proposed_read_walk r hk hB hp hpk
  have hV := proposal_read_walk_parent_viable hclean hB hs hfault
  have hst : slotStart r B.slot = 4 * r.1.ΔAC * ((k + 1 : Nat) : Int) := by
    change 4 * r.1.ΔAC * (B.slot : Int) = _
    rw [hk]
  dsimp only at hV
  rw [hst] at hV
  -- the walk head in the proposer's store
  have hfg := proposalRead_fg_eq_atCut r v i k
  obtain ⟨W0, hW0, hW0e⟩ := hV
  change W0 ∈ (proposalRead ep r i v (slotStart r (k + 1))).node.fg.toFrame.viableHeads at hW0
  rw [hfg] at hW0
  have hil' : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hB.1).1
  have hW0e' : eraseBlock W0 = W0 := erase_of_tree hW0.1
  rw [hW0e'] at hW0e
  -- the cast's store
  obtain ⟨c, e, ℓ, hce, -, -, hqf⟩ := cast_call_store hv hq hh
  have hcl : c < (eventLog r y j).length := (List.getElem?_eq_some_iff.mp hce).1
  have hjl' : j < r.2.events.length := (isCall_of_log_index hcl).1
  obtain ⟨ev, hevj, hevt⟩ := cast_event r hv hq hh
  have htq : evtTime r j = q.time := (evtTime_of_getElem hevj).trans hevt
  have hyj : r.2.point.HonestAt y (evtTime r j) := htq ▸ hy
  have hSU : (fgBeforeCall r y j c).tree ⊆ (Reads.atCut r y (j + 1)).node.fg.tree :=
    (fgBeforeCall_tree_bounds (r := r) y j c).2
  rw [hqf] at hRq ⊢
  obtain ⟨R0, hR0, hR0e⟩ := hRq
  obtain rfl : R0 = R := (erase_of_tree (hSU hR0.1)).symm.trans hR0e
  -- the parent is the walk head
  have hPsub : (Reads.atCut r v i).node.fg.tree ⊆ HonestBlocks r := fun _ hX =>
    ⟨v, i, evtTime r i, hil'.le, evtTime_nonneg hv i,
      fun k' hk' => evtTime_mono hv hk'.le hil', hvy, hX⟩
  have hSsub : (fgBeforeCall r y j c).tree ⊆ HonestBlocks r :=
    fgBeforeCall_honestBlocks hv hjl' hyj
  have hRW : R0 = W0 := hcoh.1 (hSsub hR0.1) (hPsub hW0.1)
    (Option.some.inj (hpar.symm.trans (hW0e ▸ hparW)))
  subst hRW
  -- transfer through the window
  have hcall := Family.tick_isCall hv hB.1
  have h0 : 0 < (eventLog r v i).length := List.length_pos_iff.mpr hcall.2
  have hV' : (fgBeforeCall r y j c).IsViable R0 :=
    isViable_transfer_of_frameWindow hW hclean (x := v) (k := i) (q := 0) h0 hcl hvy hyj hil hih
      (htq ▸ hjl) (htq ▸ hjh) hW0.1 hR0.1 hW0.2.2
  exact ⟨R0, ⟨hR0.1, hR0.2, hV'⟩, erase_of_tree (hSU hR0.1)⟩

/-- **Item 5b in a frame window, for an honest proposal with slot-based window bounds**:
`parentViable_of_cast_frameWindow` with the proposal's fault bound from Healthy's horizon bound
and the cast at `ts(B.slot) + Δ`. -/
theorem parentViable_of_cast_frameWindow_slot {g : Time} (hH : HealthyRun r g) {lo hi : Time}
    {M : Nat} {top : Prop} {J : Beacon (Fintype.card V)} (hW : FrameWindow r lo hi M top J)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hs : 0 < B.slot)
    (hlo : lo ≤ slotStart r B.slot) (hhi : slotStart r B.slot + r.1.ΔAC ≤ hi)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hh : q.emittedHead = some h)
    (ht : q.time = slotStart r B.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time) :
    ∀ R ∈ q.frame.tree, B.parent = some R.root → R ∈ q.frame.viableHeads := by
  have hv := hH.1.1
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hti : evtTime r i = slotStart r B.slot := Proposed.evtTime_eq_slotStart hB.1
  have hle : evtTime r i ≤ r.2.horizon := by
    have := hv.in_horizon _ (List.mem_of_getElem? hB.1.1)
    simpa only [evtTime, Model.Run.cutTime, hB.1.1] using this.2
  have hf := Finset.card_le_card (r.2.faultyAt_mono hle)
  have hhf := horizon_faults_below_intersection hH.2.2.2.1.1
  have heq : ({k | r.2.point.HonestAt (r.2.key k) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ =
      r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
    ext k
    simp [EnvPoint.HonestAt]
  have hrange : (↑(r.2.point.faultyAt r.2.horizon) : Set V) ⊆ Set.range r.2.key := by
    rw [r.2.key.surjective.range_eq]
    exact Set.subset_univ _
  rw [heq, Set.ncard_preimage_of_injective_subset_range r.2.key.injective hrange,
    Set.ncard_coe_finset] at hhf
  have hvy : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i) :=
    honestAt_of_le (by rw [hti]; linarith) hB.2
  exact parentViable_of_cast_frameWindow hH.1 hW hB.1 hs (hf.trans_lt hhf) hvy (hti ▸ hlo)
    (by rw [hti]; linarith) hq hh hy (by rw [ht]; linarith) (ht ▸ hhi)

end Consensus.EpbsGoldilocks

end
