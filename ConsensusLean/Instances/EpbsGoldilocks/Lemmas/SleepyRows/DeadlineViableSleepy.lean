module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSleepy
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SharedViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.RelayViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Round
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ProposalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ChildBinds
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined

/-! # Viability at a Sleepy deadline cast

At an honest HEAD cast whose earlier events are all compatible with a block `X` of the cast
frame, `X` has a viable head of the cast frame above it (`castFrame_viable_above`): fewer than an
FG quorum are faulty at the horizon of a Sleepy run, and every honest FG row names a block
comparable with `X` (`released_row_comparable`), so `ProtocolBlocks.mem_viableTree_of_line` applies
at height `0`. This is `cast_proposal_viable` for a block of the cast store itself rather than of
an earlier cut. For a proposal `B` of the cast's slot in the cast frame, a frame block above `B` is
of a later slot unless it is `B`, and no frame block is of a later slot (`cast_frame_slot_le`), so
`B` is itself a viable head (`deadline_proposal_viableHead`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

open Goldilocks in
/-- **The cast store at a Sleepy cast is on the line of a block compatible with every earlier
event**: fewer than an FG quorum are faulty at the horizon, and every honest FG row of the cast
store above height `0` names a block comparable with the block (`released_row_comparable`). -/
private theorem castStore_line (hrun : SleepyRun r) {v : V} {j : Nat}
    (hjl : j < r.2.events.length) (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {st : Goldilocks.Store (Family.params (Reads.atCut r v (j + 1))).toParams
      (Header (Fintype.card V))}
    (hhi : st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree)
    (hanc : ∀ X ∈ st.tree, ∀ Y ∈ st.tree,
      (Reads.atCut r v (j + 1)).node.fg.Anc X Y → st.Anc X Y)
    {X : Beacon (Fintype.card V)} (hX : X ∈ st.tree)
    (hP : ∀ x, EventWithin r j x → CompatibleNodes r x ⟨X.root, .pending⟩)
    (hgb : RunExtends r ⟨ep.genesisRoot, .pending⟩ ⟨X.root, .pending⟩) :
    ({x | r.2.point.HonestAt (r.2.key x) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ.ncard <
        (Family.params (Reads.atCut r v (j + 1))).toParams.fg.q ∧
      ∀ Y ∈ st.tree, ∀ a ∈ Y.fgPayload, r.2.point.HonestAt (r.2.key a.val) r.2.horizon →
        0 < a.h → ∀ E ∈ st.tree, E.root = a.T → st.Anc E X ∨ st.Anc X E := by
  have hv := hrun.1.1
  have hcut1 : HonestCut r v (j + 1) := ⟨hjl, hvh⟩
  have hR1 := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v (j + 1))).1
  have hinj1 : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root)
      (Reads.atCut r v (j + 1)).node.fg.tree := (Goldilocks.Store.accepted_tree _ _ _ _ hR1).2.1.1
  have conv : ∀ {Y Z : Beacon (Fintype.card V)}, Y ∈ st.tree → Z ∈ st.tree →
      RunExtends r ⟨Y.root, .pending⟩ ⟨Z.root, .pending⟩ → st.Anc Y Z := by
    intro Y Z hY hZ h
    have he := extends_store_of_run_valid hv hrun.1.2 hcut1 h ⟨Z, hhi hZ, rfl⟩
    obtain ⟨C, hC, hCr, hYC⟩ := anc_of_extends hinj1 (hhi hY) he
    obtain rfl : C = Z := hinj1 hC (hhi hZ) hCr
    exact hanc Y hY C hZ hYC
  refine ⟨?_, fun Y hY a ha haH _ E hE hEr => ?_⟩
  · let Hs : Set (Fin (Fintype.card V)) := {x | r.2.point.HonestAt (r.2.key x) r.2.horizon}
    have he : Hsᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
      ext x
      simp [Hs, EnvPoint.HonestAt]
    have hc : Hsᶜ.ncard = r.2.point.faultCount r.2.horizon := by
      rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective,
        Set.ncard_coe_finset]
      · rfl
      · rw [r.2.key.surjective.range_eq]
        exact Set.subset_univ _
    have h0 : 0 ≤ r.2.horizon := by
      have hlaws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
      have h1 : r.2.cutTime 0 ≤ r.2.cutTime (j + 1) := hlaws.cutTime_mono 0 (j + 1) (by omega) hjl
      have h2 : r.2.cutTime (j + 1) ≤ r.2.horizon := hlaws.cutTime_le_horizon (j + 1) hjl
      exact (show (0 : Time) ≤ r.2.cutTime 0 from le_refl 0).trans (h1.trans h2)
    have hf2 := sleepy_faults_half hrun h0
    change Hsᶜ.ncard < _
    rw [hc]
    change r.2.point.faultCount r.2.horizon < (2 * Fintype.card V + 2) / 3
    omega
  · obtain ⟨j', hj', t, o, hs, ho, hom⟩ := held_att_released_before hv
      (Fintype.card_pos_iff.mpr ⟨v⟩) (hhi hY) ha haH
    rcases nodesComparable_iff.mp (released_row_comparable hrun hP hgb (attest_locks_anchored hv)
      hs ho hom hj' haH hEr) with h | h
    · exact Or.inl (conv hE hX h)
    · exact Or.inr (conv hX hE h)

/-- **A cast-frame block compatible with every earlier event has a viable head above it.** -/
theorem castFrame_viable_above (hrun : SleepyRun r) {v : V} {j : Nat}
    (hjl : j < r.2.events.length) (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    {X : Beacon (Fintype.card V)} (hX : X ∈ q.frame.tree)
    (hP : ∀ x, EventWithin r j x → CompatibleNodes r x ⟨X.root, .pending⟩)
    (hgb : RunExtends r ⟨ep.genesisRoot, .pending⟩ ⟨X.root, .pending⟩) :
    ∃ W ∈ q.frame.tree, W ∈ q.frame.viableHeads ∧ q.frame.Anc X W := by
  obtain ⟨st, hr, -, hf, -, hhi, -, hanc, -⟩ := Family.castStore_in_cut hq ha
  rw [hf] at hX ⊢
  obtain ⟨X₀, ⟨hX₀, hFX₀⟩, rfl⟩ := hX
  obtain ⟨hq', hT⟩ := castStore_line hrun hjl hvh hhi hanc hX₀ hP hgb
  obtain ⟨-, -, W, hW, hWv, hXW⟩ := ProtocolBlocks.mem_viableTree_of_line hr hq' 0 (Pb := X₀)
    hT hX₀ hFX₀ .refl (by have := ProtocolBlocks.hj_lt_h hr hX₀; omega)
  exact ⟨eraseBlock W, ⟨W, ⟨hWv.1, hWv.2.1⟩, rfl⟩, ⟨W, hWv, rfl⟩,
    anc_erase (Φ := st.toFrame) hXW⟩

/-- **The parent of a cast-frame block compatible with every earlier event, and with no
later-slot block above it, is a viable head** (`parent_mem_viableHeads_of_line` at height `0`). -/
theorem castFrame_parent_viable (hrun : SleepyRun r) {v : V} {j : Nat}
    (hjl : j < r.2.events.length) (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    {X : Beacon (Fintype.card V)} (hX : X ∈ q.frame.tree) (hXs : a.slot ≤ X.slot)
    (hP : ∀ x, EventWithin r j x → CompatibleNodes r x ⟨X.root, .pending⟩)
    (hgb : RunExtends r ⟨ep.genesisRoot, .pending⟩ ⟨X.root, .pending⟩) :
    ∀ R ∈ q.frame.tree, X.parent = some R.root → R ∈ q.frame.viableHeads := by
  have hv := hrun.1.1
  obtain ⟨st, hr, -, hf, -, hhi, -, hanc, -⟩ := Family.castStore_in_cut hq ha
  have hslot := cast_frame_slot_le hv hq ha
  rw [hf] at hX hslot ⊢
  intro R hR hpar
  obtain ⟨X₀, ⟨hX₀, hFX₀⟩, rfl⟩ := hX
  obtain ⟨R₀, ⟨hR₀, hFR₀⟩, rfl⟩ := hR
  obtain ⟨hq', hT⟩ := castStore_line hrun hjl hvh hhi hanc hX₀ hP hgb
  refine ⟨R₀, parent_mem_viableHeads_of_line hr hq' 0 hT hR₀ hX₀ hpar hFR₀
    (by have := ProtocolBlocks.hj_lt_h hr hR₀; omega) fun Y hY hXY => ?_, rfl⟩
  exact (hslot _ ⟨Y, ⟨hY, hFX₀.trans hXY⟩, rfl⟩).trans hXs

/-- Store blocks carry no wire evidence. -/
private theorem erase_of_tree' {y : V} {i : Nat} {X : Beacon (Fintype.card V)}
    (hX : X ∈ (Reads.atCut r y i).node.fg.tree) : eraseBlock X = X := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ((Family.store_header_retained r y i X).mp hX)
  have h := ((Family.headers_iff _).mp (Family.headers_atCut r y i) e he).2.1
  obtain ⟨⟨_, _, _, _, _, _, ⟨_, _, _, ev⟩⟩, _⟩ := e
  change ev = [] at h
  subst h
  rfl

/-- Run ancestry between PENDING nodes of honest blocks is honest beacon ancestry. -/
private theorem honest_anc_of_run (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {Y Z : Beacon (Fintype.card V)}
    (hY : Y ∈ HonestBlocks r) (hZ : Z ∈ HonestBlocks r)
    (h : RunExtends r ⟨Y.root, .pending⟩ ⟨Z.root, .pending⟩) :
    Goldilocks.Anc (HonestBlocks r) Y Z := by
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  obtain ⟨G, -, hext⟩ := runExtends_iff.mp h
  obtain ⟨C, hC, hCr, hYC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G, ∅⟩) hinj hY hext
  obtain rfl : C = Z := hinj hC hZ hCr
  exact hYC

open Goldilocks in
/-- **The target of an FG row released by a horizon-honest signer is anchored**: below the
genesis node or an honest event before the release (its attest-time fast lock's target, as in
`released_row_comparable`). -/
private theorem released_target_anchored (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {w : V} {j : Nat} {t : Time} {o : (Model.protoOf (epbsFamily ep) r.1).Object}
    (hs : r.2.SendsAt w j t) (ho : o ∈ r.2.releasesAt j) {a : FG.Att (Fintype.card V)}
    (hom : o.msg = .data (.fg a)) (haH : r.2.point.HonestAt w r.2.horizon) :
    ∃ x, (x = ⟨ep.genesisRoot, .pending⟩ ∨ EventWithin r (j + 1) x) ∧
      RunExtends r ⟨a.T, .pending⟩ x := by
  obtain ⟨pre, post, hds, he, hw, l, hl, -, -, E', hE', hE'r, -, X, hX, hXr, hE'X⟩ :=
    attest_source_lock r hs ho hom
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hlaws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hct : r.2.cutTime (j + 1) = t := by simp only [Model.Run.cutTime, he]; rfl
  have hth : t ≤ r.2.horizon := by
    have h : r.2.cutTime (j + 1) ≤ r.2.horizon := hlaws.cutTime_le_horizon (j + 1) hjl
    rwa [hct] at h
  have hwt : r.2.point.HonestAt w t :=
    fun hf => haH (r.2.point.faultyAt_mono hth hf)
  have hcut : HonestCut r w (j + 1) := ⟨hjl, by rw [hct]; exact hwt⟩
  have hsub : (Family.tickPre r w j t pre).1.st.node.fg.tree ⊆ HonestBlocks r :=
    fun _ h => honestBlocks_of_cut hv hcut (tickPre_store_sub hv he hw hds h)
  have hEl : RunExtends r ⟨E'.root, .pending⟩ l.target := by
    have h := runExtends_pending_of_anc
      (honestChildBinds_iff.mpr (honestChildBinds_of_run hv hnc)) (hsub hE')
      (Goldilocks.Anc.mono hsub hE'X) l.target.status
    rwa [hXr] at h
  rw [← hE'r]
  rcases attest_locks_anchored hv _ j t pre post he hw hds hwt l hl with hg | ⟨x, hx, hlx⟩
  · exact ⟨_, Or.inl rfl, hg ▸ hEl⟩
  · exact ⟨x, Or.inr hx, runExtends_trans hEl hlx⟩

open Goldilocks in
/-- **Old viable heads at a Sleepy deadline cast** (the first conjunct of `DeadlineViable`): a
block of the proposer's frame that is a viable head of the caster's frame is a viable head of the
proposer's. The proposer's blocks above the caster's finalized tip reach the caster's call store
before the deadline (`ACServiceBefore.relay`; the caster has not restarted since the previous
slot), and honest FG targets are anchored below agreeing events (`released_target_anchored`,
`EventSafety`), so `ProtocolBlocks.isViable_of_relay_targets` applies without FG safety. -/
theorem deadline_sharedViable_sleepy (hrun : SleepyRun r) (hsvc : ACServiceBefore r r.2.horizon)
    (hsafe : ∀ i x y, i ≤ r.2.events.length →
      EventWithin r i x → EventWithin r i y → CompatibleNodes r x y)
    {i k : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B) (hk : B.slot = k + 1)
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC))
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key B.proposer) i)
    (hpk : p.kind = .proposer)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hh : q.emittedHead = some h) (hsl : h.slot = B.slot)
    (ht : q.time = slotStart r B.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time) :
    ∀ X ∈ p.frame.tree, X ∈ q.frame.viableHeads → X ∈ p.frame.viableHeads := by
  classical
  intro X hXp hXq
  have hv := hrun.1.1
  have hnc := hrun.1.2
  have hΔ := r.1.ΔAC_pos
  have hlaws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hcoh : Coherent (HonestBlocks r) := FGProjection.RunCuts.held_coherent r hv hnc
    fun _ ⟨y', i', _, _, _, _, _, h'⟩ => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨y', i', h'⟩
  set v := r.2.key B.proposer with hvdef
  set P := (Reads.atCut r v i).node.fg with hPdef
  have hpf : p.frame = eraseFrame P.toFrame := by
    obtain ⟨-, hfr, -, -, -, -⟩ := proposed_read_walk r hk hB hp hpk
    rw [hfr]
    change eraseFrame (proposalRead ep r i v (slotStart r (k + 1))).node.fg.toFrame = _
    rw [proposalRead_fg_eq_atCut r v i k]
  obtain ⟨c, e, ℓ, hce, -, -, hqf⟩ := cast_call_store hv hq hh
  set S := fgBeforeCall r y j c with hSdef
  have hcl : c < (eventLog r y j).length := (List.getElem?_eq_some_iff.mp hce).1
  have hcall : IsCall r y j := isCall_of_log_index hcl
  have hjl : j < r.2.events.length := hcall.1
  have hev := hB.1
  have hti : evtTime r i = 4 * r.1.ΔAC * (B.slot : Int) := evtTime_of_getElem hev
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hvh : r.2.point.HonestAt v (evtTime r i) := fun hf => hhold (r.2.faultyAt_mono
    (show evtTime r i ≤ evtTime r i + r.1.ΔAC by linarith) hf)
  obtain ⟨ev, hevj, hevt⟩ := cast_event r hv hq hh
  have htq : evtTime r j = q.time := (evtTime_of_getElem hevj).trans hevt
  have hyj : r.2.point.HonestAt y (evtTime r j) := htq ▸ hy
  have hSsub : S.tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv hjl hyj
  have hPsub : P.tree ⊆ HonestBlocks r := fun _ hX =>
    ⟨v, i, evtTime r i, hil.le, evtTime_nonneg hv i,
      fun k' hk' => evtTime_mono hv hk'.le hil, hvh, hX⟩
  have hrP := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)).1
  have hrS := reachable_fgBeforeCall (r := r) y j c
  have hjH : evtTime r j ≤ r.2.horizon := hlaws.cutTime_le_horizon (j + 1) hjl
  have hij : i < j := by
    by_contra hc
    have := evtTime_mono hv (Nat.le_of_not_lt hc) hil
    rw [hti, htq, ht] at this
    change 4 * r.1.ΔAC * (B.slot : Int) + r.1.ΔAC ≤ _ at this
    linarith
  -- fewer than an FG quorum are faulty at the horizon
  let Hs : Set (Fin (Fintype.card V)) := {x | r.2.point.HonestAt (r.2.key x) r.2.horizon}
  have hq' : Hsᶜ.ncard < (Family.params (Reads.atCut r v i)).toParams.fg.q := by
    have he : Hsᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
      ext x
      simp [Hs, EnvPoint.HonestAt]
    have hc : Hsᶜ.ncard = r.2.point.faultCount r.2.horizon := by
      rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective,
        Set.ncard_coe_finset]
      · rfl
      · rw [r.2.key.surjective.range_eq]
        exact Set.subset_univ _
    have h0 : 0 ≤ r.2.horizon := (evtTime_nonneg hv j).trans hjH
    have hf2 := sleepy_faults_half hrun h0
    rw [hc]
    change r.2.point.faultCount r.2.horizon < (2 * Fintype.card V + 2) / 3
    omega
  -- honest targets of either store are anchored, hence pairwise compatible
  have hanch : ∀ Y, (Y ∈ P.tree ∨ Y ∈ S.tree) → ∀ a ∈ Y.fgPayload, a.val ∈ Hs →
      ∃ x, (x = ⟨ep.genesisRoot, .pending⟩ ∨ EventWithin r (j + 1) x) ∧
        RunExtends r ⟨a.T, .pending⟩ x := by
    intro Y hY a ha haH
    have hYc : ∃ w m, m ≤ j ∧ Y ∈ (Reads.atCut r w (m + 1)).node.fg.tree := by
      rcases hY with hY | hY
      · exact ⟨v, i, hij.le, store_tree_mono_le (Nat.le_succ i) hil hY⟩
      · exact ⟨y, j, le_rfl, (fgBeforeCall_tree_bounds (r := r) y j c).2 hY⟩
    obtain ⟨w, m, hm, hYm⟩ := hYc
    obtain ⟨j', hj', t, o, hs, ho, hom⟩ := held_att_released_before hv
      (Fintype.card_pos_iff.mpr ⟨v⟩) hYm ha haH
    obtain ⟨x, hx, hax⟩ := released_target_anchored hv hnc hs ho hom haH
    refine ⟨x, hx.imp_right fun ⟨w', k', p', hk', hw', hc'⟩ => ⟨w', k', p', by omega, hw', hc'⟩,
      hax⟩
  have hgen : ∀ E, (E ∈ P.tree ∨ E ∈ S.tree) →
      RunExtends r ⟨ep.genesisRoot, .pending⟩ ⟨E.root, .pending⟩ := by
    intro E hE
    rcases hE with hE | hE
    · exact genesis_le_store hv ⟨hil, hvh⟩ (store_tree_mono_le (Nat.le_succ i) hil hE)
    · exact genesis_le_store hv ⟨hjl, hyj⟩ ((fgBeforeCall_tree_bounds (r := r) y j c).2 hE)
  have hpair : ∀ E₁ E₂ : Beacon (Fintype.card V), (E₁ ∈ P.tree ∨ E₁ ∈ S.tree) →
      (E₂ ∈ P.tree ∨ E₂ ∈ S.tree) →
      (∃ Y, (Y ∈ P.tree ∨ Y ∈ S.tree) ∧ ∃ a ∈ Y.fgPayload, a.val ∈ Hs ∧ a.T = E₁.root) →
      (∃ Y, (Y ∈ P.tree ∨ Y ∈ S.tree) ∧ ∃ a ∈ Y.fgPayload, a.val ∈ Hs ∧ a.T = E₂.root) →
      Goldilocks.Compatible (HonestBlocks r) E₁ E₂ := by
    intro E₁ E₂ hE₁ hE₂ ⟨Y₁, hY₁, a₁, ha₁, haH₁, haT₁⟩ ⟨Y₂, hY₂, a₂, ha₂, haH₂, haT₂⟩
    have hH₁ : E₁ ∈ HonestBlocks r := hE₁.elim (fun h => hPsub h) (fun h => hSsub h)
    have hH₂ : E₂ ∈ HonestBlocks r := hE₂.elim (fun h => hPsub h) (fun h => hSsub h)
    obtain ⟨x₁, hx₁, h₁⟩ := hanch Y₁ hY₁ a₁ ha₁ haH₁
    obtain ⟨x₂, hx₂, h₂⟩ := hanch Y₂ hY₂ a₂ ha₂ haH₂
    rw [haT₁] at h₁
    rw [haT₂] at h₂
    have hrun_cmp : CompatibleNodes r ⟨E₁.root, .pending⟩ ⟨E₂.root, .pending⟩ := by
      rcases hx₁ with rfl | hx₁
      · exact Or.inl (runExtends_trans h₁ (hgen E₂ hE₂))
      rcases hx₂ with rfl | hx₂
      · exact Or.inr (runExtends_trans h₂ (hgen E₁ hE₁))
      rcases hsafe (j + 1) x₁ x₂ hjl hx₁ hx₂ with h12 | h21
      · exact run_extends_total hrun.1 (runExtends_trans h₁ h12) h₂
      · exact run_extends_total hrun.1 h₁ (runExtends_trans h₂ h21)
    rcases hrun_cmp with h | h
    · exact Or.inl (honest_anc_of_run hv hnc hH₁ hH₂ h)
    · exact Or.inr (honest_anc_of_run hv hnc hH₂ hH₁ h)
  -- the proposer's blocks above the caster's finalized tip are relayed into the call store
  have hrelay : ∀ Z ∈ P.tree, Goldilocks.Anc (HonestBlocks r) S.F Z → Z ∈ S.tree := by
    intro Z hZ hFZ
    have hcut := (fgBeforeCall_tree_bounds (r := r) y j c).1
    rcases Family.tree_first v hZ with h0 | ⟨e', he', h1, h2⟩
    · have h0' : (Reads.atCut r y 0).node.fg.blocks Z.root = some Z := h0
      exact hcut (Family.fg_blocks_mono hv y (Nat.zero_le j) h0')
    have hacc := (Family.new_block hv v h1 h2).1
    have hei := evtTime_mono hv he'.le hil
    have hve : r.2.point.HonestAt v (evtTime r e') := fun hf => hvh (r.2.faultyAt_mono hei hf)
    have hrs := head_cast_restarts hv hq hh
    rw [hsl, hk] at hrs
    have hdl : deadline r y j (evtTime r e') r.1.ΔAC ≤ evtTime r j := by
      have hd := Family.deadline_le (r := r) (y := y) (k := j) (τ := evtTime r e')
        (δ := r.1.ΔAC) (fun l hl hR => hrs l hl hR)
      have hmx : max (evtTime r e') (4 * r.1.ΔAC * ((k + 1 - 1 : Nat) : Int)) ≤
          4 * r.1.ΔAC * ((k + 1 : Nat) : Int) := by
        refine max_le (by rw [hti, hk] at hei; exact hei) ?_
        have : ((k + 1 - 1 : Nat) : Int) ≤ ((k + 1 : Nat) : Int) := by exact_mod_cast (by omega)
        nlinarith
      rw [htq, ht]
      change _ ≤ 4 * r.1.ΔAC * (B.slot : Int) + r.1.ΔAC
      rw [hk]
      linarith
    obtain ⟨k', p', e'', hEarl, he'', hcb, -⟩ := hsvc.relay v e' Z hve hacc
      (evtTime_nonneg hv e') y j c hyj hcl (hdl.trans hjH) hdl hFZ
    rcases hEarl with hlt | ⟨rfl, hpc⟩
    · have hk'l : k' < r.2.events.length := hlt.trans hjl
      have hacc' : Z ∈ (Reads.atCut r y (k' + 1)).node.fg.tree :=
        Family.accept_tree hv ⟨hk'l, e'', List.mem_of_getElem? he'', hcb⟩
      exact hcut (store_tree_mono_le (by omega) hjl.le hacc')
    · exact (fgBeforeCall_mono (r := r) y k' hpc).1 (mem_fgBeforeCall_of_accepted he'' hcb)
  -- transfer through the stores
  rw [hpf] at hXp ⊢
  rw [hqf] at hXq
  obtain ⟨X0, hX0, rfl⟩ := hXp
  obtain ⟨X1, hX1, hX1e⟩ := hXq
  have hX1P : X1 = X0 :=
    ((erase_of_tree' ((fgBeforeCall_tree_bounds (r := r) y j c).2 hX1.1)).symm.trans
      hX1e).trans (erase_of_tree' hX0.1)
  subst hX1P
  exact ⟨X1, ProtocolBlocks.isViable_of_relay_targets hrP hrS hcoh hPsub hSsub hq' hpair hrelay
    hX0 hX1, rfl⟩

open Goldilocks in
/-- **The finalized tip of a ready proposer's frame is in its viable tree** under Sleepy: every
honest FG row of the proposer's store names a block below an agreeing event (or genesis), as is
the anchored finalized tip, so all are compatible with it, and
`ProtocolBlocks.mem_viableTree_of_line` applies at height `0`. -/
theorem proposal_finalized_viableTree_sleepy (hrun : SleepyRun r) (hfr : AnchoredFrames r)
    (hsafe : ∀ i x y, i ≤ r.2.events.length →
      EventWithin r i x → EventWithin r i y → CompatibleNodes r x y)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC)) :
    let L := proposalRead ep r i (r.2.key B.proposer) (slotStart r B.slot)
    let Φ := eraseFrame L.node.fg.toFrame
    Φ.F ∈ Φ.viableTree Φ.tree := by
  intro L Φ
  have hv := hrun.1.1
  have hnc := hrun.1.2
  have hΔ := r.1.ΔAC_pos
  have hlaws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  set v := r.2.key B.proposer with hvdef
  let st := (Reads.atCut r v i).node.fg
  have hs := Proposed.slot_pos hB
  have hfg : L.node.fg = st := by
    have hslot : B.slot - 1 + 1 = B.slot := by omega
    change (proposalRead ep r i v (slotStart r B.slot)).node.fg = _
    rw [← hslot, proposalRead_fg_eq_atCut]
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hB.1).1
  have hvh : r.2.point.HonestAt v (evtTime r i) := fun hf => hhold (r.2.faultyAt_mono
    (show evtTime r i ≤ evtTime r i + r.1.ΔAC by linarith) hf)
  have hcut1 : HonestCut r v (i + 1) := ⟨hil, hvh⟩
  have hcut : HonestCut r v i := ⟨hil.le, fun hf => hvh (r.2.faultyAt_mono
    (hlaws.cutTime_mono i (i + 1) (Nat.le_succ i) hil) hf)⟩
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)).1
  have hcoh : Coherent (HonestBlocks r) := FGProjection.RunCuts.held_coherent r hv hnc
    fun _ ⟨y', i', _, _, _, _, _, h'⟩ => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨y', i', h'⟩
  have hsub : st.tree ⊆ HonestBlocks r := fun _ h => honestBlocks_of_cut hv hcut h
  have hF := (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  have hgen : ∀ E ∈ st.tree, RunExtends r ⟨ep.genesisRoot, .pending⟩ ⟨E.root, .pending⟩ :=
    fun E hE => genesis_le_store hv hcut hE
  -- the finalized tip is anchored
  have hFa : ∃ x, (x = ⟨ep.genesisRoot, .pending⟩ ∨ EventWithin r i x) ∧
      RunExtends r ⟨st.F.root, .pending⟩ x := by
    rcases (hfr v i hcut).1 with hg | ⟨x, hx, hFx⟩
    · refine ⟨_, Or.inl rfl, ?_⟩
      have h := hgen _ hF
      rw [show (⟨st.F.root, .pending⟩ : Node) = ⟨ep.genesisRoot, .pending⟩ from hg] at h ⊢
      exact h
    · exact ⟨x, Or.inr hx, hFx⟩
  -- fewer than an FG quorum are faulty at the horizon
  let Hs : Set (Fin (Fintype.card V)) := {x | r.2.point.HonestAt (r.2.key x) r.2.horizon}
  have hq' : Hsᶜ.ncard < (Family.params (Reads.atCut r v i)).toParams.fg.q := by
    have he : Hsᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
      ext x
      simp [Hs, EnvPoint.HonestAt]
    have hc : Hsᶜ.ncard = r.2.point.faultCount r.2.horizon := by
      rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective,
        Set.ncard_coe_finset]
      · rfl
      · rw [r.2.key.surjective.range_eq]
        exact Set.subset_univ _
    have h0 : 0 ≤ r.2.horizon :=
      (evtTime_nonneg hv i).trans (hlaws.cutTime_le_horizon (i + 1) hil)
    have hf2 := sleepy_faults_half hrun h0
    rw [hc]
    change r.2.point.faultCount r.2.horizon < (2 * Fintype.card V + 2) / 3
    omega
  have hT : ∀ Y ∈ st.tree, ∀ a ∈ Y.fgPayload, a.val ∈ Hs → 0 < a.h →
      ∀ E ∈ st.tree, E.root = a.T → st.Anc E st.F ∨ st.Anc st.F E := by
    intro Y hY a ha haH _ E hE hEr
    obtain ⟨j', hj', t, o, hsd, ho, hom⟩ := held_att_released_before hv
      (Fintype.card_pos_iff.mpr ⟨v⟩) (store_tree_mono_le (Nat.le_succ i) hil hY) ha haH
    obtain ⟨x, hx, hax⟩ := released_target_anchored hv hnc hsd ho hom haH
    rw [← hEr] at hax
    obtain ⟨x', hx', hFx'⟩ := hFa
    have hcmp : CompatibleNodes r ⟨E.root, .pending⟩ ⟨st.F.root, .pending⟩ := by
      rcases hx with rfl | hx
      · exact Or.inl (runExtends_trans hax (hgen _ hF))
      rcases hx' with rfl | hx'
      · exact Or.inr (runExtends_trans hFx' (hgen _ hE))
      have hxw : EventWithin r i x := by
        obtain ⟨w', k', p', hk', hw', hc'⟩ := hx
        exact ⟨w', k', p', by omega, hw', hc'⟩
      rcases hsafe i x x' hil.le hxw hx' with h12 | h21
      · exact run_extends_total hrun.1 (runExtends_trans hax h12) hFx'
      · exact run_extends_total hrun.1 hax (runExtends_trans hFx' h21)
    rcases hcmp with h | h
    · exact Or.inl (ProtocolBlocks.anc_of_anc_universe hr hcoh hsub
        (honest_anc_of_run hv hnc (hsub hE) (hsub hF) h) hF)
    · exact Or.inr (ProtocolBlocks.anc_of_anc_universe hr hcoh hsub
        (honest_anc_of_run hv hnc (hsub hF) (hsub hE) h) hE)
  obtain ⟨-, -, W, hW, hWv, hFW⟩ := ProtocolBlocks.mem_viableTree_of_line hr hq' 0 (Pb := st.F)
    hT hF .refl .refl (by have := ProtocolBlocks.hj_lt_h hr hF; omega)
  change (eraseFrame L.node.fg.toFrame).F ∈
    (eraseFrame L.node.fg.toFrame).viableTree (eraseFrame L.node.fg.toFrame).tree
  rw [hfg]
  exact ⟨⟨st.F, ⟨hF, .refl⟩, rfl⟩, .refl, eraseBlock W, ⟨W, ⟨hWv.1, hWv.2.1⟩, rfl⟩,
    ⟨W, hWv, rfl⟩, anc_erase (Φ := st.toFrame) hFW⟩

/-- **The proposer walk's tip at a Sleepy proposal** (the third conjunct of `DeadlineViable`):
the proposal's parent, the walk's head, is a viable head of the proposer's frame
(`proposal_read_walk_parent_viable_of_F` with `proposal_finalized_viableTree_sleepy`), so the
EMPTY-binding arm holds. -/
theorem deadline_proposer_tip_sleepy (hrun : SleepyRun r) (hfr : AnchoredFrames r)
    (hsafe : ∀ i x y, i ≤ r.2.events.length →
      EventWithin r i x → EventWithin r i y → CompatibleNodes r x y)
    {i k : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B) (hk : B.slot = k + 1)
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC))
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key B.proposer) i)
    (hpk : p.kind = .proposer) {y : V} {j : Nat} :
    let sp := Family.params (Reads.atCut r y j)
    (AC.walk sp (eraseState (proposalRead ep r i (r.2.key B.proposer)
      (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time true).2.1.status ≠ .pending ∨
      (∀ R ∈ p.frame.tree, ChildBinds R B .empty → R ∈ p.frame.viableHeads ∨
        ∃ C ∈ p.frame.viableTree p.frame.tree, ChildBinds R C .empty) := by
  refine Or.inr fun R hR hBind => Or.inl ?_
  have hHP : HonestProposal r i B := by
    refine ⟨hB, ?_⟩
    change r.2.point.HonestAt _ (4 * r.1.ΔAC * B.slot + r.1.ΔAC)
    rw [← Proposed.evtTime_eq hB]
    exact hhold
  have hV := proposal_read_walk_parent_viable_of_F hrun.1 hB (by omega)
    (proposal_finalized_viableTree_sleepy hrun hfr hsafe hB hhold)
  obtain ⟨-, hframe, -, -, hparent, -⟩ := proposed_read_walk r hk hB hp hpk
  rw [← hk] at hframe hparent
  let t := slotStart r B.slot
  let L := proposalRead ep r i (r.2.key B.proposer) t
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  change p.frame = Φ at hframe
  change (AC.walk (Family.params L) (eraseState L.node.ac) Φ t true).2.2.head ∈ Φ.viableHeads
    at hV
  rw [← hframe] at hV
  have hOK := deadline_proposer_frame_ok hk hHP hp hpk
  change B.parent = some (AC.walk (Family.params L) (eraseState L.node.ac) Φ t true).2.2.head.root
    at hparent
  rw [← hframe] at hparent
  obtain rfl := hOK.coherent.1 hR (hOK.viableHeads_subset hV)
    (Option.some.inj (hBind.1.symm.trans hparent))
  exact hV

/-- **A proposal in its deadline cast frame is a viable head there**, when every event before
the cast is compatible with it. -/
theorem deadline_proposal_viableHead (hrun : SleepyRun r) {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC))
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hh : q.emittedHead = some h) (hsl : h.slot = B.slot)
    (hy : r.2.point.HonestAt y q.time) (hmem : B ∈ q.frame.tree)
    (hP : ∀ x, EventWithin r j x → CompatibleNodes r x ⟨B.root, .pending⟩) :
    B ∈ q.frame.viableHeads := by
  have hv := hrun.1.1
  have hnc := hrun.1.2
  have hΔ := r.1.ΔAC_pos
  have hHP : HonestProposal r i B := by
    refine ⟨hB, ?_⟩
    change r.2.point.HonestAt _ (4 * r.1.ΔAC * B.slot + r.1.ΔAC)
    rw [← Proposed.evtTime_eq hB]
    exact hhold
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hB.1).1
  have hPcut : HonestCut r (r.2.key B.proposer) (i + 1) :=
    ⟨hil, fun hf => hhold (r.2.faultyAt_mono
      (show evtTime r i ≤ evtTime r i + r.1.ΔAC by linarith) hf)⟩
  have hgb := genesis_le_store hv hPcut (proposal_held_after hv hnc hHP (Proposed.slot_pos hB))
  obtain ⟨ev, hev, het⟩ := cast_event r hv hq hh
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hct : r.2.cutTime (j + 1) = q.time := by simpa only [Model.Run.cutTime, hev] using het
  obtain ⟨W, hW, hWv, hBW⟩ :=
    castFrame_viable_above hrun hjl (hct ▸ hy) hq hh hmem hP hgb
  rcases (castFrame_line hv hq hh).2.1 B W hBW with rfl | hlt
  · exact hWv
  · have := cast_frame_slot_le hv hq hh W hW
    omega

/-- **The Sleepy supplier of the viability family** (`DeadlineViable`), from the proposal's
membership in the deadline cast frame (`DeadlineCastMem`) and the compatibility of every event
before an honest deadline cast with the proposal (`hP`, the shared early-events lemma of the
membership family). -/
theorem deadlineViable_sleepy
    (mem : SleepyDeadlineFamily ep V DeadlineCastMem)
    (hP : ∀ (r : (epbsSystem ep V).Run), SleepyRun r →
      ACServiceBefore r r.2.horizon → AnchoredFrames r →
      ∀ {i : Nat} {B : Beacon (Fintype.card V)}, Proposed ep r i B →
      ReadyRead ep r (r.2.key B.proposer) (evtTime r i) →
      r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC) →
      ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
        q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = B.slot →
        q.time = slotStart r B.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
        (∀ a ja, EmittedAt r a ja → a.slot = B.slot → ja < j →
          a.target = ⟨B.root, .pending⟩) →
        ∀ x, EventWithin r j x → CompatibleNodes r x ⟨B.root, .pending⟩) :
    SleepyDeadlineFamily ep V DeadlineViable := by
  rw [sleepyDeadlineFamily_iff]
  intro r hrun hsvc hfr i B hB hready hhold
  have hsafe := sleepy_eventSafety hrun hsvc hfr
  have hv := hrun.1.1
  rw [deadlineViable_iff]
  intro y j q h hq hh hsl ht hy hcasts sp k p hk hp hpk
  have hmem := (deadlineCastMem_iff.mp (sleepyDeadlineFamily_iff.mp mem r hrun hsvc hfr hB hready
    hhold)) y j q h hq hh hsl
    ht hy hcasts
  have hPj := hP r hrun hsvc hfr hB hready hhold y j q h hq hh hsl ht hy hcasts
  obtain ⟨ev, hev, het⟩ := cast_event r hv hq hh
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hct : r.2.cutTime (j + 1) = q.time := by simpa only [Model.Run.cutTime, hev] using het
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hB.1).1
  have hvh : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i) := fun hf => hhold
    (r.2.faultyAt_mono (show evtTime r i ≤ evtTime r i + r.1.ΔAC by linarith [r.1.ΔAC_pos]) hf)
  have hgb := genesis_le_store hv ⟨hil, hvh⟩ (proposal_held_after hv hrun.1.2
    ⟨hB, by change r.2.point.HonestAt _ (4 * r.1.ΔAC * B.slot + r.1.ΔAC)
            rw [← Proposed.evtTime_eq hB]; exact hhold⟩ (Proposed.slot_pos hB))
  refine ⟨fun X hX _ hXq => deadline_sharedViable_sleepy hrun hsvc hsafe hB hk hhold hp hpk hq hh
    hsl ht hy X hX hXq, castFrame_parent_viable hrun hjl (hct ▸ hy) hq hh hmem hsl.le hPj hgb,
    deadline_proposer_tip_sleepy hrun hfr hsafe hB hk hhold hp hpk,
    deadline_proposal_viableHead hrun hB hhold hq hh hsl hy hmem hPj⟩

end Consensus.EpbsGoldilocks

end
