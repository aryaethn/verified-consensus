module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ProposalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.DeadlineSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The honest proposal at the deadline casts of its slot, in a frame window

In a healthy run with a frame window around an honest proposal `Q`'s slot start and its deadline
cast, the proposer's own acceptance of `Q` puts it at height at least `M − 1`, above the
justified height (`own_proposal_height_index_of_healthy`), which is `Q`'s line height in the window
(`proposal_lineHeight`). Hence every honest call store of the window has its finalized block below
`Q` (`proposal_floor_of_window`, from the proposer's store after the acceptance), and at an honest
deadline cast of `Q`'s slot `Q` is a viable head of the cast frame (`proposal_cast_viableHead`).
Every FULL edge below `Q` in such a cast frame is ready in the cast's input, with a sample strictly
before the cast (`cast_fullLine_ready`): the caster accepted `Q` strictly before the deadline, and
its store then held the FULL child of each such edge, whose parent is ready there
(`full_parent_ready`). Only the window's pinned top height and justification are used; no HEAD
unanimity. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Goldilocks FGProjection.RunCuts

/-- **The proposer's store after accepting its own proposal**: in a frame window around the slot
start, it holds `Q` at height at least `M − 1`, and above `M − 1` at a tight window. -/
theorem proposal_post_store {g lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hW : FrameWindow r lo hi M top J) (hh : HealthyRun r g)
    {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hlo : lo ≤ slotStart r Q.slot) (hhi : slotStart r Q.slot ≤ hi) :
    ∃ q, q + 1 < (eventLog r (r.2.key Q.proposer) i).length ∧
      Q ∈ (fgBeforeCall r (r.2.key Q.proposer) i (q + 1)).tree ∧
      M - 1 ≤ ((fgBeforeCall r (r.2.key Q.proposer) i (q + 1)).σ Q.root).h ∧
      (top → M - 1 < ((fgBeforeCall r (r.2.key Q.proposer) i (q + 1)).σ Q.root).h) := by
  obtain ⟨q, e, ht, he, hc, hn, hh1, hh2⟩ := own_proposal_height_index_of_healthy hh hQ
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hyi : r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r i) := fun hf =>
    hQ.2 (r.2.point.faultyAt_mono (by rw [ht]; linarith only [hΔ]) hf)
  obtain ⟨hM, htop, -⟩ := hW _ i q (by omega) hyi (ht ▸ hlo) (ht ▸ hhi)
  have hQpost : Q ∈ (fgBeforeCall r (r.2.key Q.proposer) i (q + 1)).tree := by
    have h := fgBeforeCall_of_accepted_block he hc
    obtain ⟨-, -, -, -, -, -, hb, -, -⟩ := Store.onBlock_fields h
    change (fgBeforeCall r (r.2.key Q.proposer) i (q + 1)).blocks Q.root = some Q
    rw [hb, Function.update_self]
    rfl
  exact ⟨q, hn, hQpost, by omega, fun ht' => by have := htop.2 ht'; omega⟩

/-- **The honest proposal's line height in a frame window around its slot start**
(`LineHeight r lo hi M top J Q`, stock's proposal-height leaf): at every honest call store of the
window holding `Q`, `Q` is at height at least `M − 1`, and above `M − 1` at a tight window. -/
theorem proposal_lineHeight {g lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hW : FrameWindow r lo hi M top J) (hh : HealthyRun r g)
    {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hlo : lo ≤ slotStart r Q.slot) (hhi : slotStart r Q.slot ≤ hi) :
    LineHeight r lo hi M top J Q := by
  obtain ⟨q, hn, hQpost, hlow, htop⟩ := proposal_post_store hW hh hQ hlo hhi
  have hcoh := held_coherent r hh.1.1 hh.1.2
    (S := HonestBlocks r) fun _ ⟨z, l, _, _, _, _, _, hz⟩ => mem_heldBlocks.mpr ⟨z, l, hz⟩
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hil : i < r.2.events.length := (isCall_of_log_index hn).1
  have ht : evtTime r i = slotStart r Q.slot := Proposed.evtTime_eq_slotStart hQ.1
  have hyi : r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r i) := fun hf =>
    hQ.2 (r.2.point.faultyAt_mono (by rw [ht]; linarith only [hΔ]) hf)
  rw [lineHeight_iff]
  intro y i' p hp hy _ _ hQy
  have hσ := ProtocolBlocks.σ_eq_of_mem (reachable_fgBeforeCall (r := r) y i' p)
    (reachable_fgBeforeCall (r := r) (r.2.key Q.proposer) i (q + 1)) hcoh.1
    (fgBeforeCall_honestBlocks hh.1.1 (isCall_of_log_index hp).1 hy)
    (fgBeforeCall_honestBlocks hh.1.1 hil hyi) hQy hQpost
  rw [hσ]
  exact ⟨hlow, fun ht' hEq => by have := htop ht'; omega⟩

/-- **The finalized block of every honest call store of the window is below the honest
proposal** (`floor_anc_of_frameWindow` from the proposer's store after the acceptance, where `Q`
is viable at its line height). -/
theorem proposal_floor_of_window {g lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hW : FrameWindow r lo hi M top J) (hh : HealthyRun r g)
    {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hlo : lo ≤ slotStart r Q.slot) (hhi : slotStart r Q.slot ≤ hi)
    {y : V} {j p : Nat} (hp : p < (eventLog r y j).length)
    (hy : r.2.point.HonestAt y (evtTime r j)) (hyl : lo ≤ evtTime r j) (hyh : evtTime r j ≤ hi) :
    Anc (HonestBlocks r) (fgBeforeCall r y j p).F Q := by
  obtain ⟨q, hn, hQpost, hlow, htop⟩ := proposal_post_store hW hh hQ hlo hhi
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have ht : evtTime r i = slotStart r Q.slot := Proposed.evtTime_eq_slotStart hQ.1
  have hyi : r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r i) := fun hf =>
    hQ.2 (r.2.point.faultyAt_mono (by rw [ht]; linarith only [hΔ]) hf)
  have hV := isViable_of_frameWindow hW hh.1 hn hyi (ht ▸ hlo) (ht ▸ hhi) hQpost hlow
    (fun ht' hEq => by have := htop ht'; omega)
  exact floor_anc_of_frameWindow hW hh.1 hn hp hyi hy (ht ▸ hlo) (ht ▸ hhi) hyl hyh hQpost hV
    (horizon_faults_below_intersection hh.2.2.2.1.1)

/-- **`hfloor` of the deadline cast** (D1's `heads_target_proposal_of_window` input): at an
honest deadline cast of `Q`'s slot inside the window, every call store of the cast event has its
finalized block below `Q`. -/
theorem cast_floor_below_proposal {g lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hW : FrameWindow r lo hi M top J) (hh : HealthyRun r g)
    {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hlo : lo ≤ slotStart r Q.slot) (hhi : slotStart r Q.slot + r.1.ΔAC ≤ hi) :
    ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = Q.slot →
      q.time = slotStart r Q.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
      ∀ p < (eventLog r y j).length, Anc (HonestBlocks r) (fgBeforeCall r y j p).F Q := by
  intro y j q h hq hh' _ ht hy p hp
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨ev, hev, het⟩ := cast_event r hh.1.1 hq hh'
  have hjt : evtTime r j = q.time := (Family.evtTime_of hev).trans het
  exact proposal_floor_of_window hW hh hQ hlo (by linarith only [hhi, hΔ]) hp (hjt ▸ hy)
    (by rw [hjt, ht]; linarith only [hlo, hΔ]) (by rw [hjt, ht]; exact hhi)

/-- **The honest proposal is a viable head of an honest deadline cast frame of its slot**
(D1's viability conjunct): in a healthy run served through the cast, with a frame window around
the slot start and the cast. -/
theorem proposal_cast_viableHead {g z lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hW : FrameWindow r lo hi M top J) (hh : HealthyRun r g)
    (hnet : NetService r g z) {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hs0 : 0 < Q.slot) (hg : max g 0 ≤ slotStart r Q.slot)
    (hlo : lo ≤ slotStart r Q.slot) (hhi : slotStart r Q.slot + r.1.ΔAC ≤ hi)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hh' : q.emittedHead = some h) (hhs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hz : q.time ≤ z) :
    Q ∈ q.frame.viableHeads := by
  have hv := hh.1.1
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hfloor := cast_floor_below_proposal hW hh hQ hlo hhi y j q h hq hh' hhs ht hy
  have hmem := proposal_mem_cast_frame hh hnet hQ hs0 hg hq hh' ht hy hz hfloor
  obtain ⟨p, e, ℓ, hpe, -, -, hf⟩ := cast_call_store hv hq hh'
  have hp := (List.getElem?_eq_some_iff.mp hpe).1
  obtain ⟨ev, hev, het⟩ := cast_event r hv hq hh'
  have hjt : evtTime r j = q.time := (Family.evtTime_of hev).trans het
  rw [hf] at hmem ⊢
  obtain ⟨X, ⟨hX, hFX⟩, hXe⟩ := hmem
  -- `X` is `Q`: both are held, with one root
  obtain ⟨q₀, hn, hQpost, -, -⟩ := proposal_post_store hW hh hQ hlo (by linarith only [hhi, hΔ])
  have hXQ : X = Q := (heldBlocks_coherent hv hh.1.2).1 (mem_heldBlocks.mpr ⟨_, _,
    (fgBeforeCall_tree_bounds (r := r) y j p).2 hX⟩)
    (mem_heldBlocks.mpr ⟨_, _, (fgBeforeCall_tree_bounds (r := r) (r.2.key Q.proposer) i
      (q₀ + 1)).2 hQpost⟩)
    (show X.root = Q.root from (congrArg Block.root hXe : (eraseBlock X).root = Q.root))
  subst hXQ
  have hL := proposal_lineHeight hW hh hQ hlo (by linarith only [hhi, hΔ])
  have hyj : r.2.point.HonestAt y (evtTime r j) := hjt ▸ hy
  have hjl : lo ≤ evtTime r j := by rw [hjt, ht]; linarith only [hlo, hΔ]
  have hjh : evtTime r j ≤ hi := by rw [hjt, ht]; exact hhi
  obtain ⟨hl1, hl2⟩ := lineHeight_iff.mp hL y j p hp hyj hjl hjh hX
  exact ⟨X, ⟨hX, hFX, isViable_of_frameWindow hW hh.1 hp hyj hjl hjh hX hl1 hl2⟩, hXe⟩

/-- **`hReady` at one deadline cast, from its floors** (no frame window): when every call
store of this honest deadline cast of `Q`'s slot has its finalized block below `Q` (`hfloor`),
every FULL edge `⟨C, FULL⟩` below `⟨Q, PENDING⟩` in the cast frame is ready in every state keeping
the cut's envelopes and observations, with a sample
strictly before the cast. The caster accepted `Q` strictly before the deadline
(`proposal_accepted_before_deadline`); its store after that acceptance holds `Q`'s line, so the
FULL child of `C` on it, and a stored FULL child makes its parent ready (`full_parent_ready`), with
the sample stamped by that earlier cut. -/
theorem cast_fullLine_ready_of_floor_at {g z : Time} (hh : HealthyRun r g)
    (hnet : NetService r g z) {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hs0 : 0 < Q.slot) (hg : max g 0 ≤ slotStart r Q.slot)
    (hzQ : slotStart r Q.slot + r.1.ΔAC ≤ z)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hh' : q.emittedHead = some h) (hhs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hfloor : ∀ p < (eventLog r y j).length, Anc (HonestBlocks r) (fgBeforeCall r y j p).F Q) :
    let L := (Reads.atCut r y j).node.ac
    ∀ A : State (Fintype.card V), (∀ x ∈ L.envelopes, x ∈ A.envelopes) →
      (∀ x ∈ L.observations, x ∈ A.observations) →
      ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨Q.root, .pending⟩ →
        ReadyPayload C A.holds (fun E => ∃ τ < q.time,
          (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id := by
  intro L A hEnv hObs C hC hpath
  have hv := hh.1.1
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨p, e, ℓ, hpe, -, -, hf⟩ := cast_call_store hv hq hh'
  have hp := (List.getElem?_eq_some_iff.mp hpe).1
  obtain ⟨ev, hev, het⟩ := cast_event r hv hq hh'
  have hjt : evtTime r j = q.time := (Family.evtTime_of hev).trans het
  have hjy : r.2.point.HonestAt y (evtTime r j) := hjt ▸ hy
  have hc := isCall_of_log_index hp
  have hjl : j < r.2.events.length := hc.1
  -- the caster accepted `Q` strictly before the deadline
  obtain ⟨-, hF0⟩ := fgBeforeCall_mono (r := r) y j (Nat.zero_le p)
  have hsubH := fgBeforeCall_honestBlocks hv (p := p) hjl hjy
  have hfl0 : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F Q :=
    (Goldilocks.Anc.mono hsubH hF0).trans (hfloor p hp)
  obtain ⟨hacc, -⟩ := proposal_own_accept hv hh.1.2 hQ hs0
  obtain ⟨a, haj, hA, hat⟩ := proposal_accepted_before_deadline hh hnet hQ (Or.inl hacc) hg hjy
    hc (by rw [hjt, ht]; exact hzQ) (by rw [hjt, ht]) hfl0
  have haj' : a < j := by
    rcases Nat.lt_or_eq_of_le haj with h' | rfl
    · exact h'
    · rw [hjt, ht] at hat; exact absurd hat (lt_irrefl _)
  have hal : a < r.2.events.length := by omega
  have hcm : r.2.cutTime (a + 1) = evtTime r a := by
    simp only [Model.Run.cutTime, evtTime, List.getElem?_eq_getElem hal]
  have hmq : r.2.cutTime (a + 1) < q.time := by rw [hcm, ht]; exact hat
  have hym : r.2.point.HonestAt y (r.2.cutTime (a + 1)) := fun hf' =>
    hy (r.2.point.faultyAt_mono hmq.le hf')
  have hQm := Family.accept_tree hv hA
  have hsubm := store_subset_honestBlocks hv (by omega : a + 1 ≤ r.2.events.length) hym
  have hcoh := honestBlocks_coherent hh.1
  -- the FULL child of `C` on `Q`'s line in the cast frame
  have hΦH : (fgBeforeCall r y j p).toFrame.tree ⊆ HonestBlocks r := fun X hX => hsubH hX.1
  have hroot : Set.InjOn Goldilocks.Block.root (fgBeforeCall r y j p).toFrame.tree :=
    hcoh.1.mono hΦH
  have hQq := proposal_mem_cast_frame hh hnet hQ hs0 hg hq hh' ht hy (ht ▸ hzQ) hfloor
  rw [hf] at hC hpath hQq
  obtain ⟨C₀, hC₀, rfl⟩ := hC
  obtain ⟨Q₀, hQ₀, hQe⟩ := hQq
  rcases hpath.cases_head with heq | ⟨x, ⟨B', ⟨B, hB, rfl⟩, hBr, hst | ⟨-, D', ⟨D, hD, rfl⟩,
    hDr, hbind⟩⟩, htail⟩
  · cases congrArg Node.status heq
  · cases hst.1
  have hQr : Q₀.root = Q.root :=
    (congrArg Goldilocks.Block.root hQe : (eraseBlock Q₀).root = Q.root)
  have hDQ := anc_of_erased_extends hroot hD hQ₀ hDr hQr htail
  have hBQ : (fgBeforeCall r y j p).toFrame.Anc B Q₀ :=
    ((show (fgBeforeCall r y j p).toFrame.Anc B B from .refl).tail ⟨hB, hD, hbind.1⟩).trans hDQ
  obtain rfl : Q₀ = Q := hcoh.1 (hΦH hQ₀) (hsubm hQm) hQr
  -- the caster's store after the acceptance holds that edge
  have hBm := anc_mem_left (store_anc_of_honest_anc hcoh hsubm (hBQ.mono hΦH) hQm) hQm
  have hDm := anc_mem_left (store_anc_of_honest_anc hcoh hsubm (hDQ.mono hΦH) hQm) hQm
  obtain ⟨P, ⟨u, hu⟩, hb, ⟨w, hw⟩⟩ := full_parent_ready hv (by omega : a + 1 ≤ r.2.events.length)
    hDm hbind.1 hBm hbind.2.2
  have hBC : B = C₀ := hroot hB hC₀ hBr
  subst hBC
  have hwq : w < q.time := (sample_time_le_cut r.2 hv y (by omega) hw).trans_lt hmq
  exact ⟨P, ⟨u, hEnv _ (envelope_mono r.2 hv y (by omega : a + 1 ≤ j) hjl.le hu)⟩, hb, w, hwq,
    hObs _ (samples_mono r.2 y (by omega : a + 1 ≤ j) hw)⟩

/-- **`hReady` of the deadline cast, from the cast floors at every cast**
(`cast_fullLine_ready_of_floor_at` at each cast). -/
theorem cast_fullLine_ready_of_floor {g z : Time} (hh : HealthyRun r g)
    (hnet : NetService r g z) {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hs0 : 0 < Q.slot) (hg : max g 0 ≤ slotStart r Q.slot)
    (hzQ : slotStart r Q.slot + r.1.ΔAC ≤ z)
    (hfloor : ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = Q.slot →
      q.time = slotStart r Q.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
      ∀ p < (eventLog r y j).length, Anc (HonestBlocks r) (fgBeforeCall r y j p).F Q) :
    ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = Q.slot →
      q.time = slotStart r Q.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
      let L := (Reads.atCut r y j).node.ac
      ∀ A : State (Fintype.card V), (∀ x ∈ L.envelopes, x ∈ A.envelopes) →
        (∀ x ∈ L.observations, x ∈ A.observations) →
        ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨Q.root, .pending⟩ →
          ReadyPayload C A.holds (fun E => ∃ τ < q.time,
            (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id :=
  fun y j q h hq hh' hhs ht hy => cast_fullLine_ready_of_floor_at hh hnet hQ hs0 hg hzQ hq hh'
    hhs ht hy (hfloor y j q h hq hh' hhs ht hy)

/-- **`hReady` of the deadline cast** (D1's `heads_target_proposal_of_window` input): at an honest
deadline cast of `Q`'s slot inside the window, every FULL edge below `⟨Q, PENDING⟩` in the cast
frame is ready in every state keeping the cut's envelopes and observations, with a sample strictly
before the cast (`cast_fullLine_ready_of_floor` with `cast_floor_below_proposal`). -/
theorem cast_fullLine_ready {g z lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hW : FrameWindow r lo hi M top J) (hh : HealthyRun r g)
    (hnet : NetService r g z) {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hs0 : 0 < Q.slot) (hg : max g 0 ≤ slotStart r Q.slot)
    (hlo : lo ≤ slotStart r Q.slot) (hhi : slotStart r Q.slot + r.1.ΔAC ≤ hi)
    (hzQ : slotStart r Q.slot + r.1.ΔAC ≤ z) :
    ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = Q.slot →
      q.time = slotStart r Q.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
      let L := (Reads.atCut r y j).node.ac
      ∀ A : State (Fintype.card V), (∀ x ∈ L.envelopes, x ∈ A.envelopes) →
        (∀ x ∈ L.observations, x ∈ A.observations) →
        ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨Q.root, .pending⟩ →
          ReadyPayload C A.holds (fun E => ∃ τ < q.time,
            (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id :=
  cast_fullLine_ready_of_floor hh hnet hQ hs0 hg hzQ (cast_floor_below_proposal hW hh hQ hlo hhi)

end Consensus.EpbsGoldilocks

end
