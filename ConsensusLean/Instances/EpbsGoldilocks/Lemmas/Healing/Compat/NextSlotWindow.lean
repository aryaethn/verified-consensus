module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerCover
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocksEff
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotPending
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotDrained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.GapCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastProposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts

/-! # `NextSlotFastCarry` without the supported-target disjunction

`nextSlotFastCarry_of_frameDomain` (`Compat/ProposerCover`) asks, besides each previous-slot lock's
target line (`hlock`), that every supported target of every slot-`s` tally be above or below the
proposer's finalized block (`hF`). That premise quantifies over faulty support and is not needed:
the lock writer's optimistic supporters refine the lock's target, so when the target's honest
blocks are above the finalized block theirs are too (`prevSlotLock_comparable`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Classical in
/-- **`NextSlotFastCarry` from the proposer-walk cover, the domain asked only at a target held
above the proposer's finalized block, without `hF`**: `nextSlotFastCarry_of_frameDomain` with
`prevSlotLock_comparable` in place of `proposal_extends_prevSlot_lock`. -/
theorem nextSlotFastCarry_of_frameDomain_noF (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time}
    (hnet : NetService r g z) {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (slotStart r C.slot + r.1.ΔAC))
    (hz : evtTime r i ≤ z)
    (hrs : ∀ k ≤ i, RestartAt r (r.2.key C.proposer) k → evtTime r k ≤ 4 * r.1.ΔAC * s)
    (hg : g ≤ 4 * r.1.ΔAC * s) (hE : HonestEmitsOnce r)
    (hHalf : 2 * ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats)
    {gH : Time}
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) gH r)
    (hgH : gH ≤ 4 * r.1.ΔAC * s)
    (hlock : ∀ (w : V) (n : Nat) (l : Lock), n ≤ r.2.events.length →
      r.2.point.HonestAt w (r.2.cutTime n) → r.2.cutTime n < slotStart r C.slot →
      l ∈ (Reads.atCut r w n).node.ac.locks → l.fast = true → l.slot + 1 = C.slot →
      let L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)
      let sp := Family.params L
      let A := eraseState L.node.ac
      let Φ := eraseFrame (Goldilocks.Node.frame L.node)
      ((∀ D ∈ HonestBlocks r, D.root = l.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F D) ∨
        RunExtends r l.target ⟨(Reads.atCut r (r.2.key C.proposer) i).node.fg.F.root, .pending⟩) ∧
      ((∃ R ∈ (Reads.atCut r (r.2.key C.proposer) i).node.fg.tree, R.root = l.target.root ∧
          (Reads.atCut r (r.2.key C.proposer) i).node.fg.Anc
            (Reads.atCut r (r.2.key C.proposer) i).node.fg.F R) →
        ∀ x, Extends Φ x l.target → AC.domain sp A Φ Φ.tree x)) :
    NextSlotFastCarry r C := by
  refine nextSlotFastCarry_iff.mpr fun w n hn hwn hnt l hl hlf hls => ?_
  have hpos : 0 < C.slot := by omega
  obtain ⟨hFl, hD⟩ := hlock w n l hn hwn hnt hl hlf hls
  have : Nonempty V := ⟨r.2.key C.proposer⟩
  have ht : evtTime r i = slotStart r C.slot := by
    simp only [evtTime, Model.Run.cutTime, hC.1]
    rfl
  have hyi : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i) := fun hf =>
    hy (r.2.faultyAt_mono (ht ▸ le_add_of_nonneg_right r.1.ΔAC_pos.le) hf)
  have hCH := honestProposal_mem_honestBlocks hv hnc ⟨hC, hy⟩ hpos
  exact prevSlotLock_comparable hv hnc hnet hC hs hyi (proposal_isCall hC hpos) hz hrs hg
    hE hHalf hCH hn hwn hnt hl hlf (committeeHonestHalf_of_healthy_gst hv hH hgH) le_rfl
    (by omega) hFl hD

open Classical in
/-- **An honest supporter of an optimistic writer's quorum**, honest at the horizon and seated
in the slot's committee (`optimisticSupporter_emitted` with both facts kept): three quarters of
the committee support the confirmed node and fewer than half of the seats are faulty. -/
private theorem honest_optimistic_supporter (hv : (epbsSystem ep V).Valid r) {s : Nat}
    (hHalf : 2 * ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats)
    {v₁ : V} {j₁ : Nat} {q : Tally (Fintype.card V)} {x' : Node}
    (hk : q.kind = .optimistic) (hqs : q.slot = s) (hj₁ : j₁ < r.2.events.length)
    (hp : ReadPooled r v₁ j₁ q) (hc : Compat.Confirms (Family.params (Reads.atCut r v₁ j₁)) q x') :
    ∃ a ∈ optimisticSupporters q x', ∃ ja, EmittedAt r a ja ∧ a.slot = s ∧
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon ∧ a.signer ∈ r.2.sel (.c1 s) := by
  set seats := r.2.sel (.c1 s)
  set F := seats.filter fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon
  set S := (optimisticSupporters q x').image Ballot.signer
  obtain ⟨hQq, hQs⟩ := optimistic_quorum hk hc
  have hSseats : S ⊆ seats := by
    intro k hk'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk'
    have := hp.seated hv b (Finset.mem_union_right _ (hQs b hb).1)
    rw [hqs] at this
    exact this
  have hQ' : 3 * min (Fintype.card V) ep.headSeats ≤ 4 * S.card := hQq
  obtain ⟨k, hkS, hkF⟩ : ∃ k ∈ S, k ∉ F := by
    by_contra hall
    push Not at hall
    have := Finset.card_le_card (show S ⊆ F from hall)
    omega
  have hkh : r.2.point.HonestAt (r.2.key k) r.2.horizon := by
    by_contra h
    exact hkF (Finset.mem_filter.mpr ⟨hSseats hkS, h⟩)
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hkS
  obtain ⟨hasl, u, hu⟩ := readPooled_iff.mp hp a (Finset.mem_union_right _ (hQs a ha).1)
  have hτ : r.2.cutTime (j₁ + 1) ≤ r.2.horizon := by
    have hv' : r.2.ExecutionValid := hv
    simp only [Model.Run.cutTime, List.getElem?_eq_getElem hj₁]
    exact (hv'.in_horizon _ (List.getElem_mem hj₁)).2
  obtain ⟨ja, -, he⟩ := pool_ballot_emitted hv (Nat.succ_le_of_lt hj₁) hu
    (fun hf => hkh (r.2.point.faultyAt_mono hτ hf))
  exact ⟨a, ha, ja, he, hasl.trans hqs, hkh, hSseats hkS⟩

/-- A node refining-below another, read at an honest block of its root, gives an honest block of
the other's root above it. -/
private theorem honest_anc_of_runExtends (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {X : Beacon (Fintype.card V)} (hX : X ∈ HonestBlocks r)
    {x y : Node} (hxr : X.root = x.root) (h : RunExtends r x y) :
    ∃ Y ∈ HonestBlocks r, Y.root = y.root ∧ Goldilocks.Anc (HonestBlocks r) X Y := by
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  obtain ⟨B0, -, hE⟩ := runExtends_iff.mp h
  have hxe : x = ⟨X.root, x.status⟩ := by
    cases x; simp only [Node.mk.injEq, and_true]; exact hxr.symm
  rw [hxe] at hE
  exact anc_of_extends (Φ := ⟨HonestBlocks r, B0, ∅⟩) hinj hX hE

open Classical in
/-- **The lock writer's honest supporter** for a slot-`s` lock held at an honest cut before
`ts(s + 1)`: its writing read is optimistic, and an honest seated supporter `a` of slot `s`
extends the lock's target (`honest_optimistic_supporter`). -/
private theorem prevSlotLock_supporter (hv : (epbsSystem ep V).Valid r) {s : Nat}
    (hHalf : 2 * ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats)
    {w : V} {n : Nat} (hn : n ≤ r.2.events.length) (hwn : r.2.point.HonestAt w (r.2.cutTime n))
    (hnt : r.2.cutTime n < slotStart r (s + 1)) {l : Lock}
    (hl : l ∈ (Reads.atCut r w n).node.ac.locks) (hls : l.slot = s) :
    ∃ a ja, EmittedAt r a ja ∧ a.slot = s ∧ r.2.point.HonestAt (r.2.key a.signer) r.2.horizon ∧
      a.signer ∈ r.2.sel (.c1 s) ∧ RunExtends r l.target a.target := by
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  obtain ⟨v₁, j₁, q, x', hWr, -⟩ := lock_writer_atCut hv hn hwn hl
  obtain ⟨hjn, hj₁, hh₁, hq, hqs, hp, hc, hxx'⟩ := writtenBy_iff.mp hWr
  have hk : q.kind = .optimistic := writtenBy_optimistic_of_early hv hWr (by
    have := hmono (j₁ + 1) n (by omega) hn
    change r.2.cutTime (j₁ + 1) ≤ r.2.cutTime n at this
    have hQs : slotStart r (s + 1) = 4 * r.1.ΔAC * (l.slot + 1 : Nat) := by rw [hls]; rfl
    have hΔ := r.1.ΔAC_pos
    linarith)
  obtain ⟨a, ha, ja, hae, has, hah, hseat⟩ :=
    honest_optimistic_supporter hv hHalf hk (hqs.trans hls) hj₁ hp hc
  exact ⟨a, ja, hae, has, hah, hseat, runExtends_trans hxx'
    (runExtends_of_tally hv hj₁ hh₁ hq (mem_optimisticSupporters.mp ha).2.1)⟩

/-- **An honest seated ballot at or after the seed's slot extends the seed**: by
`gapBallotsAbove_of_frameWindow` at a later slot, and at the seed's own slot by
`HeadsTargetProposal` (the ballot targets `⟨B, PENDING⟩`). -/
theorem seed_below_ballot {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hb : b ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i' : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i' B) (hBs₀ : s₀ ≤ B.slot)
    (hcasts : HeadsTargetProposal r B) {a : HeadVote (Fintype.card V)} {ja : Nat}
    (hae : EmittedAt r a ja) (hah : r.2.point.HonestAt (r.2.key a.signer) r.2.horizon)
    (hseat : a.signer ∈ r.2.sel (.c1 a.slot)) (hBa : B.slot ≤ a.slot) (haN : a.slot ≤ N) :
    RunExtends r ⟨B.root, .pending⟩ a.target := by
  rcases Nat.lt_or_eq_of_le hBa with hlt | heq
  · exact gapBallotsAbove_of_frameWindow hh hnet hb hW hg hNb hB hBs₀ hcasts a ja hae hah hseat
      hlt haN
  · have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
    have hBpos : 0 < B.slot := by
      by_contra! h0
      have hz : B.slot = 0 := by omega
      have h1 : slotStart r s₀ ≤ slotStart r B.slot :=
        mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hBs₀) (by linarith only [hΔ])
      have h2 : slotStart r B.slot = 0 := by simp [hz, slotStart]
      linarith only [h1, h2, hg, le_max_right g 0, hΔ]
    rw [headsTargetProposal_iff.mp hcasts a ja hae heq.symm]
    exact ⟨B, honestProposal_mem_honestBlocks hh.1.1 hh.1.2 hB hBpos, .refl⟩

open Classical in
/-- **A previous-slot lock's target is comparable with the proposer's finalized block, inside a
frame window** (the `hFl` of `prevSlotLock_comparable`). Let `Q` be an honest proposal of slot
`s + 1` and `l` a lock of slot `s` held at an honest cut before `ts(Q.slot)`. Its writing read is
optimistic, so an honest seated supporter `a` of slot `s` extends the lock's target
(`honest_optimistic_supporter`). Given an earlier honest proposal `B` of slot in `[s₀, s]` whose
honest deadline casts target it (the seed `HeadsTargetProposal r B`), `a` extends `⟨B, PENDING⟩`
(`seed_below_ballot`), and the proposer's finalized block `F` is below `B`
(`proposal_floor_of_window`). So the lock's target and `⟨F, PENDING⟩` are both below `a`'s target,
hence comparable (`nodesComparable_of_common`). -/
theorem prevSlotLock_F_of_window {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hb : b ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i s : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hs : Q.slot = s + 1)
    (hQN : Q.slot ≤ N)
    (hHalf : 2 * ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats)
    {i' : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i' B) (hBs₀ : s₀ ≤ B.slot)
    (hBs : B.slot ≤ s) (hcasts : HeadsTargetProposal r B)
    {w : V} {n : Nat} (hn : n ≤ r.2.events.length) (hwn : r.2.point.HonestAt w (r.2.cutTime n))
    (hnt : r.2.cutTime n < slotStart r Q.slot) {l : Lock}
    (hl : l ∈ (Reads.atCut r w n).node.ac.locks) (hls : l.slot = s) :
    (∀ D ∈ HonestBlocks r, D.root = l.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key Q.proposer) i).node.fg.F D) ∨
      RunExtends r l.target ⟨(Reads.atCut r (r.2.key Q.proposer) i).node.fg.F.root, .pending⟩ := by
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hsm {u v : Nat} (huv : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huv) (by linarith only [hΔ])
  set y := r.2.key Q.proposer
  have hpos : 0 < Q.slot := by omega
  -- an honest seated supporter of the lock's writer extends the target
  obtain ⟨a, ja, hae, has, hah, hseat, hla⟩ :=
    prevSlotLock_supporter hv hHalf hn hwn (hs ▸ hnt) hl hls
  have hBa : RunExtends r ⟨B.root, .pending⟩ a.target :=
    seed_below_ballot hh hnet hb hW hg hNb hB hBs₀ hcasts hae hah (has ▸ hseat) (by omega)
      (by omega)
  -- the proposer's finalized block is below `B`
  obtain ⟨pp, e, he, -⟩ := proposal_call_logged hQ.1 hpos
  have hpp := (List.getElem?_eq_some_iff.mp he).1
  have hil : i < r.2.events.length := (isCall_of_log_index hpp).1
  have hit : evtTime r i = slotStart r Q.slot := Proposed.evtTime_eq_slotStart hQ.1
  have hyi : r.2.point.HonestAt y (evtTime r i) := fun hf =>
    hQ.2 (r.2.point.faultyAt_mono (by rw [hit]; linarith only [hΔ]) hf)
  have hBlo : slotStart r s₀ ≤ slotStart r B.slot := hsm hBs₀
  have hBhi : slotStart r B.slot ≤ slotStart r N + 2 * r.1.ΔAC := by
    have := hsm (show B.slot ≤ N by omega); linarith only [this, hΔ]
  have hFB0 := proposal_floor_of_window hW hh hB hBlo hBhi hpp hyi
    (by rw [hit]; exact hsm (by omega))
    (by rw [hit]; have := hsm hQN; linarith only [this, hΔ])
  obtain ⟨-, hF0⟩ := fgBeforeCall_mono (r := r) y i (Nat.zero_le pp)
  have hsubH := fgBeforeCall_honestBlocks hv (p := pp) hil hyi
  have hFB : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y i).node.fg.F B :=
    (Goldilocks.Anc.mono hsubH hF0).trans hFB0
  have hyc : r.2.point.HonestAt y (r.2.cutTime i) := fun hf => hyi (r.2.point.faultyAt_mono
    (hmono i (i + 1) (Nat.le_succ i) hil) hf)
  have hR := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
  have hFH : (Reads.atCut r y i).node.fg.F ∈ HonestBlocks r :=
    store_subset_honestBlocks hv hil.le hyc (Goldilocks.Store.cache_invariants _ _ _ _ hR).1
  have hFa : RunExtends r ⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩ a.target :=
    runExtends_trans (runExtends_pending_of_anc (honestChildBinds hv hnc) hFH hFB .pending) hBa
  rcases nodesComparable_iff.mp (nodesComparable_of_common hv hnc hFa hla) with hFl | hlF
  · left
    intro D hD hDr
    obtain ⟨D', hD', hD'r, hFD⟩ := honest_anc_of_runExtends hv hnc hFH rfl hFl
    obtain rfl : D' = D := (heldBlocks_coherent hv hnc).1 (honestBlocks_subset_held hD')
      (honestBlocks_subset_held hD) (hD'r.trans hDr.symm)
    exact hFD
  · exact Or.inr hlF

/-- **The proposer-frame line of a previous-slot fast lock in a frame window** (named premise of
`nextSlotFastCarry_of_window`): at the honest proposal `Q` of slot `s + 1`, for every fast lock
of slot `s` held at an honest cut before `ts(Q.slot)` and every block `R` of its target's root
held above the proposer's finalized block, `R` is in the viable tree of the proposer's erased
read frame, and for a FULL or EMPTY target it is a viable head or has a viable-tree child binding
the target's status. This is what the held status line gives in a drained run
(`viable_line_local` from `heldStatusLine_of_highLock`); in a frame window it follows from an
earlier honest proposal whose casts target it (`windowLockLine_of_seed`). -/
def WindowLockLine (r : (epbsSystem ep V).Run) (i : Nat) (Q : Beacon (Fintype.card V)) : Prop :=
  ∀ (w : V) (n : Nat) (l : Lock), n ≤ r.2.events.length →
    r.2.point.HonestAt w (r.2.cutTime n) → r.2.cutTime n < slotStart r Q.slot →
    l ∈ (Reads.atCut r w n).node.ac.locks → l.fast = true → l.slot + 1 = Q.slot →
    ∀ R ∈ (Reads.atCut r (r.2.key Q.proposer) i).node.fg.tree, R.root = l.target.root →
      (Reads.atCut r (r.2.key Q.proposer) i).node.fg.Anc
        (Reads.atCut r (r.2.key Q.proposer) i).node.fg.F R →
      let Φ := eraseFrame (Goldilocks.Node.frame
        (proposalRead ep r i (r.2.key Q.proposer) (4 * r.1.ΔAC * Q.slot)).node)
      eraseBlock R ∈ Φ.viableTree Φ.tree ∧ (l.target.status ≠ .pending →
        eraseBlock R ∈ Φ.viableHeads ∨ ∃ C ∈ Φ.viableTree Φ.tree,
          ChildBinds (eraseBlock R) C l.target.status)

theorem windowLockLine_iff {i : Nat} {Q : Beacon (Fintype.card V)} :
    WindowLockLine r i Q ↔ ∀ (w : V) (n : Nat) (l : Lock), n ≤ r.2.events.length →
      r.2.point.HonestAt w (r.2.cutTime n) → r.2.cutTime n < slotStart r Q.slot →
      l ∈ (Reads.atCut r w n).node.ac.locks → l.fast = true → l.slot + 1 = Q.slot →
      ∀ R ∈ (Reads.atCut r (r.2.key Q.proposer) i).node.fg.tree, R.root = l.target.root →
        (Reads.atCut r (r.2.key Q.proposer) i).node.fg.Anc
          (Reads.atCut r (r.2.key Q.proposer) i).node.fg.F R →
        let Φ := eraseFrame (Goldilocks.Node.frame
          (proposalRead ep r i (r.2.key Q.proposer) (4 * r.1.ΔAC * Q.slot)).node)
        eraseBlock R ∈ Φ.viableTree Φ.tree ∧ (l.target.status ≠ .pending →
          eraseBlock R ∈ Φ.viableHeads ∨ ∃ C ∈ Φ.viableTree Φ.tree,
            ChildBinds (eraseBlock R) C l.target.status) :=
  Iff.rfl

open Classical in
set_option backward.isDefEq.respectTransparency false in
/-- **The proposer-frame line of a node below an honest ballot after the seed, inside a frame
window.** At the honest proposal `Q` of slot `s + 1`, for a node `x` run-below the target of a
horizon-honest seated ballot `a` of slot in `[B.slot, N]` (`B` the seed), and every block `R` of
`x`'s root held above the proposer's finalized block, `R` is in the viable tree of the proposer's
erased read frame, and for a FULL or EMPTY `x` it is a viable head or has a viable-tree child
binding `x`'s status: `x` and `⟨B, PENDING⟩` are both below `a`'s target, so comparable
(`seed_below_ballot`), and `windowLockLine_of_seed`'s argument applies. -/
theorem lockLine_viable_of_ballot {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hb : b ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i s : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hs : Q.slot = s + 1)
    (hQN : Q.slot ≤ N)
    {i' : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i' B) (hBs₀ : s₀ ≤ B.slot)
    (hBs : B.slot ≤ s) (hcasts : HeadsTargetProposal r B)
    {a : HeadVote (Fintype.card V)} {ja : Nat} (hae : EmittedAt r a ja)
    (hah : r.2.point.HonestAt (r.2.key a.signer) r.2.horizon)
    (hseat : a.signer ∈ r.2.sel (.c1 a.slot)) (hBa' : B.slot ≤ a.slot) (haN : a.slot ≤ N)
    {x : Node} (hla : RunExtends r x a.target) :
    ∀ R ∈ (Reads.atCut r (r.2.key Q.proposer) i).node.fg.tree, R.root = x.root →
      (Reads.atCut r (r.2.key Q.proposer) i).node.fg.Anc
        (Reads.atCut r (r.2.key Q.proposer) i).node.fg.F R →
      let Φ := eraseFrame (Goldilocks.Node.frame
        (proposalRead ep r i (r.2.key Q.proposer) (4 * r.1.ΔAC * Q.slot)).node)
      eraseBlock R ∈ Φ.viableTree Φ.tree ∧ (x.status ≠ .pending →
        eraseBlock R ∈ Φ.viableHeads ∨ ∃ C ∈ Φ.viableTree Φ.tree,
          ChildBinds (eraseBlock R) C x.status) := by
  set y := r.2.key Q.proposer
  set S := (Reads.atCut r y i).node.fg with hSdef
  intro R hR hRr hFR
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hsm {u v : Nat} (huv : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huv) (by linarith only [hΔ])
  have hpos : 0 < Q.slot := by omega
  have hBpos : 0 < B.slot := by
    by_contra! h0
    have hz : B.slot = 0 := by omega
    have h1 := hsm hBs₀
    have h2 : slotStart r B.slot = 0 := by simp [hz, slotStart]
    linarith only [h1, h2, hg, le_max_right g 0, hΔ]
  have hBa : RunExtends r ⟨B.root, .pending⟩ a.target :=
    seed_below_ballot hh hnet hb hW hg hNb hB hBs₀ hcasts hae hah hseat hBa' haN
  -- the proposer's store at its proposal
  obtain ⟨pp, e, he, -⟩ := proposal_call_logged hQ.1 hpos
  have hpp := (List.getElem?_eq_some_iff.mp he).1
  have h0 : 0 < (eventLog r y i).length := lt_of_le_of_lt (Nat.zero_le _) hpp
  have hil : i < r.2.events.length := (isCall_of_log_index hpp).1
  have hit : evtTime r i = slotStart r Q.slot := Proposed.evtTime_eq_slotStart hQ.1
  have hyi : r.2.point.HonestAt y (evtTime r i) := fun hf =>
    hQ.2 (r.2.point.faultyAt_mono (by rw [hit]; linarith only [hΔ]) hf)
  have hyc : r.2.point.HonestAt y (r.2.cutTime i) := fun hf => hyi (r.2.point.faultyAt_mono
    (hmono i (i + 1) (Nat.le_succ i) hil) hf)
  have hilo : slotStart r s₀ ≤ evtTime r i := by rw [hit]; exact hsm (by omega)
  have hihi : evtTime r i ≤ slotStart r N + 2 * r.1.ΔAC := by
    rw [hit]; have := hsm hQN; linarith only [this, hΔ]
  have hiz : evtTime r i ≤ b := hihi.trans hNb
  have hS0 : fgBeforeCall r y i 0 = S := rfl
  have hreachS := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
  have hsubS : S.tree ⊆ HonestBlocks r := store_subset_honestBlocks hv hil.le hyc
  have hcoh := honestBlocks_coherent hh.1
  -- `B` is held and viable there
  have hBlo : slotStart r s₀ ≤ slotStart r B.slot := hsm hBs₀
  have hBhi : slotStart r B.slot ≤ slotStart r N + 2 * r.1.ΔAC := by
    have := hsm (show B.slot ≤ N by omega); linarith only [this, hΔ]
  have hFB : Goldilocks.Anc (HonestBlocks r) S.F B :=
    proposal_floor_of_window hW hh hB hBlo hBhi h0 hyi hilo hihi
  have hit' : evtTime r i' = slotStart r B.slot := Proposed.evtTime_eq_slotStart hB.1
  have hxB : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i') := fun hf =>
    hB.2 (r.2.point.faultyAt_mono (by rw [hit']; linarith only [hΔ]) hf)
  have hdl : deadline r y i (max (evtTime r i') g) r.1.ΔAC ≤ evtTime r i := by
    have h := Family.deadline_le (r := r) (y := y) (k := i) (τ := max (evtTime r i') g)
      (δ := r.1.ΔAC) (S := max g 0) (fun j' _ hj' => by
        obtain ⟨t, ht'⟩ := Family.restart_event hv hj'
        rw [Family.evtTime_of ht']
        exact restart_event_le_gst_of_healthy hv hh.2.2 (List.mem_of_getElem? ht'))
    have hgB : max g 0 ≤ slotStart r B.slot := by linarith only [hg, hBlo, hΔ]
    have hm : max (max (evtTime r i') g) (max g 0) = slotStart r B.slot := by
      rw [hit', max_assoc, max_eq_right (le_max_left g 0), max_eq_left hgB]
    rw [hm] at h
    have hBQ := hsm (show B.slot + 1 ≤ Q.slot by omega)
    have hsucc : slotStart r (B.slot + 1) = slotStart r B.slot + 4 * r.1.ΔAC := by
      simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    rw [hit]; linarith only [h, hBQ, hsucc, hΔ]
  have hBS : B ∈ S.tree := by
    have h := held_at_close_of_served_block hnet hxB
      (Or.inl (proposal_own_accept hv hnc hB hBpos).1) hyi h0 hiz hdl hFB
    rw [hS0] at h
    exact h
  have hFBS : S.Anc S.F B := store_anc_of_honest_anc hcoh hsubS hFB hBS
  have hBv : S.IsViable B := by
    have hL := proposal_lineHeight hW hh hB hBlo hBhi
    obtain ⟨hl1, hl2⟩ := lineHeight_iff.mp hL y i 0 h0 hyi hilo hihi (hS0 ▸ hBS)
    exact isViable_of_frameWindow hW hh.1 h0 hyi hilo hihi (hS0 ▸ hBS) hl1 hl2
  -- the erased proposer frame is the erasure of `S`'s frame
  have hfg : (proposalRead ep r i y (4 * r.1.ΔAC * Q.slot)).node.fg = S := by
    have h := proposalRead_fg_eq_atCut r y i s
    rw [show slotStart r (s + 1) = 4 * r.1.ΔAC * Q.slot by rw [← hs]; rfl] at h
    exact h
  have hΦ : Goldilocks.Node.frame (proposalRead ep r i y (4 * r.1.ΔAC * Q.slot)).node =
      S.toFrame := by
    change (proposalRead ep r i y (4 * r.1.ΔAC * Q.slot)).node.fg.toFrame = S.toFrame
    rw [hfg]
  intro Φ
  have hΦ' : Φ = eraseFrame S.toFrame := by simp only [Φ]; rw [hΦ]
  rw [hΦ']
  have frame_anc : ∀ {X W : Beacon (Fintype.card V)}, S.Anc S.F X → S.Anc X W →
      S.toFrame.Anc X W := by
    intro X W hFX hXW
    induction hXW with
    | refl => exact .refl
    | @tail Y W' hXY hYW ih =>
      exact ih.tail ⟨⟨hYW.1, hFX.trans hXY⟩, ⟨hYW.2.1, (hFX.trans hXY).tail hYW⟩, hYW.2.2⟩
  have inVT : ∀ {X W : Beacon (Fintype.card V)}, X ∈ S.tree → S.Anc S.F X → W ∈ S.tree →
      S.Anc X W → S.IsViable W →
      eraseBlock X ∈ (eraseFrame S.toFrame).viableTree (eraseFrame S.toFrame).tree :=
    fun {X W} hX hFX hW hXW hWv => ⟨⟨X, ⟨hX, hFX⟩, rfl⟩, anc_erase (frame_anc .refl hFX),
      eraseBlock W, ⟨W, ⟨hW, hFX.trans hXW⟩, rfl⟩, ⟨W, ⟨hW, hFX.trans hXW, hWv⟩, rfl⟩,
      anc_erase (frame_anc hFX hXW)⟩
  have hRH : R ∈ HonestBlocks r := hsubS hR
  have hBH : B ∈ HonestBlocks r := hsubS hBS
  have hte : x = ⟨R.root, x.status⟩ := by
    cases hxt : x; rw [hxt] at hRr; simp only [Node.mk.injEq, and_true]; exact hRr.symm
  rcases nodesComparable_iff.mp (nodesComparable_of_common hv hnc hBa hla) with hBl | hlB
  · -- the target is at or above `⟨B, PENDING⟩`: `R` is above `B`, hence viable
    obtain ⟨R', hR', hR'r, hBR'⟩ := honest_anc_of_runExtends hv hnc hBH rfl hBl
    obtain rfl : R' = R := hcoh.1 hR' hRH (hR'r.trans hRr.symm)
    have hBRS : S.Anc B R' := store_anc_of_honest_anc hcoh hsubS hBR' hR
    have hRv : S.IsViable R' := by
      have hle : (S.σ B.root).h ≤ (S.σ R'.root).h :=
        Goldilocks.Healing.h_le_of_store_anc hreachS hBRS
      rcases hBv with h1 | ⟨h1, h2⟩
      · exact Or.inl (h1.trans hle)
      · by_cases hlt : S.hmax ≤ (S.σ R'.root).h
        · exact Or.inl hlt
        · exact Or.inr ⟨by omega, h2.imp_right fun hJ => hJ.trans hBRS⟩
    exact ⟨inVT hR hFR hR .refl hRv, fun _ => Or.inl ⟨R', ⟨hR, hFR, hRv⟩, rfl⟩⟩
  · -- the target is below `⟨B, PENDING⟩`: `R` and its status child are below `B`
    obtain ⟨B', hB', hB'r, hRB'⟩ := honest_anc_of_runExtends hv hnc hRH hRr hlB
    obtain rfl : B' = B := hcoh.1 hB' hBH hB'r
    have hRBS : S.Anc R B' := store_anc_of_honest_anc hcoh hsubS hRB' hBS
    refine ⟨inVT hR hFR hBS hRBS hBv, fun hst => Or.inr ?_⟩
    obtain ⟨B0, hB0, hE⟩ := runExtends_iff.mp hlB
    rw [hte] at hE
    rcases hE.cases_head with heq | ⟨x, ⟨D, hD, hDr, hpe | ⟨hxp, C, hC, hCx, hbind⟩⟩, htail⟩
    · exact absurd (congrArg Node.status heq) hst
    · exact absurd hpe.1 hst
    have hDR : D = R := hcoh.1 hD hRH hDr
    rw [hDR] at hbind
    obtain ⟨B'', hB'', hB''r, hCB⟩ := honest_anc_of_runExtends hv hnc hC hCx ⟨B0, hB0, htail⟩
    obtain rfl : B'' = B' := hcoh.1 hB'' hBH hB''r
    have hCBS : S.Anc C B'' := store_anc_of_honest_anc hcoh hsubS hCB hBS
    have hCS : C ∈ S.tree := anc_mem_left hCBS hBS
    have hRC : S.Anc R C := (show S.Anc R R from .refl).tail ⟨hR, hCS, hbind.1⟩
    exact ⟨eraseBlock C, inVT hCS (hFR.trans hRC) hBS hCBS hBv, hbind⟩

open Classical in
set_option backward.isDefEq.respectTransparency false in
/-- **The proposer-frame line of a previous-slot fast lock, inside a frame window, from the seed**
(`WindowLockLine` holds). The seed proposal `B` is held and viable at the proposer's store
(`held_at_close_of_served_block`; `proposal_lineHeight` with `isViable_of_frameWindow`), and the
lock's target and `⟨B, PENDING⟩` are both below an honest supporter's target, so comparable. If the
target is at or above `⟨B, PENDING⟩`, its block `R` is above `B`, hence viable (heights grow along
the store's ancestry, and a tight cut's justification below `B` is below `R`). Otherwise `R` is
below `B`, so in the viable tree, and for a FULL or EMPTY target the first edge from it goes to a
child binding the target's status that is below `B`, hence in the viable tree too. -/
theorem windowLockLine_of_seed {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hb : b ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i s : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hs : Q.slot = s + 1)
    (hQN : Q.slot ≤ N)
    (hHalf : 2 * ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats)
    {i' : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i' B) (hBs₀ : s₀ ≤ B.slot)
    (hBs : B.slot ≤ s) (hcasts : HeadsTargetProposal r B) :
    WindowLockLine r i Q := by
  rw [windowLockLine_iff]
  set y := r.2.key Q.proposer
  set S := (Reads.atCut r y i).node.fg with hSdef
  intro w n l hn hwn hnt hl _ hls R hR hRr hFR
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hsm {u v : Nat} (huv : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huv) (by linarith only [hΔ])
  have hpos : 0 < Q.slot := by omega
  have hBpos : 0 < B.slot := by
    by_contra! h0
    have hz : B.slot = 0 := by omega
    have h1 := hsm hBs₀
    have h2 : slotStart r B.slot = 0 := by simp [hz, slotStart]
    linarith only [h1, h2, hg, le_max_right g 0, hΔ]
  obtain ⟨a, ja, hae, has, hah, hseat, hla⟩ :=
    prevSlotLock_supporter hv hHalf hn hwn (hs ▸ hnt) hl (by omega)
  exact lockLine_viable_of_ballot hh hnet hb hW hg hNb hQ hs hQN hB hBs₀ hBs hcasts hae hah
    (has ▸ hseat) (by omega) (by omega) hla R hR hRr hFR

open Classical in
set_option backward.isDefEq.respectTransparency false in
/-- **`NextSlotFastCarry` at an honest proposal in a frame window** (no reset, no `DrainedAt`).
For the honest proposal `Q` with `s₀ + 2k ≤ Q.slot` and `Q.slot + 1 ≤ N`, in a healthy run served
through `ts(N) + 2Δ` with the frame window `[ts(s₀), ts(N) + 2Δ]` after `max g 0 + 4Δ ≤ ts(s₀)`:
`nextSlotFastCarry_of_frameDomain_noF`, with each previous-slot fast lock's target comparable with
the proposer's finalized block (`prevSlotLock_F_of_window`, from the seed `hSeed`: an earlier
honest proposal of slot in `[s₀, Q.slot - k]` whose honest deadline casts target it), and the
target's line in the proposer's domain (`proposerDomain_of_viable`, from an honest seated supporter
of the lock's writer and the proposer-frame line `windowLockLine_of_seed`). -/
theorem nextSlotFastCarry_of_window {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hb : b ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hmargin : s₀ + 2 * ep.k ≤ Q.slot) (hQN : Q.slot + 1 ≤ N)
    (hSeed : ∃ (i' : Nat) (B : Beacon (Fintype.card V)), HonestProposal r i' B ∧
      HeadsTargetProposal r B ∧ s₀ ≤ B.slot ∧ B.slot + ep.k ≤ Q.slot) :
    NextSlotFastCarry r Q := by
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hk2 := ep.two_le_k
  obtain ⟨avail, hAdm⟩ := hh.2.1
  have hHl := hh.2.2
  have : Nonempty V := ⟨r.2.key Q.proposer⟩
  set s := Q.slot - 1 with hsdef
  have hs : Q.slot = s + 1 := by omega
  have hpos : 0 < Q.slot := by omega
  have hsm {u v : Nat} (huv : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huv) (by linarith only [hΔ])
  have hgs : g ≤ 4 * r.1.ΔAC * s := by
    have h1 := hsm (show s₀ ≤ s by omega)
    change slotStart r s₀ ≤ 4 * r.1.ΔAC * s at h1
    linarith only [h1, hg, le_max_left g 0, hΔ]
  have hit : evtTime r i = slotStart r Q.slot := Proposed.evtTime_eq_slotStart hQ.1
  have hz : evtTime r i ≤ b := by
    rw [hit]; have := hsm (show Q.slot ≤ N by omega); linarith only [this, hNb, hΔ]
  have hFk := committeeHonestHalf_of_healthy_gst hv hHl hgs
  have hHalf : 2 * ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats := by
    have hstart : 4 * r.1.ΔAC * s ≤ r.2.horizon := by
      have h2 : (4 * r.1.ΔAC * Q.slot : Time) ≤ r.2.horizon :=
        (hv.in_horizon _ (List.mem_of_getElem? hQ.1.1)).2
      have h3 := hsm (show s ≤ Q.slot by omega)
      change 4 * r.1.ΔAC * (s : Time) ≤ 4 * r.1.ΔAC * Q.slot at h3
      linarith only [h2, h3]
    exact committeeHonestHalf_iff.mp hFk s le_rfl hstart
  obtain ⟨i', B, hB, hcasts, hBs₀, hBQ⟩ := hSeed
  have hLine := windowLockLine_of_seed hh hnet hb hW hg hNb hQ hs (by omega) hHalf hB hBs₀
    (by omega) hcasts
  have hgw : g ≤ slotStart r (Q.slot - 1) := hgs
  refine nextSlotFastCarry_of_frameDomain_noF hv hnc hnet hQ.1 hs hQ.2 hz
    (restarts_le_of_healthy hv hHl hgs _ i) hgs (honestEmitsOnce_of_run hv) hHalf hHl hgs
    fun w n l hn hwn hnt hl hlf hls => ⟨prevSlotLock_F_of_window hh hnet hb hW hg hNb hQ hs
      (by omega) hHalf hB hBs₀ (by omega) hcasts hn hwn hnt hl (by omega), ?_⟩
  rintro ⟨R, hR, hRr, hFR⟩
  -- an honest supporter of the lock's writer extends the target
  obtain ⟨a, ja, hae, has, -, -, hla⟩ :=
    prevSlotLock_supporter hv hHalf hn hwn (hs ▸ hnt) hl (by omega)
  obtain ⟨hbV, hTop⟩ := windowLockLine_iff.mp hLine w n l hn hwn hnt hl hlf hls R hR hRr hFR
  have hyi : r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r i) := fun hf =>
    hQ.2 (r.2.point.faultyAt_mono (by rw [hit]; linarith only [hΔ]) hf)
  exact proposerDomain_of_viable hv hnc hAdm.2.2.1 hAdm.2.2.2 hnet hHl hQ.1 hpos hyi
    (proposal_isCall hQ.1 hpos) hz hgw hae (by omega) hla hbV hRr.symm hTop

/-- **Named input (`hFB`): the proposer's finalized block is below the previous slot's honest HEAD
targets.** At the proposal `Q` (event `i`), the finalized block of the proposer's store at the cut
before the event is below the block of every horizon-honest HEAD target of slot `Q.slot − 1`. -/
def ProposerFloorPrev (r : (epbsSystem ep V).Run) (i : Nat) (Q : Beacon (Fintype.card V)) :
    Prop :=
  ∀ a j, EmittedAt r a j → a.slot + 1 = Q.slot →
    r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
    ∀ D ∈ HonestBlocks r, D.root = a.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key Q.proposer) i).node.fg.F D

theorem proposerFloorPrev_iff {i : Nat} {Q : Beacon (Fintype.card V)} :
    ProposerFloorPrev r i Q ↔ ∀ a j, EmittedAt r a j → a.slot + 1 = Q.slot →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ D ∈ HonestBlocks r, D.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key Q.proposer) i).node.fg.F D :=
  Iff.rfl

/-- **Named input (`hFB`, node form): the proposer's finalized block is comparable with the
previous slot's honest HEAD targets.** At the proposal `Q` (event `i`), the node
`⟨F, PENDING⟩` of the finalized block `F` of the proposer's store at the cut before the event is
below or above every horizon-honest HEAD target of slot `Q.slot − 1`. Implied by
`ProposerFloorPrev` (`proposerNodeFloorPrev_of_floor`). -/
def ProposerNodeFloorPrev (r : (epbsSystem ep V).Run) (i : Nat) (Q : Beacon (Fintype.card V)) :
    Prop :=
  ∀ a j, EmittedAt r a j → a.slot + 1 = Q.slot →
    r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
    RunExtends r ⟨(Reads.atCut r (r.2.key Q.proposer) i).node.fg.F.root, .pending⟩ a.target ∨
      RunExtends r a.target ⟨(Reads.atCut r (r.2.key Q.proposer) i).node.fg.F.root, .pending⟩

theorem proposerNodeFloorPrev_iff {i : Nat} {Q : Beacon (Fintype.card V)} :
    ProposerNodeFloorPrev r i Q ↔ ∀ a j, EmittedAt r a j → a.slot + 1 = Q.slot →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      RunExtends r ⟨(Reads.atCut r (r.2.key Q.proposer) i).node.fg.F.root, .pending⟩ a.target ∨
        RunExtends r a.target ⟨(Reads.atCut r (r.2.key Q.proposer) i).node.fg.F.root, .pending⟩ :=
  Iff.rfl

/-- The finalized block of an honest proposer's store at the cut before its proposal is an honest
block. -/
private theorem proposerF_honest (hv : (epbsSystem ep V).Valid r) {i : Nat}
    {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hpos : 0 < Q.slot) :
    (Reads.atCut r (r.2.key Q.proposer) i).node.fg.F ∈ HonestBlocks r := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  obtain ⟨pp, e, he, -⟩ := proposal_call_logged hQ.1 hpos
  have hpp := (List.getElem?_eq_some_iff.mp he).1
  have hil : i < r.2.events.length := (isCall_of_log_index hpp).1
  have hit : evtTime r i = slotStart r Q.slot := Proposed.evtTime_eq_slotStart hQ.1
  have hyi : r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r i) := fun hf =>
    hQ.2 (r.2.point.faultyAt_mono (by rw [hit]; linarith only [hΔ]) hf)
  have hyc : r.2.point.HonestAt (r.2.key Q.proposer) (r.2.cutTime i) := fun hf =>
    hyi (r.2.point.faultyAt_mono (hmono i (i + 1) (Nat.le_succ i) hil) hf)
  have hR := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key Q.proposer) i)).1
  exact store_subset_honestBlocks hv hil.le hyc (Goldilocks.Store.cache_invariants _ _ _ _ hR).1

/-- **The block floor gives the node floor**: an honest HEAD's target is named by a block of its
voter's store after the cast (`emitted_target_held`), so the finalized block below that block
puts `⟨F, PENDING⟩` below the target (`runExtends_pending_of_anc`). -/
theorem proposerNodeFloorPrev_of_floor (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {i : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hpos : 0 < Q.slot) (hFB : ProposerFloorPrev r i Q) :
    ProposerNodeFloorPrev r i Q := by
  rw [proposerNodeFloorPrev_iff]
  intro a j ha has hah
  left
  obtain ⟨q, hq, hqa, -⟩ := emittedAt_iff.mp ha
  obtain ⟨T, hT, hTr⟩ := emitted_target_held hv hq hqa
  have hjl := emittedAt_lt_length hv ha
  have hjh : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (j + 1)) := fun hf =>
    hah (r.2.point.faultyAt_mono (by
      have := (show r.2.ExecutionValid from hv).in_horizon _ (List.getElem_mem hjl)
      simp only [Model.Run.cutTime, List.getElem?_eq_getElem hjl]
      exact this.2) hf)
  have hTH : T ∈ HonestBlocks r := store_subset_honestBlocks hv hjl hjh hT
  have h := runExtends_pending_of_anc (honestChildBinds hv hnc) (proposerF_honest hv hQ hpos)
    (proposerFloorPrev_iff.mp hFB a j ha has hah T hTH hTr) a.target.status
  rwa [hTr] at h

open Classical in
/-- **A previous-slot lock's target is comparable with the proposer's finalized block, from the
node floor**: an honest seated supporter's target `a` extends the lock's target
(`prevSlotLock_supporter`) and is comparable with `⟨F, PENDING⟩` (`ProposerNodeFloorPrev`). If
`⟨F, PENDING⟩` is below `a`, the lock's target and `⟨F, PENDING⟩` are comparable as two nodes
below `a`; if `a` is below `⟨F, PENDING⟩`, so is the lock's target. -/
theorem prevSlotLock_F_of_nodeFloor (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {i s : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hs : Q.slot = s + 1)
    (hHalf : 2 * ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats)
    (hFB : ProposerNodeFloorPrev r i Q)
    {w : V} {n : Nat} (hn : n ≤ r.2.events.length) (hwn : r.2.point.HonestAt w (r.2.cutTime n))
    (hnt : r.2.cutTime n < slotStart r Q.slot) {l : Lock}
    (hl : l ∈ (Reads.atCut r w n).node.ac.locks) (hls : l.slot = s) :
    (∀ D ∈ HonestBlocks r, D.root = l.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key Q.proposer) i).node.fg.F D) ∨
      RunExtends r l.target ⟨(Reads.atCut r (r.2.key Q.proposer) i).node.fg.F.root, .pending⟩ := by
  obtain ⟨a, ja, hae, has, hah, -, hla⟩ := prevSlotLock_supporter hv hHalf hn hwn (hs ▸ hnt) hl hls
  rcases proposerNodeFloorPrev_iff.mp hFB a ja hae (by omega) hah with hFa | haF
  · have hFH := proposerF_honest hv hQ (by omega)
    rcases nodesComparable_iff.mp (nodesComparable_of_common hv hnc hFa hla) with hFl | hlF
    · left
      intro D' hD' hD'r
      obtain ⟨D'', hD'', hD''r, hFD'⟩ := honest_anc_of_runExtends hv hnc hFH rfl hFl
      obtain rfl : D'' = D' := (heldBlocks_coherent hv hnc).1 (honestBlocks_subset_held hD'')
        (honestBlocks_subset_held hD') (hD''r.trans hD'r.symm)
      exact hFD'
    · exact Or.inr hlF
  · exact Or.inr (runExtends_trans hla haF)

open Classical in
/-- **A previous-slot lock's target is comparable with the proposer's finalized block, without a
seed**: both are below an honest seated supporter's target (`prevSlotLock_supporter`, and the
finalized block below that target by `ProposerFloorPrev`). The conclusion of
`prevSlotLock_F_of_window`. -/
theorem prevSlotLock_F_of_floor (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {i s : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hs : Q.slot = s + 1)
    (hHalf : 2 * ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats)
    (hFB : ProposerFloorPrev r i Q)
    {w : V} {n : Nat} (hn : n ≤ r.2.events.length) (hwn : r.2.point.HonestAt w (r.2.cutTime n))
    (hnt : r.2.cutTime n < slotStart r Q.slot) {l : Lock}
    (hl : l ∈ (Reads.atCut r w n).node.ac.locks) (hls : l.slot = s) :
    (∀ D ∈ HonestBlocks r, D.root = l.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key Q.proposer) i).node.fg.F D) ∨
      RunExtends r l.target ⟨(Reads.atCut r (r.2.key Q.proposer) i).node.fg.F.root, .pending⟩ := by
  exact prevSlotLock_F_of_nodeFloor hv hnc hQ hs hHalf
    (proposerNodeFloorPrev_of_floor hv hnc hQ (by omega) hFB) hn hwn hnt hl hls

/-- **The proposer-frame line of a previous-slot fast lock, over its effective target**
(`WindowLockLine` with the status clause asked of `effTarget r l`): every block `R` of the target's
root held above the proposer's finalized block is in the viable tree of the proposer's erased read
frame, and for a FULL or EMPTY effective target it is a viable head or has a viable-tree child
binding that status. A presented EMPTY target that no honest exact-target ballot chose is
effectively PENDING, so only the first clause is asked of it. -/
def WindowLockLineEff (r : (epbsSystem ep V).Run) (i : Nat) (Q : Beacon (Fintype.card V)) :
    Prop :=
  ∀ (w : V) (n : Nat) (l : Lock), n ≤ r.2.events.length →
    r.2.point.HonestAt w (r.2.cutTime n) → r.2.cutTime n < slotStart r Q.slot →
    l ∈ (Reads.atCut r w n).node.ac.locks → l.fast = true → l.slot + 1 = Q.slot →
    ∀ R ∈ (Reads.atCut r (r.2.key Q.proposer) i).node.fg.tree, R.root = l.target.root →
      (Reads.atCut r (r.2.key Q.proposer) i).node.fg.Anc
        (Reads.atCut r (r.2.key Q.proposer) i).node.fg.F R →
      let Φ := eraseFrame (Goldilocks.Node.frame
        (proposalRead ep r i (r.2.key Q.proposer) (4 * r.1.ΔAC * Q.slot)).node)
      eraseBlock R ∈ Φ.viableTree Φ.tree ∧ ((effTarget r l).status ≠ .pending →
        eraseBlock R ∈ Φ.viableHeads ∨ ∃ C ∈ Φ.viableTree Φ.tree,
          ChildBinds (eraseBlock R) C (effTarget r l).status)

theorem windowLockLineEff_iff {i : Nat} {Q : Beacon (Fintype.card V)} :
    WindowLockLineEff r i Q ↔ ∀ (w : V) (n : Nat) (l : Lock), n ≤ r.2.events.length →
      r.2.point.HonestAt w (r.2.cutTime n) → r.2.cutTime n < slotStart r Q.slot →
      l ∈ (Reads.atCut r w n).node.ac.locks → l.fast = true → l.slot + 1 = Q.slot →
      ∀ R ∈ (Reads.atCut r (r.2.key Q.proposer) i).node.fg.tree, R.root = l.target.root →
        (Reads.atCut r (r.2.key Q.proposer) i).node.fg.Anc
          (Reads.atCut r (r.2.key Q.proposer) i).node.fg.F R →
        let Φ := eraseFrame (Goldilocks.Node.frame
          (proposalRead ep r i (r.2.key Q.proposer) (4 * r.1.ΔAC * Q.slot)).node)
        eraseBlock R ∈ Φ.viableTree Φ.tree ∧ ((effTarget r l).status ≠ .pending →
          eraseBlock R ∈ Φ.viableHeads ∨ ∃ C ∈ Φ.viableTree Φ.tree,
            ChildBinds (eraseBlock R) C (effTarget r l).status) :=
  Iff.rfl

/-- **The raw line gives the effective one**: a FULL or EMPTY effective target is the raw
target. -/
theorem windowLockLineEff_of_raw {i : Nat} {Q : Beacon (Fintype.card V)}
    (h : WindowLockLine r i Q) : WindowLockLineEff r i Q := by
  rw [windowLockLineEff_iff]
  intro w n l hn hwn hnt hl hlf hls R hR hRr hFR
  obtain ⟨h1, h2⟩ := windowLockLine_iff.mp h w n l hn hwn hnt hl hlf hls R hR hRr hFR
  refine ⟨h1, fun hst => ?_⟩
  have he := effTarget_eq_of_status_ne_pending hst
  rw [he] at hst ⊢
  exact h2 hst

open Classical in
set_option backward.isDefEq.respectTransparency false in
/-- **`NextSlotFastCarryEff` at a warm proposal from the node floor**: as
`nextSlotFastCarryEff_of_window_warm`, with the proposer's floor in node form
(`ProposerNodeFloorPrev`, through `prevSlotLock_F_of_nodeFloor`). -/
theorem nextSlotFastCarryEff_of_window_warm_nodeFloor {g b : Time} {s₀ N : Nat}
    (hh : HealthyRun r g) (hnet : NetService r g b)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hmargin : s₀ + 2 * ep.k ≤ Q.slot) (hQN : Q.slot + 1 ≤ N)
    (hFB : ProposerNodeFloorPrev r i Q) (hLine : WindowLockLineEff r i Q) :
    NextSlotFastCarryEff r Q := by
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hk2 := ep.two_le_k
  obtain ⟨avail, hAdm⟩ := hh.2.1
  have hHl := hh.2.2
  have : Nonempty V := ⟨r.2.key Q.proposer⟩
  set s := Q.slot - 1 with hsdef
  have hs : Q.slot = s + 1 := by omega
  have hpos : 0 < Q.slot := by omega
  have hsm {u v : Nat} (huv : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huv) (by linarith only [hΔ])
  have hgs : g ≤ 4 * r.1.ΔAC * s := by
    have h1 := hsm (show s₀ ≤ s by omega)
    change slotStart r s₀ ≤ 4 * r.1.ΔAC * s at h1
    linarith only [h1, hg, le_max_left g 0, hΔ]
  have hit : evtTime r i = slotStart r Q.slot := Proposed.evtTime_eq_slotStart hQ.1
  have hz : evtTime r i ≤ b := by
    rw [hit]; have := hsm (show Q.slot ≤ N by omega); linarith only [this, hNb, hΔ]
  have hFk := committeeHonestHalf_of_healthy_gst hv hHl hgs
  have hHalf : 2 * ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats := by
    have hstart : 4 * r.1.ΔAC * s ≤ r.2.horizon := by
      have h2 : (4 * r.1.ΔAC * Q.slot : Time) ≤ r.2.horizon :=
        (hv.in_horizon _ (List.mem_of_getElem? hQ.1.1)).2
      have h3 := hsm (show s ≤ Q.slot by omega)
      change 4 * r.1.ΔAC * (s : Time) ≤ 4 * r.1.ΔAC * Q.slot at h3
      linarith only [h2, h3]
    exact committeeHonestHalf_iff.mp hFk s le_rfl hstart
  have hgw : g ≤ slotStart r (Q.slot - 1) := hgs
  have hyi : r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r i) := fun hf =>
    hQ.2 (r.2.point.faultyAt_mono (by rw [hit]; linarith only [hΔ]) hf)
  have hQH := honestProposal_mem_honestBlocks hv hnc hQ hpos
  have hrs := restarts_le_of_healthy hv hHl hgs (r.2.key Q.proposer) i
  have hσF := committeeHonestHalf_of_healthy_gst hv hHl hgs
  rw [nextSlotFastCarryEff_iff]
  intro w n hn hwn hnt l hl hlf hls
  have hFl := prevSlotLock_F_of_nodeFloor hv hnc hQ hs hHalf hFB hn hwn hnt hl (by omega)
  obtain ⟨a, ja, hae, has, -, -, hla⟩ :=
    prevSlotLock_supporter hv hHalf hn hwn (hs ▸ hnt) hl (by omega)
  have hLn := windowLockLineEff_iff.mp hLine w n l hn hwn hnt hl hlf hls
  rcases effTarget_cases (r := r) (l := l) with he | ⟨he, -⟩
  · rw [he]
    refine prevSlotLock_comparable hv hnc hnet hQ.1 hs hyi (proposal_isCall hQ.1 hpos) hz hrs hgs
      (honestEmitsOnce_of_run hv) hHalf hQH hn hwn hnt hl hlf hσF le_rfl (by omega) hFl ?_
    rintro ⟨R, hR, hRr, hFR⟩
    obtain ⟨hbV, hTop⟩ := hLn R hR hRr hFR
    rw [he] at hTop
    exact proposerDomain_of_viable hv hnc hAdm.2.2.1 hAdm.2.2.2 hnet hHl hQ.1 hpos hyi
      (proposal_isCall hQ.1 hpos) hz hgw hae (by omega) hla hbV hRr.symm hTop
  · have htl := effTarget_runExtends_of_held hv hn hwn hl
    rw [he] at htl ⊢
    refine prevSlotLock_comparable_pending hv hnc hnet hQ.1 hs hyi (proposal_isCall hQ.1 hpos) hz
      hrs hgs (honestEmitsOnce_of_run hv) hHalf hQH hn hwn hnt hl hlf hσF le_rfl (by omega) hFl ?_
    rintro ⟨R, hR, hRr, hFR⟩
    obtain ⟨hbV, -⟩ := hLn R hR hRr hFR
    exact proposerDomain_of_viable hv hnc hAdm.2.2.1 hAdm.2.2.2 hnet hHl hQ.1 hpos hyi
      (proposal_isCall hQ.1 hpos) hz hgw hae (by omega) (runExtends_trans htl hla) hbV hRr.symm
      (fun h => (h rfl).elim)

/-- **`NextSlotFastCarryEff` at a warm honest proposal in a frame window, without a seed**
(`nextSlotFastCarry_of_window` with `hSeed` removed, over effective lock targets). The
previous-slot locks' comparability with the proposer's finalized block is
`prevSlotLock_F_of_floor` from the named input `hFB` (`ProposerFloorPrev`), and their
proposer-frame line is the named input `hLine` (`WindowLockLineEff`). An effective target equal to
the raw target goes through `prevSlotLock_comparable`; an effectively PENDING one through
`prevSlotLock_comparable_pending`, whose walk domain is asked only below `⟨root, PENDING⟩`. The
window itself is not used: its role was the seed's. -/
theorem nextSlotFastCarryEff_of_window_warm {g b : Time} {s₀ N : Nat}
    (hh : HealthyRun r g) (hnet : NetService r g b)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hmargin : s₀ + 2 * ep.k ≤ Q.slot) (hQN : Q.slot + 1 ≤ N)
    (hFB : ProposerFloorPrev r i Q) (hLine : WindowLockLineEff r i Q) :
    NextSlotFastCarryEff r Q :=
  nextSlotFastCarryEff_of_window_warm_nodeFloor hh hnet hg hNb hQ hmargin hQN
    (proposerNodeFloorPrev_of_floor hh.1.1 hh.1.2 hQ (by have := ep.two_le_k; omega) hFB) hLine

end Consensus.EpbsGoldilocks

end
