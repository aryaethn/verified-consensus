module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerCover
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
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
/-- **A previous-slot lock's target is comparable with the proposer's finalized block, inside a
frame window** (the `hFl` of `prevSlotLock_comparable`). Let `Q` be an honest proposal of slot
`s + 1` and `l` a lock of slot `s` held at an honest cut before `ts(Q.slot)`. Its writing read is
optimistic, so an honest seated supporter `a` of slot `s` extends the lock's target
(`honest_optimistic_supporter`). Given an earlier honest proposal `B` of slot in `[s₀, s)` whose
honest deadline casts target it (the seed `HeadsTargetProposal r B`), `a` extends `⟨B, PENDING⟩`
(`gapBallotsAbove_of_frameWindow`), and the proposer's finalized block `F` is below `B`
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
    (hBs : B.slot < s) (hcasts : HeadsTargetProposal r B)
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
  -- the writing read is optimistic, and an honest seated supporter extends the target
  obtain ⟨v₁, j₁, q, x', hWr, -⟩ := lock_writer_atCut hv hn hwn hl
  obtain ⟨hjn, hj₁, hh₁, hq, hqs, hp, hc, hxx'⟩ := writtenBy_iff.mp hWr
  have hk : q.kind = .optimistic := writtenBy_optimistic_of_early hv hWr (by
    have := hmono (j₁ + 1) n (by omega) hn
    change r.2.cutTime (j₁ + 1) ≤ r.2.cutTime n at this
    have hQs : slotStart r Q.slot = 4 * r.1.ΔAC * (l.slot + 1 : Nat) := by rw [hs, hls]; rfl
    linarith)
  obtain ⟨a, ha, ja, hae, has, hah, hseat⟩ :=
    honest_optimistic_supporter hv hHalf hk (hqs.trans hls) hj₁ hp hc
  have hla : RunExtends r l.target a.target := runExtends_trans hxx'
    (runExtends_of_tally hv hj₁ hh₁ hq (mem_optimisticSupporters.mp ha).2.1)
  have hBa : RunExtends r ⟨B.root, .pending⟩ a.target :=
    gapBallotsAbove_of_frameWindow hh hnet hb hW hg hNb hB hBs₀ hcasts a ja hae hah
      (has ▸ hseat) (by omega) (by omega)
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
(`viable_line_local` from `heldStatusLine_of_highLock`); the window analogue is open. -/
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
/-- **`NextSlotFastCarry` at an honest proposal in a frame window** (no reset, no `DrainedAt`).
For the honest proposal `Q` with `s₀ + 2k ≤ Q.slot` and `Q.slot + 1 ≤ N`, in a healthy run served
through `ts(N) + 2Δ` with the frame window `[ts(s₀), ts(N) + 2Δ]` after `max g 0 + 4Δ ≤ ts(s₀)`:
`nextSlotFastCarry_of_frameDomain_noF`, with each previous-slot fast lock's target comparable with
the proposer's finalized block (`prevSlotLock_F_of_window`, from the seed `hSeed`: an earlier
honest proposal in `[s₀, Q.slot - 1)` whose honest deadline casts target it), and the target's line
in the proposer's domain (`proposerDomain_of_viable`, from an honest seated supporter of the lock's
writer and the named proposer-frame line `WindowLockLine`). -/
theorem nextSlotFastCarry_of_window {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hb : b ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hmargin : s₀ + 2 * ep.k ≤ Q.slot) (hQN : Q.slot + 1 ≤ N)
    (hSeed : ∃ (i' : Nat) (B : Beacon (Fintype.card V)), HonestProposal r i' B ∧
      s₀ ≤ B.slot ∧ B.slot + 1 < Q.slot ∧ HeadsTargetProposal r B)
    (hLine : WindowLockLine r i Q) :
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
  obtain ⟨i', B, hB, hBs₀, hBQ, hcasts⟩ := hSeed
  have hgw : g ≤ slotStart r (Q.slot - 1) := hgs
  refine nextSlotFastCarry_of_frameDomain_noF hv hnc hnet hQ.1 hs hQ.2 hz
    (restarts_le_of_healthy hv hHl hgs _ i) hgs (honestEmitsOnce_of_run hv) hHalf hHl hgs
    fun w n l hn hwn hnt hl hlf hls => ⟨prevSlotLock_F_of_window hh hnet hb hW hg hNb hQ hs
      (by omega) hHalf hB hBs₀ (by omega) hcasts hn hwn hnt hl (by omega), ?_⟩
  rintro ⟨R, hR, hRr, hFR⟩
  -- an honest supporter of the lock's writer extends the target
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  obtain ⟨v₁, j₁, q, x', hWr, -⟩ := lock_writer_atCut hv hn hwn hl
  obtain ⟨hjn, hj₁, hh₁, hq, hqs, hp, hc, hxx'⟩ := writtenBy_iff.mp hWr
  have hk : q.kind = .optimistic := writtenBy_optimistic_of_early hv hWr (by
    have := hmono (j₁ + 1) n (by omega) hn
    change r.2.cutTime (j₁ + 1) ≤ r.2.cutTime n at this
    have hQs : slotStart r Q.slot = 4 * r.1.ΔAC * (l.slot + 1 : Nat) := by
      rw [show l.slot + 1 = Q.slot by omega]; rfl
    linarith)
  obtain ⟨a, ha, ja, hae, has, -, -⟩ :=
    honest_optimistic_supporter hv hHalf hk (by omega) hj₁ hp hc
  have hla : RunExtends r l.target a.target := runExtends_trans hxx'
    (runExtends_of_tally hv hj₁ hh₁ hq (mem_optimisticSupporters.mp ha).2.1)
  obtain ⟨hbV, hTop⟩ := windowLockLine_iff.mp hLine w n l hn hwn hnt hl hlf hls R hR hRr hFR
  have hyi : r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r i) := fun hf =>
    hQ.2 (r.2.point.faultyAt_mono (by rw [hit]; linarith only [hΔ]) hf)
  exact proposerDomain_of_viable hv hnc hAdm.2.2.1 hAdm.2.2.2 hnet hHl hQ.1 hpos hyi
    (proposal_isCall hQ.1 hpos) hz hgw hae (by omega) hla hbV hRr.symm hTop

end Consensus.EpbsGoldilocks

end
