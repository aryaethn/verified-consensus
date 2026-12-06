module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.HeadsSupply
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowProposerSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowStatusFamily
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.RegularRead
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallFloorWindow
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedCarry
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCast
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowConfDomain
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SlowLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocksEff
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.FinalitySlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WalkHeadDeadline
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # HEAD targets of a warm proposal in report_follow's window

`heads_target_proposal_of_window` with its per-cast older-split readiness supplied by
`olderSplitReady_of_window`, from the early seed (`acHealing_report_follow_of_earlySeed`), and the
seedless route (`acHealing_report_follow_of_window_warm`): the same core
(`heads_target_proposal_of_carries`) fed by the window's warm-margin inputs, each named after the
lane export that will supply it (`WarmWindowInputs`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **Honest HEADs of a warm proposal's slot target it** in report_follow's frame window, from the
early seed (`EarlySeed`) and the kept demoted locks (`KeptDemotedLockBelow`): the status domain
input at the seed is `statusDomainInput_writtenAny` and the beacon carry
`olderFastBeaconCarry_of_earlySeed`. -/
theorem heads_target_proposal_of_frameWindow {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hbH : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hseed : EarlySeed r s₀)
    {i : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hmarg : s₀ + 2 * ep.k ≤ Q.slot) (hQN : Q.slot + 1 ≤ N)
    (hKept : KeptDemotedLockBelow r Q) :
    HeadsTargetProposal r Q := by
  have hSD := statusDomainInput_writtenAny hh hnet hbH hW hg
  obtain ⟨i', B, hB, hcastsB, hBs₀, hBk⟩ := earlySeed_iff.mp hseed
  exact heads_target_proposal_of_window hh hnet hbH hW hg hB hcastsB hBs₀ hBk hQ hmarg hQN
    (olderFastBeaconCarry_of_earlySeed hh hnet hbH hW hg le_rfl hseed hSD hQ hmarg (by omega))
    hKept (olderSplitReady_of_window hh hnet hbH hg hQ hmarg hQN)

/-- `NetService` up to `z` gives it up to any earlier `z'`. -/
private theorem netService_mono {g z z' : Time} (h : NetService r g z) (hz : z' ≤ z) :
    NetService r g z' :=
  ⟨h.deltaF, fun x i m hx hm y j hy hc hj hd => h.message x i m hx hm y j hy hc (hj.trans hz) hd,
    fun x i B hx hB y j hy hc hj hd hF => h.block x i B hx hB y j hy hc (hj.trans hz) hd hF,
    fun x i a hx ha y j hy hc hj hd => h.signedRow x i a hx ha y j hy hc (hj.trans hz) hd⟩

/-- **Main's healing report input from the early seed and the later fast-lock carry**
(`acHealing_report_follow` with its HEAD targets from `heads_target_proposal_of_frameWindow`).
The window fast-lock carry comes from the same seed (`windowFastCarry_of_seed`); the named
inputs are the early seed of each window (`seed`) and the kept demoted locks at each warm
proposal (`kept`, `KeptDemotedLockBelow`). -/
theorem acHealing_report_follow_of_earlySeed
    (seed : ∀ (r : (epbsSystem ep V).Run) g b, HealthyRun r g → NetService r g b →
      CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon → ∀ s₀ N M top J,
      FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
      EarlySeed r s₀)
    (kept : ∀ (r : (epbsSystem ep V).Run) g b, HealthyRun r g → NetService r g b →
      CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon → ∀ s₀ N M top J,
      FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
      ∀ i Q, HonestProposal r i Q → s₀ + 2 * ep.k ≤ Q.slot → Q.slot + 1 ≤ N →
      KeptDemotedLockBelow r Q) :
    ∀ (r : (epbsSystem ep V).Run) g b, HealthyRun r g → NetService r g b →
      CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon → ∀ s₀ N M top J,
      FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
      ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
      ∀ y, r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
      ∃ j p Φ E R, ReportEntry r y j p Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
        R ∈ HonestBlocks r ∧ slotStart r B.slot ≤ evtTime r j ∧
        evtTime r j ≤ slotStart r (B.slot + 1) + 2 * r.1.ΔAC ∧
        Goldilocks.Anc (HonestBlocks r) B R ∧
        ∀ w k, r.2.point.HonestAt w (evtTime r k) → ∀ e ∈ eventLog r w k, ∀ ℓ, e.cut = .ac ℓ →
        ℓ.call = .proposal → ∀ d h, ((epbsAC (Family.params (Reads.atCut r w k))).proposal
          e.acPre ℓ.frame (evtTime r k)).2 = some (d, h) →
        slotStart r (B.slot + 3) ≤ evtTime r k → evtTime r k ≤ slotStart r N →
        ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧
          Goldilocks.Anc (HonestBlocks r) R D :=
  acHealing_report_follow (fun r g b hh hnet hcatch hb s₀ N M top J hW hg hNb i Q hB hwarm hBN =>
    heads_target_proposal_of_frameWindow hh (netService_mono hnet hNb) (hNb.trans hb) hW hg
      (seed r g b hh hnet hcatch hb s₀ N M top J hW hg hNb) hB hwarm hBN
      (kept r g b hh hnet hcatch hb s₀ N M top J hW hg hNb i Q hB hwarm hBN))
    (fun r g b s₀ N M top J => windowFastCarry_of_seed
      (fun hh hnet hcatch hb hW hg hNb => seed r g b hh hnet hcatch hb s₀ N M top J hW hg hNb))


/-! ## The seedless route -/

/-- **The seedless window inputs** of report_follow's HEAD targets, each field named after the
export that will supply it. `z := slotStart N + 2Δ`, floor `s₀ + k`, warm proposals
`s₀ + 2k ≤ Q.slot`. The proposer floor `hFB` of the lane-A carries is not a field: it is
`proposerFloorPrev_of_walkHead` from `walkHeadViable` and `proposalRead_F_slot`.
- `x1`: the warm cast conclusion X1 (lane R).
- `olderFastBeaconCarry_of_window_warm`: X2's beacon carry (lane R).
- `confWalkDomainPending_writtenAny_warm`: I1 at floor `s₀ + k` (lane R).
- `confAnchorPendingNode`, `statusAnchorInputIH`: I2 and I4, the post-unlock anchor inputs
  (lane R, open).
- `statusFinalCase_warmFloor`: I3 (lane OW).
- `statusDomainInput_warmFloor`: the status domain at floor `s₀ + k` (lane OW).
- `walkHeadViable`: D4's part (b) of OH's walk-head input for the window's casts: for a walk
  input state that emits the ballot and presents its walk head, the walk head's beacon, or a
  current-slot child of it, is viable in the cast frame. Part (a) is OH's
  `honestHeadPresented_walkInput`; `honestHeadWalkHead_of_viable` combines them.
- `olderSlowHeldWitness`: the held witness of the slow carry (open).
- `olderSlowCarry_of_window_warm`: the older slow carry from X1 and the held witness (lane D4).
- `olderFastStatusCarryEff_of_window_warm`, `nextSlotFastCarryEff_of_window_warm`,
  `deadline_prefix_of_frameWindow_warm`: lane A's carries (over effective lock targets) and prefix
  callbacks, from I1–I4, the status domain and the proposer floor (lane A's own line inputs,
  `OlderWindowLockLine` and `WindowLockLineEff`, are inside these fields).
- `keptDemotedLockBelow`: F2's kept demoted locks below `⟨Q, PENDING⟩` (`KeptDemotedLockBelow`,
  supplier to be agreed between F2 and lane A). -/
structure WarmWindowInputs (r : (epbsSystem ep V).Run) (g : Time) (s₀ N M : Nat) (top : Prop)
    (J : Beacon (Fintype.card V)) : Prop where
  x1 : ∀ l n, WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) l n →
    ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ slotStart r N + 2 * r.1.ΔAC →
      l.slot < a.slot → BallotAbove r l.target.root a ∧ RunExtends r l.target a.target
  olderFastBeaconCarry_of_window_warm : ∀ k Q, HonestProposal r k Q →
    s₀ + 2 * ep.k ≤ Q.slot → Q.slot ≤ N → OlderFastBeaconCarry r Q
  confWalkDomainPending_writtenAny_warm : ConfWalkDomainPending r
    (slotStart r N + 2 * r.1.ΔAC) (WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC))
  confAnchorPendingNode : ConfAnchorPendingNode r (slotStart r N + 2 * r.1.ΔAC)
    (WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC))
  statusFinalCase_warmFloor : StatusFinalCase r
    (WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC)) (slotStart r N + 2 * r.1.ΔAC)
  statusAnchorInputIH : StatusAnchorInputIH r
    (WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC)) (slotStart r N + 2 * r.1.ΔAC)
  statusDomainInput_warmFloor : StatusDomainInput r
    (WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC)) (slotStart r N + 2 * r.1.ΔAC)
  walkHeadViable : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r →
    ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (a : HeadVote (Fintype.card V)),
      slotStart r s₀ ≤ evtTime r j → evtTime r j ≤ slotStart r N + 2 * r.1.ΔAC →
      q ∈ Reads.talliesAt r y j → q.emittedHead = some a → r.2.point.HonestAt y q.time →
      g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) → 0 < a.slot →
      let sp := Family.params (Reads.atCut r y j)
      ∀ A, WalkInput sp q false A →
        (∃ self em, em ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ em.msg = .head a) →
        let H := (AC.walk sp A q.frame q.time false).2.1
        a.target = AC.present H ((AC.beacon sp q.frame H).slot == sp.slot q.time) →
        AC.beacon sp q.frame H ∈ q.frame.viableHeads ∨
          ∃ C ∈ q.frame.viableHeads, C.parent = some (AC.beacon sp q.frame H).root ∧
            C.slot = sp.slot q.time
  olderSlowHeldWitness : ∀ l n, WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) l n →
    l.target.status ≠ .pending → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
    ∀ a ja, ja < n → EmittedAt r a ja → a.slot = l.slot → RunExtends r l.target a.target →
    ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ slotStart r N + 2 * r.1.ΔAC →
    l.slot < c.slot → ∃ W, LineHeight r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC)
      M top J W ∧ W.slot < c.slot ∧
      (∃ k ≤ j, W ∈ (Reads.atCut r (r.2.key c.signer) k).node.fg.tree ∧
        r.2.cutTime k < slotStart r (c.slot - 1) + 3 * r.1.ΔAC) ∧
      (W = P ∨ RunExtends r l.target ⟨W.root, .pending⟩)
  olderSlowCarry_of_window_warm : ∀ i C, HonestProposal r i C → s₀ + 2 * ep.k ≤ C.slot →
    C.slot ≤ N →
    (∀ l n, WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) l n →
      ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ slotStart r N + 2 * r.1.ΔAC →
        l.slot < a.slot → BallotAbove r l.target.root a ∧ RunExtends r l.target a.target) →
    (∀ l n, WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) l n →
      l.target.status ≠ .pending → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
      ∀ a ja, ja < n → EmittedAt r a ja → a.slot = l.slot → RunExtends r l.target a.target →
      ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ slotStart r N + 2 * r.1.ΔAC →
      l.slot < c.slot → ∃ W, LineHeight r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC)
        M top J W ∧ W.slot < c.slot ∧
        (∃ k ≤ j, W ∈ (Reads.atCut r (r.2.key c.signer) k).node.fg.tree ∧
          r.2.cutTime k < slotStart r (c.slot - 1) + 3 * r.1.ΔAC) ∧
        (W = P ∨ RunExtends r l.target ⟨W.root, .pending⟩)) →
    OlderSlowCarry r C
  olderFastStatusCarryEff_of_window_warm : ∀ i Q, HonestProposal r i Q → Q.slot ≤ N →
    s₀ + 2 * ep.k ≤ Q.slot →
    ConfWalkDomainPending r (slotStart r N + 2 * r.1.ΔAC)
      (WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC)) →
    ConfAnchorPendingNode r (slotStart r N + 2 * r.1.ΔAC)
      (WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC)) →
    StatusFinalCase r (WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC))
      (slotStart r N + 2 * r.1.ΔAC) →
    StatusAnchorInputIH r (WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC))
      (slotStart r N + 2 * r.1.ΔAC) →
    StatusDomainInput r (WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC))
      (slotStart r N + 2 * r.1.ΔAC) →
    (∀ a j, EmittedAt r a j → a.slot + 1 = Q.slot →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ D ∈ HonestBlocks r, D.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key Q.proposer) i).node.fg.F D) →
    OlderFastStatusCarryEff r Q
  nextSlotFastCarryEff_of_window_warm : ∀ i Q, HonestProposal r i Q → s₀ + 2 * ep.k ≤ Q.slot →
    Q.slot + 1 ≤ N →
    (∀ a j, EmittedAt r a j → a.slot + 1 = Q.slot →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ D ∈ HonestBlocks r, D.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key Q.proposer) i).node.fg.F D) →
    NextSlotFastCarryEff r Q
  deadline_prefix_of_frameWindow_warm : ∀ i Q, HonestProposal r i Q → Q.slot ≤ N →
    s₀ + 2 * ep.k ≤ Q.slot →
    ConfWalkDomainPending r (slotStart r N + 2 * r.1.ΔAC)
      (WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC)) →
    ConfAnchorPendingNode r (slotStart r N + 2 * r.1.ΔAC)
      (WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC)) →
    StatusFinalCase r (WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC))
      (slotStart r N + 2 * r.1.ΔAC) →
    StatusAnchorInputIH r (WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC))
      (slotStart r N + 2 * r.1.ΔAC) →
    StatusDomainInput r (WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC))
      (slotStart r N + 2 * r.1.ΔAC) →
    (∀ a j, EmittedAt r a j → a.slot + 1 = Q.slot →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ D ∈ HonestBlocks r, D.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key Q.proposer) i).node.fg.F D) →
    DeadlinePrefixCallbacks r i Q
  keptDemotedLockBelow : ∀ i Q, HonestProposal r i Q → s₀ + 2 * ep.k ≤ Q.slot → Q.slot + 1 ≤ N →
    KeptDemotedLockBelow r Q

/-- **OH's walk-head input from part (b)**: part (a) is `honestHeadPresented_walkInput` (on a walk
input state), and the viability of the presented walk head is `walkHeadViable`. -/
theorem honestHeadWalkHead_of_viable (hv : (epbsSystem ep V).Valid r) {g : Time} {s₀ N M : Nat}
    {top : Prop} {J : Beacon (Fintype.card V)} (hin : WarmWindowInputs r g s₀ N M top J) :
    HonestHeadWalkHead r g
      (fun _ j => slotStart r s₀ ≤ evtTime r j ∧ evtTime r j ≤ slotStart r N + 2 * r.1.ΔAC) := by
  rw [honestHeadWalkHead_iff]
  intro hH y j q a hP hq hqa hy hg hs
  obtain ⟨A, hA, hem, hready, htgt⟩ := honestHeadPresented_walkInput hv hH hq hqa hg hs
  exact ⟨A, hem, hready, htgt,
    hin.walkHeadViable hH y j q a hP.1 hP.2 hq hqa hy hg hs A hA hem htgt⟩

/-- **The proposer's read finalizes a block at least two slots below the proposal**: the read is
the store of the proposal's call, whose finalized block is below the store's after the event
(`fgBeforeCall_F_anc`); that store holds blocks of slot at most the proposal's (`lockSlot_atCut`,
every event up to the proposal's tick is before the next slot), and its finalized block is genesis
or two slots below one of them (`store_F_slot`). -/
theorem proposalRead_F_slot (hv : (epbsSystem ep V).Valid r) {i : Nat}
    {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hQ2 : 2 ≤ Q.slot) :
    (proposalRead ep r i (r.2.key Q.proposer) (slotStart r Q.slot)).node.fg.F.slot + 2 ≤
      Q.slot := by
  have hΔ := r.1.ΔAC_pos
  obtain ⟨pp, e, he, -, -, hfg⟩ := proposal_call_logged hQ.1 (by omega)
  rw [← hfg]
  set y := r.2.key Q.proposer
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hQ.1.1).1
  have hti : evtTime r i = slotStart r Q.slot := Proposed.evtTime_eq_slotStart hQ.1
  obtain ⟨-, hanc⟩ := fgBeforeCall_F_anc (r := r) y pp (Nat.lt_succ_self i)
  obtain ⟨hr, hbd, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (i + 1))
  have hle : (fgBeforeCall r y i pp).F.slot ≤ (Reads.atCut r y (i + 1)).node.fg.F.slot := by
    rcases AC.slot_lt_of_store_anc hbd hanc with heq | hlt
    · rw [heq]
    · exact hlt.le
  have hcut : r.2.cutTime (i + 1) = evtTime r i := by
    simp only [Model.Run.cutTime, evtTime, List.getElem?_eq_getElem hil]
  have hT : ∀ j < i + 1, ∀ e, r.2.events[j]? = some e → e.node = y → e.phase ≠ 0 →
      e.time < 4 * r.1.ΔAC * ((Q.slot + 1 : Nat) : Int) := by
    intro j hj e he _ _
    rw [← Family.evtTime_of he]
    have h1 : evtTime r j ≤ r.2.cutTime (i + 1) := by
      have := cutTime_le hv (show j + 1 ≤ i + 1 by omega) (by omega)
      have hcj : r.2.cutTime (j + 1) = evtTime r j := by
        simp only [Model.Run.cutTime, evtTime,
          List.getElem?_eq_getElem (show j < r.2.events.length by omega)]
      rw [hcj] at this; exact this
    have h2 : slotStart r (Q.slot + 1) = slotStart r Q.slot + 4 * r.1.ΔAC := by
      simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    change evtTime r j < slotStart r (Q.slot + 1)
    rw [hcut, hti] at h1
    linarith
  have hslot := (AC.lockSlot_iff.mp (Family.lockSlot_atCut r hv y (by omega) Q.slot hT)).1
  obtain ⟨hFm, -⟩ := Goldilocks.Store.cache_invariants _ _ _ _ hr
  rcases store_F_slot hr with hgen | ⟨Y, hY, hFY⟩
  · have htrees := (Goldilocks.Store.accepted_tree _ _ _ _ hr).2
    have heq := htrees.1.1 hFm htrees.2.1 hgen
    rw [heq] at hle
    exact (Nat.le_zero.mp hle) ▸ hQ2
  · have := hslot Y hY
    omega

/-- **The proposer's finalized block is below every previous-slot honest HEAD target** (lane A's
`hFB`, `ProposerFloorPrev`), without a seed: H2 (`callFloor_below_head_of_viable`) at the
proposal's call, with `HonestHeadTargetViable` from OH's walk-head input
(`honestHeadTargetViable_of_walkHead`), and the pre-event finalized block below the call's. The
proposal's read has a finalized block older than the previous slot (`hFs`, from
`proposalRead_F_slot`), which H2 needs when the HEAD's target is not viable but its current-slot
child is. -/
theorem proposerFloorPrev_of_walkHead {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    (hwh : HonestHeadWalkHead r g
      (fun _ j => slotStart r s₀ ≤ evtTime r j ∧ evtTime r j ≤ slotStart r N + 2 * r.1.ΔAC))
    {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hwarm : s₀ + 2 * ep.k ≤ Q.slot) (hQN : Q.slot ≤ N)
    (hFs : (proposalRead ep r i (r.2.key Q.proposer) (slotStart r Q.slot)).node.fg.F.slot + 2 ≤
      Q.slot) :
    ∀ a j, EmittedAt r a j → a.slot + 1 = Q.slot →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ D ∈ HonestBlocks r, D.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key Q.proposer) i).node.fg.F D := by
  intro a j ha has hya D hD hDr
  have hv := hh.1.1
  have hΔ := r.1.ΔAC_pos
  have hk2 := ep.two_le_k
  have hpos : 0 < Q.slot := by omega
  have hmono {u v : Nat} (huv : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huv) (by linarith only [hΔ])
  have hvia := honestHeadTargetViable_of_walkHead hv hh.1.2 hh.2.2 hg hwh
  obtain ⟨pp, e, he, -, -, hfg⟩ := proposal_call_logged hQ.1 hpos
  have hp := (List.getElem?_eq_some_iff.mp he).1
  have hti : evtTime r i = slotStart r Q.slot := Proposed.evtTime_eq_slotStart hQ.1
  have hil' : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hQ.1.1).1
  have htH : evtTime r i ≤ r.2.horizon := hti ▸ (hv.in_horizon _ (List.mem_of_getElem? hQ.1.1)).2
  have hw : r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r i) := fun hf =>
    hQ.2 (r.2.point.faultyAt_mono (by rw [hti]; linarith only [hΔ]) hf)
  have hkl : slotStart r s₀ ≤ evtTime r i := hti ▸ hmono (by omega)
  have hkh : evtTime r i ≤ slotStart r N + 2 * r.1.ΔAC := by
    rw [hti]; linarith only [hmono hQN, hΔ]
  -- the HEAD's event lies in the window, before the proposal
  have hjl := emittedAt_lt_length hv ha
  have hcut : r.2.cutTime (j + 1) = evtTime r j := by
    simp only [Model.Run.cutTime, evtTime, List.getElem?_eq_getElem hjl]
  obtain ⟨hat1, hat2⟩ := emittedAt_time hv ha
  rw [hcut] at hat1 hat2
  have hQa : slotStart r Q.slot = 4 * r.1.ΔAC * a.slot + 4 * r.1.ΔAC := by
    simp only [slotStart, ← has, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hjQ : evtTime r j < slotStart r Q.slot := by linarith only [hat2, hQa, hΔ]
  have hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) := fun hf =>
    hya (r.2.point.faultyAt_mono (by linarith only [hjQ, hti, htH]) hf)
  have hil : slotStart r s₀ ≤ evtTime r j := by
    have h := hmono (show s₀ ≤ a.slot by omega)
    change slotStart r s₀ ≤ 4 * r.1.ΔAC * a.slot at h
    linarith only [h, hat1]
  have hih : evtTime r j ≤ slotStart r N + 2 * r.1.ΔAC := by
    linarith only [hjQ, hmono hQN, hΔ]
  have hFs' : (fgBeforeCall r (r.2.key Q.proposer) i pp).F.slot < a.slot := by
    rw [hfg]; omega
  have hFD := callFloor_below_head_of_viable hW hh hvia hp hw hkl hkh ha hy hil hih hFs' hD hDr
  obtain ⟨-, hF0⟩ := fgBeforeCall_mono (r := r) (r.2.key Q.proposer) i (Nat.zero_le pp)
  exact (Goldilocks.Anc.mono (fgBeforeCall_honestBlocks hv (p := pp) hil' hw) hF0).trans hFD

/-- **Honest HEADs of a warm proposal's slot target it**, without a seed:
`heads_target_proposal_of_carries` with the older slow carry, the recent fast locks
(`fastLocksComparableEff_of_carry`), the kept demoted locks and the prefix callbacks from the
window's `WarmWindowInputs`, the proposer floor from `proposerFloorPrev_of_walkHead`, and the
per-cast older-split readiness from `olderSplitReady_of_window`. -/
theorem heads_target_proposal_of_frameWindow_warm {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hbH : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hin : WarmWindowInputs r g s₀ N M top J)
    {i : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hwarm : s₀ + 2 * ep.k ≤ Q.slot) (hQN : Q.slot + 1 ≤ N) :
    HeadsTargetProposal r Q := by
  have hQN' : Q.slot ≤ N := by omega
  have hFB := proposerFloorPrev_of_walkHead hh hW hg (honestHeadWalkHead_of_viable hh.1.1 hin) hQ
    hwarm hQN' (proposalRead_F_slot hh.1.1 hQ (by have := ep.two_le_k; omega))
  have I1 := hin.confWalkDomainPending_writtenAny_warm
  have I2 := hin.confAnchorPendingNode
  have I3 := hin.statusFinalCase_warmFloor
  have I4 := hin.statusAnchorInputIH
  have hSD := hin.statusDomainInput_warmFloor
  exact heads_target_proposal_of_carries hh hnet hW hg hQ hwarm hQN
    (hin.olderSlowCarry_of_window_warm i Q hQ hwarm hQN' hin.x1 hin.olderSlowHeldWitness)
    (fastLocksComparableEff_of_carry hh.1.1 hh.1.2
      (hin.olderFastBeaconCarry_of_window_warm i Q hQ hwarm hQN')
      (hin.olderFastStatusCarryEff_of_window_warm i Q hQ hQN' hwarm I1 I2 I3 I4 hSD hFB)
      (hin.nextSlotFastCarryEff_of_window_warm i Q hQ hwarm hQN hFB))
    (hin.deadline_prefix_of_frameWindow_warm i Q hQ hQN' hwarm I1 I2 I3 I4 hSD hFB)
    (hin.keptDemotedLockBelow i Q hQ hwarm hQN)
    (olderSplitReady_of_window hh hnet hbH hg hQ hwarm hQN)

/-- **Main's healing report input without the early seed**: `acHealing_report_follow` with its HEAD
targets from `heads_target_proposal_of_frameWindow_warm` and its window fast-lock carry from
lane R's `windowFastCarry_of_window_warm`. Named inputs: that carry, and the seedless window inputs
of every report_follow window (`warm`). Replacing `acHealing_report_follow_of_earlySeed seed kept`
in `Main` by this theorem removes `seed` and `kept`. -/
theorem acHealing_report_follow_of_window_warm
    (windowFastCarry_of_window_warm : ∀ (r : (epbsSystem ep V).Run) g b s₀ N M top J,
      WindowFastCarry r g b s₀ N M top J)
    (warm : ∀ (r : (epbsSystem ep V).Run) g b, HealthyRun r g → NetService r g b →
      CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon → ∀ s₀ N M top J,
      FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
      WarmWindowInputs r g s₀ N M top J) :
    ∀ (r : (epbsSystem ep V).Run) g b, HealthyRun r g → NetService r g b →
      CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon → ∀ s₀ N M top J,
      FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
      ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
      ∀ y, r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
      ∃ j p Φ E R, ReportEntry r y j p Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
        R ∈ HonestBlocks r ∧ slotStart r B.slot ≤ evtTime r j ∧
        evtTime r j ≤ slotStart r (B.slot + 1) + 2 * r.1.ΔAC ∧
        Goldilocks.Anc (HonestBlocks r) B R ∧
        ∀ w k, r.2.point.HonestAt w (evtTime r k) → ∀ e ∈ eventLog r w k, ∀ ℓ, e.cut = .ac ℓ →
        ℓ.call = .proposal → ∀ d h, ((epbsAC (Family.params (Reads.atCut r w k))).proposal
          e.acPre ℓ.frame (evtTime r k)).2 = some (d, h) →
        slotStart r (B.slot + 3) ≤ evtTime r k → evtTime r k ≤ slotStart r N →
        ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧
          Goldilocks.Anc (HonestBlocks r) R D :=
  acHealing_report_follow (fun r g b hh hnet hcatch hb s₀ N M top J hW hg hNb _ _ hB hwarm hBN =>
    heads_target_proposal_of_frameWindow_warm hh (netService_mono hnet hNb) (hNb.trans hb) hW hg
      (warm r g b hh hnet hcatch hb s₀ N M top J hW hg hNb) hB hwarm hBN)
    windowFastCarry_of_window_warm

end Consensus.EpbsGoldilocks

end
