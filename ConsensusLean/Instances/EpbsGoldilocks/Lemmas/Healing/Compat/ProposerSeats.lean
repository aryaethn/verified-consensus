module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastStatus
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockMove
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.RegularSupport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Votes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Settlement
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally

/-! # The proposer walk's cover from the committee's honest seats

The run-level form of `AC.proposerStatusCover_of_seats` at the read of an honest proposal `C`
(event `i`, slot `s + 1`). The proposer's views read the slot-`s` pool of the read state
without a freeze (`AC.views` with `proposer = true`), and that pool is kept by the event
(`proposalRead_heads_after`). So its participants are seats of slot `s`'s committee, and a
seat honest at the horizon holds at most one ballot there: every pooled ballot of an honest
signer was emitted (`pool_ballot_emitted`), and an honest signer emits once per slot. With the
committee fault bound, the horizon-honest seats are a strict majority of the seats, so they are
the walk's cover once each holds a supporting ballot above `x` (`ProposerSeatSupport`). Stock
Goldilocks needs no cover: its proposer extends its own fork-choice head, a single block
(Goldilocks/Lemmas/Growing/Simulation/GoldilocksReadPoint.lean:230-237). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Named input: each horizon-honest seat supports `x` in the proposer's views.** Every seat
of slot `C.slot - 1`'s HEAD committee honest at the horizon holds, in the views of the read of
the proposal `C` made at event `i`, a supported ballot whose target is at or above `x`. -/
def ProposerSeatSupport (r : (epbsSystem ep V).Run) (i : Nat) (C : Beacon (Fintype.card V))
    (x : Node) : Prop :=
  let L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)
  let sp := Family.params L
  let A := eraseState L.node.ac
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  let t : Time := 4 * r.1.ΔAC * C.slot
  ∀ k ∈ r.2.sel (.c1 (C.slot - 1)), r.2.point.HonestAt (r.2.key k) r.2.horizon →
    ∃ a ∈ (AC.views sp A Φ t true).held, a.signer = k ∧
      a ∈ (AC.views sp A Φ t true).support ∧ Extends Φ x a.target

theorem proposerSeatSupport_iff {i : Nat} {C : Beacon (Fintype.card V)} {x : Node} :
    ProposerSeatSupport r i C x ↔
      let L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)
      let sp := Family.params L
      let A := eraseState L.node.ac
      let Φ := eraseFrame (Goldilocks.Node.frame L.node)
      let t : Time := 4 * r.1.ΔAC * C.slot
      ∀ k ∈ r.2.sel (.c1 (C.slot - 1)), r.2.point.HonestAt (r.2.key k) r.2.horizon →
        ∃ a ∈ (AC.views sp A Φ t true).held, a.signer = k ∧
          a ∈ (AC.views sp A Φ t true).support ∧ Extends Φ x a.target :=
  Iff.rfl

/-- **The read pool of a tick is kept by the tick event**: the `.tick` duty runs first, so the
duty read state at `t` (`proposalRead`) has a HEAD pool kept by the rest of the event. -/
theorem proposalRead_heads_after_of_tick (hv : (epbsSystem ep V).Valid r) {i : Nat} {v : V}
    {t : Time} (he : r.2.events[i]? = some (.tick v t)) :
    ∀ e ∈ (proposalRead ep r i v t).node.ac.heads,
      e ∈ (Reads.atCut r v (i + 1)).node.ac.heads := by
  have hw := hv.tick_awake v t (List.mem_of_getElem? he)
  obtain ⟨post, hd⟩ : ∃ post, (Model.protoOf (epbsFamily ep) r.1).duties t = [.tick t] ++ post :=
    ⟨_, rfl⟩
  have hL : (Family.tickPre r v i t [.tick t]).1.st = proposalRead ep r i v t := by
    rw (config := {transparency := .default})
      [Family.tickPre_eq, r.2.runDuties_cons, r.2.runDuties_nil]
    rfl
  have hg := Family.nodeStepOn_tickPost r
    (Compat.grows_step (Family.tickPre r v i t [.tick t]).1.st _ fun _ => True) v he hw trivial
    hd (Compat.grows_refl _)
  rw [hL] at hg
  exact (Compat.grows_iff.mp hg).1

/-- **The proposal's read pool is kept by the proposal event.** -/
theorem proposalRead_heads_after (hv : (epbsSystem ep V).Valid r) {i : Nat}
    {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) :
    ∀ e ∈ (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node.ac.heads,
      e ∈ (Reads.atCut r (r.2.key C.proposer) (i + 1)).node.ac.heads :=
  proposalRead_heads_after_of_tick hv hC.1

set_option backward.isDefEq.respectTransparency false in
/-- **The proposer walk's cover from the committee's honest seats** (run level). At the read of
an honest proposal `C` of positive slot, with fewer than half of slot `C.slot - 1`'s committee
faulty at the horizon (`CommitteeHonestHalf`), a node `x` named by a frame block of an earlier
slot (two earlier when `x` is FULL or EMPTY) is covered by the proposer's walk
(`ProposerStatusCover`) when each horizon-honest seat supports it (`ProposerSeatSupport`), the
recent stored locks are comparable with it, and its line is in the walk domain. -/
theorem proposerStatusCover_of_seatSupport (hv : (epbsSystem ep V).Valid r) {i : Nat}
    {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hpos : 0 < C.slot)
    (hF : CommitteeHonestHalf r (C.slot - 1)) {x : Node}
    (hx : ∃ B ∈ (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
        (4 * r.1.ΔAC * C.slot)).node)).tree, B.root = x.root ∧ B.slot < C.slot ∧
      (x.status ≠ .pending → B.slot + 1 < C.slot))
    (hLocks : ∀ l ∈ (eraseState (proposalRead ep r i (r.2.key C.proposer)
        (4 * r.1.ΔAC * C.slot)).node.ac).locks, C.slot - 1 ≤ l.slot → C.slot ≤ l.expiry →
      (∃ B ∈ (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
        (4 * r.1.ΔAC * C.slot)).node)).tree, B.root = l.target.root) →
      Extends (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
        (4 * r.1.ΔAC * C.slot)).node)) x l.target ∨
      Extends (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
        (4 * r.1.ΔAC * C.slot)).node)) l.target x)
    (hDom : ∀ y, Extends (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i
        (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node)) y x →
      AC.domain (Family.params (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)))
        (eraseState (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node.ac)
        (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
          (4 * r.1.ΔAC * C.slot)).node))
        (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
          (4 * r.1.ΔAC * C.slot)).node)).tree y)
    (hSeat : ProposerSeatSupport r i C x) : ProposerStatusCover r i C x := by
  classical
  rw [proposerStatusCover_iff]
  set v := r.2.key C.proposer with hvdef
  set t : Time := 4 * r.1.ΔAC * C.slot with htdef
  set L := proposalRead ep r i v t with hLdef
  set sp := Family.params L with hspdef
  set A := eraseState L.node.ac with hAdef
  set Φ := eraseFrame (Goldilocks.Node.frame L.node) with hΦdef
  set s := C.slot - 1 with hsdef
  have hCs : C.slot = s + 1 := by omega
  have ht : t = 4 * r.1.ΔAC * (s + 1 : Nat) := by rw [htdef, hCs]
  have he : r.2.events[i]? = some (.tick v t) := hC.1
  have hi : i < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hslot : sp.slot t = C.slot := by rw [ht, hCs]; exact Family.slot_slotStart L s
  obtain ⟨-, hchain⟩ := Family.lockSlot_proposalRead r hv ht he
  obtain ⟨hr, hb, -, -⟩ := AC.nodeChain_iff.mp hchain
  have hTree : Φ.tree.Finite := AC.erase_finite hr
  have hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree := AC.erase_injOn hr
  have hFm : Φ.F ∈ Φ.tree := AC.erase_F_mem hr
  obtain ⟨B, hB, hBr, hBs, hst⟩ := hx
  have hFx : Extends Φ ⟨Φ.F.root, .pending⟩ x := AC.erase_anchored hb x ⟨B, hB, hBr⟩
  -- the proposer's views read the slot-`s` pool, kept by the event
  have hcutH : r.2.cutTime (i + 1) ≤ r.2.horizon := by
    have hte : r.2.cutTime (i + 1) = t := by simp only [Model.Run.cutTime, he]; rfl
    rw [hte]
    exact (hv.in_horizon _ (List.mem_of_getElem? he)).2
  have pooled : ∀ a ∈ (AC.views sp A Φ t true).held, a.slot = s ∧
      ∃ u, (a, u) ∈ (Reads.atCut r v (i + 1)).node.ac.heads := by
    intro a ha
    have hs0 : sp.slot t ≠ 0 := by omega
    have hV : AC.views sp A Φ t true = A.headView Φ (sp.slot t - 1) ⊤ := by
      unfold AC.views; simp only [hs0, ↓reduceDIte, ↓reduceIte]
    rw [hV] at ha
    obtain ⟨u, hu, has⟩ := AC.mem_headView_held ha
    exact ⟨by omega, u, proposalRead_heads_after hv hC _ hu⟩
  -- seats, the honest majority among them, and one ballot per honest seat
  let seats := r.2.sel (.c1 s)
  let H := seats.filter fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon
  have hPart : (AC.views sp A Φ t true).participants ⊆ seats := by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨has, u, hu⟩ := pooled a ha
    have h := (Compat.seated_iff.mp (Compat.seated_atCut hv v (i + 1))).2 _ hu
    rw [has] at h
    exact h
  have hcard : seats.card = min (Fintype.card V) ep.headSeats := by
    have h := (show r.2.ExecutionValid from hv).selValid (.c1 s)
    change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at h
    rw [h, min_comm]
  have hstart : 4 * r.1.ΔAC * s ≤ r.2.horizon := by
    have hΔ : 0 ≤ 4 * r.1.ΔAC := Int.mul_nonneg (by decide) r.1.ΔAC_pos.le
    have h1 : (4 * r.1.ΔAC * s : Time) ≤ t := by
      rw [ht]; exact Int.mul_le_mul_of_nonneg_left (by push_cast; omega) hΔ
    have h2 : t ≤ r.2.horizon := by
      have := (hv.in_horizon _ (List.mem_of_getElem? he)).2
      exact this
    exact h1.trans h2
  have hbad := committeeHonestHalf_iff.mp hF s le_rfl hstart
  have hsplit : H.card + (seats.filter fun k => ¬ r.2.point.HonestAt (r.2.key k)
      r.2.horizon).card = seats.card := Finset.card_filter_add_card_filter_not _
  have hbad' : 2 * (seats.filter fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card <
      seats.card := by
    rw [hcard]; convert hbad using 3
  have hlt : seats.card < 2 * H.card := by omega
  have hH : sp.committeeSize ≤ 2 * H.card := by
    change min (Fintype.card V) ep.headSeats ≤ _
    omega
  have hSeats : ∀ k ∈ H, k ∈ (AC.views sp A Φ t true).participants ∧
      ((AC.views sp A Φ t true).held.filter fun (w : HeadVote sp.n) => w.signer = k).card ≤ 1 ∧
      ∃ a ∈ (AC.views sp A Φ t true).held, a.signer = k ∧
        a ∈ (AC.views sp A Φ t true).support ∧ Extends Φ x a.target := by
    intro k hk
    obtain ⟨hkS, hkh⟩ := Finset.mem_filter.mp hk
    obtain ⟨a, ha, hak, hsu, hxa⟩ := proposerSeatSupport_iff.mp hSeat k hkS hkh
    have uniq : ∀ c ∈ (AC.views sp A Φ t true).held, c.signer = k → c = a := by
      intro c hc hck
      obtain ⟨hcs, u, hu⟩ := pooled c hc
      obtain ⟨has, w, hw⟩ := pooled a ha
      obtain ⟨jc, -, hec⟩ := pool_ballot_emitted hv (Nat.succ_le_of_lt hi) hu (by
        rw [hck]; exact fun hf => hkh (r.2.point.faultyAt_mono hcutH hf))
      obtain ⟨ja, -, hea⟩ := pool_ballot_emitted hv (Nat.succ_le_of_lt hi) hw (by
        rw [hak]; exact fun hf => hkh (r.2.point.faultyAt_mono hcutH hf))
      exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) c a jc ja hec hea
        (hck.trans hak.symm) (hcs.trans has.symm)
    refine ⟨Finset.mem_image.mpr ⟨a, ha, hak⟩, ?_, a, ha, hak, hsu, hxa⟩
    exact Finset.card_le_one.mpr fun c₁ h₁ c₂ h₂ =>
      (uniq c₁ (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₁).2).trans
        (uniq c₂ (Finset.mem_filter.mp h₂).1 (Finset.mem_filter.mp h₂).2).symm
  have hBs' : B.slot < sp.slot t := hslot ▸ hBs
  have hst' : x.status ≠ .pending → B.slot + 1 < sp.slot t := hslot ▸ hst
  have hLocks' : ∀ l ∈ A.locks, sp.slot t - 1 ≤ l.slot → sp.slot t ≤ l.expiry →
      (∃ B ∈ Φ.tree, B.root = l.target.root) → Extends Φ x l.target ∨ Extends Φ l.target x := by
    rw [hslot]; exact hLocks
  exact AC.proposerStatusCover_of_seats hTree hRoot hFm hB hBr hBs' hst' hFx H seats hPart
    (Finset.filter_subset _ _) hlt hH hSeats hLocks' hDom

open Family in
set_option backward.isDefEq.respectTransparency false in
/-- **The views of a slot-start tick hold and support an honest cast of the previous slot**:
`proposer_view_supports_honest_cast` for the tick of `y` at `ts(c)`, without the release of a
proposal. -/
theorem proposer_view_supports_honest_cast_of_tick (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z) {i s : Nat}
    {y : V} {c : Nat} (hC : r.2.events[i]? = some (.tick y (4 * r.1.ΔAC * c))) (hs : c = s + 1)
    (hy : r.2.point.HonestAt y (evtTime r i))
    (hcall : IsCall r y i) (hz : evtTime r i ≤ z)
    (hrs : ∀ k ≤ i, RestartAt r y k → evtTime r k ≤ 4 * r.1.ΔAC * s)
    (hg : g ≤ 4 * r.1.ΔAC * s) {a : HeadVote (Fintype.card V)} {j : Nat}
    (haE : EmittedAt r a j) (haH : r.2.point.HonestAt (r.2.key a.signer) r.2.horizon)
    (has : a.slot = s)
    (hFB : ∀ B ∈ HonestBlocks r, B.root = a.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y i).node.fg.F B)
    (hShape : ∀ B ∈ HonestBlocks r, B.root = a.target.root →
      B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending)) :
    let L := proposalRead ep r i y (4 * r.1.ΔAC * c)
    let sp := Family.params L
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    let t : Time := 4 * r.1.ΔAC * c
    a ∈ (AC.views sp A Φ t true).held ∧ a ∈ (AC.views sp A Φ t true).support ∧
      ∃ X ∈ Φ.tree, X.root = a.target.root := by
  intro L sp A Φ t
  classical
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨q₁, hq₁, ha, hax⟩ := emittedAt_iff.mp haE
  obtain ⟨hsa, hta, -, hra⟩ := head_cast_sends hv hq₁ ha
  rw [has] at hra
  have hx : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) := hta ▸ hax
  have hil : i < r.2.events.length := hcall.1
  have hti : evtTime r i = 4 * r.1.ΔAC * c := by
    simp only [evtTime, Model.Run.cutTime, hC, Model.Event.time]
  have hCs : (4 * r.1.ΔAC * c : Time) = 4 * r.1.ΔAC * s + 4 * r.1.ΔAC := by
    rw [hs]; push_cast; ring
  have ht0 : (0 : Time) ≤ 4 * r.1.ΔAC * c := by positivity
  have hcutH : r.2.cutTime (i + 1) ≤ r.2.horizon := by
    change evtTime r i ≤ _
    rw [evtTime_of (List.getElem?_eq_getElem hil)]
    exact (hv.in_horizon _ (List.getElem_mem hil)).2
  -- the cast in the proposal's read pool
  have emitted : ∀ c : HeadVote (Fintype.card V), c.signer = a.signer → c.slot = a.slot →
      ∀ u, (c, u) ∈ L.node.ac.heads → c = a := by
    intro c hcs hcl u hu
    obtain ⟨j', -, he'⟩ := pool_ballot_emitted hv (Nat.succ_le_of_lt hil)
      (proposalRead_heads_after_of_tick hv hC _ hu) (by
        rw [hcs]; exact fun hf => haH (r.2.point.faultyAt_mono hcutH hf))
    exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) c a j' j he' haE hcs hcl
  obtain ⟨u, hu, hm⟩ : ∃ u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC, (a, u) ∈ L.node.ac.heads := by
    rcases proposalRead_head_held_of_tick hv hnet hti hy hcall hz (a := a) (by omega)
        (fun k hk hR => has ▸ hrs k hk hR) hx hsa
        (max_lt (by rw [has]; linarith) (by rw [has]; linarith)) with
      h | ⟨a₁, a₂, h12, -, -, hs1, hs2, hl1, hl2, ⟨u₁, -, hm₁⟩, u₂, -, hm₂⟩
    · exact h
    · exact absurd ((emitted a₁ hs1 hl1 u₁ hm₁).trans (emitted a₂ hs2 hl2 u₂ hm₂).symm) h12
  rw [has] at hu
  -- the target, relayed to the proposer before `ts(s) + 2Δ`
  have hjl : j < r.2.events.length := hsa.2.1
  have hcut1 : r.2.cutTime (j + 1) = q₁.time := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hq₁ ha
    simp only [Model.Run.cutTime, hev]; exact het
  have hxH := store_subset_honestBlocks hv (z := r.2.key a.signer) (k := j + 1) hjl
    (hcut1 ▸ hax)
  obtain ⟨D, hD, hDr, hDk, ⟨ub, hub, hbk⟩, henvk⟩ := cast_target_relayed_early hv hnet hq₁ ha
    hax has hg hy hcall hz (by rw [hti, hCs]; linarith) hrs
    (fun D hD hDr => hFB D (hxH hD) hDr)
  have hrec := Family.dutyStep_tick_receipts r.2 ht0 y
    ⟨(Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore i y).st
      (4 * r.1.ΔAC * c) (Model.mempool r.2.inbox y (4 * r.1.ΔAC * c)),
      (r.2.stateBefore i y).seen⟩ (blocks_erased hv y i)
  have hrecB : ∀ e ∈ (Reads.atCut r y i).node.ac.blocks, e ∈ L.node.ac.blocks := hrec.1
  have hrecE : ∀ e ∈ (Reads.atCut r y i).node.ac.envelopes, e ∈ L.node.ac.envelopes := hrec.2
  have hfg : L.node.fg = (Reads.atCut r y i).node.fg := by
    have h := proposalRead_fg_eq_atCut r y i s
    rw [show slotStart r (s + 1) = 4 * r.1.ΔAC * c by rw [hs]; rfl] at h
    exact h
  have hFD : (Reads.atCut r y i).node.fg.Anc (Reads.atCut r y i).node.fg.F D :=
    store_anc_of_held_anc (heldBlocks_coherent hv hnc)
      ((hFB D (hxH hD) hDr).mono honestBlocks_subset_held) hDk
  have hDL : D ∈ L.node.fg.tree := hfg ▸ hDk
  have hFDL : L.node.fg.Anc L.node.fg.F D := by rw [hfg]; exact hFD
  -- the stamp is finite
  have hsup := honest_votes_in_early_view (A := A) (Φ := Φ) (s := s)
    (c := 4 * r.1.ΔAC * s + 3 * r.1.ΔAC) has ⟨u, hu, hm⟩
    ⟨eraseBlock D, ⟨D, ⟨hDL, hFDL⟩, rfl⟩, hDr, (hShape D (hxH hD) hDr).1,
      (hShape D (hxH hD) hDr).2⟩
    ⟨eraseBlock (eraseBlock D), ub, List.mem_map.mpr ⟨_, hrecB _ hbk, rfl⟩, hDr, by linarith⟩
    (fun hfull => by
      obtain ⟨E, w, hw, hEm, hb⟩ := henvk hfull
      exact ⟨E, w, eraseBlock (eraseBlock D), ub, hrecE _ hEm, by linarith,
        List.mem_map.mpr ⟨_, hrecB _ hbk, rfl⟩, hDr, by rw [eraseBlock_idem]; exact hb⟩)
  have hstamp : A.headStamp Φ a < ⊤ := by
    unfold State.headView Pool.read at hsup
    exact lt_of_lt_of_le (Finset.mem_filter.mp hsup).2 le_top
  have hslot : sp.slot t = c := by
    have ht : t = 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) := by
      change 4 * r.1.ΔAC * (c : Int) = _; rw [hs]
    rw [ht, hs]; exact Family.slot_slotStart L s
  have hs0 : sp.slot t ≠ 0 := by omega
  have hV : AC.views sp A Φ t true = A.headView Φ s ⊤ := by
    unfold AC.views; simp only [hs0, ↓reduceDIte, ↓reduceIte]
    rw [hslot, hs]; rfl
  have htop := mem_headView_top_support (A := A) (Φ := Φ) (s := s) |>.mpr ⟨⟨u, hm, has⟩, hstamp⟩
  rw [hV]
  refine ⟨?_, htop, eraseBlock D, ⟨D, ⟨hDL, hFDL⟩, rfl⟩, hDr⟩
  unfold State.headView Pool.read at htop ⊢
  exact (Finset.mem_filter.mp htop).1

open Family in
set_option backward.isDefEq.respectTransparency false in
/-- **An honest proposal's views hold and support an honest cast of the previous slot.** Let an
honest `x` cast a HEAD `a` of slot `s` at event `j`, its signer honest at the horizon, with the
GST `g` by `ts(s)`, and let `C` be proposed at event `i` with `C.slot = s + 1`, its proposer
honest and calling then, within the service horizon `z`, its restarts by `ts(s)`. With every
honest block of `a`'s target root above the proposer's finalized block at the cut before the
proposal, and of at most `a`'s slot (`a` PENDING when equal), the proposer's views hold and
support `a`. The cast reaches the proposal's read pool before `ts(s) + 3Δ`
(`proposalRead_head_held`; two other ballots of its honest signer cannot, since it emits once per
slot); its target block, entry and envelope reach the proposer before `ts(s) + 2Δ`
(`cast_target_relayed_early` at the proposal event) and are kept by the slot-start tick
(`dutyStep_tick_receipts`); so its stamp is finite (`honest_votes_in_early_view`). The voter
analogue is `voter_view_supports_honest_cast`. -/
theorem proposer_view_supports_honest_cast (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z) {i s : Nat}
    {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i))
    (hcall : IsCall r (r.2.key C.proposer) i) (hz : evtTime r i ≤ z)
    (hrs : ∀ k ≤ i, RestartAt r (r.2.key C.proposer) k → evtTime r k ≤ 4 * r.1.ΔAC * s)
    (hg : g ≤ 4 * r.1.ΔAC * s) {a : HeadVote (Fintype.card V)} {j : Nat}
    (haE : EmittedAt r a j) (haH : r.2.point.HonestAt (r.2.key a.signer) r.2.horizon)
    (has : a.slot = s)
    (hFB : ∀ B ∈ HonestBlocks r, B.root = a.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F B)
    (hShape : ∀ B ∈ HonestBlocks r, B.root = a.target.root →
      B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending)) :
    let L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)
    let sp := Family.params L
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    let t : Time := 4 * r.1.ΔAC * C.slot
    a ∈ (AC.views sp A Φ t true).held ∧ a ∈ (AC.views sp A Φ t true).support ∧
      ∃ X ∈ Φ.tree, X.root = a.target.root :=
  proposer_view_supports_honest_cast_of_tick hv hnc hnet hC.1 hs hy hcall hz hrs hg haE haH has
    hFB hShape

/-- **`ProposerSeatSupport` from the honest seats' casts.** At the proposal `C` of slot `s + 1`
(its proposer honest and calling at the proposal event within the service horizon, its restarts
by `ts(s)`), with the GST by `ts(s)`, if every horizon-honest seat of slot `s`'s committee emits
a slot-`s` HEAD (`honest_seat_casts`), every such cast's target is above the proposer's
finalized block and of at most its slot (PENDING when equal), and its target is at or above `x`
in the proposer's frame, then each seat supports `x` in the proposer's views
(`proposer_view_supports_honest_cast`). The above-`x` premise is at run level, for every honest
ballot of slot at least `s` emitted by the proposal (the form `statusCarry_all` gives); the
ancestry moves into the proposer's frame (`frame_extends_of_runExtends`). -/
theorem proposerSeatSupport_of_casts (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z) {i s : Nat}
    {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i))
    (hcall : IsCall r (r.2.key C.proposer) i) (hz : evtTime r i ≤ z)
    (hrs : ∀ k ≤ i, RestartAt r (r.2.key C.proposer) k → evtTime r k ≤ 4 * r.1.ΔAC * s)
    (hg : g ≤ 4 * r.1.ΔAC * s)
    (hcast : ∀ k ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key k) r.2.horizon →
      ∃ a j, EmittedAt r a j ∧ a.signer = k ∧ a.slot = s)
    (hFB : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F B)
    (hShape : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending))
    {x : Node}
    (hx : ∃ B ∈ (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
      (4 * r.1.ΔAC * C.slot)).node)).tree, B.root = x.root)
    (habove : ∀ a j, EmittedAt r a j → s ≤ a.slot →
      r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * C.slot → RunExtends r x a.target) :
    ProposerSeatSupport r i C x := by
  rw [proposerSeatSupport_iff]
  intro L sp A Φ t k hk hkh
  rw [show C.slot - 1 = s by omega] at hk
  obtain ⟨a, j, ha, hak, has⟩ := hcast k hk hkh
  have haH : r.2.point.HonestAt (r.2.key a.signer) r.2.horizon := hak ▸ hkh
  obtain ⟨hh, hsu, hX⟩ := proposer_view_supports_honest_cast hv hnc hnet hC hs hy hcall hz hrs hg
    ha haH has (hFB a j ha has haH) (hShape a j ha has haH)
  refine ⟨a, hh, hak, hsu, ?_⟩
  -- the run ancestry moves into the proposer's frame, the store at the cut before the event
  set y := r.2.key C.proposer
  have hil : i < r.2.events.length := hcall.1
  have hfg : L.node.fg = (Reads.atCut r y i).node.fg := by
    have h := proposalRead_fg_eq_atCut r y i s
    rw [show slotStart r (s + 1) = 4 * r.1.ΔAC * C.slot by rw [hs]; rfl] at h
    exact h
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hyi : r.2.point.HonestAt y (r.2.cutTime i) := fun hf => hy (r.2.point.faultyAt_mono
    (hmono i (i + 1) (Nat.le_succ i) hil) hf)
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  have hΦ : Φ = eraseFrame (Reads.atCut r y i).node.fg.toFrame := by
    change eraseFrame L.node.fg.toFrame = _
    rw [hfg]
  have hΦ' : eraseFrame (Goldilocks.Node.frame (proposalRead ep r i y
      (4 * r.1.ΔAC * C.slot)).node) = eraseFrame (Reads.atCut r y i).node.fg.toFrame := hΦ
  rw [hΦ'] at hX hx
  change Extends (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i y
    (4 * r.1.ΔAC * C.slot)).node)) x a.target
  rw [hΦ']
  exact frame_extends_of_runExtends hinj
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
    (store_subset_honestBlocks hv hil.le hyi) hx hX (habove a j ha has.ge (by
      have h := (emittedAt_time hv ha).2
      rw [has] at h
      have hΔ := r.1.ΔAC_pos
      have hCs : (4 * r.1.ΔAC * C.slot : Time) = 4 * r.1.ΔAC * s + 4 * r.1.ΔAC := by
        rw [hs]; push_cast; ring
      rw [hCs]; linarith))

/-- **The proposer walk's cover from the honest casts** (run level, all inputs but the domain).
At the proposal `C` of slot `s + 1` (its proposer honest and calling at the proposal event within
the service horizon, its restarts by `ts(s)`), with the GST by `ts(s)`, fewer than half of slot
`s`'s committee faulty, and every horizon-honest seat casting (`honest_seat_casts`) a ballot whose
target is above the proposer's finalized block and of at most its slot, a node `x` named by a
frame block of an earlier slot (two earlier when FULL or EMPTY) is covered by the proposer's walk
if every honest ballot of slot at least `s` emitted by the proposal extends `x` and `x`'s line is
in the walk domain. The recent stored locks are comparable with `x`: each has an honest counted
ballot of its slot emitted by the proposal extending its target (`walkInput_of_proposal_locks`),
which also extends `x` (`nodesComparable_of_common`). -/
theorem proposerStatusCover_of_casts (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z) {i s : Nat}
    {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i))
    (hcall : IsCall r (r.2.key C.proposer) i) (hz : evtTime r i ≤ z)
    (hrs : ∀ k ≤ i, RestartAt r (r.2.key C.proposer) k → evtTime r k ≤ 4 * r.1.ΔAC * s)
    (hg : g ≤ 4 * r.1.ΔAC * s) (hF : CommitteeHonestHalf r s)
    (hcast : ∀ k ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key k) r.2.horizon →
      ∃ a j, EmittedAt r a j ∧ a.signer = k ∧ a.slot = s)
    (hFB : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F B)
    (hShape : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending))
    {x : Node}
    (hx : ∃ B ∈ (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
        (4 * r.1.ΔAC * C.slot)).node)).tree, B.root = x.root ∧ B.slot < C.slot ∧
      (x.status ≠ .pending → B.slot + 1 < C.slot))
    (habove : ∀ a j, EmittedAt r a j → s ≤ a.slot →
      r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * C.slot → RunExtends r x a.target)
    (hDom : ∀ y, Extends (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i
        (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node)) y x →
      AC.domain (Family.params (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)))
        (eraseState (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node.ac)
        (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
          (4 * r.1.ΔAC * C.slot)).node))
        (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
          (4 * r.1.ΔAC * C.slot)).node)).tree y) :
    ProposerStatusCover r i C x := by
  have hpos : 0 < C.slot := by omega
  have hx' := hx
  obtain ⟨B, hB, hBr, hBs, hst⟩ := hx
  have hxΦ : ∃ B ∈ (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
      (4 * r.1.ΔAC * C.slot)).node)).tree, B.root = x.root := ⟨B, hB, hBr⟩
  have hSeat := proposerSeatSupport_of_casts hv hnc hnet hC hs hy hcall hz hrs hg hcast hFB hShape
    hxΦ habove
  -- the recent stored locks
  set y := r.2.key C.proposer
  have hil : i < r.2.events.length := hcall.1
  have hti : evtTime r i = 4 * r.1.ΔAC * C.slot := Proposed.evtTime_eq_slotStart hC
  obtain ⟨-, qp, hqp, -, hpk, -⟩ := proposed_walk_read hC hpos
  have hlocks := (walkInput_of_proposal_locks hv hs hC hqp hpk hF (hti ▸ hy)).2
  have hfg : (proposalRead ep r i y (4 * r.1.ΔAC * C.slot)).node.fg =
      (Reads.atCut r y i).node.fg := by
    have h := proposalRead_fg_eq_atCut r y i s
    rw [show slotStart r (s + 1) = 4 * r.1.ΔAC * C.slot by rw [hs]; rfl] at h
    exact h
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hyi : r.2.point.HonestAt y (r.2.cutTime i) := fun hf => hy (r.2.point.faultyAt_mono
    (hmono i (i + 1) (Nat.le_succ i) hil) hf)
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  have hΦ : eraseFrame (Goldilocks.Node.frame (proposalRead ep r i y
      (4 * r.1.ΔAC * C.slot)).node) = eraseFrame (Reads.atCut r y i).node.fg.toFrame := by
    change eraseFrame (proposalRead ep r i y (4 * r.1.ΔAC * C.slot)).node.fg.toFrame = _
    rw [hfg]
  have hF' : CommitteeHonestHalf r (C.slot - 1) := by
    rw [show C.slot - 1 = s by omega]; exact hF
  refine proposerStatusCover_of_seatSupport hv hC hpos hF' hx'
    (fun l hl hsl _ hlΦ => ?_) hDom hSeat
  obtain ⟨a, j, ha, hjt, has, hla⟩ := hlocks l hl (by omega)
  have hxa := habove a j ha (by omega) hjt
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
  have hsub := store_subset_honestBlocks hv hil.le hyi
  rw [hΦ] at hlΦ hxΦ ⊢
  rcases nodesComparable_iff.mp (nodesComparable_of_common hv hnc hxa hla) with h | h
  · exact Or.inl (frame_extends_of_runExtends hinj hr hsub hxΦ hlΦ h)
  · exact Or.inr (frame_extends_of_runExtends hinj hr hsub hlΦ hxΦ h)

open Family in
/-- **The proposer's restarts are by the GST** in a healthy run (`restart_event_le_gst_of_healthy`):
with the GST `g` by `ts(s)`, every restart of any node, the proposer's included, is by `ts(s)`. -/
theorem restarts_le_of_healthy (hv : (epbsSystem ep V).Valid r) {g : Time}
    (hh : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {s : Nat} (hg : g ≤ 4 * r.1.ΔAC * s) (y : V) (i : Nat) :
    ∀ k ≤ i, RestartAt r y k → evtTime r k ≤ 4 * r.1.ΔAC * s := by
  intro k _ hR
  obtain ⟨w, hw⟩ := restart_event hv hR
  rw [evtTime_of hw]
  have h0 : (0 : Time) ≤ 4 * r.1.ΔAC * s := by
    have := r.1.ΔAC_pos; positivity
  exact (restart_event_le_gst_of_healthy hv hh (List.mem_of_getElem? hw)).trans (max_le hg h0)

end Consensus.EpbsGoldilocks

end
