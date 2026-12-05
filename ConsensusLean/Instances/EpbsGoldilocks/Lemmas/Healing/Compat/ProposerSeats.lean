module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastStatus
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockMove
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Lemmas.Model.Laws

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

/-- **The proposal's read pool is kept by the proposal event.** -/
theorem proposalRead_heads_after (hv : (epbsSystem ep V).Valid r) {i : Nat}
    {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) :
    ∀ e ∈ (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node.ac.heads,
      e ∈ (Reads.atCut r (r.2.key C.proposer) (i + 1)).node.ac.heads := by
  set v := r.2.key C.proposer
  set t : Time := 4 * r.1.ΔAC * C.slot
  have he : r.2.events[i]? = some (.tick v t) := hC.1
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
    obtain ⟨a, ha, hak, hsu, hxa⟩ := hSeat k hkS hkh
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

end Consensus.EpbsGoldilocks

end
