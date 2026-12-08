module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Viability
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Engine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.FGLine
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordWriter
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticSupporter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.RegularSupport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore

set_option linter.style.longFile 1700

/-! # Assembling the post-reset proposal line -/
public section
namespace Consensus.EpbsGoldilocks

open Goldilocks (Anc)
variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  {r : (epbsSystem ep V).Run} {u : Nat} {z : Time}
private theorem slotStart_mono : Monotone (slotStart r) :=
  fun _ _ h => Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h)
    (Int.mul_nonneg (by decide) r.1.ΔAC_pos.le)

private theorem slotStart_add (s k : Nat) :
    slotStart r (s + k) = slotStart r s + slotStart r k := by
  simp only [slotStart, Nat.cast_add, Int.mul_add]

/-- The predecessor of a protected proposal is strictly later than the reset
seed's lock and is serviced, even when it is itself before the drain slot. -/
theorem opening_predecessor_window {g a : Time} {s : Nat} {l : Lock}
    (hd : DrainedAt ep r g a u z) (hu : u ≤ s + 1)
    (hfloor : (g / (4 * r.1.ΔAC)).toNat + 3 ≤ l.slot)
    (hseed : l.slot ≤ (a / (4 * r.1.ΔAC)).toNat) :
    l.slot < s ∧ g ≤ slotStart r s := by
  have hdr := hd.2.2.2.2.1
  unfold drainTime at hdr
  have hls : l.slot < s := by omega
  exact ⟨hls, (g_le_floor g _ (by have := r.1.ΔAC_pos; linarith)).trans
    (slotStart_mono (hfloor.trans hls.le))⟩

/-- Service through the proposer call suffices for relaying the preceding
slot's cast and its dependencies. The proposer's own close is irrelevant. -/
private theorem drained_proposal_relay_window (hv : (epbsSystem ep V).Valid r)
    {g a : Time} {j s : Nat} (hd : DrainedAt ep r g a u z)
    {D : Beacon (Fintype.card V)} (hD : HonestProposal r j D)
    (hs : D.slot = s + 1) (hg : g ≤ slotStart r s) (hz : slotStart r D.slot ≤ z) :
    let y := r.2.key D.proposer
    g ≤ slotStart r s ∧ r.2.point.HonestAt y (evtTime r j) ∧ evtTime r j ≤ z ∧
      slotStart r s + 2 * r.1.ΔAC ≤ evtTime r j ∧
      (∀ k ≤ j, RestartAt r y k → evtTime r k ≤ slotStart r s) := by
  intro y
  have hΔ := r.1.ΔAC_pos
  have hj := (List.getElem?_eq_some_iff.mp hD.1.1).1
  have htime := proposed_evtTime hD.1
  have h2 : slotStart r s + 2 * r.1.ΔAC ≤ evtTime r j := by
    rw [htime, hs, slotStart_add]
    simp only [slotStart, Nat.cast_one, mul_one]
    linarith only [hΔ]
  have hHon {t : Time} (ht : t ≤ evtTime r j) : r.2.point.HonestAt y t := by
    intro hf
    exact hD.2 (r.2.point.faultyAt_mono
      (ht.trans (htime.symm ▸ le_add_of_nonneg_right hΔ.le)) hf)
  have hjz := htime.trans_le hz
  refine ⟨hg, hHon le_rfl, hjz, h2, fun k hk hr => ?_⟩
  have hkj := cutTime_le hv (show k + 1 ≤ j + 1 by omega) hj
  exact (hd.2.2.2.1.2.2.2.2.2 y k (hHon hkj) hr (hkj.trans hjz)).trans
    (max_le hg (mul_nonneg (by linarith) (Int.natCast_nonneg s)))

/-- A drained proposer has each previous-slot honest cast in its pre-event
pool before freeze, or already holds two distinct votes by that signer. -/
theorem head_relayed_before_drained_proposal (hv : (epbsSystem ep V).Valid r)
    {g a : Time} {i j s : Nat} (hd : DrainedAt ep r g a u z)
    {D : Beacon (Fintype.card V)} (hD : HonestProposal r j D)
    (hslot : D.slot = s + 1) (hg : g ≤ slotStart r s) (hz : slotStart r D.slot ≤ z)
    (hcall : IsCall r (r.2.key D.proposer) j)
    {x : V} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r x i)
    {b : HeadVote (Fintype.card V)} (hb : q.emittedHead = some b)
    (hHon : r.2.point.HonestAt x q.time) (hs : b.slot = s) :
    let H := (Reads.atCut r (r.2.key D.proposer) j).node.ac.heads
    let f := slotStart r s + 3 * r.1.ΔAC
    (∃ t < f, (b, t) ∈ H) ∨ ∃ b₁ b₂ : HeadVote (Fintype.card V), b₁ ≠ b₂ ∧
      b₁.signer = b.signer ∧ b₂.signer = b.signer ∧ b₁.slot = s ∧ b₂.slot = s ∧
      (∃ t < f, (b₁, t) ∈ H) ∧ ∃ t < f, (b₂, t) ∈ H := by
  intro H f
  classical
  have hΔ := r.1.ΔAC_pos
  obtain ⟨_, hhon, hzs, _, hrs⟩ := drained_proposal_relay_window hv hd hD hslot hg hz
  have htime := proposed_evtTime hD.1
  have hstart : evtTime r j = (4 * r.1.ΔAC * s : Time) + 4 * r.1.ΔAC := by
    rw [htime, hslot, slotStart_add]
    simp only [slotStart, Nat.cast_one, mul_one]
  obtain ⟨hbSend, ht, hlo, hhi⟩ := head_cast_sends hv hq hb
  rw [hs] at hlo hhi
  have hmax : max (evtTime r i) (slotStart r s) ≤ slotStart r s + r.1.ΔAC :=
    max_le hhi (le_add_of_nonneg_right hΔ.le)
  have hdeadline : deadline r (r.2.key D.proposer) j (evtTime r i) r.1.ΔAC ≤
      max (evtTime r i) (slotStart r s) + r.1.ΔAC := by
    unfold deadline
    cases hl : lastRestart r (r.2.key D.proposer) j with
    | none => exact add_le_add_left (le_max_left (evtTime r i) (slotStart r s)) _
    | some w =>
      unfold lastRestart at hl
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hl
      obtain ⟨hk₁, hk₂⟩ := List.mem_filter.mp (List.mem_of_getLast? hk)
      exact add_le_add_left (max_le_max (le_refl (evtTime r i))
        (hrs k (Nat.lt_succ_iff.mp (List.mem_range.mp hk₁)) (of_decide_eq_true hk₂))) _
  have hrelay := head_held_before_freeze hv hd.2.2.2.1.1 (ht ▸ hHon) hbSend (hg.trans hlo)
    (by rw [hs]; linarith) hhon hcall hzs
    (by rw [hs]; change _ ≤ f; dsimp only [f, slotStart] at *; linarith only [hdeadline, hmax, hΔ])
    (by rw [hs, hstart]; linarith) (by rwa [hs])
  rw [hs] at hrelay
  rcases hrelay with h | ⟨b₁, b₂, hne, _, _, h₁, h₂, hs₁, hs₂, h₁t, h₂t⟩
  · exact Or.inl h
  · exact Or.inr ⟨b₁, b₂, hne, h₁, h₂, hs₁, hs₂, h₁t, h₂t⟩

set_option backward.isDefEq.respectTransparency false in
/-- Replay from the pre-cut through the `.tick` duty and from that exact
proposal input through the remaining duties and gossip. Neither half restarts. -/
theorem proposalRead_grows (hv : (epbsSystem ep V).Valid r)
    {j : Nat} {D : Beacon (Fintype.card V)} (hD : Proposed ep r j D) :
    let y := r.2.key D.proposer
    let L := proposalRead ep r j y (slotStart r D.slot)
    Compat.Grows (Reads.atCut r y j) L ∧ Compat.Grows L (Reads.atCut r y (j + 1)) := by
  intro y L
  let t := slotStart r D.slot
  have he : r.2.events[j]? = some (.tick y t) := hD.1
  have hw := hv.tick_awake y t (List.mem_of_getElem? he)
  obtain ⟨P, R, hds, _, _⟩ := FGProjection.Calls.duties_shape (ep := ep) (E := r.1)
    (Fintype.card_pos_iff.mpr ⟨y⟩) t
  have hds' : (Model.protoOf (epbsFamily ep) r.1).duties t = [.tick t] ++ (P ++ R) := hds
  have hL : (Family.tickPre r y j t [.tick t]).1.st = L := by
    rw [Family.tickPre_eq, r.2.runDuties_cons, r.2.runDuties_nil]
    rfl
  refine ⟨hL ▸ (Family.nodeStepOn_tickPre r
    (Compat.grows_step (Reads.atCut r y j) _ (fun _ => True)) y he hw trivial hds'
    (Compat.grows_refl _)).1, ?_⟩
  exact Family.nodeStepOn_tickPost r (Compat.grows_step L _ (fun _ => True)) y he hw
    trivial hds' (hL.symm ▸ Compat.grows_refl L)

set_option backward.isDefEq.respectTransparency false in
/-- A target held in the proposer frame resolves once its slot is admissible
and, for FULL only, its binding envelope is held. No freeze applies. -/
theorem proposalRead_headStamp {j : Nat} {D : Beacon (Fintype.card V)}
    (hD : Proposed ep r j D) (b : HeadVote (Fintype.card V)) :
    let L := proposalRead ep r j (r.2.key D.proposer) (slotStart r D.slot)
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    ∀ B ∈ Φ.tree, B.root = b.target.root → B.slot ≤ b.slot →
      (B.slot = b.slot → b.target.status = .pending) →
      (b.target.status = .full → ∃ E, A.holds E ∧ E.Binds B id) → A.headStamp Φ b < ⊤ := by
  intro L A Φ B hB hroot hs heq hfull
  classical
  obtain ⟨_, _, _, _, _, _, _, _, _, hreach⟩ := proposed_walk_read hD (proposed_slot_pos hD)
  have hC : BlockCorrespondence L := hreach BlockCorrespondence
    (fun _ d h => h.act d) (fun _ o ds h => h.recordOwn o ds) (fun _ t tx h => h.clock r t tx)
    (blockCorrespondence_atCut r _ j)
  obtain ⟨u, hu⟩ := hC.frame hB
  have hu' : (B, u) ∈ A.blocks := hC.erase.symm ▸ hu
  have stamp {α : Type} {l : List (α × Time)} {ok : α → Prop} {p : α × Time}
      (hp : p ∈ l) (hok : ok p.1) : State.stamp l ok < ⊤ := by
    have go (l : List (α × Time)) (t : Goldilocks.AC.ETime) :
        (t < ⊤ ∨ p ∈ l) →
        l.foldl (fun u x => if ok x.1 then min u (Goldilocks.AC.ETime.of x.2) else u) t < ⊤ := by
      induction l generalizing t with
      | nil => simp
      | cons x l ih =>
        intro hx
        apply ih
        dsimp only
        rcases hx with ht | hmem
        · left
          split
          · exact (min_le_left _ _).trans_lt ht
          · exact ht
        · rcases List.mem_cons.mp hmem with rfl | hp'
          · left
            rw [ite_eq_left hok]
            exact (min_le_right _ _).trans_lt (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _))
          · exact Or.inr hp'
    exact go l ⊤ (Or.inr hp)
  unfold State.headStamp State.targetStamp
  rw [ite_eq_left ⟨B, hB, hroot, hs, heq⟩]
  have hb := stamp (ok := fun C => C.root = b.target.root) hu' hroot
  split
  · rename_i h
    obtain ⟨E, ⟨w, hw⟩, hbind⟩ := hfull h
    exact max_lt hb (stamp (ok := fun e => ∃ C w, (C, w) ∈ A.blocks ∧
      C.root = b.target.root ∧ e.Binds C id) hw ⟨B, u, hu', hroot, hbind⟩)
  · exact hb

set_option backward.isDefEq.respectTransparency false in
/-- Both sides of the actual proposer read matter: the relayed ballot survives
from the pre-cut, and every competing same-seat ballot persists to the post-cut
where signed provenance rules it out. Late admissions need not be absent. -/
theorem unique_drained_proposer_support (hv : (epbsSystem ep V).Valid r)
    {g a : Time} {i j s : Nat} (hd : DrainedAt ep r g a u z)
    {D : Beacon (Fintype.card V)} (hD : HonestProposal r j D)
    (hslot : D.slot = s + 1) (hg : g ≤ slotStart r s) (hz : slotStart r D.slot ≤ z)
    (hcall : IsCall r (r.2.key D.proposer) j)
    {x : V} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r x i)
    {b : HeadVote (Fintype.card V)} (hb : q.emittedHead = some b)
    (hHon : r.2.point.HonestAt x q.time) (hs : b.slot = s)
    (hHon' : r.2.point.HonestAt (r.2.key b.signer) (r.2.cutTime (j + 1)))
    (hEmit : EmittedAt r b i) :
    let y := r.2.key D.proposer
    let L := proposalRead ep r j y (slotStart r D.slot)
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    A.headStamp Φ b < ⊤ →
    b ∈ (A.headView Φ s ⊤).held ∧ b ∈ (A.headView Φ s ⊤).support ∧
      ∀ c ∈ (A.headView Φ s ⊤).held, c.signer = b.signer → c = b := by
  intro y L A Φ hStamp
  classical
  obtain ⟨hlo, hhi⟩ := proposalRead_grows hv hD.1
  have hlo : (Reads.atCut r y j).node.ac.heads ⊆ A.heads := (Compat.grows_iff.mp hlo).1
  have hhi : A.heads ⊆ (Reads.atCut r y (j + 1)).node.ac.heads := (Compat.grows_iff.mp hhi).1
  have unique {c : HeadVote (Fintype.card V)} {t : Time}
      (hc : (c, t) ∈ A.heads) (hk : c.signer = b.signer) (hcs : c.slot = s) : c = b := by
    obtain ⟨j', _, he⟩ := pool_ballot_emitted hv hcall.1 (hhi hc) (hk ▸ hHon')
    exact (honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv)) c b j' i he hEmit hk
      (hcs.trans hs.symm)
  obtain ⟨t, ht⟩ : ∃ t, (b, t) ∈ A.heads := by
    rcases head_relayed_before_drained_proposal hv hd hD hslot hg hz hcall hq hb hHon hs with
      ⟨t, _, ht⟩ | ⟨b₁, b₂, hne, h₁, h₂, hs₁, hs₂, ⟨t₁, _, ht₁⟩, ⟨t₂, _, ht₂⟩⟩
    · exact ⟨t, hlo ht⟩
    · exact (hne ((unique (hlo ht₁) h₁ hs₁).trans (unique (hlo ht₂) h₂ hs₂).symm)).elim
  have mem_held (c : HeadVote (Fintype.card V)) : c ∈ (A.headView Φ s ⊤).held ↔
      ∃ w, (c, w) ∈ A.heads ∧ c.slot = s := by
    unfold State.headView Pool.read
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨⟨d, w⟩, hw, rfl⟩
      obtain ⟨hw, hpos⟩ := List.mem_filter.mp hw
      exact ⟨w, hw, (of_decide_eq_true hpos).1⟩
    · rintro ⟨w, hw, hcs⟩
      exact ⟨(c, w), List.mem_filter.mpr
        ⟨hw, decide_eq_true ⟨hcs, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top w)⟩⟩, rfl⟩
  have hheld := (mem_held b).mpr ⟨t, ht, hs⟩
  refine ⟨hheld, ?_, ?_⟩
  · simpa only [State.headView, Pool.read, Finset.mem_filter] using And.intro hheld hStamp
  · intro c hc hk
    obtain ⟨w, hw, hcs⟩ := (mem_held c).mp hc
    exact unique hw hk hcs

/-- A resolved majority along the seed line handles all locks older than the
preceding batch. Only live locks that unlock leaves at their clipped target
need a separate comparison. -/
theorem proposer_anchor_of_directional_votes {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {B : Beacon sp.n}
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree)
    (hFloor : Extends Φ ⟨Φ.F.root, .pending⟩ ⟨B.root, .pending⟩)
    (H : Finset (Fin sp.n)) (hMajority : sp.committeeSize ≤ 2 * H.card)
    (hVotes : ∀ k ∈ H, ∃ v ∈ (AC.views sp A Φ t true).support,
      v ∈ (AC.views sp A Φ t true).held ∧ v.signer = k ∧ Extends Φ ⟨B.root, .pending⟩ v.target)
    (hRecent : ∀ l ∈ AC.live sp A Φ t, sp.slot t - 1 ≤ l.slot →
      Extends Φ ⟨B.root, .pending⟩ l.target ∨ Extends Φ l.target ⟨B.root, .pending⟩) :
    ∀ a d, (AC.walk sp A Φ t true).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
      Extends Φ ⟨B.root, .pending⟩ a ∨ Extends Φ a ⟨B.root, .pending⟩ := by
  intro a d hd
  unfold AC.walk at hd
  simp only [List.head?_cons, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hd
  obtain ⟨rfl, -⟩ := hd
  let U := AC.unlock sp A Φ t (AC.views sp A Φ t true)
  change Extends Φ ⟨B.root, .pending⟩ (AC.anchor sp U Φ t) ∨
    Extends Φ (AC.anchor sp U Φ t) ⟨B.root, .pending⟩
  rcases AC.anchor_cases (A := U) with h | ⟨l, hl, h⟩
  · rw [h]; exact Or.inr hFloor
  obtain ⟨m, hm, -, -, -, -, -, -, hlm⟩ := AC.mem_live hl
  have hcomp : Extends Φ ⟨B.root, .pending⟩ m.target ∨ Extends Φ m.target ⟨B.root, .pending⟩ := by
    by_cases hlt : m.slot < sp.slot t - 1
    · exact AC.unlock_comparable hRoot hFloor H hMajority hVotes hm hlt
    · obtain ⟨l₀, hl₀, hslot, -, -, heq, -⟩ := AC.unlock_locks hm
      have h := hslot ▸ Nat.le_of_not_gt hlt
      exact heq h ▸ hRecent l₀ hl₀ h
  rw [h] at hlm
  rcases hcomp with hBm | hmB
  · exact extends_total hRoot hBm hlm
  · exact Or.inr (hlm.trans hmB)

/-- Unlike the voter, the proposer needs only the viable prefix and its sampled FULL
ancestors. The viability witness must be supplied in the actual proposal frame. -/
theorem proposer_walk_extends_sampled_viable_carrier {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree) (hF : Φ.F ∈ Φ.tree)
    {B : Beacon sp.n} (hB : B ∈ Φ.viableTree Φ.tree) (hBs : B.slot < sp.slot t)
    (hFloor : ∀ x : Node, (∃ X ∈ Φ.tree, X.root = x.root) →
      Extends Φ ⟨Φ.F.root, .pending⟩ x)
    (hFull : ∀ X ∈ Φ.tree, Extends Φ ⟨X.root, .full⟩ ⟨B.root, .pending⟩ →
      ReadyPayload X A.holds A.sampled id)
    (seats honest : Finset (Fin sp.n)) (hHonest : honest ⊆ seats)
    (hFault : 2 * (seats \ honest).card < seats.card)
    (hPart : (AC.views sp A Φ t true).participants ⊆ seats)
    (hVotes : ∀ k ∈ honest, ∃ v ∈ (AC.views sp A Φ t true).held,
      v.signer = k ∧ v ∈ (AC.views sp A Φ t true).support ∧
      Extends Φ ⟨B.root, .pending⟩ v.target ∧
      ∀ w ∈ (AC.views sp A Φ t true).held, w.signer = k → w = v)
    (hAnchor : ∀ a d,
      (AC.walk sp A Φ t true).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
        Extends Φ ⟨B.root, .pending⟩ a ∨ Extends Φ a ⟨B.root, .pending⟩) :
    (AC.walk sp A Φ t true).2.2.head ∈ Φ.tree ∧
      Extends Φ ⟨B.root, .pending⟩ ⟨(AC.walk sp A Φ t true).2.2.head.root,
        (AC.walk sp A Φ t true).2.1.status⟩ := by
  classical
  refine proposer_walk_extends_carrier hTree hRoot hF hB.1 hBs seats honest hHonest hFault hPart
    hVotes (fun a d hd => ⟨hAnchor a d hd, fun x hx => ?_⟩)
  have hline : ∀ X ∈ Φ.tree, Φ.Anc Φ.F X → Φ.Anc X B → X ∈ Φ.viableTree Φ.tree := by
    intro X hX hFX hXB
    obtain ⟨_, _, W, hW, hv, hBW⟩ := hB
    exact ⟨hX, hFX, W, hW, hv, hXB.trans hBW⟩
  unfold AC.walk at hd
  simp only [List.head?_cons, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hd
  obtain ⟨-, rfl⟩ := hd
  exact ⟨Or.inl ⟨AC.domain_of_line hTree hRoot hF hB.1 hline hFull
    (hFloor x (root_of_extends_left ⟨B, hB.1, rfl⟩ hx)) hx, Or.inl (Or.inl trivial)⟩,
    Or.inl trivial⟩

private theorem proposal_views_eq {j s : Nat} {D : Beacon (Fintype.card V)} (hs : D.slot = s + 1) :
    let L := proposalRead ep r j (r.2.key D.proposer) (slotStart r D.slot)
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    AC.views (Family.params L) A Φ (slotStart r D.slot) true = A.headView Φ s ⊤ := by
  intro L A Φ
  have hslot : (Family.params L).slot (slotStart r D.slot) = s + 1 := by
    rw [hs]
    exact Family.slot_slotStart L s
  unfold AC.views
  rw [hslot]
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem proposal_participants_seated (hv : (epbsSystem ep V).Valid r)
    {j s : Nat} {D : Beacon (Fintype.card V)} (hD : Proposed ep r j D) :
    let L := proposalRead ep r j (r.2.key D.proposer) (slotStart r D.slot)
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    (A.headView Φ s ⊤).participants ⊆ r.2.sel (.c1 s) := by
  intro L A Φ k hk
  classical
  let y := r.2.key D.proposer
  obtain ⟨_, hhi⟩ := proposalRead_grows hv hD
  have hhi : A.heads ⊆ (Reads.atCut r y (j + 1)).node.ac.heads := (Compat.grows_iff.mp hhi).1
  have hseat := (Compat.seated_iff.mp (Compat.seated_atCut hv y (j + 1))).2
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
  unfold State.headView Pool.read at hb
  simp only [List.mem_toFinset, List.mem_map] at hb
  obtain ⟨⟨b, w⟩, hw, rfl⟩ := hb
  obtain ⟨hm, ht⟩ := List.mem_filter.mp hw
  rw [← (of_decide_eq_true ht).1]
  exact hseat (b, w) (hhi hm)

/-- Directional casts count at the actual proposer read. The run-level cast
direction and relay of the target and its FULL envelope are separate inputs. -/
theorem proposal_votes_of_directional_casts (hv : (epbsSystem ep V).Valid r)
    {g a : Time} {j s : Nat} (hd : DrainedAt ep r g a u z)
    {B D : Beacon (Fintype.card V)} (hD : HonestProposal r j D)
    (hs : D.slot = s + 1) (hg : g ≤ slotStart r s) (hz : slotStart r D.slot ≤ z)
    (hcall : IsCall r (r.2.key D.proposer) j) (H : Finset (Fin (Fintype.card V))) :
    let L := proposalRead ep r j (r.2.key D.proposer) (slotStart r D.slot)
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    let views := AC.views (Family.params L) A Φ (slotStart r D.slot) true
    ∀ (_directionalCasts : ∀ k ∈ H,
      r.2.point.HonestAt (r.2.key k) (r.2.cutTime (j + 1)) ∧
        ∃ b i X, b.signer = k ∧ b.slot = s ∧ EmittedAt r b i ∧ X ∈ Φ.tree ∧
          X.root = b.target.root ∧ X.slot ≤ b.slot ∧
          (X.slot = b.slot → b.target.status = .pending) ∧
          (b.target.status = .full → ∃ E, A.holds E ∧ E.Binds X id) ∧
          Extends Φ ⟨B.root, .pending⟩ b.target),
    ∀ k ∈ H, ∃ b ∈ views.held, b.signer = k ∧ b ∈ views.support ∧
      Extends Φ ⟨B.root, .pending⟩ b.target ∧ ∀ c ∈ views.held, c.signer = k → c = b := by
  intro L A Φ views directionalCasts k hk
  obtain ⟨hh, b, i, X, hkey, hbslot, he, hX, hroot, hXslot, hstatus, hfull, hext⟩ :=
    directionalCasts k hk
  obtain ⟨q, hq, hqemit, hHon⟩ := emittedAt_iff.mp he
  have hstamp := proposalRead_headStamp hD.1 b X hX hroot hXslot hstatus hfull
  have ⟨hheld, hsup, hunique⟩ := unique_drained_proposer_support hv hd hD hs hg hz hcall hq hqemit
    hHon hbslot (hkey.symm ▸ hh) he hstamp
  rw [show views = _ from proposal_views_eq (r := r) (j := j) hs]
  exact ⟨b, hheld, hkey, hsup, hext, fun c hc hck => hunique c hc (hck.trans hkey.symm)⟩

/-- Read the signed parent in the actual FG accepting state, using a strict
previous-slot majority in the actual proposer read. FG viability belongs to
the proposal frame, not the subsequent accept. No close of `D` is needed. -/
theorem held_parent_of_drained_proposal_line (hclean : CleanRun r)
    {j p s : Nat} {C B D : Beacon (Fintype.card V)} (hD : HonestProposal r j D)
    (hs : D.slot = s + 1)
    (hstep : (fgBeforeCall r (r.2.key D.proposer) j p).onBlock D =
      some (fgBeforeCall r (r.2.key D.proposer) j (p + 1)))
    (hpre : (fgBeforeCall r (r.2.key D.proposer) j p).Reachable
      (epbsAC (Family.params (Reads.atCut r (r.2.key D.proposer) j))).genesisPayload)
    (hsub : (fgBeforeCall r (r.2.key D.proposer) j p).tree ⊆
      (Reads.atCut r (r.2.key D.proposer) (j + 1)).node.fg.tree)
    (hCB : Anc (HonestBlocks r) C B)
    (H : Finset (Fin (Fintype.card V))) (hH : H ⊆ r.2.sel (.c1 s))
    (hFault : 2 * (r.2.sel (.c1 s) \ H).card < (r.2.sel (.c1 s)).card) :
    let L := proposalRead ep r j (r.2.key D.proposer) (slotStart r D.slot)
    let A := eraseState L.node.ac
    let raw := Goldilocks.Node.frame L.node
    let Φ := eraseFrame raw
    let sp := Family.params L
    let t := slotStart r D.slot
    let views := AC.views sp A Φ t true
    ∀ (_fgAtCut : L.node.fg = (Reads.atCut r (r.2.key D.proposer) j).node.fg)
      (_fgViable : B ∈ raw.viableTree raw.tree) (_olderSlot : B.slot < D.slot)
      (_sampledFullPrefix : ∀ X ∈ Φ.tree, Extends Φ ⟨X.root, .full⟩ ⟨B.root, .pending⟩ →
        ReadyPayload X A.holds A.sampled id)
      (_comparableAnchor : ∀ a d,
        (AC.walk sp A Φ t true).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
        Extends Φ ⟨B.root, .pending⟩ a ∨ Extends Φ a ⟨B.root, .pending⟩)
      (_directionalVotes : ∀ k ∈ H, ∃ b ∈ views.held, b.signer = k ∧ b ∈ views.support ∧
        Extends Φ ⟨B.root, .pending⟩ b.target ∧ ∀ c ∈ views.held, c.signer = k → c = b),
    ∃ P ∈ HonestBlocks r, D.parent = some P.root ∧ Anc (HonestBlocks r) C P ∧
      P ∈ (fgBeforeCall r (r.2.key D.proposer) j p).tree := by
  intro L A raw Φ sp t views fgAtCut fgViable hBs sampledFullPrefix comparableAnchor votes
  have hΦ : Φ = eraseFrame (Goldilocks.Node.frame (Reads.atCut r (r.2.key D.proposer) j).node) := by
    change eraseFrame L.node.fg.toFrame = _
    rw [fgAtCut]
    rfl
  obtain ⟨ht, hr, hF, hfloor, _⟩ := Family.frame_wellFormed_atCut r (r.2.key D.proposer) j
  have hraw : raw.tree ⊆ HonestBlocks r := by
    intro X hX
    have hj := (List.getElem?_eq_some_iff.mp hD.1.1).1
    have ht := proposed_evtTime hD.1
    have hhon : r.2.point.HonestAt (r.2.key D.proposer) (evtTime r j) := by
      intro hf
      exact hD.2 (r.2.point.faultyAt_mono (ht.symm ▸ le_add_of_nonneg_right r.1.ΔAC_pos.le) hf)
    have hheld : X ∈ (Reads.atCut r (r.2.key D.proposer) j).node.fg.tree :=
      fgAtCut ▸ (show X ∈ L.node.fg.tree from hX.1)
    have htime := (hclean.1.in_horizon _ (List.mem_of_getElem? hD.1.1)).1
    refine ⟨r.2.key D.proposer, j, evtTime r j, hj.le, ht.symm ▸ htime, ?_, hhon, hheld⟩
    intro k hk
    exact ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hclean.1).cutTime_mono
      (k + 1) (j + 1) (by omega) hj
  have hslot : sp.slot t = D.slot := by
    change (Family.params L).slot (slotStart r D.slot) = D.slot
    rw [hs]
    exact Family.slot_slotStart L s
  have hpart : views.participants ⊆ r.2.sel (.c1 s) := by
    rw [show views = _ from proposal_views_eq (r := r) (j := j) hs]
    exact proposal_participants_seated hclean.1 hD.1
  have hBs' : (eraseBlock B).slot < sp.slot t := hslot.symm ▸ hBs
  have hV : eraseBlock B ∈ Φ.viableTree Φ.tree := by
    obtain ⟨hB, hFB, W, hW, hv, hBW⟩ := fgViable
    exact ⟨⟨B, hB, rfl⟩, anc_erase hFB, eraseBlock W, ⟨W, hW, rfl⟩, ⟨W, hv, rfl⟩, anc_erase hBW⟩
  obtain ⟨hw, he⟩ := proposer_walk_extends_sampled_viable_carrier (Φ := Φ)
    (hΦ.symm ▸ ht) (hΦ.symm ▸ hr) (hΦ.symm ▸ hF) hV hBs'
    (hΦ.symm ▸ hfloor) sampledFullPrefix _ H hH hFault hpart votes comparableAnchor
  exact held_parent_of_proposer_line hclean hD hstep hpre hsub ⟨B, fgViable.1, hraw, hCB, hw, he⟩

/-- Restrict the source family by its label's relay deadline, not its hold time.
This gives the same-slot premise for both fast and slow sources. -/
theorem refinedSameSlot_of_bounded_sources (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g : Time} {σ : Nat} (hnet : NetService r g z)
    (hF : CommitteeHonestHalf r σ) (hg : g ≤ slotStart r σ) {S : Lock → Nat → Prop}
    (hsource : ∀ l n, S l n → SourceLock r σ l n)
    (hdeadline : ∀ l n, S l n → slotStart r l.slot + 3 * r.1.ΔAC ≤ z) :
    RefinedSameSlot r S := by
  apply refinedSameSlot_iff.mpr
  intro l n m k hl hm heq
  exact sourceLocks_sameSlot_of_netService hv hnc hnet hF hg l n m k
    (hsource l n hl) (hsource m k hm) heq (hdeadline l n hl)

/-- A pre-call lock inherited from an honest cut witnesses a source for any
ancestor reached by clipping it in the call frame. -/
theorem refinedSourceOf_clipped_atCut {σ n : Nat} {v : V} {l : Lock} {a : Node}
    (hn : HonestCut r v n) (hl : l ∈ (Reads.atCut r v n).node.ac.locks)
    (hσ : σ ≤ l.slot) (ha : RunExtends r a l.target) :
    RefinedSourceOf r (SourceLock r σ) a := by
  exact refinedSourceOf_iff.mpr ⟨l, n, sourceLock_iff.mpr (Or.inr ⟨hn.1, v, hn.2, hl, hσ⟩), ha⟩

/-- A resolved honest supporter carried into the event comes from a strictly earlier
HEAD emission, including when both events have the same timestamp. Ballots first
pooled during the current event are not covered by this lemma. -/
theorem opening_target_of_preCut_supporter (hv : (epbsSystem ep V).Valid r)
    {Q : Beacon (Fintype.card V)} {y : V} {k : Nat} {b : HeadVote (Fintype.card V)} {t : Time}
    (hk : k ≤ r.2.events.length) (hz : r.2.cutTime k ≤ z)
    (hb : (b, t) ∈ (Reads.atCut r y k).node.ac.heads)
    (hh : r.2.point.HonestAt (r.2.key b.signer) (r.2.cutTime k)) (hs : b.slot = Q.slot)
    (prior : ∀ j < k, ∀ a : HeadVote (Fintype.card V), EmittedAt r a j →
      a.slot = Q.slot → evtTime r j ≤ z → a.target = ⟨Q.root, .pending⟩) :
    b.target = ⟨Q.root, .pending⟩ := by
  obtain ⟨j, hj, he⟩ := pool_ballot_emitted hv hk hb hh
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  exact prior j hj b he hs ((hmono (j + 1) k hj hk).trans hz)

open Classical in
/-- A pre-cast optimistic tally reaches the opening through a strictly earlier
HEAD, even if a supporter was first pooled during the cast event. -/
theorem opening_extends_from_optimistic_read (hv : (epbsSystem ep V).Valid r)
    {Q : Beacon (Fintype.card V)} {c : HeadVote (Fintype.card V)} {j : Nat}
    (hc : EmittedAt r c j) (hz : evtTime r j ≤ z)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key c.signer) j)
    (hk : q.kind = .optimistic) (hs : q.slot = c.slot) (hQ : c.slot = Q.slot)
    (hfresh : c ∉ q.heads.support) {x : Node}
    (hx : Compat.Confirms (Family.params (Reads.atCut r (r.2.key c.signer) j)) q x)
    (hFault : 2 * ((r.2.sel (.c1 q.slot)).filter
      (fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon)).card <
        min (Fintype.card V) ep.headSeats)
    (prior : ∀ i < j, ∀ b : HeadVote (Fintype.card V), EmittedAt r b i →
      b.slot = Q.slot → evtTime r i ≤ z → b.target = ⟨Q.root, .pending⟩) :
    RunExtends r x ⟨Q.root, .pending⟩ := by
  classical
  obtain ⟨qc, hqc, hce, hh⟩ := emittedAt_iff.mp hc
  obtain ⟨ev, hev, ht⟩ := cast_event r hv hqc hce
  have hj := (List.getElem?_eq_some_iff.mp hev).1
  have hjH := (Family.evtTime_of hev).trans_le (hv.in_horizon _ (List.mem_of_getElem? hev)).2
  have node {y : V} {q' : Tally _} (hq' : q' ∈ Reads.talliesAt r y j) : ev.node = y := by
    by_contra hne
    obtain ⟨he, -⟩ := Family.atCut_succ_other (r := r) y (i := j)
      (fun e h => (Option.some.inj (h.symm.trans hev)).symm ▸ hne)
    unfold Reads.talliesAt at hq'
    rw [he] at hq'
    exact List.not_mem_nil (a := q') (by
      simpa only [Nat.sub_self, List.take_zero, List.reverse_nil] using hq')
  obtain ⟨hcard, hsupport⟩ := optimistic_quorum hk hx
  rw [← ht, ← Family.evtTime_of hev] at hh
  obtain ⟨b, i, hij, hb, hbs, hxb, hbq, _⟩ := optimistic_supporter_emitted hv hj
    hh hq hk hjH hFault hcard hsupport
  have hlt : i < j := by
    rcases Nat.lt_or_eq_of_le hij with h | rfl
    · exact h
    obtain ⟨qb, hqb, _, _⟩ := emittedAt_iff.mp hb
    have hsigner := r.2.key.injective ((node hqb).symm.trans (node hqc))
    exact (hfresh (honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) b c i i hb hc
      hsigner (hbs.trans hs) ▸ hbq)).elim
  exact prior i hlt b hb (hbs.trans (hs.trans hQ))
    ((cutTime_le hv (Nat.succ_le_succ hij) (Nat.succ_le_of_lt hj)).trans hz) ▸ hxb

/-- Compare the opening and the post-unlock anchor through genuine sources. -/
theorem opening_walk_anchor_of_sources (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} (hD : DrainedAt ep r g aR u z)
    {S : Lock → Nat → Prop} (hC : RefinedCountedBefore r S) (hS : RefinedSameSlot r S)
    (hSg : ∀ l n, S l n → g ≤ slotStart r l.slot)
    (hA : AttSourcedByLock r S (resetHeight r g))
    {σ : Nat} (hHalf : CommitteeHonestHalf r σ) (hJoint : ∀ l n, S l n → JointLock r σ l n)
    (hSh : ∀ l n, S l n → HighAt r (resetHeight r g) l.target.root)
    (hK : LockCarryStep r (resetHeight r g) z S)
    (hSz : ∀ l n, S l n → n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z)
    (hSt : StatusCarried r S z) {hn : 0 < Fintype.card V}
    {fg : Goldilocks.Store (clock ep (Model.pubOf r.1) hn).toParams (Header (Fintype.card V))}
    {A : State (Fintype.card V)} {t : Time}
    {Q : Beacon (Fintype.card V)} {U : Frame (Fintype.card V)}
    (hfg : fg.Reachable (epbsAC (clock ep (Model.pubOf r.1) hn)).genesisPayload)
    (hU : Goldilocks.Coherent U.tree) (hsub : fg.tree ⊆ U.tree)
    (hglobal : U.tree = HonestBlocks r)
    (hQ : Q ∈ fg.toFrame.tree) (hslots : ∀ B ∈ fg.toFrame.tree, B.slot ≤ Q.slot)
    (hroot : Set.InjOn Goldilocks.Block.root (eraseFrame fg.toFrame).tree)
    (hF : (eraseFrame fg.toFrame).F ∈ (eraseFrame fg.toFrame).tree)
    (hfloor : let Φ := eraseFrame fg.toFrame
      ∀ x : Node, (∃ B ∈ Φ.tree, B.root = x.root) → Extends Φ ⟨Φ.F.root, .pending⟩ x)
    (hrefined : let sp := clock ep (Model.pubOf r.1) hn
      let Φ := eraseFrame fg.toFrame
      let a := AC.anchor sp (AC.unlock sp A Φ t (AC.views sp A Φ t false)) Φ t
      a.status ≠ .pending → ∃ B ∈ Φ.tree, B.root = a.root ∧ B.slot < Q.slot)
    (hopening : RefinedSourceOf r S ⟨Q.root, .pending⟩)
    (hstored : ∀ l ∈ A.locks, (clock ep (Model.pubOf r.1) hn).slot t ≤ l.expiry →
      RefinedSourceOf r S l.target ∨ Extends (eraseFrame fg.toFrame) l.target ⟨Q.root, .pending⟩) :
    let sp := clock ep (Model.pubOf r.1) hn
    ∀ a d, (AC.walk sp A (eraseFrame fg.toFrame) t false).1.tallies.head?.bind Tally.walkDomain =
      some (a, d) → Extends (eraseFrame fg.toFrame) a ⟨Q.root, .pending⟩ := by
  intro sp
  let Φ := eraseFrame fg.toFrame
  let b : Node := ⟨Q.root, .pending⟩
  let a := AC.anchor sp (AC.unlock sp A Φ t (AC.views sp A Φ t false)) Φ t
  apply opening_walk_anchor_of_global_comparison hfg hU hsub hQ hslots hroot hF hrefined
  change Extends (eraseFrame U) b a ∨ Extends (eraseFrame U) a b
  have htrace : a = ⟨Φ.F.root, .pending⟩ ∨
      ∃ l ∈ A.locks, sp.slot t ≤ l.expiry ∧ Extends Φ a l.target :=
    opening_anchor_floor_or_source hfloor
  have liftLocal {x y : Node} (h : Extends Φ x y) : Extends (eraseFrame U) x y :=
    extends_mono (Φ := Φ) (Ψ := eraseFrame U) (fun _ ⟨B, hB, he⟩ => ⟨B, hsub hB.1, he⟩) h
  rcases htrace with ha | ⟨l, hl, he, hx⟩
  · rw [ha]
    exact Or.inr (liftLocal (hfloor b ⟨eraseBlock Q, ⟨Q, hQ, rfl⟩, rfl⟩))
  · rcases hstored l hl he with hl' | hl'
    swap
    · exact Or.inr (liftLocal (hx.trans hl'))
    have hQU := hsub hQ.1
    have hQH : Q ∈ HonestBlocks r := hglobal ▸ hQU
    have hxl : RunExtends r _ l.target := ⟨Q, hQH,
      extends_of_erase (Ψ := fg.toFrame) (fun _ h => hglobal ▸ hsub h.1) hx⟩
    obtain ⟨m, n, hm, hml⟩ := refinedSourceOf_iff.mp hl'
    have hb := refinedSourceOf_iff.mpr ⟨m, n, hm, runExtends_trans hxl hml⟩
    have hcomp := runExtends_total_of_sources hv hnc hD hC hS hSg hA
      (countedHonest_iff.mpr fun l n h => countedBallot_joint hv hHalf (hJoint l n h))
      (resolvedRelay_of_drained hv hnc hD) (lockLineSampled_of_drained hv hD S)
      hSh hK hSz hSt hopening hb
    have lift {x y : Node} (h : RunExtends r x y) : Extends (eraseFrame U) x y := by
      obtain ⟨B, hB, h⟩ := h
      induction h with
      | refl => exact .refl
      | tail _ he ih =>
        obtain ⟨C, hC, hCr, he | ⟨hp, D, hD, hDr, hb⟩⟩ := he
        · exact ih.tail ⟨eraseBlock C, ⟨C, hglobal.symm ▸ hC, rfl⟩, hCr, Or.inl he⟩
        · exact ih.tail ⟨eraseBlock C, ⟨C, hglobal.symm ▸ hC, rfl⟩, hCr,
            Or.inr ⟨hp, eraseBlock D, ⟨D, hglobal.symm ▸ hD, rfl⟩, hDr, hb⟩⟩
    exact hcomp.imp lift lift

/- A FULL edge on the prefix to a held PENDING node comes from a held child
that binds FULL. Admission supplies the sample independently of the walk. -/
theorem sampled_full_prefix_of_proposal {j : Nat} {B D : Beacon (Fintype.card V)}
    (hv : (epbsSystem ep V).Valid r) (hD : Proposed ep r j D) :
    let y := r.2.key D.proposer
    let L := proposalRead ep r j y (slotStart r D.slot)
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    L.node.fg = (Reads.atCut r y j).node.fg →
    ∀ X ∈ Φ.tree, Extends Φ ⟨X.root, .full⟩ ⟨B.root, .pending⟩ →
      ReadyPayload X A.holds A.sampled id := by
  intro y L A Φ hfg X hX he
  rcases he.cases_head with h | ⟨_, ⟨X', hX', hroot, hstep⟩, _⟩
  · cases congrArg Node.status h
  have hr := Family.frame_wellFormed_atCut r y j
  have hΦ : Φ = eraseFrame (Goldilocks.Node.frame (Reads.atCut r y j).node) := by
    change eraseFrame L.node.fg.toFrame = _
    rw [hfg]
    rfl
  have hXX' : X' = X := hr.2.1 (hΦ ▸ hX') (hΦ ▸ hX) hroot
  subst X'
  rcases hstep with ⟨h, _⟩ | ⟨-, C, hC, -, hbind⟩
  · cases h
  obtain ⟨N, ⟨hN, -⟩, rfl⟩ := hX
  obtain ⟨M, ⟨hM, -⟩, rfl⟩ := hC
  have hN' : (Reads.atCut r y j).node.fg.blocks N.root = some N := hfg ▸ hN
  have hM' : (Reads.atCut r y j).node.fg.blocks M.root = some M := hfg ▸ hM
  have hj := (List.getElem?_eq_some_iff.mp hD.1).1.le
  obtain ⟨E, ⟨t, ht⟩, hE, _⟩ := full_parent_ready hv hj hM' hbind.1 hN' hbind.2.2
  obtain ⟨_, _, _, _, _, _, _, _, _, hreach⟩ := proposed_walk_read hD (proposed_slot_pos hD)
  have hhold : A.holds E := hreach (fun U => U.node.ac.holds E)
    (fun U d ⟨t, ht⟩ => ⟨t, act_envelopes_subset U d ht⟩)
    (fun U o ds ⟨t, ht⟩ => ⟨t, recordOwn_envelopes_subset U o ds ht⟩)
    (fun _ _ _ h => h) ⟨t, ht⟩
  have hsample : FullParentsSampled L := hreach _ (fun _ d h => h.act d)
    (fun _ o ds h => h.recordOwn o ds)
    (fun _ _ _ h => h.keep rfl (List.Subset.refl _) (List.Subset.refl _))
    (run_fullParentsSampled r.2 j y)
  obtain ⟨s, hs⟩ := sample_of_ready (hsample.sampled_of_binding hN hM hbind)
  obtain ⟨hEk, hEs, hEr, hEp⟩ := hE
  refine ⟨E, hhold, ⟨hEk, hEs, hEr, hEp⟩, s, ?_⟩
  change ((⟨E.slot, E.root, E.payload⟩ : SampleObs), s) ∈ L.node.ac.observations
  simpa only [payloadId, hEs, hEr, ← hEp, id_eq] using hs

/-- Restrict a direction in the honest tree to the proposer's frame by its
held endpoints. This preserves binding edges as well as raw ancestry. -/
private theorem runExtends_in_proposal_frame (hclean : CleanRun r)
    {L : Family.Local ep (Model.pubOf r.1)} {b c : Beacon (Fintype.card V)}
    {x y : Node} (hx : b.root = x.root) (hy : c.root = y.root)
    (hreach : L.node.fg.Reachable (epbsAC (Family.params L)).genesisPayload)
    (hsub : L.node.fg.tree ⊆ HonestBlocks r)
    (hb : b ∈ L.node.fg.toFrame.tree) (hct : c ∈ L.node.fg.toFrame.tree)
    (hcast : RunExtends r x y) : Extends (eraseFrame L.node.fg.toFrame) x y := by
  obtain ⟨F, _, hcast⟩ := hcast
  have hcoh := FGProjection.RunCuts.held_coherent r hclean.1 hclean.2 (S := HonestBlocks r)
    (fun _ ⟨x, i, _, _, _, _, _, h⟩ => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨x, i, h⟩)
  let U : Frame (Fintype.card V) := ⟨HonestBlocks r, F, ∅⟩
  have erase {x y : Node} (h : Extends U x y) : Extends (eraseFrame U) x y := by
    induction h with
    | refl => exact .refl
    | tail _ he ih =>
      obtain ⟨B, hB, hBr, ht | ⟨hp, C, hC, hCr, hbind⟩⟩ := he
      · exact ih.tail ⟨eraseBlock B, ⟨B, hB, rfl⟩, hBr, Or.inl ht⟩
      · exact ih.tail ⟨eraseBlock B, ⟨B, hB, rfl⟩, hBr,
          Or.inr ⟨hp, eraseBlock C, ⟨C, hC, rfl⟩, hCr, hbind⟩⟩
  have hU : Goldilocks.Coherent U.tree := hcoh
  have hSU : L.node.fg.tree ⊆ U.tree := hsub
  exact extends_in_held_frame hreach hU hSU hb hct hx hy (erase hcast)

/-- A recent live lock is comparable with the seed if its stored source has
an honest counted ballot on the seed's line. The clipped target is not used
as a source, and the counted ballot need not be held in the proposal frame. -/
theorem live_lock_comparable_of_counted_seed (hclean : CleanRun r)
    {L : Family.Local ep (Model.pubOf r.1)} {t : Time} {B : Beacon (Fintype.card V)}
    (hreach : L.node.fg.Reachable (epbsAC (Family.params L)).genesisPayload)
    (hsub : L.node.fg.tree ⊆ HonestBlocks r) (hB : B ∈ L.node.fg.toFrame.tree) :
    let Φ := eraseFrame L.node.fg.toFrame
    let A := eraseState L.node.ac
    let s := (Family.params L).slot t - 1
    (∀ m ∈ A.locks, s ≤ m.slot → ∃ b : HeadVote (Fintype.card V),
      RunExtends r m.target b.target ∧ RunExtends r ⟨B.root, .pending⟩ b.target) →
    ∀ l ∈ AC.live (Family.params L) A Φ t, s ≤ l.slot →
      Extends Φ ⟨B.root, .pending⟩ l.target ∨ Extends Φ l.target ⟨B.root, .pending⟩ := by
  intro Φ A s counted l hl hs
  obtain ⟨m, hm, -, -, hsm, -, -, -, hclip⟩ := AC.mem_live hl
  obtain ⟨b, hmb, hBb⟩ := counted m hm (hsm ▸ hs)
  obtain ⟨_, ⟨X, hX, rfl⟩, hXr⟩ := AC.live_root hl
  have hlm : RunExtends r l.target m.target :=
    ⟨B, hsub hB.1, extends_of_erase (Ψ := L.node.fg.toFrame) (fun _ h => hsub h.1) hclip⟩
  have hr : X.root = l.target.root := hXr
  rcases nodesComparable_iff.mp
      (nodesComparable_of_common hclean.1 hclean.2 hBb (runExtends_trans hlm hmb)) with h | h
  · exact Or.inl (runExtends_in_proposal_frame hclean rfl hr hreach hsub hB hX h)
  · exact Or.inr (runExtends_in_proposal_frame hclean hr rfl hreach hsub hX hB h)

private theorem proposal_target_of_relay (hclean : CleanRun r) {j : Nat}
    {B D X : Beacon (Fintype.card V)} (hD : HonestProposal r j D)
    {a : HeadVote (Fintype.card V)}
    (hXr : X.root = a.target.root)
    (hX : X ∈ (Reads.atCut r (r.2.key D.proposer) j).node.fg.tree)
    (hEnv : a.target.status = .full → ∃ E, (Reads.atCut r (r.2.key D.proposer) j).node.ac.holds E ∧
      E.Binds (eraseBlock X) id)
    (hslot : X.slot ≤ a.slot) (hpending : X.slot = a.slot → a.target.status = .pending)
    (hcast : RunExtends r ⟨B.root, .pending⟩ a.target) :
    let L := proposalRead ep r j (r.2.key D.proposer) (slotStart r D.slot)
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    let A := eraseState L.node.ac
    ∀ (_fgAtCut : L.node.fg = (Reads.atCut r (r.2.key D.proposer) j).node.fg)
      (_hB : B ∈ L.node.fg.toFrame.tree)
      (_hAnc : (Reads.atCut r (r.2.key D.proposer) j).node.fg.Anc
        (Reads.atCut r (r.2.key D.proposer) j).node.fg.F X)
      (_hSub : L.node.fg.tree ⊆ HonestBlocks r),
    eraseBlock X ∈ Φ.tree ∧ (eraseBlock X).root = a.target.root ∧ (eraseBlock X).slot ≤ a.slot ∧
      ((eraseBlock X).slot = a.slot → a.target.status = .pending) ∧
      (a.target.status = .full → ∃ E, A.holds E ∧ E.Binds (eraseBlock X) id) ∧
      Extends Φ ⟨B.root, .pending⟩ a.target := by
  intro L Φ A fgAtCut hB hAnc hSub
  have hXt : X ∈ L.node.fg.tree := fgAtCut.symm ▸ hX
  have hXraw : X ∈ L.node.fg.toFrame.tree := ⟨hXt, fgAtCut.symm ▸ hAnc⟩
  have hR : L.node.fg.Reachable (epbsAC (Family.params L)).genesisPayload := by
    rw [fgAtCut]
    exact (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key D.proposer) j)).1
  refine ⟨⟨X, hXraw, rfl⟩, hXr, hslot, hpending, ?_,
    runExtends_in_proposal_frame hclean rfl hXr hR hSub hB hXraw hcast⟩
  intro hfull
  obtain ⟨E, hE, hbind⟩ := hEnv hfull
  obtain ⟨_, _, _, _, _, _, _, _, _, hreach⟩ := proposed_walk_read hD.1 (proposed_slot_pos hD.1)
  refine ⟨E, ?_, hbind⟩
  exact hreach (fun U => U.node.ac.holds E)
    (fun U d ⟨t, ht⟩ => ⟨t, act_envelopes_subset U d ht⟩)
    (fun U o ds ⟨t, ht⟩ => ⟨t, recordOwn_envelopes_subset U o ds ht⟩)
    (fun _ _ _ h => h) hE

/-- A cast in the carrier's direction relays into the actual proposal frame.
The relay's ancestry premise follows from global ancestry above the receiver's
finalized floor. The carrier need not already be held at the receiver. -/
private theorem drained_cast_inputs (hclean : CleanRun r) {g a : Time} {j s : Nat}
    (hd : DrainedAt ep r g a u z) {B D : Beacon (Fintype.card V)}
    (hD : HonestProposal r j D) (hs : D.slot = s + 1) (hg : g ≤ slotStart r s)
    (hz : slotStart r D.slot ≤ z) (hc : IsCall r (r.2.key D.proposer) j)
    {i : Nat} {b : HeadVote (Fintype.card V)} (he : EmittedAt r b i)
    (hbs : b.slot = s) (hcast : RunExtends r ⟨B.root, .pending⟩ b.target) :
    let y := r.2.key D.proposer
    let U := Reads.atCut r y j
    B ∈ HonestBlocks r → Anc (HonestBlocks r) U.node.fg.F B →
    ∃ X ∈ U.node.fg.tree, X.root = b.target.root ∧ U.node.fg.Anc U.node.fg.F X ∧
      Anc (HonestBlocks r) B X ∧
      (b.target.status = .full → ∃ E, U.node.ac.holds E ∧ E.Binds (eraseBlock X) id) := by
  intro y U hB hFB
  let S := (Reads.atCut r (r.2.key b.signer) (i + 1)).node.fg.tree
  obtain ⟨_, hHon, hjz, h2, hrs⟩ := drained_proposal_relay_window hclean.1 hd hD hs hg hz
  have hy : r.2.point.HonestAt y (r.2.cutTime j) := by
    intro hf
    exact hHon (r.2.point.faultyAt_mono (cutTime_le hclean.1 (Nat.le_succ j) hc.1) hf)
  have hsub := store_subset_honestBlocks hclean.1 hc.1.le hy
  have hcoh := FGProjection.RunCuts.held_coherent r hclean.1 hclean.2 (S := HonestBlocks r)
    (fun _ ⟨x, k, _, _, _, _, _, h⟩ => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨x, k, h⟩)
  obtain ⟨q, hq, hb, hh⟩ := emittedAt_iff.mp he
  obtain ⟨hsend, hi, _, _⟩ := head_cast_sends hclean.1 hq hb
  have hsub' := store_subset_honestBlocks hclean.1 (Nat.succ_le_of_lt hsend.2.1) (hi ▸ hh)
  obtain ⟨F, _, hcast⟩ := hcast
  obtain ⟨T, hT, hTr, hBT⟩ := anc_of_extends hcoh.1 hB hcast
  have hAnc : ∀ X ∈ S, X.root = b.target.root → Anc (HonestBlocks r) B X := by
    intro X hX hXr
    have hTX := hcoh.1 hT (hsub' hX) (hTr.trans hXr.symm)
    exact hTX ▸ hBT
  obtain ⟨X, hX, hr, hheld, _, hE⟩ := cast_target_relayed_early hclean.1
    hd.2.2.2.1.1 hq hb hh hbs hg hHon hc hjz h2 hrs (fun X hX hr => hFB.trans (hAnc X hX hr))
  exact ⟨X, hheld, hr, store_anc_of_honest_anc hcoh hsub (hFB.trans (hAnc X hX hr)) hheld,
    hAnc X hX hr, fun hf => by
      obtain ⟨E, t, _, hE, hbind⟩ := hE hf
      exact ⟨E, ⟨t, hE⟩, hbind⟩⟩

/-- The old seed is below the proposer floor or is viable in the actual frame.
In the second case, obtain the held seed via a predecessor cast's relayed
target. Only the seed needs to be viable; the target's line may diverge above it. -/
theorem opening_seed_viable_of_predecessor_cast (hclean : CleanRun r) {g a : Time} {j s : Nat}
    (hd : DrainedAt ep r g a u z) {B D : Beacon (Fintype.card V)} (hB : B ∈ HonestBlocks r)
    {x : V} {k : Nat} (hBx : B ∈ (Reads.atCut r x k).node.fg.tree)
    (hHigh : resetHeight r g < ((Reads.atCut r x k).node.fg.σ B.root).h)
    (hD : HonestProposal r j D) (hs : D.slot = s + 1) (hg : g ≤ slotStart r s)
    (hz : slotStart r D.slot ≤ z) (hc : IsCall r (r.2.key D.proposer) j)
    {i : Nat} {b : HeadVote (Fintype.card V)} (he : EmittedAt r b i)
    (hbs : b.slot = s) (hcast : RunExtends r ⟨B.root, .pending⟩ b.target) :
    let y := r.2.key D.proposer
    let st := (Reads.atCut r y j).node.fg
    let L := proposalRead ep r j y (slotStart r D.slot)
    L.node.fg = st →
    (Anc (HonestBlocks r) B st.F ∨ Anc (HonestBlocks r) st.F B) →
    (B ∈ st.tree → st.Anc st.F B → resetHeight r g + 1 ≤ (st.σ B.root).h →
      B ∈ st.toFrame.viableTree st.tree) →
    Anc (HonestBlocks r) B st.F ∨
      B ∈ (Goldilocks.Node.frame L.node).viableTree (Goldilocks.Node.frame L.node).tree := by
  intro y st L hfg hcompare seedViable
  rcases hcompare with hBF | hFB
  · exact Or.inl hBF
  obtain ⟨W, hW, _, _, hBW, _⟩ :=
    drained_cast_inputs hclean hd hD hs hg hz hc he hbs hcast hB hFB
  have hrx := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r x k)).1
  have hreach := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).1
  have hcoh := FGProjection.RunCuts.held_coherent r hclean.1 hclean.2
    (S := FGProjection.RunCuts.HeldBlocks r) subset_rfl
  have hxSub : (Reads.atCut r x k).node.fg.tree ⊆ FGProjection.RunCuts.HeldBlocks r :=
    fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨x, k, h⟩
  have hySub : st.tree ⊆ FGProjection.RunCuts.HeldBlocks r :=
    fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨y, j, h⟩
  have hBW' := store_anc_of_held_anc hcoh (hBW.mono honestBlocks_subset_held) hW
  have hBy : B ∈ st.tree := by
    by_cases h : B = W
    · exact h ▸ hW
    · exact (Anc.mem hBW' h).1
  have hEq := ProtocolBlocks.σ_eq_of_mem hrx hreach hcoh.1 hxSub hySub hBx hBy
  have hFBy := store_anc_of_held_anc hcoh (hFB.mono honestBlocks_subset_held) hBy
  obtain ⟨_, hF, X, _, hhead, hBX⟩ := seedViable hBy hFBy (hEq ▸ hHigh)
  right
  change B ∈ L.node.fg.toFrame.viableTree L.node.fg.toFrame.tree
  rw [hfg]
  exact ⟨⟨hBy, hFBy⟩, hF, X, ⟨hhead.1, hFBy.trans (hBX.mono fun _ h => h.1)⟩, hhead, hBX⟩

open Classical in
private theorem directional_cast_majority_of_seat (hv : (epbsSystem ep V).Valid r)
    {σ s : Nat} (hHalf : CommitteeHonestHalf r σ) (hσ : σ ≤ s)
    (hs : slotStart r s ≤ r.2.horizon) {B : Beacon (Fintype.card V)}
    (hEmit : ∀ k ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key k) r.2.horizon →
      ∃ b i, EmittedAt r b i ∧ b.signer = k ∧ b.slot = s)
    (above : ∀ b i, EmittedAt r b i → b.slot = s →
      r.2.point.HonestAt (r.2.key b.signer) r.2.horizon → b.signer ∈ r.2.sel (.c1 s) →
      RunExtends r ⟨B.root, .pending⟩ b.target) :
    ∃ H ⊆ r.2.sel (.c1 s), (r.2.sel (.c1 s)).card < 2 * H.card ∧
      ∀ k ∈ H, r.2.point.HonestAt (r.2.key k) r.2.horizon ∧
        ∃ b i, b.signer = k ∧ b.slot = s ∧ EmittedAt r b i ∧
          RunExtends r ⟨B.root, .pending⟩ b.target := by
  let seats := r.2.sel (.c1 s)
  let honest := fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon
  have hsize := hv.selValid (.c1 s)
  change seats.card = min ep.headSeats (Fintype.card V) at hsize
  have hbad := committeeHonestHalf_iff.mp hHalf s hσ hs
  have hbad' : 2 * (seats.filter fun k => ¬ honest k).card < seats.card := by
    rw [hsize, Nat.min_comm]
    exact hbad
  have hcard := Finset.card_filter_add_card_filter_not (s := seats) honest
  refine ⟨seats.filter honest, Finset.filter_subset _ _, ?_, ?_⟩
  · change seats.card < 2 * (seats.filter honest).card
    omega
  intro k hk
  obtain ⟨hks, hHon⟩ := Finset.mem_filter.mp hk
  obtain ⟨b, i, he, hkey, hb⟩ := hEmit k hks hHon
  refine ⟨hHon, b, i, hkey, hb, he, above b i he hb ?_ ?_⟩
  · rwa [hkey]
  · rwa [hkey]

/-- Count the horizon-honest seats from the next-slot ballot supplier. -/
theorem directional_cast_majority (hv : (epbsSystem ep V).Valid r)
    {σ s : Nat} (hHalf : CommitteeHonestHalf r σ) (hσ : σ ≤ s)
    (hs : slotStart r s ≤ r.2.horizon) {B : Beacon (Fintype.card V)}
    (hEmit : ∀ k ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key k) r.2.horizon →
      ∃ b i, EmittedAt r b i ∧ b.signer = k ∧ b.slot = s)
    (above : ∀ b i, EmittedAt r b i → r.2.point.HonestAt (r.2.key b.signer) r.2.horizon →
      b.signer ∈ r.2.sel (.c1 b.slot) → B.slot ≤ b.slot → b.slot ≤ B.slot + 1 →
      RunExtends r ⟨B.root, .pending⟩ b.target)
    (hlo : B.slot ≤ s) (hhi : s ≤ B.slot + 1) :
    ∃ H ⊆ r.2.sel (.c1 s), (r.2.sel (.c1 s)).card < 2 * H.card ∧
      ∀ k ∈ H, r.2.point.HonestAt (r.2.key k) r.2.horizon ∧
        ∃ b i, b.signer = k ∧ b.slot = s ∧ EmittedAt r b i ∧
          RunExtends r ⟨B.root, .pending⟩ b.target :=
  directional_cast_majority_of_seat hv hHalf hσ hs hEmit fun b i he hb hHon hseat =>
    above b i he hHon (hb ▸ hseat) (hb ▸ hlo) (hb ▸ hhi)

private theorem runExtends_of_ballotAbove (hclean : CleanRun r)
    {B : Beacon (Fintype.card V)} (hB : B ∈ HonestBlocks r)
    {b : HeadVote (Fintype.card V)} (h : BallotAbove r B.root b) :
    RunExtends r ⟨B.root, .pending⟩ b.target := by
  obtain ⟨R, hR, hRr, T, _, hTr, hRT⟩ := ballotAbove_iff.mp h
  have hcoh := FGProjection.RunCuts.held_coherent r hclean.1 hclean.2 (S := HonestBlocks r)
    (fun _ ⟨v, k, _, _, _, _, _, hh⟩ => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨v, k, hh⟩)
  have hRB := hcoh.1 hR hB hRr
  subst R
  have ht : (⟨T.root, b.target.status⟩ : Node) = b.target := by rw [hTr]
  rw [← ht]
  exact runExtends_pending_of_anc (honestChildBinds hclean.1 hclean.2) hB hRT _

/-- Compare two high sources held within the service horizon. For unequal
labels the older source is carried by the newer source's counted ballot;
equal labels use the same-slot supplier instead. -/
theorem opening_seed_comparable_of_counted_carry (hclean : CleanRun r)
    {Q : Lock → Nat → Prop} (counted : CountedBefore r Q) (same : SameSlotComparable r Q z)
    (carry : ∀ l n, Q l n → n ≤ r.2.events.length → r.2.cutTime n ≤ z →
      ∀ b i, EmittedAt r b i → r.2.cutTime (i + 1) ≤ z → l.slot < b.slot →
        BallotAbove r l.target.root b)
    {l m : Lock} {n k : Nat} (hl : Q l n) (hm : Q m k)
    (hn : n ≤ r.2.events.length) (hk : k ≤ r.2.events.length)
    (hnz : r.2.cutTime n ≤ z) (hkz : r.2.cutTime k ≤ z)
    (hlabel : slotStart r l.slot + 3 * r.1.ΔAC ≤ z) :
    RootsComparable r l.target.root m.target.root := by
  have hcoh := FGProjection.RunCuts.held_coherent r hclean.1 hclean.2
    (S := FGProjection.RunCuts.HeldBlocks r) subset_rfl
  have below {L M : Lock} {N K : Nat} (hL : Q L N) (hM : Q M K)
      (hN : N ≤ r.2.events.length) (hNz : r.2.cutTime N ≤ z)
      (hK : K ≤ r.2.events.length) (hKz : r.2.cutTime K ≤ z) (hLM : L.slot < M.slot) :
      RootsComparable r L.target.root M.target.root := by
    obtain ⟨b, i, hi, he, hs, habove⟩ := countedBefore_iff.mp counted M K hM
    exact rootsComparable_of_common_ballot hcoh
      (carry L N hL hN hNz b i he ((cutTime_le hclean.1 hi hK).trans hKz) (hs ▸ hLM)) habove
  rcases lt_trichotomy l.slot m.slot with h | h | h
  · exact below hl hm hn hnz hk hkz h
  · exact sameSlotComparable_iff.mp same l n m k hl hm h hlabel
  · exact rootsComparable_iff.mpr fun X hX hrX Y hY hrY =>
      (rootsComparable_iff.mp (below hm hl hk hkz hn hnz h) Y hY hrY X hX hrX).symm

/-- At an honest cut the seed itself is viable once held above finality.
Apply the FG line lemma to the seed, not to the predecessor cast's target. -/
theorem opening_seed_viable_of_high_sources (hclean : CleanRun r) {g a : Time}
    (hd : DrainedAt ep r g a u z) {B : Beacon (Fintype.card V)} (hB : B ∈ HonestBlocks r)
    {Q : Lock → Nat → Prop} (sources : AttSourcedByLock r Q (resetHeight r g))
    (counted : CountedBefore r Q) (same : SameSlotComparable r Q z)
    (carry : ∀ l n, Q l n → n ≤ r.2.events.length → r.2.cutTime n ≤ z →
      ∀ b i, EmittedAt r b i → r.2.cutTime (i + 1) ≤ z → l.slot < b.slot →
        BallotAbove r l.target.root b)
    {l : Lock} {n : Nat} (hl : Q l n) (hroot : l.target.root = B.root)
    (hn : n ≤ r.2.events.length) (hnz : r.2.cutTime n ≤ z)
    (hlabel : slotStart r l.slot + 3 * r.1.ΔAC ≤ z)
    {y : V} {j : Nat} (hj : j ≤ r.2.events.length) (hjz : r.2.cutTime j ≤ z)
    (hy : r.2.point.HonestAt y (r.2.cutTime j)) :
    let st := (Reads.atCut r y j).node.fg
    B ∈ st.tree → st.Anc st.F B → resetHeight r g + 1 ≤ (st.σ B.root).h →
      B ∈ st.toFrame.viableTree st.tree := by
  intro st hheld hF hHigh
  have hcoh := FGProjection.RunCuts.held_coherent r hclean.1 hclean.2
    (S := FGProjection.RunCuts.HeldBlocks r) subset_rfl
  have lines m k (hk : k ≤ j) (hm : Q m k) : RootsComparable r m.target.root B.root := by
    have h := opening_seed_comparable_of_counted_carry hclean counted same carry hl hm hn
      (hk.trans hj) hnz ((cutTime_le hclean.1 hk hj).trans hjz) hlabel
    exact rootsComparable_iff.mpr fun X hX hrX Y hY hrY =>
      (rootsComparable_iff.mp h Y hY (hrY.trans hroot.symm) X hX hrX).symm
  exact fg_line_viable_step hclean.1 hd hB j hj
    (honestTargetsOnLineBefore_of_lines hcoh sources lines) y hy B hheld hF .refl hHigh

/-- At the slot-start proposal read, a lock of the preceding batch or later
cannot already have been written by a regular confirmation. The regular
clock is the timing conclusion of `regular_event`; the optimistic supporter
comes from the indexed confirming read, not from the clipped target. -/
theorem recent_counted_ballot_of_writer (hv : (epbsSystem ep V).Valid r)
    {n s j : Nat} {v : V} {q : Tally (Fintype.card V)} {x : Node} {m : Lock}
    (hw : WrittenBy r m n v j q x) (hRecent : s ≤ m.slot)
    (hj : r.2.cutTime (j + 1) ≤ slotStart r (s + 1))
    (hz : slotStart r (s + 1) ≤ z)
    (regularTime : q.kind = .regular →
      slotStart r (q.slot + 1) + 2 * r.1.ΔAC ≤ r.2.cutTime (j + 1))
    (optimisticSupporter : q.kind = .optimistic →
      ∃ b i, i ≤ j ∧ EmittedAt r b i ∧ b.slot = q.slot ∧ RunExtends r x b.target) :
    ∃ b i, EmittedAt r b i ∧ r.2.cutTime (i + 1) ≤ z ∧
      b.slot = m.slot ∧ RunExtends r m.target b.target := by
  obtain ⟨_, hjl, _, _, hslot, _, hconf, hmx⟩ := writtenBy_iff.mp hw
  rcases Compat.confirms_iff.mp hconf with ⟨hreg, _⟩ | ⟨hopt, _⟩
  · have hmono := slotStart_mono (r := r) (Nat.succ_le_succ (hslot.symm ▸ hRecent))
    linarith only [hmono, regularTime hreg, hj, r.1.ΔAC_pos]
  · obtain ⟨b, i, hij, he, hbs, hxb⟩ := optimisticSupporter hopt
    exact ⟨b, i, he, (cutTime_le hv (Nat.succ_le_succ hij) (Nat.succ_le_of_lt hjl)).trans
      (hj.trans hz), hbs.trans hslot, runExtends_trans hmx hxb⟩

open Classical in
/-- Resolve a recent lock through the writing tally's actual clock and support.
Only the optimistic case needs an honest signer at the comparison horizon. -/
theorem recent_counted_ballots_at_proposal (hv : (epbsSystem ep V).Valid r)
    {j s : Nat} {D : Beacon (Fintype.card V)} (hD : HonestProposal r j D)
    (hs : D.slot = s + 1) (hz : slotStart r D.slot ≤ z)
    (hhalf : ∀ t, s ≤ t → 2 * ((r.2.sel (.c1 t)).filter
      (fun k => ¬ r.2.point.HonestAt (r.2.key k) z)).card < min (Fintype.card V) ep.headSeats) :
    let y := r.2.key D.proposer
    let A := eraseState (proposalRead ep r j y (slotStart r D.slot)).node.ac
    (A.locks = (Reads.atCut r y j).node.ac.locks) →
    ∀ m ∈ A.locks, s ≤ m.slot → ∃ b i, EmittedAt r b i ∧ r.2.cutTime (i + 1) ≤ z ∧
      b.slot = m.slot ∧ RunExtends r m.target b.target := by
  intro y A hlocks m hm hRecent
  have hj := (List.getElem?_eq_some_iff.mp hD.1.1).1
  have htime := proposed_evtTime hD.1
  have hy : r.2.point.HonestAt y (r.2.cutTime j) := by
    intro hf
    exact hD.2 (r.2.point.faultyAt_mono ((cutTime_le hv (Nat.le_succ j) hj).trans
      (htime.symm ▸ le_add_of_nonneg_right r.1.ΔAC_pos.le)) hf)
  obtain ⟨v, i, q, x, hw, _⟩ := lock_writer_atCut hv hj.le hy (hlocks ▸ hm)
  obtain ⟨hi, hil, hvh, hq, hqs, _, hconf, _⟩ := writtenBy_iff.mp hw
  have hit : r.2.cutTime (i + 1) ≤ slotStart r (s + 1) := by
    rw [← hs, ← htime]
    exact cutTime_le hv (Nat.succ_le_succ hi.le) (Nat.succ_le_of_lt hj)
  refine recent_counted_ballot_of_writer hv hw hRecent hit (hs ▸ hz) ?_ ?_
  · intro hk
    obtain ⟨_, _, _, hqt, _, hreg, _⟩ := Family.regular_event hv v hq hk
    have hclock : q.time = slotStart r (q.slot + 1) + 2 * r.1.ΔAC :=
      (AC.regTally_iff.mp hreg).1
    exact hclock ▸ hqt
  · intro hk
    obtain ⟨hcard, hsupport⟩ := optimistic_quorum hk hconf
    obtain ⟨b, k, hki, hb, hbs, hbx, _⟩ := optimistic_supporter_emitted hv hil hvh hq hk
      (hit.trans (hs ▸ hz)) (hhalf q.slot (hqs.symm ▸ hRecent)) hcard hsupport
    exact ⟨b, k, hki, hb, hbs, hbx⟩

/-- A recent source's indexed counted ballot and the older seed's carry share
the same target. This reduces proposer-read anchor comparison to write
provenance, without requiring the counted ballot to be in the proposer pool. -/
theorem live_lock_comparable_of_counted_carry (hclean : CleanRun r)
    {L : Family.Local ep (Model.pubOf r.1)} {t : Time} {B : Beacon (Fintype.card V)}
    (hreach : L.node.fg.Reachable (epbsAC (Family.params L)).genesisPayload)
    (hsub : L.node.fg.tree ⊆ HonestBlocks r) (hB : B ∈ L.node.fg.toFrame.tree)
    {l₀ : Lock} (hroot : B.root = l₀.target.root)
    (hold : l₀.slot < (Family.params L).slot t - 1)
    (carry : ∀ b i, EmittedAt r b i → r.2.cutTime (i + 1) ≤ z → l₀.slot < b.slot →
      BallotAbove r l₀.target.root b) :
    let Φ := eraseFrame L.node.fg.toFrame
    let A := eraseState L.node.ac
    let s := (Family.params L).slot t - 1
    (∀ m ∈ A.locks, s ≤ m.slot → ∃ b i, EmittedAt r b i ∧ r.2.cutTime (i + 1) ≤ z ∧
      b.slot = m.slot ∧ RunExtends r m.target b.target) →
    ∀ l ∈ AC.live (Family.params L) A Φ t, s ≤ l.slot →
      Extends Φ ⟨B.root, .pending⟩ l.target ∨ Extends Φ l.target ⟨B.root, .pending⟩ := by
  intro Φ A s counted
  refine live_lock_comparable_of_counted_seed hclean hreach hsub hB fun m hm hs => ?_
  obtain ⟨b, i, he, hiz, hslot, hmb⟩ := counted m hm hs
  have hAbove := carry b i he hiz (hslot ▸ hold.trans_le hs)
  exact ⟨b, hmb, runExtends_of_ballotAbove hclean (hsub hB.1) (hroot.symm ▸ hAbove)⟩

/-- A seed older than the predecessor committee supplies a directional
majority before the opening, without a ballot that already names the opening.
`carry` is the conclusion of high-lock carry for the chosen seed lock. -/
theorem directional_cast_majority_of_seed (hclean : CleanRun r)
    {σ s : Nat} (hHalf : CommitteeHonestHalf r σ) (hσ : σ ≤ s)
    (hs : slotStart r s ≤ r.2.horizon) (hz : slotStart r s + r.1.ΔAC ≤ z)
    {B : Beacon (Fintype.card V)} (hB : B ∈ HonestBlocks r)
    {l : Lock} (hroot : B.root = l.target.root) (hold : l.slot < s)
    (hEmit : ∀ k ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key k) r.2.horizon →
      ∃ b i, EmittedAt r b i ∧ b.signer = k ∧ b.slot = s)
    (carry : ∀ b i, EmittedAt r b i → r.2.cutTime (i + 1) ≤ z → l.slot < b.slot →
      BallotAbove r l.target.root b) :
    ∃ H ⊆ r.2.sel (.c1 s), (r.2.sel (.c1 s)).card < 2 * H.card ∧
      ∀ k ∈ H, r.2.point.HonestAt (r.2.key k) r.2.horizon ∧
        ∃ b i, b.signer = k ∧ b.slot = s ∧ EmittedAt r b i ∧
          RunExtends r ⟨B.root, .pending⟩ b.target := by
  refine directional_cast_majority_of_seat hclean.1 hHalf hσ hs hEmit fun b i he hb _ _ => ?_
  obtain ⟨q, hq, hem, _⟩ := emittedAt_iff.mp he
  obtain ⟨_, _, _, hi⟩ := head_cast_sends hclean.1 hq hem
  rw [hb] at hi
  exact runExtends_of_ballotAbove hclean hB (hroot.symm ▸ carry b i he (hi.trans hz) (hb ▸ hold))

/-- Join the accepting FG call to the actual proposal walk. The replay inputs
describe the logged call, not the event as a whole. The preceding slot need
only start after GST. If the finalized block is already above `C`, the
directional-cast premises are unnecessary. -/
theorem held_parent_of_drained_accept_of_slotStart (hclean : CleanRun r)
    {g a z : Time} {u j p s : Nat} (hd : DrainedAt ep r g a u z)
    {C D : Beacon (Fintype.card V)} (hD : HonestProposal r j D)
    (hs : D.slot = s + 1) (hg : g ≤ slotStart r s) (hz : slotStart r D.slot ≤ z)
    {e : LogEntry (Family.params (Reads.atCut r (r.2.key D.proposer) j))}
    (he : (eventLog r (r.2.key D.proposer) j)[p]? = some e)
    (hc : e.cut = .fg (.block D true)) :
    let y := r.2.key D.proposer
    let pre := fgBeforeCall r y j p
    let L := proposalRead ep r j y (slotStart r D.slot)
    let raw := Goldilocks.Node.frame L.node
    let Φ := eraseFrame raw
    let A := eraseState L.node.ac
    (Anc (HonestBlocks r) C pre.F ∨
      (L.node.fg = (Reads.atCut r y j).node.fg ∧
        ∃ B ∈ raw.viableTree raw.tree, Anc (HonestBlocks r) C B ∧ B.slot < D.slot ∧
        (∀ x d, (AC.walk (Family.params L) A Φ (slotStart r D.slot) true).1.tallies.head?.bind
          Tally.walkDomain = some (x, d) →
          Extends Φ ⟨B.root, .pending⟩ x ∨ Extends Φ x ⟨B.root, .pending⟩) ∧
        ∃ H ⊆ r.2.sel (.c1 s), (r.2.sel (.c1 s)).card < 2 * H.card ∧
          ∀ k ∈ H, r.2.point.HonestAt (r.2.key k) r.2.horizon ∧
            ∃ b i, b.signer = k ∧ b.slot = s ∧ EmittedAt r b i ∧
              RunExtends r ⟨B.root, .pending⟩ b.target)) →
    ∃ P ∈ HonestBlocks r, D.parent = some P.root ∧ Anc (HonestBlocks r) C P ∧ P ∈ pre.tree := by
  intro y pre L raw Φ A hcase
  have hstep : pre.onBlock D = some (fgBeforeCall r y j (p + 1)) :=
    fgBeforeCall_of_accepted_block he hc
  have hpre := reachable_fgBeforeCall (r := r) y j p
  have held (q : Nat) := (fgBeforeCall_tree_bounds (r := r) y j q).2
  rcases hcase with hfinal | ⟨hfg, B, hB, hCB, hBs, hAnchor, H, hH, hMajority, hCasts⟩
  · exact held_parent_of_finalized_at_accept hclean hD hstep hpre (held p) (held (p + 1)) hfinal
  classical
  have hj := (List.getElem?_eq_some_iff.mp hD.1.1).1
  have hcall : IsCall r y j := by
    refine ⟨hj, fun h => ?_⟩
    change eventLog r (r.2.key D.proposer) j = [] at h
    simp [h] at he
  have hDtime := proposed_evtTime hD.1
  have hEnd := (hclean.1.in_horizon _ (List.mem_of_getElem? hD.1.1)).2
  have hsub : L.node.fg.tree ⊆ HonestBlocks r := by
    rw [hfg]
    refine store_subset_honestBlocks hclean.1 hj.le fun hf => hD.2 ?_
    apply r.2.point.faultyAt_mono _ hf
    exact (cutTime_le hclean.1 (Nat.le_succ j) hj).trans
      (hDtime.symm ▸ le_add_of_nonneg_right r.1.ΔAC_pos.le)
  have hdiff := Finset.card_sdiff_add_card_inter (r.2.sel (.c1 s)) H
  rw [Finset.inter_eq_right.mpr hH] at hdiff
  refine held_parent_of_drained_proposal_line hclean hD hs hstep hpre (held p) hCB H hH
    (by omega) hfg hB hBs (sampled_full_prefix_of_proposal (B := B) hclean.1 hD.1 hfg) hAnchor ?_
  refine proposal_votes_of_directional_casts hclean.1 hd hD hs hg hz hcall H ?_
  intro k hk
  obtain ⟨hHon, b, i, hkey, hb, hem, hcast⟩ := hCasts k hk
  obtain ⟨X, hX, hroot, hAnc, _, hEnv⟩ :=
    drained_cast_inputs hclean hd hD hs hg hz hcall hem hb hcast (hsub hB.1.1)
      ((hfg ▸ hB.1.2).mono (hfg ▸ hsub))
  obtain ⟨hslot, hstatus⟩ := (honestTargetSlot_iff.mp (honestTargetSlot_of_run hclean.1 hclean.2))
    b i hem X (hsub (hfg.symm ▸ hX)) hroot
  have htarget := proposal_target_of_relay hclean hD hroot hX hEnv hslot hstatus hcast
    hfg hB.1 hAnc hsub
  exact ⟨fun hf => hHon (r.2.point.faultyAt_mono (hDtime.trans_le hEnd) hf),
    b, i, eraseBlock X, hkey, hb, hem, htarget⟩

/-- Horizon-honest slot-`s` casts extending a viable proposer-frame block `B` are unique held,
supported votes at the actual proposer read. -/
theorem proposal_votes_of_emitted_casts (hclean : CleanRun r)
    {g a : Time} {j s : Nat} (hd : DrainedAt ep r g a u z)
    {B D : Beacon (Fintype.card V)} (hD : HonestProposal r j D)
    (hs : D.slot = s + 1) (hg : g ≤ slotStart r s) (hz : slotStart r D.slot ≤ z)
    (hcall : IsCall r (r.2.key D.proposer) j) (H : Finset (Fin (Fintype.card V))) :
    let y := r.2.key D.proposer
    let L := proposalRead ep r j y (slotStart r D.slot)
    let raw := Goldilocks.Node.frame L.node
    let A := eraseState L.node.ac
    let Φ := eraseFrame raw
    let views := AC.views (Family.params L) A Φ (slotStart r D.slot) true
    L.node.fg = (Reads.atCut r y j).node.fg → B ∈ raw.viableTree raw.tree →
    (∀ k ∈ H, r.2.point.HonestAt (r.2.key k) r.2.horizon ∧
      ∃ b i, b.signer = k ∧ b.slot = s ∧ EmittedAt r b i ∧
        RunExtends r ⟨B.root, .pending⟩ b.target) →
    ∀ k ∈ H, ∃ b ∈ views.held, b.signer = k ∧ b ∈ views.support ∧
      Extends Φ ⟨B.root, .pending⟩ b.target ∧ ∀ c ∈ views.held, c.signer = k → c = b := by
  intro y L raw A Φ views hfg hB hCasts
  have hj := (List.getElem?_eq_some_iff.mp hD.1.1).1
  have hDtime := proposed_evtTime hD.1
  have hEnd := (hclean.1.in_horizon _ (List.mem_of_getElem? hD.1.1)).2
  have hsub : L.node.fg.tree ⊆ HonestBlocks r := by
    rw [hfg]
    refine store_subset_honestBlocks hclean.1 hj.le fun hf => hD.2 ?_
    apply r.2.point.faultyAt_mono _ hf
    exact (cutTime_le hclean.1 (Nat.le_succ j) hj).trans
      (hDtime.symm ▸ le_add_of_nonneg_right r.1.ΔAC_pos.le)
  refine proposal_votes_of_directional_casts hclean.1 hd hD hs hg hz hcall H ?_
  intro k hk
  obtain ⟨hHon, b, i, hkey, hb, hem, hcast⟩ := hCasts k hk
  obtain ⟨X, hX, hroot, hAnc, _, hEnv⟩ :=
    drained_cast_inputs hclean hd hD hs hg hz hcall hem hb hcast (hsub hB.1.1)
      ((hfg ▸ hB.1.2).mono (hfg ▸ hsub))
  obtain ⟨hslot, hstatus⟩ := (honestTargetSlot_iff.mp (honestTargetSlot_of_run hclean.1 hclean.2))
    b i hem X (hsub (hfg.symm ▸ hX)) hroot
  have htarget := proposal_target_of_relay hclean hD hroot hX hEnv hslot hstatus hcast
    hfg hB.1 hAnc hsub
  exact ⟨fun hf => hHon (r.2.point.faultyAt_mono (hDtime.trans_le hEnd) hf),
    b, i, eraseBlock X, hkey, hb, hem, htarget⟩

/-- The drain-indexed interface accepts the explicit replay and relay witnesses;
the slot-start variant recovers them directly from the logged call and casts. -/
theorem held_parent_of_drained_accept (hclean : CleanRun r)
    {g a z : Time} {u j p s : Nat} (hd : DrainedAt ep r g a u z)
    {C D : Beacon (Fintype.card V)} (hD : HonestProposal r j D)
    (hs : D.slot = s + 1) (hu : u ≤ s) (hz : slotStart r D.slot ≤ z)
    {e : LogEntry (Family.params (Reads.atCut r (r.2.key D.proposer) j))}
    (he : (eventLog r (r.2.key D.proposer) j)[p]? = some e)
    (hc : e.cut = .fg (.block D true)) :
    let y := r.2.key D.proposer
    let pre := fgBeforeCall r y j p
    let post := fgBeforeCall r y j (p + 1)
    let L := proposalRead ep r j y (slotStart r D.slot)
    let raw := Goldilocks.Node.frame L.node
    let Φ := eraseFrame raw
    let A := eraseState L.node.ac
    ∀ (_replay : (eventLog r y j)[p]? = some e → e.cut = .fg (.block D true) →
        pre.onBlock D = some post)
      (_reachable : pre.Reachable (epbsAC (Family.params (Reads.atCut r y j))).genesisPayload)
      (_held : ∀ q, (fgBeforeCall r y j q).tree ⊆ (Reads.atCut r y (j + 1)).node.fg.tree),
    (Anc (HonestBlocks r) C pre.F ∨
      (L.node.fg = (Reads.atCut r y j).node.fg ∧
        (∀ N M : Beacon (Fintype.card V), (Reads.atCut r y j).node.fg.blocks N.root = some N →
          (Reads.atCut r y j).node.fg.blocks M.root = some M → ChildBinds N M .full →
          ∃ E, (Reads.atCut r y j).node.ac.holds E ∧ E.Binds N id) ∧
        ∃ B ∈ raw.viableTree raw.tree, Anc (HonestBlocks r) C B ∧ B.slot < D.slot ∧
        (∀ x d, (AC.walk (Family.params L) A Φ (slotStart r D.slot) true).1.tallies.head?.bind
          Tally.walkDomain = some (x, d) →
          Extends Φ ⟨B.root, .pending⟩ x ∨ Extends Φ x ⟨B.root, .pending⟩) ∧
        ∃ H ⊆ r.2.sel (.c1 s), (r.2.sel (.c1 s)).card < 2 * H.card ∧
          ∀ k ∈ H, r.2.point.HonestAt (r.2.key k) r.2.horizon ∧
            ∃ b i, b.signer = k ∧ b.slot = s ∧ EmittedAt r b i ∧
              RunExtends r ⟨B.root, .pending⟩ b.target ∧
              (∀ X ∈ (Reads.atCut r y j).node.fg.tree, X.root = b.target.root →
                X.slot ≤ b.slot ∧ (X.slot = b.slot → b.target.status = .pending)) ∧
              (let S := (Reads.atCut r (r.2.key b.signer) (i + 1)).node.fg.tree
               let U := Reads.atCut r y j
               NetService r g z → g ≤ slotStart r s → r.2.point.HonestAt y (evtTime r j) →
               IsCall r y j → evtTime r j ≤ z → slotStart r s + 2 * r.1.ΔAC ≤ evtTime r j →
               (∀ k ≤ j, RestartAt r y k → evtTime r k ≤ slotStart r s) →
               (∀ X ∈ S, X.root = b.target.root → Anc (HonestBlocks r) U.node.fg.F X) →
               ∃ X ∈ S, X.root = b.target.root ∧ X ∈ U.node.fg.tree ∧
                 (b.target.status = .full → ∃ E, U.node.ac.holds E ∧ E.Binds (eraseBlock X) id)))) →
    ∃ P ∈ HonestBlocks r, D.parent = some P.root ∧ Anc (HonestBlocks r) C P ∧ P ∈ pre.tree := by
  intro y pre post L raw Φ A _ _ _ hcase
  have hg : g ≤ slotStart r u := by
    simpa only [slotStart] using hd.2.1.trans (sub_le_self _ r.1.ΔAC_pos.le)
  apply held_parent_of_drained_accept_of_slotStart hclean hd hD hs
    (hg.trans (slotStart_mono hu)) hz he hc
  refine hcase.imp id ?_
  rintro ⟨hfg, _, B, hB, hCB, hBs, hAnchor, H, hH, hMajority, hCasts⟩
  refine ⟨hfg, B, hB, hCB, hBs, hAnchor, H, hH, hMajority, fun k hk => ?_⟩
  obtain ⟨hHon, b, i, hkey, hb, hem, hdir, _⟩ := hCasts k hk
  exact ⟨hHon, b, i, hkey, hb, hem, hdir⟩

/-- Finish the opening's height at its real accepting call. Above the floor,
the resolved predecessor majority and indexed recent-lock comparison control
the proposer anchor. Below the accepting floor no AC walk is needed. -/
theorem opening_height_of_seed_and_votes (hclean : CleanRun r) {g : Time}
    {i j p s : Nat} {x : V} {B D : Beacon (Fintype.card V)}
    (hi : i ≤ r.2.events.length) (hBx : B ∈ (Reads.atCut r x i).node.fg.tree)
    (hHigh : resetHeight r g < ((Reads.atCut r x i).node.fg.σ B.root).h)
    (hD : HonestProposal r j D) (hs : D.slot = s + 1) :
    let y := r.2.key D.proposer
    let pre := fgBeforeCall r y j p
    let post := fgBeforeCall r y j (p + 1)
    let cut := (Reads.atCut r y (j + 1)).node.fg
    let L := proposalRead ep r j y (slotStart r D.slot)
    let A := eraseState L.node.ac
    let raw := Goldilocks.Node.frame L.node
    let Φ := eraseFrame raw
    let sp := Family.params L
    let t := slotStart r D.slot
    let views := AC.views sp A Φ t true
    pre.onBlock D = some post →
    pre.Reachable (epbsAC (Family.params (Reads.atCut r y j))).genesisPayload →
    pre.tree ⊆ cut.tree → post.tree ⊆ cut.tree →
    (Anc (HonestBlocks r) B pre.F ∨
      (L.node.fg = (Reads.atCut r y j).node.fg ∧ B ∈ raw.viableTree raw.tree ∧ B.slot < D.slot ∧
        (∀ l ∈ AC.live sp A Φ t, s ≤ l.slot →
          Extends Φ ⟨B.root, .pending⟩ l.target ∨ Extends Φ l.target ⟨B.root, .pending⟩) ∧
        ∃ H ⊆ r.2.sel (.c1 s), (r.2.sel (.c1 s)).card < 2 * H.card ∧
          ∀ k ∈ H, ∃ b ∈ views.held, b.signer = k ∧ b ∈ views.support ∧
            Extends Φ ⟨B.root, .pending⟩ b.target ∧ ∀ c ∈ views.held, c.signer = k → c = b)) →
    B ∈ HonestBlocks r ∧ Anc (HonestBlocks r) B D ∧
      D ∈ cut.tree ∧ resetHeight r g < (cut.σ D.root).h := by
  intro y pre post cut L A raw Φ sp t views hstep hpre hsub hpost hcase
  have hj := (List.getElem?_eq_some_iff.mp hD.1.1).1
  have hparent : ∃ P ∈ HonestBlocks r, D.parent = some P.root ∧
      Anc (HonestBlocks r) B P ∧ P ∈ pre.tree := by
    rcases hcase with hfinal | ⟨hfg, hBV, hBD, hrecent, H, hH, hmaj, hVotes⟩
    · exact held_parent_of_finalized_at_accept hclean hD hstep hpre hsub hpost hfinal
    classical
    have hΦ : Φ = eraseFrame (Goldilocks.Node.frame (Reads.atCut r y j).node) := by
      change eraseFrame L.node.fg.toFrame = _
      rw [hfg]
      rfl
    obtain ⟨_, hR, _, hF, _⟩ := Family.frame_wellFormed_atCut r y j
    have hfloor : Extends Φ ⟨Φ.F.root, .pending⟩ ⟨B.root, .pending⟩ := by
      rw [hΦ]
      exact hF _ ⟨eraseBlock B, hΦ ▸ ⟨B, hBV.1, rfl⟩, rfl⟩
    have hclock : sp.slot t = s + 1 := by
      change (Family.params L).slot (slotStart r D.slot) = s + 1
      rw [hs]
      exact Family.slot_slotStart L s
    have hsize := hclean.1.selValid (.c1 s)
    change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at hsize
    have hsize' : (r.2.sel (.c1 s)).card = sp.committeeSize := by
      change (r.2.sel (.c1 s)).card = min (Fintype.card V) ep.headSeats
      rwa [min_comm]
    have hdiff := Finset.card_sdiff_add_card_inter (r.2.sel (.c1 s)) H
    rw [Finset.inter_eq_right.mpr hH] at hdiff
    refine held_parent_of_drained_proposal_line hclean hD hs hstep hpre hsub (B := B) .refl H hH
      (by omega) hfg hBV hBD (sampled_full_prefix_of_proposal (B := B) hclean.1 hD.1 hfg) ?_ hVotes
    have hroot : Set.InjOn Goldilocks.Block.root Φ.tree := by rw [hΦ]; exact hR
    have hmajority : sp.committeeSize ≤ 2 * H.card := by rw [← hsize']; exact hmaj.le
    intro a d hd
    refine proposer_anchor_of_directional_votes (sp := sp) (A := A) (t := t)
      hroot hfloor H hmajority ?_ ?_ a d hd
    · intro k hk
      obtain ⟨b, hb, hkey, hsupp, hext, _⟩ := hVotes k hk
      exact ⟨b, hsupp, hb, hkey, hext⟩
    · rwa [hclock, Nat.add_sub_cancel]
  obtain ⟨P, hP, hp, hBP, hheld⟩ := hparent
  obtain ⟨hDmem, hDh⟩ := opening_height_of_accept_above_seed hclean hi hj hBx hHigh hBP hp
    hpre hsub hpost hheld hstep
  have hDH := honestBlocks_of_proposal_held hclean.1 hD hDmem
  have hBH : B ∈ HonestBlocks r := by
    by_cases h : B = P
    · exact h ▸ hP
    · exact (Anc.mem hBP h).1
  exact ⟨hBH, hBP.tail ⟨hP, hDH, hp⟩, hDmem, hDh⟩

/-- A drained source satisfies the clean-label floor of the status family. -/
theorem drained_source_floor {g a : Time} (hd : DrainedAt ep r g a u z) {s : Nat} (hs : u ≤ s) :
    (a / (4 * r.1.ΔAC)).toNat + ep.k + 5 + ep.k ≤ s := by
  have h := hd.2.2.2.2.1.trans hs
  unfold drainTime at h
  omega

/-- At gap two the requisite casts can relay before proposal time, and are
already inside the earlier proposal's six-delay window. -/
theorem gap_two_cast_deadline (hv : (epbsSystem ep V).Valid r)
    {i j : Nat} {C D : Beacon (Fintype.card V)} (hD : Proposed ep r j D)
    (hgap : D.slot = C.slot + 2) {b : HeadVote (Fintype.card V)}
    (hb : EmittedAt r b i) (hs : b.slot = C.slot + 1) :
    evtTime r i + r.1.ΔAC < evtTime r j ∧ evtTime r i < slotStart r C.slot + 6 * r.1.ΔAC := by
  obtain ⟨q, hq, he, _⟩ := emittedAt_iff.mp hb
  obtain ⟨_, _, _, hi⟩ := head_cast_sends hv hq he
  rw [proposed_evtTime hD, hgap]
  rw [hs] at hi
  simp only [slotStart, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, mul_add, mul_one] at hi ⊢
  constructor <;> nlinarith only [hi, r.1.ΔAC_pos]

/-- Separate the adjacent and gap-two transfers from the gap-three-or-later
report route. The gap-two parent is not supplied by `report_follow`. -/
theorem heal_after_reset_of_transfers (hv : (epbsSystem ep V).Valid r)
    (proposalHeld : ∀ i B, HonestProposal r i B → u < B.slot →
      slotStart r B.slot + 6 * r.1.ΔAC ≤ z →
      B ∈ (Reads.atCut r (r.2.key B.proposer) (i + 1)).node.fg.tree)
    (nextParent : ∀ i j B C, HonestProposal r i B → HonestProposal r j C → u ≤ B.slot →
      C.slot = B.slot + 1 → slotStart r C.slot + 6 * r.1.ΔAC ≤ z →
      ∃ P ∈ HonestBlocks r, C.parent = some P.root ∧ Anc (HonestBlocks r) B P)
    (gapTwoReportParent : ∀ i j B C, HonestProposal r i B → HonestProposal r j C →
      u ≤ B.slot → C.slot = B.slot + 2 → slotStart r C.slot + 6 * r.1.ΔAC ≤ z →
      ∃ P ∈ HonestBlocks r, C.parent = some P.root ∧ Anc (HonestBlocks r) B P)
    (openingReport : ∀ i j B C, HonestProposal r i B → HonestProposal r j C →
      u ≤ B.slot → B.slot + 3 ≤ C.slot → slotStart r C.slot + 6 * r.1.ΔAC ≤ z →
      ∃ y k p Φ E R, ReportEntry r y k p Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
        r.2.point.HonestAt y (evtTime r k) ∧ slotStart r B.slot ≤ evtTime r k ∧
        evtTime r k ≤ slotStart r B.slot + 6 * r.1.ΔAC ∧ Anc (HonestBlocks r) B R ∧
        (evtTime r k + r.1.ΔAC ≤ evtTime r j →
          ∃ P ∈ HonestBlocks r, C.parent = some P.root ∧ Anc (HonestBlocks r) R P)) :
    HealedFrom r u z := by
  intro i j B C hB hC hu hBC hCz
  have hΔ : (0 : Int) < r.1.ΔAC := r.1.ΔAC_pos
  have hCtime := proposed_evtTime hC.1
  have hCm := honestBlocks_of_proposal_held hv hC (proposalHeld j C hC (hu.trans_lt hBC) hCz)
  by_cases hn : C.slot = B.slot + 1
  · obtain ⟨P, hP, he, hBP⟩ := nextParent i j B C hB hC hu hn hCz
    exact hBP.tail ⟨hP, hCm, he⟩
  by_cases htwoSlots : C.slot = B.slot + 2
  · obtain ⟨P, hP, he, hBP⟩ := gapTwoReportParent i j B C hB hC hu htwoSlots hCz
    exact hBP.tail ⟨hP, hCm, he⟩
  have hnext : slotStart r (B.slot + 2) ≤ slotStart r C.slot := slotStart_mono (by omega)
  rw [slotStart_add] at hnext
  have htwo : slotStart r 2 = 8 * r.1.ΔAC := by
    change 4 * r.1.ΔAC * 2 = 8 * r.1.ΔAC
    rw [Int.mul_comm (4 * r.1.ΔAC) 2, ← Int.mul_assoc]
    rfl
  rw [htwo] at hnext
  obtain ⟨_, k, _, _, _, _, _, _, _, _, _, ht, hBR, reportParent⟩ :=
    openingReport i j B C hB hC hu (by omega) hCz
  obtain ⟨P, hP, hp, hRP⟩ := reportParent (by linarith only [ht, hnext, hCtime, hΔ])
  exact (hBR.trans hRP).tail ⟨hP, hCm, hp⟩

/-- A carried prefix reaching the proposed beacon also reaches its exact accepting parent.
Project away statuses, then match the last ancestry edge with the replayed parent by root. -/
theorem held_parent_of_runExtends_proposal (hclean : CleanRun r)
    {i p : Nat} {C D : Beacon (Fintype.card V)} (hD : HonestProposal r i D)
    (hCD : C.slot < D.slot) (hC : C ∈ HonestBlocks r)
    (carry : RunExtends r ⟨C.root, .pending⟩ ⟨D.root, .pending⟩)
    {e : LogEntry (Family.params (Reads.atCut r (r.2.key D.proposer) i))}
    (he : (eventLog r (r.2.key D.proposer) i)[p]? = some e) (hc : e.cut = .fg (.block D true)) :
    ∃ P ∈ HonestBlocks r, D.parent = some P.root ∧ Anc (HonestBlocks r) C P ∧
      P ∈ (fgBeforeCall r (r.2.key D.proposer) i p).tree := by
  let y := r.2.key D.proposer
  have hstep := fgBeforeCall_of_accepted_block he hc
  have hsub q := (fgBeforeCall_tree_bounds (r := r) y i q).2
  obtain ⟨P, hP, hp, hheld⟩ := held_parent_of_accept_replay hclean.1 hD hstep
    (reachable_fgBeforeCall (r := r) y i p) (hsub p)
  obtain ⟨_, _, _, _, _, _, hblocks, _, _⟩ := Goldilocks.Store.onBlock_fields hstep
  have hDmem := honestBlocks_of_proposal_held hclean.1 hD
    (hsub (p + 1) ((congrFun hblocks D.root).trans (Function.update_self ..)))
  obtain ⟨F, _, hpath⟩ := runExtends_iff.mp carry
  have hroot := (heldBlocks_coherent hclean.1 hclean.2).1.mono honestBlocks_subset_held
  obtain ⟨D', hD', hr, hanc⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩) hroot hC hpath
  have hEq : D' = D := hroot hD' hDmem hr
  subst D'
  rcases Relation.ReflTransGen.cases_tail hanc with h | ⟨Q, hCQ, hQD⟩
  · exact (hCD.ne (congrArg Goldilocks.Block.slot h.symm)).elim
  · have hQP : Q = P := hroot hQD.1 hP (Option.some.inj (hQD.2.2.symm.trans hp))
    exact ⟨P, hP, hp, hQP ▸ hCQ, hheld⟩

/-- A carried prefix from the closing proposal to the destination supplies the
indexed parent transfer, without requiring the closing proposal's HEAD unanimity. -/
theorem shortHorizonParentTransfer_of_carried_prefix {g a : Time}
    (source : ∀ u i j (C D : Beacon (Fintype.card V)), HealthyRun r g → DrainedAt ep r g a u z →
      HonestProposal r i C → HonestProposal r j D → u ≤ C.slot → C.slot + 2 ≤ D.slot →
      slotStart r C.slot + 6 * r.1.ΔAC ≤ z → slotStart r D.slot ≤ z →
      RunExtends r ⟨C.root, .pending⟩ ⟨D.root, .pending⟩) :
    ShortHorizonParentTransfer r g a z := by
  apply (shortHorizonParentTransfer_iff r g a z).mpr
  intro u i j C D run hd hC hD hu hgap hclose hz p e he hc
  exact held_parent_of_runExtends_proposal run.1 hD (by omega)
    (honestProposal_mem_honestBlocks run.1.1 run.1.2 hC (proposed_slot_pos hC.1))
    (source u i j C D run hd hC hD hu hgap hclose hz) he hc

/-- Own acceptance supplies the indexed call to both parent transfers. -/
theorem heal_after_reset_of_short_horizon {g a : Time} (hd : DrainedAt ep r g a u z)
    (hclean : CleanRun r) (hadm : ∃ avail, Relayed r avail)
    (transfer : ShortHorizonParentTransfer r g a z)
    (nextParent : ∀ i j B C, HonestProposal r i B → HonestProposal r j C → u ≤ B.slot →
      C.slot = B.slot + 1 → slotStart r C.slot + 6 * r.1.ΔAC ≤ z →
      ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r (r.2.key C.proposer) j))),
        (eventLog r (r.2.key C.proposer) j)[p]? = some e → e.cut = .fg (.block C true) →
        ∃ P ∈ HonestBlocks r, C.parent = some P.root ∧ Anc (HonestBlocks r) B P) :
    HealedFrom r u z := by
  intro i j B C hB hC hu hBC hz
  obtain ⟨hA, p, e, _, hp, _, hc⟩ := proposal_own_accept hclean.1 hclean.2 hC (by omega)
  have hCH := honestBlocks_of_proposal_held hclean.1 hC (Family.accept_tree hclean.1 hA)
  by_cases hn : C.slot = B.slot + 1
  · obtain ⟨P, hP, hpar, hBP⟩ := nextParent i j B C hB hC hu hn hz p e hp hc
    exact hBP.tail ⟨hP, hCH, hpar⟩
  have hgap : B.slot + 2 ≤ C.slot := by omega
  have hΔ := r.1.ΔAC_pos
  obtain ⟨P, hP, hpar, hBP, _⟩ := (shortHorizonParentTransfer_iff r g a z).mp transfer
    u i j B C ⟨hclean, hadm, hd.2.2.1⟩ hd hB hC hu hgap
    (by linarith only [close_relay_le_proposal_start (r := r) hgap, hz, hΔ])
    (by linarith only [hz, hΔ]) p e hp hc
  exact hBP.tail ⟨hP, hCH, hpar⟩

/-- A read at the finalized PENDING floor needs no confirmation writer. Every
other read lies below the actual stored record and raw head in its own frame. -/
theorem confirmed_read_source_at_cut (y : V) (k : Nat) :
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    let floor : Node := ⟨Φ.F.root, .pending⟩
    let tip := confirmedReadAtCut r y k
    tip = floor ∨ tip ≠ floor ∧ Extends Φ floor tip ∧
      Extends Φ tip L.node.ac.latestConfirmed ∧ Extends Φ tip (headReadAtCut r y k) := by
  classical
  intro L Φ floor tip
  by_cases hn : tip = floor
  · exact Or.inl hn
  right
  refine ⟨hn, ?_⟩
  simp only [tip, confirmedReadAtCut, AC.refinedTip, Confirmation.deepest]
  split
  · rename_i h
    exact h.choose_spec.1
  · rename_i h
    apply (hn ?_).elim
    simp only [tip, confirmedReadAtCut, AC.refinedTip, Confirmation.deepest, dite_eq_right h]
    rfl

/-- Between two engine cuts the record either survives intact or comes from an
effective write in the half-open event interval. Equal times do not erase order. -/
theorem confirmed_record_interval (hv : (epbsSystem ep V).Valid r) (y : V) {j k : Nat}
    (hjk : j ≤ k) :
    let record := (Reads.atCut r y k).node.ac.latestConfirmed
    record = (Reads.atCut r y j).node.ac.latestConfirmed ∨
      ∃ i, j ≤ i ∧ i < k ∧ ∃ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y i))),
        (eventLog r y i)[p]? = some e ∧ ∃ ℓ, e.cut = .ac ℓ ∧
          Compat.RecordWrite e ℓ (evtTime r i) record := by
  dsimp only
  induction hjk with
  | refl => exact Or.inl rfl
  | @step k hjk ih =>
    rcases Compat.lastWrite_atCut r hv y k with h | ⟨p, e, he, ℓ, hcut, hw⟩
    · rw [h]
      rcases ih with h | ⟨i, hji, hik, p, e, he, ℓ, hcut, hw⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, hji, Nat.lt_succ_of_lt hik, p, e, he, ℓ, hcut, hw⟩
    · exact Or.inr ⟨k, hjk, Nat.lt_succ_self k, p, e, he, ℓ, hcut, hw⟩

/-- Classify a confirmed read relative to the repaired cut. The non-floor tip
is below either the carried repair record or the exact effective writer since it. -/
theorem confirmed_read_source_since (hv : (epbsSystem ep V).Valid r) (y : V) {j k : Nat}
    (hjk : j ≤ k) :
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    let floor : Node := ⟨Φ.F.root, .pending⟩
    let tip := confirmedReadAtCut r y k
    tip = floor ∨ tip ≠ floor ∧ Extends Φ floor tip ∧ Extends Φ tip (headReadAtCut r y k) ∧
      (Extends Φ tip (Reads.atCut r y j).node.ac.latestConfirmed ∨
        ∃ i, j ≤ i ∧ i < k ∧ ∃ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y i))),
          (eventLog r y i)[p]? = some e ∧ ∃ ℓ, e.cut = .ac ℓ ∧
            Compat.RecordWrite e ℓ (evtTime r i) e.acPost.latestConfirmed ∧
            Extends Φ tip e.acPost.latestConfirmed) := by
  intro L Φ floor tip
  rcases confirmed_read_source_at_cut (r := r) y k with h | ⟨hne, hfloor, hrec, hhead⟩
  · exact Or.inl h
  refine Or.inr ⟨hne, hfloor, hhead, ?_⟩
  rcases confirmed_record_interval hv y hjk with h | ⟨i, hji, hik, p, e, he, ℓ, hcut, hw⟩
  · exact Or.inl (h ▸ hrec)
  · have hpost := (Compat.recordWrite_iff.mp hw).1
    exact Or.inr ⟨i, hji, hik, p, e, he, ℓ, hcut, hpost.symm ▸ hw, hpost.symm ▸ hrec⟩

/-- A carried record's earlier writer is still an actual honest confirmation for a reader
honest at the later cut. Provenance alone does not bound its label from below. -/
theorem confirmed_record_eventWithin (hv : (epbsSystem ep V).Valid r) {y : V} {j k : Nat}
    (hjk : j ≤ k) (hk : HonestCut r y k) :
    let record := (Reads.atCut r y j).node.ac.latestConfirmed
    record = ⟨ep.genesisRoot, .pending⟩ ∨ EventWithin r j record := by
  intro record
  rcases Compat.latestConfirmed_writer r hv y j with h | ⟨i, hi, p, e, he, ℓ, hcut, hw⟩
  · exact Or.inl h
  right
  have hit : evtTime r i ≤ r.2.cutTime k :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      (i + 1) k (by omega) hk.1
  refine ⟨y, i, p, hi, fun hf => hk.2 (r.2.faultyAt_mono hit hf), e, he, ℓ, hcut, ?_⟩
  rcases (Compat.recordWrite_iff.mp hw).2 with ⟨U, hU, hsel, -⟩ | ⟨q, hq, hkind, -, hsel, -⟩
  · exact Or.inr ⟨U, hU, hsel⟩
  · exact Or.inl ⟨q, hq, hkind, hsel⟩

/-- A source below the floor can survive pruning. Otherwise the source must
reach both the recorded confirmation and the walk anchor in the actual frame. -/
theorem source_extends_confirmed_at_cut {y : V} {k : Nat} {x : Node} :
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    Φ.tree ⊆ HonestBlocks r → Φ.F ∈ Φ.tree →
    (RunExtends r x ⟨Φ.F.root, .pending⟩ ∨
      Extends Φ ⟨Φ.F.root, .pending⟩ x ∧ Extends Φ x L.node.ac.latestConfirmed ∧
      Extends Φ x (AC.anchor (Family.params L) L.node.ac Φ L.time)) →
    RunExtends r x (confirmedReadAtCut r y k) := by
  classical
  intro L Φ hsub hF hsource
  have hHeld := Family.frame_header_retained r y k
  let retained := (L.node.ac.blocks.map Prod.fst).toFinset
  have hTree : Φ.tree.Finite := (Finset.finite_toSet retained).subset
    (fun C hC => List.mem_toFinset.mpr (hHeld C hC))
  have hUnique := (Family.retained_headers r y k).2
  have hRoot : Set.InjOn (fun C => C.root) Φ.tree :=
    fun C hC D hD he => hUnique C (hHeld C hC) D (hHeld D hD) he
  have lift {a b : Node} (h : Extends Φ a b) : RunExtends r a b :=
    ⟨Φ.F, hsub hF, extends_mono hsub h⟩
  rcases hsource with hx | ⟨hfloor, hrecord, hanchor⟩
  · have htip : Extends Φ ⟨Φ.F.root, .pending⟩ (confirmedReadAtCut r y k) := by
      rcases confirmed_read_source_at_cut (r := r) y k with h | ⟨_, h, _⟩
      · rw [h]
      · exact h
    exact runExtends_trans hx (lift htip)
  · exact lift (extends_refinedTip_of_record_and_anchor hTree hRoot hF hfloor hrecord hanchor)

/-- Opening coverage at a time read is checked at its end cut, so an FG write
after the confirming tick at the same time is included in the check. -/
theorem opening_extends_confirmed_of_cut {y : V} {t : Time} {B : Beacon (Fintype.card V)} :
    let k := ((epbsSystem ep V).trace r).endCut t
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    let x : Node := ⟨B.root, .pending⟩
    Φ.tree ⊆ HonestBlocks r → Φ.F ∈ Φ.tree →
    (RunExtends r x ⟨Φ.F.root, .pending⟩ ∨
      Extends Φ ⟨Φ.F.root, .pending⟩ x ∧ Extends Φ x L.node.ac.latestConfirmed ∧
      Extends Φ x (AC.anchor (Family.params L) L.node.ac Φ L.time)) →
    RunExtends r x (confirmedRead r y t) := by
  intro k L Φ x hsub hF hsource
  exact source_extends_confirmed_at_cut (k := k) hsub hF hsource

/-- At an honest cut the finalized floor belongs to the honest block universe;
the only remaining directional obligations concern the read's source. -/
theorem source_extends_confirmed_of_honestCut (hv : (epbsSystem ep V).Valid r)
    {y : V} {k : Nat} {x : Node} (hk : HonestCut r y k) :
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    (RunExtends r x ⟨Φ.F.root, .pending⟩ ∨
      Extends Φ ⟨Φ.F.root, .pending⟩ x ∧ Extends Φ x L.node.ac.latestConfirmed ∧
      Extends Φ x (AC.anchor (Family.params L) L.node.ac Φ L.time)) →
    RunExtends r x (confirmedReadAtCut r y k) := by
  intro L Φ hsource
  exact source_extends_confirmed_at_cut (k := k)
    (fun _ h => store_subset_honestBlocks hv hk.1 hk.2 h.1)
    ⟨(blockCorrespondence_iff.mp (blockCorrespondence_atCut r y k)).2.2.2, .refl⟩ hsource

/-- An end cut for a ready time read is honest and cannot end after the query.
It need not be ready at its own earlier timestamp. -/
theorem honestCut_endCut_of_readyRead {y : V} {t : Time} (hy : ReadyRead ep r y t) :
    let k := ((epbsSystem ep V).trace r).endCut t
    HonestCut r y k ∧ r.2.cutTime k ≤ t := by
  intro k
  have hkt : r.2.cutTime k ≤ t := Nat.findGreatest_spec
    (P := fun i => r.2.cutTime i ≤ t) (Nat.zero_le _)
    (by simpa [Model.Run.cutTime] using hy.1)
  exact ⟨⟨Nat.findGreatest_le _, fun hf => hy.2.2.1 (r.2.faultyAt_mono hkt hf)⟩, hkt⟩

/-- Separate read safety from source provenance. Comparability uses any common
source family; forward coverage must instead keep the earlier node under the
later floor, or under both the later record and its raw-head anchor. -/
theorem healed_read_of_sources (hv : (epbsSystem ep V).Valid r)
    {i : Nat} {B : Beacon (Fintype.card V)} {S : Lock → Nat → Prop}
    (hcompare : ∀ {x y}, RefinedSourceOf r S x → RefinedSourceOf r S y → CompatibleNodes r x y)
    (hsource : ∀ y j, evtTime r i + 6 * r.1.ΔAC < r.2.cutTime j → r.2.cutTime j ≤ z →
      ReadyCut r y j → RefinedSourceOf r S (confirmedReadAtCut r y j))
    (hforward : ∀ y j k, j ≤ k → evtTime r i + 6 * r.1.ΔAC < r.2.cutTime j →
      r.2.cutTime k ≤ z → ReadyCut r y j → ReadyCut r y k →
      let L := Reads.atCut r y k
      let Φ := Goldilocks.Node.frame L.node
      let x := confirmedReadAtCut r y j
      RunExtends r x ⟨Φ.F.root, .pending⟩ ∨
        Extends Φ ⟨Φ.F.root, .pending⟩ x ∧ Extends Φ x L.node.ac.latestConfirmed ∧
        Extends Φ x (AC.anchor (Family.params L) L.node.ac Φ L.time))
    (hopening : ∀ y t, evtTime r i + 6 * r.1.ΔAC ≤ t → t ≤ z → ReadyRead ep r y t →
      let L := Reads.atCut r y (((epbsSystem ep V).trace r).endCut t)
      let Φ := Goldilocks.Node.frame L.node
      let x : Node := ⟨B.root, .pending⟩
      RunExtends r x ⟨Φ.F.root, .pending⟩ ∨
        Extends Φ ⟨Φ.F.root, .pending⟩ x ∧ Extends Φ x L.node.ac.latestConfirmed ∧
        Extends Φ x (AC.anchor (Family.params L) L.node.ac Φ L.time)) :
    (∀ y w j k, evtTime r i + 6 * r.1.ΔAC < r.2.cutTime j →
      evtTime r i + 6 * r.1.ΔAC < r.2.cutTime k → r.2.cutTime j ≤ z → r.2.cutTime k ≤ z →
      ReadyCut r y j → ReadyCut r w k →
      CompatibleNodes r (confirmedReadAtCut r y j) (confirmedReadAtCut r w k)) ∧
    (∀ y j k, j ≤ k → evtTime r i + 6 * r.1.ΔAC < r.2.cutTime j → r.2.cutTime k ≤ z →
      ReadyCut r y j → ReadyCut r y k →
      RunExtends r (confirmedReadAtCut r y j) (confirmedReadAtCut r y k)) ∧
    ∀ y t, evtTime r i + 6 * r.1.ΔAC ≤ t → t ≤ z → ReadyRead ep r y t →
      RunExtends r ⟨B.root, .pending⟩ (confirmedRead r y t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y w j k hj hk hjz hkz hy hw
    exact hcompare (hsource y j hj hjz hy) (hsource w k hk hkz hw)
  · intro y j k hjk hj hz hjr hkr
    exact source_extends_confirmed_of_honestCut hv ⟨hkr.1, hkr.2.1⟩
      (hforward y j k hjk hj hz hjr hkr)
  · intro y t ht hz hy
    exact source_extends_confirmed_of_honestCut hv (honestCut_endCut_of_readyRead hy).1
      (hopening y t ht hz hy)
end Consensus.EpbsGoldilocks
end
