module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotDrained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ProposerWalk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Carry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockMove
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerSeats
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ProposalReadLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore

/-! # The next-slot fast carry at a tick's `.attest` duty

`nextSlotFastCarry_of_drained` covers the fast locks of slot `C.slot − 1` held at honest cuts
before `ts(C.slot)`. The joint lock family also has the locks of the state a tick's `.attest` duty
reads (`JointLock`'s second disjunct), where the tick's earlier duties (`.retry`, `.receive`) may
have changed the locks. The same split applies: a target that is not high is carried by the reset
seed (`fastLock_comparable_of_seed_joint`); a high one is a `HighLock`, and the proposer cover
runs from the lock's writing read (`writer_tickPre_fast`) and the tick state's own node chain and
lock-slot bound, instead of the holder's cut (`prevSlotLock_comparable_of_writer`). -/

public section

namespace Consensus.EpbsGoldilocks

open Family
open FGProjection.RunCuts (HeldBlocks)

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- Slots grow along a store ancestry. -/
private theorem store_slot_le_of_anc' {sp : Goldilocks.AC.ACParams}
    {st : Goldilocks.Store sp.toParams (Header sp.n)} {acp₀ : Header sp.n}
    (hr : st.Reachable acp₀) {A Z : Beacon sp.n} (h : st.Anc A Z) : A.slot ≤ Z.slot := by
  induction h with
  | refl => exact le_rfl
  | @tail Y Y' _ hYY' ih =>
    obtain ⟨hY, hY', hp⟩ := hYY'
    have := (Goldilocks.Store.accepted_tree _ _ _ st hr).2.1.2 Y hY Y' hY' hp
    omega

private theorem anc_of_runExtends'' (hv : (epbsSystem ep V).Valid r)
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
/-- **The target of a previous-slot lock is in the proposer's erased read frame**
(`lockTarget_in_proposerFrame` with the holder's facts given: an honest block of the target's
root, and for a refined target one of slot below `s`), so it applies to a lock of any held
state, such as the state a tick's `.attest` duty reads. -/
theorem lockTarget_in_proposerFrame_of (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time}
    (hnet : NetService r g z) {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i))
    (hcall : IsCall r (r.2.key C.proposer) i) (hz : evtTime r i ≤ z)
    (hrs : ∀ k ≤ i, RestartAt r (r.2.key C.proposer) k → evtTime r k ≤ 4 * r.1.ΔAC * s)
    (hg : g ≤ 4 * r.1.ΔAC * s)
    (hHalf : 2 * ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats)
    {l : Lock} (hR₀ : ∃ R ∈ HonestBlocks r, R.root = l.target.root)
    (hRef : l.target.status ≠ .pending →
      ∃ X ∈ HonestBlocks r, X.root = l.target.root ∧ X.slot < s)
    {v₁ : V} {j₁ : Nat} {q : Tally (Fintype.card V)} {x' : Node}
    (hq : q ∈ Reads.talliesAt r v₁ j₁) (hk : q.kind = .optimistic) (hqs : q.slot = s)
    (hj₁ : j₁ < r.2.events.length) (hh₁ : r.2.point.HonestAt v₁ (r.2.cutTime (j₁ + 1)))
    (hc : Compat.Confirms (Family.params (Reads.atCut r v₁ j₁)) q x')
    (hxx' : RunExtends r l.target x')
    (hF : ∀ (b : HeadVote (Fintype.card V)), b ∈ optimisticSupporters q x' →
      ∀ D ∈ HonestBlocks r, D.root = b.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F D)
    (hFl : ∀ D ∈ HonestBlocks r, D.root = l.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F D) :
    ∃ b : Beacon (Fintype.card V), l.target = ⟨b.root, l.target.status⟩ ∧
      b ∈ (eraseFrame (Goldilocks.Node.frame
        (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node)).tree ∧
      b.slot < C.slot ∧ (l.target.status ≠ .pending → b.slot + 1 < C.slot) := by
  set y := r.2.key C.proposer
  set L := proposalRead ep r i y (4 * r.1.ΔAC * C.slot)
  have hil : i < r.2.events.length := hcall.1
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hcoh := heldBlocks_coherent hv hnc
  have hinjH : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  -- the proposer's store
  have hfg : L.node.fg = (Reads.atCut r y i).node.fg := by
    have h := proposalRead_fg_eq_atCut r y i s
    rw [show slotStart r (s + 1) = 4 * r.1.ΔAC * C.slot by rw [hs]; rfl] at h
    exact h
  have hyi : r.2.point.HonestAt y (r.2.cutTime i) := fun hf => hy (r.2.point.faultyAt_mono
    (hmono i (i + 1) (Nat.le_succ i) hil) hf)
  have hsubY := store_subset_honestBlocks hv hil.le hyi
  have hrY := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
  -- a supporter of the writer's quorum and its target block in the proposer's frame
  obtain ⟨hQq, hQs⟩ := optimistic_quorum hk hc
  obtain ⟨a, ha⟩ : (optimisticSupporters q x').Nonempty :=
    Finset.image_nonempty.mp (Finset.card_pos.mp (by omega) :
      ((optimisticSupporters q x').image Ballot.signer).Nonempty)
  obtain ⟨haS, hax⟩ := hQs a ha
  obtain ⟨-, Y, hY, hYr, hYs⟩ := supporter_resolved_at_proposal hv hnc hnet hC hs hy hcall hz
    hrs hg hq hk hqs hj₁ hh₁ haS (hF a ha)
  obtain ⟨-, -, hpool⟩ := AC.optTally_iff.mp (optimistic_event hv v₁ hq hk)
  obtain ⟨u, -, hasl⟩ := hpool a haS
  have hYst : Y ∈ (Reads.atCut r y i).node.fg.tree := hfg ▸ hY.1
  -- the lock target's block, an honest ancestor of `Y`
  obtain ⟨R, hRH, hRr⟩ := hR₀
  have hlt : l.target = ⟨R.root, l.target.status⟩ := by rw [hRr]
  obtain ⟨B₀, -, hext⟩ := runExtends_trans hxx' (runExtends_of_tally hv hj₁ hh₁ hq hax)
  rw [hlt] at hext
  obtain ⟨Y', hY'H, hY'r, hRY'⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B₀, ∅⟩) hinjH hRH hext
  obtain rfl : Y' = Y := hinjH hY'H (hsubY hYst) (hY'r.trans hYr.symm)
  have hRYs : (Reads.atCut r y i).node.fg.Anc R Y' :=
    store_anc_of_held_anc hcoh (Goldilocks.Anc.mono honestBlocks_subset_held hRY') hYst
  have hRst : R ∈ (Reads.atCut r y i).node.fg.tree := anc_mem_left hRYs hYst
  have hFR : (Reads.atCut r y i).node.fg.Anc (Reads.atCut r y i).node.fg.F R :=
    store_anc_of_held_anc hcoh (Goldilocks.Anc.mono honestBlocks_subset_held (hFl R hRH hRr)) hRst
  have hRΦ : R ∈ (Goldilocks.Node.frame L.node).tree := by
    change R ∈ L.node.fg.tree ∧ L.node.fg.Anc L.node.fg.F R
    rw [hfg]; exact ⟨hRst, hFR⟩
  have hRY := store_slot_le_of_anc' hrY hRYs
  refine ⟨eraseBlock R, hlt, ⟨R, hRΦ, rfl⟩, ?_, fun hp => ?_⟩
  · change R.slot < C.slot
    omega
  -- a refined target is named by an honest block of slot below `s`
  obtain ⟨X, hXH, hXr, hXs⟩ := hRef hp
  obtain rfl : X = R := hinjH hXH hRH (hXr.trans hRr.symm)
  change X.slot + 1 < C.slot
  omega

/-- **The proposer's locks of the previous slot are comparable with an earlier fast lock of that
slot, from its optimistic writer** (`proposerLocks_comparable_fast` with the lock's writing read
given instead of its honest holder at a cut). -/
theorem proposerLocks_comparable_written (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {σ : Nat} (hF : CommitteeHonestHalf r σ)
    {i : Nat} {C : Beacon (Fintype.card V)} (hP : Proposed ep r i C) (hC : 0 < C.slot)
    (hvi : r.2.point.HonestAt (r.2.key C.proposer) (r.2.cutTime i))
    {x : Lock} {n : Nat} {v₁ : V} {j₁ : Nat} {q₁ : Tally (Fintype.card V)} {x₁ : Node}
    (hw₁ : WrittenBy r x n v₁ j₁ q₁ x₁) (hk₁ : q₁.kind = .optimistic) (hσ : σ ≤ x.slot)
    (hxs : x.slot = C.slot - 1) :
    let v := r.2.key C.proposer
    let t : Time := 4 * r.1.ΔAC * C.slot
    let L := proposalRead ep r i v t
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    (∃ B ∈ Φ.tree, B.root = x.target.root) →
    ∀ l ∈ A.locks, (Family.params L).slot t - 1 ≤ l.slot →
      (∃ B ∈ Φ.tree, B.root = l.target.root) →
      Extends Φ x.target l.target ∨ Extends Φ l.target x.target := by
  intro v t L A Φ hxΦ l hl hls hlΦ
  obtain ⟨s, hs⟩ : ∃ s, C.slot = s + 1 := ⟨C.slot - 1, by omega⟩
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have ht : t = 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) := by
    change 4 * r.1.ΔAC * (C.slot : Int) = _; rw [hs]
  have he : r.2.events[i]? = some (Model.Event.tick v t) := hP.1
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hti : r.2.cutTime (i + 1) = t := Family.evtTime_of he
  have htH : t ≤ r.2.horizon := by
    have h := (show r.2.ExecutionValid from hv).in_horizon _ (List.getElem_mem hil)
    rw [show r.2.events[i] = .tick v t from Option.some.inj
      ((List.getElem?_eq_getElem hil).symm.trans he)] at h
    exact h.2
  -- The proposer's lock is held at the cut before its event, of slot exactly `s`.
  have hl' : l ∈ (Reads.atCut r v i).node.ac.locks := by
    rw [← Family.locks_proposalRead r hv ht he]; exact hl
  have hsl : (Family.params L).slot t = s + 1 := by
    rw [ht]; exact Family.slot_slotStart L s
  have hlub := ((AC.lockSlot_iff.mp (Family.lockSlot_proposalRead r hv ht he).1).2 l hl).1
  have hls' : l.slot = s := by omega
  -- Writers of both locks are optimistic.
  obtain ⟨v₂, j₂, q₂, x₂, hw₂, -⟩ := lock_writer_atCut hv hil.le hvi hl'
  have hk₂ : q₂.kind = .optimistic := by
    refine writtenBy_optimistic_of_early hv hw₂ ?_
    have hj := (writtenBy_iff.mp hw₂).1
    have h1 := cutTime_le hv (show j₂ + 1 ≤ i + 1 by omega) (by omega)
    rw [hls']
    push_cast
    rw [hti, ht] at *
    push_cast at h1 ⊢
    linarith
  have hH : 4 * r.1.ΔAC * x.slot ≤ r.2.horizon := by
    rw [hxs, hs]
    rw [ht] at htH
    push_cast at htH ⊢
    nlinarith
  have hcmp := optimistic_optimistic_comparable hv hnc hF (honestEmitsOnce_of_run hv) hw₁ hw₂
    hk₁ hk₂ (hxs.trans (by omega)) hσ hH
  -- Carry the comparison into the proposer's erased frame.
  obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)
  have hsub := store_subset_honestBlocks hv hil.le hvi
  have hfg : (proposalRead ep r i v t).node.fg = (Reads.atCut r v i).node.fg := by
    rw [ht]; exact proposalRead_fg_eq_atCut r v i s
  have hroot : ∀ y : Node, (∃ B ∈ Φ.tree, B.root = y.root) →
      ∃ X ∈ (Reads.atCut r v i).node.fg.toFrame.tree, X.root = y.root := by
    rintro y ⟨_, ⟨X, hX, rfl⟩, hXr⟩
    change X ∈ (proposalRead ep r i v t).node.fg.toFrame.tree at hX
    rw [hfg] at hX
    exact ⟨X, hX, hXr⟩
  have hΦ : Φ = eraseFrame (Reads.atCut r v i).node.fg.toFrame := by
    change eraseFrame (proposalRead ep r i v t).node.fg.toFrame = _
    rw [hfg]
  rw [hΦ]
  rcases nodesComparable_iff.mp hcmp with h | h
  · exact Or.inl (runExtends_to_frame hv hnc hr hsub (hroot _ hxΦ) (hroot _ hlΦ) h)
  · exact Or.inr (runExtends_to_frame hv hnc hr hsub (hroot _ hlΦ) (hroot _ hxΦ) h)

open Classical in
set_option backward.isDefEq.respectTransparency false in
/-- **A previous-slot fast lock is comparable with the proposal, from its optimistic writer and
an honest block of its target** (`prevSlotLock_comparable` with the lock's holder replaced by
the writer's read and the holder's facts), so it applies to a lock of any held state. -/
theorem prevSlotLock_comparable_of_writer (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time}
    (hnet : NetService r g z) {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i))
    (hcall : IsCall r (r.2.key C.proposer) i) (hz : evtTime r i ≤ z)
    (hrs : ∀ k ≤ i, RestartAt r (r.2.key C.proposer) k → evtTime r k ≤ 4 * r.1.ΔAC * s)
    (hg : g ≤ 4 * r.1.ΔAC * s) (hE : HonestEmitsOnce r)
    (hHalf : 2 * ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats)
    (hCH : C ∈ HonestBlocks r)
    {l : Lock} {v₁ : V} {j₁ : Nat} {q : Tally (Fintype.card V)} {x' : Node}
    (hq : q ∈ Reads.talliesAt r v₁ j₁) (hk : q.kind = .optimistic) (hqs : q.slot = l.slot)
    (hj₁ : j₁ < r.2.events.length) (hh₁ : r.2.point.HonestAt v₁ (r.2.cutTime (j₁ + 1)))
    (hp : ReadPooled r v₁ j₁ q)
    (hc : Compat.Confirms (Family.params (Reads.atCut r v₁ j₁)) q x')
    (hxx' : RunExtends r l.target x')
    (hR₀ : ∃ R ∈ HonestBlocks r, R.root = l.target.root)
    (hRef : l.target.status ≠ .pending →
      ∃ X ∈ HonestBlocks r, X.root = l.target.root ∧ X.slot < s)
    {σ : Nat} (hσF : CommitteeHonestHalf r σ) (hσ : σ ≤ s)
    (hls : l.slot = s)
    (hFl : (∀ D ∈ HonestBlocks r, D.root = l.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F D) ∨
      RunExtends r l.target ⟨(Reads.atCut r (r.2.key C.proposer) i).node.fg.F.root, .pending⟩)
    (hDom : (∃ R ∈ (Reads.atCut r (r.2.key C.proposer) i).node.fg.tree, R.root = l.target.root ∧
        (Reads.atCut r (r.2.key C.proposer) i).node.fg.Anc
          (Reads.atCut r (r.2.key C.proposer) i).node.fg.F R) →
      ∀ x, Extends (eraseFrame (Goldilocks.Node.frame
        (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node)) x l.target →
      AC.domain (Family.params (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)))
        (eraseState (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node.ac)
        (eraseFrame (Goldilocks.Node.frame
          (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node))
        (eraseFrame (Goldilocks.Node.frame
          (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node)).tree x) :
    NodesComparable r ⟨C.root, .pending⟩ l.target := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  set y := r.2.key C.proposer
  set L := proposalRead ep r i y (4 * r.1.ΔAC * C.slot)
  have hil : i < r.2.events.length := hcall.1
  have hpos : 0 < C.slot := by omega
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  -- the proposer's frame
  have hfg : L.node.fg = (Reads.atCut r y i).node.fg := by
    have h := proposalRead_fg_eq_atCut r y i s
    rw [show slotStart r (s + 1) = 4 * r.1.ΔAC * C.slot by rw [hs]; rfl] at h
    exact h
  have hrL : L.node.fg.Reachable (epbsAC (Family.params (Reads.atCut r y i))).genesisPayload := by
    rw [hfg]; exact (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
  have hcut : HonestCut r y i := ⟨hil.le, fun hf => hy (r.2.point.faultyAt_mono
    (hmono i (i + 1) (Nat.le_succ i) hil) hf)⟩
  have hbound := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).2.1
  rw [← hfg] at hbound
  -- a lock target at or below the proposer's finalized block is below the proposal
  have below : RunExtends r l.target ⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩ →
      NodesComparable r ⟨C.root, .pending⟩ l.target := fun hlo => by
    have hw := AC.erase_anchored (st := L.node.fg) hbound _
      (walk_root_mem (eraseState L.node.ac) _ (4 * r.1.ΔAC * C.slot) (AC.erase_F_mem hrL) true)
    have hFC := proposed_runExtends_of_walk hv hnc hC hpos hCH hcut ⟨_, AC.erase_F_mem hrL, rfl⟩
      hw
    refine nodesComparable_iff.mpr (Or.inr (runExtends_trans hlo ?_))
    rw [← hfg]
    exact hFC
  rcases hFl with hFl | hlo
  swap
  · exact below hlo
  -- the supported targets are above the target's honest block, hence above `F`
  have hFS : ∀ a ∈ optimisticSupporters q x', ∀ D ∈ HonestBlocks r, D.root = a.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y i).node.fg.F D := by
    intro a ha D hD hDr
    obtain ⟨-, hax, -⟩ := mem_optimisticSupporters.mp ha
    obtain ⟨X, hXH, hXr⟩ := hR₀
    obtain ⟨D', hD', hD'r, hXD⟩ := anc_of_runExtends'' hv hnc hXH hXr
      (runExtends_trans hxx' (runExtends_of_tally hv hj₁ hh₁ hq hax))
    obtain rfl : D' = D := (heldBlocks_coherent hv hnc).1 (honestBlocks_subset_held hD')
      (honestBlocks_subset_held hD) (hD'r.trans hDr.symm)
    exact (hFl X hXH hXr).trans hXD
  -- the target's beacon in the proposer's erased frame
  obtain ⟨b, hlt, hb, hbs, hst⟩ := lockTarget_in_proposerFrame_of hv hnc hnet hC hs hy hcall hz
    hrs hg hHalf hR₀ hRef hq hk (hqs.trans hls) hj₁ hh₁ hc hxx' hFS hFl
  replace hDom := hDom (by
    obtain ⟨R, ⟨hRL, hFRL⟩, hRe⟩ := hb
    rw [hfg] at hRL hFRL
    exact ⟨R, hRL, by rw [hlt, ← hRe]; rfl, hFRL⟩)
  generalize l.target.status = st at hlt hst
  rw [hlt] at hDom
  have hxΦ : ∃ X ∈ (Goldilocks.Node.frame L.node).tree, X.root = l.target.root := by
    obtain ⟨X, hX, rfl⟩ := hb
    exact ⟨X, hX, by rw [hlt]; rfl⟩
  obtain ⟨hS, hCount⟩ := proposer_quorum_cover hv hnc hnet hC hs hy hcall hz hrs hg hE hHalf hq hk
    (hqs.trans hls) hj₁ hh₁ hp hc hxx' hxΦ hFS
    (proposalRead_heads_sub_next hv hC.1)
  have hslot : (Family.params L).slot (4 * r.1.ΔAC * C.slot) = C.slot :=
    slot_at_start r L C.slot
  -- the anchor after the unlock is on the target's line (PSP's proposer locks)
  have hbΦ : ∃ B ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree, B.root = l.target.root :=
    ⟨b, hb, by rw [hlt]⟩
  have hLocks := proposerLocks_comparable_written hv hnc hσF hC hpos hcut.2
    (show WrittenBy r l (j₁ + 1) v₁ j₁ q x' from
      writtenBy_iff.mpr ⟨Nat.lt_succ_self j₁, hj₁, hh₁, hq, hqs, hp, hc, hxx'⟩) hk
    (hls ▸ hσ) (by omega) hbΦ
  have hFb := AC.erase_anchored (st := L.node.fg) hbound l.target hbΦ
  obtain ⟨hQq, -⟩ := optimistic_quorum hk hc
  have hH : min (Fintype.card V) ep.headSeats ≤
      2 * ((optimisticSupporters q x').image Ballot.signer).card := by omega
  have hAnchor := AC.unlock_anchor_comparable (A := eraseState L.node.ac)
    (t := 4 * r.1.ΔAC * C.slot) (batch := (Family.params L).slot (4 * r.1.ΔAC * C.slot) - 1)
    (AC.erase_injOn hrL) hFb ((optimisticSupporters q x').image Ballot.signer)
    hH
    (fun k hk' => ⟨(hS k hk').1, (hS k hk').2.imp_right fun ⟨a, _, hka, has, hab⟩ =>
      ⟨a, has, hka, hab⟩⟩)
    (fun l' hl' hb' _ hr' => hLocks l' hl' hb' hr')
  rw [hlt] at hAnchor
  rw [hlt] at hS ⊢
  have hw := AC.walk_proposer_cover (A := eraseState L.node.ac) (t := 4 * r.1.ΔAC * C.slot)
    (AC.erase_finite hrL) (AC.erase_injOn hrL) (AC.erase_F_mem hrL) hb (by rw [hslot]; exact hbs)
    (fun h => by rw [hslot]; exact hst h) _ hS hCount hAnchor hDom
  exact nodesComparable_iff.mpr (Or.inr (proposed_runExtends_of_walk hv hnc hC hpos hCH hcut
    ⟨b, hb, rfl⟩ hw))

/-- **A recent joint lock that is not high is comparable with the proposal** (through the reset
seed; `fastLock_comparable_of_seed` for any lock of the joint family). -/
theorem fastLock_comparable_of_seed_joint (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {H : Nat} {b : Beacon (Fintype.card V)}
    (hF : CommitteeHonestHalf r (b.slot - ep.k)) (hseed : SeedCarry r H (b.slot - ep.k) b)
    {l : Lock} {n : Nat} (hJ : JointLock r (b.slot - ep.k) l n) (hn : n ≤ r.2.events.length)
    (hts : r.2.cutTime n < slotStart r b.slot) (hk : b.slot - ep.k ≤ l.slot)
    (hlow : ¬ HighAt r H l.target.root) :
    NodesComparable r ⟨b.root, .pending⟩ l.target := by
  obtain ⟨S, hSH, hSb, hSa⟩ := seedCarry_iff.mp hseed
  obtain ⟨⟨R, hR, hRr⟩, a, j, hj, ha, has, hext, hah, hseat⟩ :=
    refinedCountedBefore_of_run_horizon hv hF l n hJ
  have hjn : r.2.cutTime (j + 1) ≤ r.2.cutTime n :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono (j + 1) n
      (by omega) hn
  have hSa' := hSa a j ha hah (has ▸ hseat) (has ▸ hk) (lt_of_le_of_lt hjn hts)
  rcases nodesComparable_iff.mp (nodesComparable_of_common hv hnc hext hSa') with h | h
  · exact nodesComparable_iff.mpr (Or.inr (runExtends_trans h hSb))
  · exfalso
    obtain ⟨y, i, t, hi, ht0, hit, hyt, hRy⟩ := hR
    have hyi : r.2.point.HonestAt y (r.2.cutTime i) := by
      refine fun hfy => hyt (r.2.faultyAt_mono ?_ hfy)
      cases i with
      | zero => exact ht0
      | succ i' => exact hit i' (Nat.lt_succ_self i')
    exact hlow (highAt_of_runExtends hv hnc hSH (s := S.status) h hi hyi ⟨R, hRy, hRr⟩)

open Classical in
set_option backward.isDefEq.respectTransparency false in
/-- **A next-slot fast lock of a tick's `.attest` state is comparable with the proposal**, at an
honest proposal `C` in an admissible run drained at `C.slot`: a fast lock of slot `C.slot − 1` in
the state the `.attest` duty of an awake tick of a node honest at the tick reads, at a tick before
`ts(C.slot)`. A target that is not high is carried by the reset seed; a high one is a high joint
lock (`highLock_F_split`, the status-line domain), and the proposer cover runs from its writing
read (`writer_tickPre_fast`) with the tick state's node chain and lock-slot bound. -/
theorem tickPreLock_comparable (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {i j' s : Nat}
    {C : Beacon (Fintype.card V)} (hD : DrainedAt ep r g aR C.slot z)
    {avail : PayloadId → Time → Prop} (hAdm : Relayed r avail)
    (hC : Proposed ep r i C) (hs : C.slot = s + 1) (hij : i = j' + 1)
    (hCH : C ∈ HonestBlocks r) (hcut : HonestCut r (r.2.key C.proposer) i)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i)) (hz : evtTime r i ≤ z)
    {v : V} {j : Nat} {t : Time} {pre post : List Duty}
    (he : r.2.events[j]? = some (.tick v t)) (hw : r.1.awake v t = true)
    (hds : (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ .attest :: post)
    (hvt : r.2.point.HonestAt v t) (hts : t < slotStart r C.slot)
    {l : Lock} (hl : l ∈ (Family.tickPre r v j t pre).1.st.node.ac.locks) (hlf : l.fast = true)
    (hls : l.slot + 1 = C.slot) :
    NodesComparable r ⟨C.root, .pending⟩ l.target := by
  classical
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hpos : 0 < C.slot := by omega
  have hcoh := heldBlocks_coherent hv hnc
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hnet := hD.2.2.2.1.1
  have hcall : IsCall r (r.2.key C.proposer) i := Family.tick_isCall hv hC.1
  have hil : i < r.2.events.length := hcall.1
  have hti : evtTime r i = 4 * r.1.ΔAC * C.slot := Proposed.evtTime_eq_slotStart hC
  have hFk := committeeHonestHalf_of_drained hv hD
  have hgk := gst_le_of_drained hD
  have hk2 := ep.two_le_k
  have hks : C.slot - ep.k ≤ s - 1 := by rw [hs]; omega
  have hg1 : g ≤ 4 * r.1.ΔAC * ((s - 1 : Nat) : Int) := hgk.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hks) (by linarith))
  have hg : g ≤ 4 * r.1.ΔAC * s := hg1.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le s 1) (by linarith))
  have hgw : g ≤ slotStart r (C.slot - 1) := by
    rw [show C.slot - 1 = s by omega]; exact hg
  have hrs := restarts_le_of_healthy hv hD.2.2.1 hg (r.2.key C.proposer) i
  have hgst := gstSlot_add_le_of_drained hD
  rw [toNat_max_ediv g _ (by positivity)] at hgst
  have hCs : (4 * r.1.ΔAC * C.slot : Time) = 4 * r.1.ΔAC * s + 4 * r.1.ΔAC := by
    rw [hs]; push_cast; ring
  have hHalf : 2 * ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats := by
    have hcard : (r.2.sel (.c1 s)).card = min (Fintype.card V) ep.headSeats := by
      have h := (show r.2.ExecutionValid from hv).selValid (.c1 s)
      change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at h
      rw [h, min_comm]
    have hstart : 4 * r.1.ΔAC * s ≤ r.2.horizon := by
      have h2 : (4 * r.1.ΔAC * C.slot : Time) ≤ r.2.horizon :=
        (hv.in_horizon _ (List.mem_of_getElem? hC.1)).2
      linarith
    have hbad := committeeHonestHalf_iff.mp (hFk.mono (by omega) : CommitteeHonestHalf r s) s
      le_rfl hstart
    convert hbad using 3
  set y := r.2.key C.proposer
  have hyi : r.2.point.HonestAt y (r.2.cutTime i) := fun hf => hy (r.2.point.faultyAt_mono
    (hmono i (i + 1) (Nat.le_succ i) hil) hf)
  have hiz : r.2.cutTime i ≤ z := (hmono i (i + 1) (Nat.le_succ i) hil).trans hz
  -- the tick: its cut, its state's node chain, store and lock-slot bound
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hjt : r.2.cutTime (j + 1) = t := Family.evtTime_of he
  have hts' : t < 4 * r.1.ΔAC * (s + 1 : Nat) := by
    rw [show ((s + 1 : Nat) : Time) = (C.slot : Time) by rw [hs]]; exact hts
  have hT' : ∀ k < j, ∀ e, r.2.events[k]? = some e → e.node = v → e.phase ≠ 0 →
      e.time < 4 * r.1.ΔAC * (s + 1 : Nat) := by
    intro k hk e hke _ _
    have hcut : r.2.cutTime (k + 1) = e.time := by simp only [Model.Run.cutTime, hke]
    have h1 := hmono (k + 1) (j + 1) (by omega) hjl
    change r.2.cutTime (k + 1) ≤ r.2.cutTime (j + 1) at h1
    rw [hcut, hjt] at h1
    exact lt_of_le_of_lt h1 hts'
  set Lt := (Family.tickPre r v j t pre).1.st with hLt
  obtain ⟨hLS, hNC, -⟩ := Family.nodeStepOn_tickPre r (Family.lockSlot_lift _ s).toStep v he hw
    hts' (pre := pre) (post := .attest :: post) hds (Family.lockSlot_atCut r hv v hjl.le s hT')
  have hgrow := (Compat.grows_iff.mp (Family.nodeStepOn_tickPost r
    (Compat.grows_step Lt _ (fun _ => True)) v he hw trivial hds (Compat.grows_refl _))).2
  have hvj : r.2.point.HonestAt v (r.2.cutTime (j + 1)) := by rw [hjt]; exact hvt
  have hsubL : Lt.node.fg.tree ⊆ HonestBlocks r :=
    fun B hB => store_subset_honestBlocks hv hjl hvj (hgrow hB)
  obtain ⟨R, hR, hRr⟩ := (AC.nodeChain_iff.mp hNC).2.2.1 l hl
  have hRH := hsubL hR
  have hnz : r.2.cutTime (j + 1) ≤ z := by
    rw [hjt]; exact hts.le.trans (le_of_eq_of_le (by rfl) (hti.symm ▸ hz))
  have hnt : r.2.cutTime (j + 1) < slotStart r C.slot := by rw [hjt]; exact hts
  have hJ : ∀ σ, σ ≤ l.slot → JointLock r σ l (j + 1) := fun σ hσ =>
    jointLock_iff.mpr (Or.inr ⟨v, j, t, pre, post, rfl, he, hw, hds, hvt, hl, hlf, hσ⟩)
  by_cases hH : HighAt r (resetHeight r g) l.target.root
  swap
  · exact fastLock_comparable_of_seed_joint hv hnc hFk
      (seedCarry_at_proposal hv hnc hD hAdm hC hs hij hCH hcut hy hz) (hJ _ (by omega)) hjl hnt
      (by omega) hH
  have hlH : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l (j + 1) :=
    highLock_iff.mpr ⟨hJ _ (by omega), hH⟩
  have hsz : 4 * r.1.ΔAC * l.slot + 3 * r.1.ΔAC ≤ z := by
    have h1 : (4 * r.1.ΔAC * l.slot : Time) + 4 * r.1.ΔAC ≤ 4 * r.1.ΔAC * C.slot := by
      have : ((l.slot : Int) + 1) ≤ (C.slot : Int) := by exact_mod_cast hls.le
      nlinarith
    linarith
  have hFl := highLock_F_split hv hnc hD hAdm hC hy hz hlH hjl hnz hls.le
  -- the domain at a target block above `F`, from its status line and the counted ballot
  have hDom : (∃ R ∈ (Reads.atCut r y i).node.fg.tree, R.root = l.target.root ∧
      (Reads.atCut r y i).node.fg.Anc (Reads.atCut r y i).node.fg.F R) →
      ∀ x, Extends (eraseFrame (Goldilocks.Node.frame
        (proposalRead ep r i y (4 * r.1.ΔAC * C.slot)).node)) x l.target →
      AC.domain (Family.params (proposalRead ep r i y (4 * r.1.ΔAC * C.slot)))
        (eraseState (proposalRead ep r i y (4 * r.1.ΔAC * C.slot)).node.ac)
        (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i y (4 * r.1.ΔAC * C.slot)).node))
        (eraseFrame (Goldilocks.Node.frame
          (proposalRead ep r i y (4 * r.1.ΔAC * C.slot)).node)).tree x := by
    rintro ⟨R', hR', hR'r, hFR'⟩
    have hR'H : R' ∈ HonestBlocks r := store_subset_honestBlocks hv hil.le hyi hR'
    have hL := heldStatusLine_of_highLock hv hnc hD hAdm hlH hjl hnz hsz hR'H hR'r hil.le hiz
    have hheld (w' : V) (m : Nat) : (Reads.atCut r w' m).node.fg.tree ⊆ HeldBlocks r :=
      fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w', m, h⟩
    have hh : resetHeight r g + 1 ≤ ((Reads.atCut r y i).node.fg.σ R'.root).h := by
      obtain ⟨x, i', -, -, X, hX, hXr, hXh⟩ := highAt_iff.mp hH
      obtain rfl : X = R' := hcoh.1 (hheld x i' hX) (hheld y i hR') (hXr.trans hR'r.symm)
      rw [ProtocolBlocks.σ_eq_of_mem (AC.nodeChain_iff.mp (Family.nodeChain_atCut r x i')).1
        (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1 hcoh.1 (hheld x i') (hheld y i)
        hX hR'] at hXh
      omega
    have hF3 := committeeHonestHalf_of_healthy_gst hv hD.2.2.1
      (g_le_floor g (4 * r.1.ΔAC) (by positivity))
    obtain ⟨-, c, jc, -, hc, hcs, hext, -, -⟩ :=
      refinedCountedBefore_of_run_horizon hv hF3 l (j + 1) (highLock_iff.mp hlH).1
    exact proposerDomain_of_statusLine hv hnc hAdm.1 hAdm.2 hD hC hpos hy hz hgw hc
      (by omega) hext hR'r hL hR' hFR' hh
  -- the lock's writing read, at or before the tick, optimistic as it is before `ts(C.slot)`
  obtain ⟨j₁, hj₁j, q, hq, hqs, hp, -, ⟨x', hc, hx'⟩, -⟩ :=
    writer_tickPre_fast v he hw (pre := pre) (post := .attest :: post) hds l hl
  have hj₁ : j₁ < r.2.events.length := by omega
  have hh₁ : r.2.point.HonestAt v (r.2.cutTime (j₁ + 1)) := fun hf =>
    hvj (r.2.point.faultyAt_mono (hmono (j₁ + 1) (j + 1) (by omega) hjl) hf)
  have hxx' : RunExtends r l.target x' := runExtends_of_local hsubL hRH hx'
  have hW : WrittenBy r l (j₁ + 1) v j₁ q x' :=
    writtenBy_iff.mpr ⟨Nat.lt_succ_self j₁, hj₁, hh₁, hq, hqs, hp, hc, hxx'⟩
  have hk : q.kind = .optimistic := writtenBy_optimistic_of_early hv hW (by
    have h1 := hmono (j₁ + 1) (j + 1) (by omega) hjl
    change r.2.cutTime (j₁ + 1) ≤ r.2.cutTime (j + 1) at h1
    rw [hjt] at h1
    have : (4 * r.1.ΔAC * ((l.slot + 1 : Nat) : Int)) = slotStart r C.slot := by
      rw [hls]; rfl
    rw [this]; linarith)
  -- a refined target is named by a held block of slot below `s`
  have hRef : l.target.status ≠ .pending →
      ∃ X ∈ HonestBlocks r, X.root = l.target.root ∧ X.slot < s := fun hp' => by
    obtain ⟨X, hX, hXr, hXs⟩ := ((AC.lockSlot_iff.mp hLS).2 l hl).2 hp'
    exact ⟨X, hsubL hX, hXr, hXs⟩
  exact prevSlotLock_comparable_of_writer hv hnc hnet hC hs hy hcall hz hrs hg
    (honestEmitsOnce_of_run hv) hHalf hCH hq hk hqs hj₁ hh₁ hp hc hxx' ⟨R, hRH, hRr⟩ hRef
    (hFk.mono (by omega)) (by omega) (by omega) hFl hDom

/-- **SC2's `htick`**: every next-slot fast lock of a tick's `.attest` state at a tick before
`ts(C.slot)` is root-comparable with the honest proposal `C` (`tickPreLock_comparable`). -/
theorem tickPre_prevSlot_roots_early (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {i j' s : Nat}
    {C : Beacon (Fintype.card V)} (hD : DrainedAt ep r g aR C.slot z)
    {avail : PayloadId → Time → Prop} (hAdm : Relayed r avail)
    (hC : Proposed ep r i C) (hs : C.slot = s + 1) (hij : i = j' + 1)
    (hCH : C ∈ HonestBlocks r) (hcut : HonestCut r (r.2.key C.proposer) i)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i)) (hz : evtTime r i ≤ z) :
    ∀ (v : V) (j : Nat) (t : Time) (pre post : List Duty),
      r.2.events[j]? = some (.tick v t) → r.1.awake v t = true →
      (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ .attest :: post →
      r.2.point.HonestAt v t → t < slotStart r C.slot →
      ∀ l ∈ (Family.tickPre r v j t pre).1.st.node.ac.locks, l.fast = true →
        l.slot + 1 = C.slot → RootsComparable r l.target.root C.root := by
  intro v j t pre post he hw hds hvt hts l hl hlf hls
  have hcmp := tickPreLock_comparable hv hnc hD hAdm hC hs hij hCH hcut hy hz he hw hds hvt hts
    hl hlf hls
  -- the target's block, held by the tick state, is honest
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hjt : r.2.cutTime (j + 1) = t := Family.evtTime_of he
  have hgrow := (Compat.grows_iff.mp (Family.nodeStepOn_tickPost r
    (Compat.grows_step (Family.tickPre r v j t pre).1.st _ (fun _ => True)) v he hw trivial hds
    (Compat.grows_refl _))).2
  have hNC := (Family.nodeStepOn_tickPre r (Compat.grows_step (Reads.atCut r v j) _
    (fun _ => True)) v he hw trivial hds (Compat.grows_refl _)).2.1
  obtain ⟨R, hR, hRr⟩ := (AC.nodeChain_iff.mp hNC).2.2.1 l hl
  have hvj : r.2.point.HonestAt v (r.2.cutTime (j + 1)) := by rw [hjt]; exact hvt
  have hRH := store_subset_honestBlocks hv hjl hvj (hgrow hR)
  have h := rootsComparable_of_nodesComparable hv hnc ⟨C, hCH, rfl⟩ ⟨R, hRH, hRr⟩ hcmp
  rw [rootsComparable_iff] at h ⊢
  exact fun X hX hXr Y hY hYr => (h Y hY hYr X hX hXr).symm

end Consensus.EpbsGoldilocks

end
