module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerSeats
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusWriters
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastLockOrigin
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FirstTransfer
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarryLater
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusChoice
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.OldOrigin
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Slow ballot carry reaches the honest proposal

The horizon-honest seats of the previous slot supply the proposer cover. Beacon carry suffices
for a PENDING source; FULL and EMPTY sources also use status carry. The shared cover lemma
transports the paths into the proposal frame and handles the proposer's recent locks.
-/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- The honest proposal extends the finalized beacon of its pre-event store. In particular,
a source already carried into finality need not still be in the proposer's erased frame. -/
theorem finalized_runExtends_proposal (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {i : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hpos : 0 < C.slot) (hCH : C ∈ HonestBlocks r)
    (hcut : HonestCut r (r.2.key C.proposer) i) :
    RunExtends r ⟨(Reads.atCut r (r.2.key C.proposer) i).node.fg.F.root, .pending⟩
      ⟨C.root, .pending⟩ := by
  let t := slotStart r C.slot
  let L := proposalRead ep r i (r.2.key C.proposer) t
  let st := (Reads.atCut r (r.2.key C.proposer) i).node.fg
  have hfg : L.node.fg = st := by
    have h := proposalRead_fg_eq_atCut r (r.2.key C.proposer) i (C.slot - 1)
    rw [show C.slot - 1 + 1 = C.slot by omega] at h
    exact h
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  have hΦ : Φ = eraseFrame st.toFrame := by
    change eraseFrame L.node.fg.toFrame = _
    rw [hfg]
  obtain ⟨hr, hb, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key C.proposer) i)
  have hF : Φ.F ∈ Φ.tree := hΦ ▸ AC.erase_F_mem hr
  have hFr : Φ.F.root = st.F.root := by rw [hΦ]; rfl
  let w := (AC.walk (Family.params L) (eraseState L.node.ac) Φ t true).2.1
  have hw : ∃ B ∈ Φ.tree, B.root = w.root := walk_root_mem _ _ _ hF true
  apply proposed_runExtends_of_walk hv hnc hC hpos hCH hcut ⟨Φ.F, hF, hFr⟩
  change Extends Φ ⟨st.F.root, .pending⟩ w
  rw [← hFr, hΦ] at ⊢
  exact AC.erase_anchored hb w (hΦ ▸ hw)

/-- An older slow lock in the cast input is below an indexed slow source before the cast slot
opens. The slot label survives lock movement, but the lock itself need not be unchanged. -/
theorem olderSlowCastLock_source (hv : (epbsSystem ep V).Valid r)
    {v : V} {j σ : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hy : r.2.point.HonestAt v (r.2.cutTime (j + 1))) {l : Lock}
    (hs : l.slot < a.slot) (hf : l.fast = false) (hσ : σ ≤ l.slot)
    (hOrigin :
      (∃ l₀ ∈ (Reads.atCut r v j).node.ac.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧
        l₀.expiry = l.expiry ∧ LocalExtends (Reads.atCut r v (j + 1)) l.target l₀.target) ∨
      ∃ p ∈ Reads.talliesAt r v j, p.slot = l.slot ∧
        ∃ x, Compat.Confirms (Family.params (Reads.atCut r v j)) p x) :
    ∃ k ≤ j, r.2.cutTime k < slotStart r a.slot ∧
      ∃ L, SourceLock r σ L k ∧ L.slot = l.slot ∧ L.fast = false ∧
        RunExtends r l.target L.target := by
  obtain ⟨e, he, -⟩ := cast_event r hv hq ha
  have hj := (List.getElem?_eq_some_iff.mp he).1
  have hj' := Nat.succ_le_of_lt hj
  obtain ⟨k, hk, hkt, L, hL, hLs, hLf, hPath, -⟩ :=
    older_cast_lock_at_early_cut hv hq ha hs hOrigin
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
    k (j + 1) (hk.trans (Nat.le_succ j)) hj'
  have hyk : r.2.point.HonestAt v (r.2.cutTime k) :=
    fun h => hy (r.2.point.faultyAt_mono hmono h)
  have hSub := store_subset_honestBlocks hv hj' hy
  have hF := (Goldilocks.Store.cache_invariants _ _ _ _
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v (j + 1))).1).1
  refine ⟨k, hk, hkt, L, sourceLock_iff.mpr (Or.inr ⟨hk.trans hj.le, v, hyk, hL, ?_⟩),
    hLs, hLf.trans hf, runExtends_of_local hSub (hSub hF) hPath⟩
  exact hLs ▸ hσ

/-- A slow source's regular writer supplies the first-successor status read. The cut carrying
the source bounds the writer's cut, so both lie within the same horizon. -/
theorem slowFirstRead_of_sourceLocks (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {σ : Nat} {z : Time} {Q : Lock → Nat → Prop}
    (hQ : ∀ l n, Q l n → SourceLock r σ l n ∧ r.2.cutTime n ≤ z) : SlowFirstRead r Q z := by
  rw [slowFirstRead_iff]
  intro l n hl hf _ c j _ _ _ _ q _ _
  obtain ⟨hSrc, hnz⟩ := hQ l n hl
  obtain ⟨w, i, R, x, hiz, hRead, hPath⟩ := slowSource_regularRead_by hv hSrc hnz hf
  obtain ⟨X, hX, hXr, -⟩ := regularRead_beacon hv hnc hRead
  obtain ⟨hi, hw, -⟩ := regularRead_iff.mp hRead
  exact ⟨w, i, R, x, X, hRead, hiz, hPath, store_subset_honestBlocks hv hi hw hX, hXr⟩

/-- High-source status carry, including slow sources, in a drained admissible run. The same
service window supplies counted provenance and same-slot comparison; the writing reads supply
both first-successor covers. The induction still needs a source family closed at casts and for
high attestations, and the caster's domain and finalized-line facts. -/
theorem highSource_statusCarry_of_drained (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) [Nonempty V] {g aR z : Time} {u σ : Nat}
    (hd : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Admissible ep r avail)
    {Q : Lock → Nat → Prop} (hQ : ∀ l n, Q l n → HighSourceLock r σ (resetHeight r g) l n)
    (hCut : StatusCutSource r Q) (hAtt : AttSourcedByLock r Q (resetHeight r g))
    (hH : 1 ≤ resetHeight r g)
    (hWindow : ∀ l n, Q l n → n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z ∧
      4 * r.1.ΔAC * l.slot + 3 * r.1.ΔAC ≤ z)
    (hσ : (aR / (4 * r.1.ΔAC)).toNat + ep.k + 5 ≤ σ) (hDom : StatusDomainInput r Q z)
    (hFB : ∀ l n, Q l n → ∀ v j s, l.slot ≤ s → r.2.point.HonestAt v (r.2.cutTime (j + 1)) →
      ∀ a i, EmittedAt r a i → a.slot = s → ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (j + 1)).node.fg.F B) :
    ∀ l n, Q l n → l.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
      r.2.cutTime (j + 1) ≤ z → l.slot < c.slot →
      BallotAbove r l.target.root c → RunExtends r l.target c.target := by
  have hSrc l n (hl : Q l n) := (highSourceLock_iff.mp (hQ l n hl)).1
  have hHigh l n (hl : Q l n) := (highSourceLock_iff.mp (hQ l n hl)).2
  have hFloor l n (hl : Q l n) := (hSrc l n hl).slot_ge
  let d : Time := 4 * r.1.ΔAC
  let σg := (g / d).toNat + 3
  have hdpos : 0 < d := Int.mul_pos (by decide) r.1.ΔAC_pos
  have hreset : d * (σg : Int) ≤ aR := (resetCut_eq g).symm.trans_le
    (resetCut_lt_of_isReset hd.2.2.2.1.2.1).le
  have hfloor : σg ≤ (aR / d).toNat := by
    have h := (Int.le_ediv_iff_mul_le hdpos).2 (mul_comm d (σg : Int) ▸ hreset)
    exact_mod_cast Int.toNat_le_toNat h
  change (aR / d).toNat + ep.k + 5 ≤ σ at hσ
  have hσg : σg ≤ σ - 1 := by omega
  have hgg := g_le_floor g d hdpos
  have hGst (s : Nat) (hs : σ - 1 ≤ s) : g ≤ slotStart r s :=
    hgg.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hσg.trans hs) hdpos.le)
  have hgσ := hGst σ (by omega)
  have hF := committeeHonestHalf_of_healthy_gst hv hd.2.2.1 hgσ
  have hNet := hd.2.2.2.1.1
  have hCount : RefinedCountedBefore r Q := refinedCountedBefore_iff.mpr fun l n hl => by
    by_cases hf : l.fast = true
    · exact refinedCountedBefore_iff.mp (refinedCountedBefore_of_run hv hF) l n
        ((hSrc l n hl).joint_of_fast hf)
    rcases sourceLock_iff.mp (hSrc l n hl) with hjoint | ⟨hn, w, hw, hHeld, hls⟩
    · exact refinedCountedBefore_iff.mp (refinedCountedBefore_of_run hv hF) l n hjoint
    obtain ⟨R, hR, hRr⟩ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w n)).2.2.1 l hHeld
    obtain ⟨v, j, q, x, hjn, hRead, hPath⟩ := slowSource_regularRead hv (hSrc l n hl)
      (Bool.eq_false_iff.mpr hf)
    have hRegular := regularCounted_iff.mp (regularCounted_of_drained hv hnc hd)
    obtain ⟨b, i, hij, -, hb, hbs, hExt⟩ := hRegular
      v j q l.slot x hRead (by omega) (hGst (l.slot - 1) (by omega)) (hWindow l n hl).2.2
      (hFB l n hl v j l.slot le_rfl (regularRead_iff.mp hRead).2.1)
    obtain ⟨hj, hvj, hq, -⟩ := regularRead_iff.mp hRead
    exact ⟨⟨R, store_subset_honestBlocks hv hn hw hR, hRr⟩, b, i, by omega, hb, hbs,
      runExtends_trans hPath (runExtends_of_tally hv hj hvj hq hExt)⟩
  have hSame : RefinedSameSlot r Q := refinedSameSlot_iff.mpr fun l n l' n' hl hl' hs =>
    sourceLocks_sameSlot hv hnc (regularRelayed_of_netService hv hNet)
      (optimisticRelayed_of_netService hv hNet) hF (honestEmitsOnce_of_run hv) hgσ
      l n l' n' (hSrc l n hl) (hSrc l' n' hl') hs (hWindow l n hl).2.2
  have hFastCarry := highCarry_of_drained hv hnc hd
    (committeeHonestHalf_of_healthy_gst hv hd.2.2.1 hgg)
    (jointCarryStep_of_rowSources hv hnc (g := g)
      (fun _ _ _ hDrain _ => castRowSources_of_drained hv hnc hDrain))
  have hBA l n (hl : Q l n) (hnz : r.2.cutTime n ≤ z) := by
    by_cases hf : l.fast = true
    · have hJ : JointLock r σg l n := by
        rcases jointLock_iff.mp ((hSrc l n hl).joint_of_fast hf) with hc | hTick
        · obtain ⟨hn, v, hv, hl, hf, hs⟩ := honestFastLock_iff.mp hc
          exact jointLock_iff.mpr (Or.inl (honestFastLock_iff.mpr ⟨hn, v, hv, hl, hf, by omega⟩))
        · obtain ⟨v, j, t, pre, post, hn, he, hw, hds, hh, hl, hf, hs⟩ := hTick
          exact jointLock_iff.mpr (Or.inr
            ⟨v, j, t, pre, post, hn, he, hw, hds, hh, hl, hf, by omega⟩)
      exact hFastCarry l n (highLock_iff.mpr ⟨hJ, hHigh l n hl⟩) (hWindow l n hl).1 hnz
    · exact ballotAbove_of_slow hv hnc hd hσ (hSrc l n hl) hnz (Bool.eq_false_iff.mpr hf)
  exact statusCarry_all_of_drained_writers hv hnc hd hAdm hCount hSame hCut hgσ hFloor hAtt hHigh
    hH hDom (slowFirstRead_of_sourceLocks hv hnc fun l n hl => ⟨hSrc l n hl, (hWindow l n hl).2.1⟩)
    (fun l n hl hf => by
      obtain ⟨v, j, q, x, hW, -, hFast⟩ := jointLock_writer_fast hv ((hSrc l n hl).joint_of_fast hf)
      exact ⟨v, j, q, x, hW, hFast⟩)
    (fun l n hl => hGst l.slot (by have := hFloor l n hl; omega))
    (fun l n hl => ⟨(hWindow l n hl).1, (hWindow l n hl).2.1⟩)
    hBA (fun l n hl v j s hs => hFB l n hl v j s hs.le)

/-- A slow source is below the honest proposal if finality already carries it, or if its target
has viable support in the proposer frame. Only high resolved sources need external status carry. -/
theorem slowLock_runExtends_proposal_of_ballotCarry
    (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {i : Nat} {C : Beacon (Fintype.card V)} (hHonestProposal : HonestProposal r i C)
    {g aR z : Time} {u σ m : Nat} {l : Lock}
    (hd : DrainedAt ep r g aR u z) (hl : SourceLock r σ l m)
    (hm : r.2.cutTime m ≤ z) (hf : l.fast = false)
    (hσ : (aR / (4 * r.1.ΔAC)).toNat + ep.k + 5 ≤ σ) (hgap : l.slot + 2 ≤ C.slot)
    {avail : PayloadId → Time → Prop} (hAdm : Admissible ep r avail)
    (hStatusCarry : HighAt r (resetHeight r g) l.target.root → l.target.status ≠ .pending →
      ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → l.slot < b.slot →
        BallotAbove r l.target.root b → RunExtends r l.target b.target)
    (hz : evtTime r i ≤ z) :
    let t : Time := slotStart r C.slot
    let L := proposalRead ep r i (r.2.key C.proposer) t
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    (RunExtends r l.target ⟨(Reads.atCut r (r.2.key C.proposer) i).node.fg.F.root, .pending⟩ ∨
      ∃ B ∈ Φ.viableTree Φ.tree, B.root = l.target.root ∧
        (l.target.status ≠ .pending → B ∈ Φ.viableHeads ∨
          ∃ D ∈ Φ.viableTree Φ.tree, ChildBinds B D l.target.status)) →
    RunExtends r l.target ⟨C.root, .pending⟩ := by
  intro t L Φ hLine
  have hpos : 0 < C.slot := by omega
  have hC := hHonestProposal.1
  have hCH := honestProposal_mem_honestBlocks hv hnc hHonestProposal hpos
  have hPrev : C.slot = C.slot - 1 + 1 := by omega
  have htime : evtTime r i = t := Proposed.evtTime_eq_slotStart hC
  have hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i) := by
    intro h
    exact hHonestProposal.2 (r.2.point.faultyAt_mono
      (htime.trans_le (le_add_of_nonneg_right r.1.ΔAC_pos.le)) h)
  have hi := (List.getElem?_eq_some_iff.mp hC.1).1
  have hti : r.2.cutTime (i + 1) = evtTime r i := by
    rw [Family.evtTime_of hC.1]
    simp only [Model.Run.cutTime, hC.1]
  have hcut : HonestCut r (r.2.key C.proposer) i :=
    ⟨hi.le, fun h => hy (r.2.point.faultyAt_mono (hti ▸
      ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
        i (i + 1) (Nat.le_succ i) hi) h)⟩
  rcases hLine with hFinalized | ⟨B, hViable, hBr, hTop⟩
  · exact runExtends_trans hFinalized (finalized_runExtends_proposal hv hnc hC hpos hCH hcut)
  have hB := hViable.1
  have hΔ := r.1.ΔAC_pos
  have hstep : t = slotStart r (C.slot - 1) + 4 * r.1.ΔAC := by
    change (4 * r.1.ΔAC * C.slot : Time) = _
    nth_rw 1 [hPrev]
    simp only [slotStart, Nat.cast_add, Nat.cast_one]
    ring
  have hg : g ≤ slotStart r (C.slot - 2) :=
    (slowSource_window_after_gst hd hσ hl (q := C.slot - 2) (by
      have := ep.two_le_k
      omega)).2
  have hg' : g ≤ slotStart r (C.slot - 1) := hg.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast (show C.slot - 2 ≤ C.slot - 1 by omega))
      (by linarith))
  let _ : Nonempty V := ⟨r.2.key C.proposer⟩
  have hFault := committeeHonestHalf_of_healthy_gst hv hd.2.2.1 hg'
  have hDeadline : slotStart r (C.slot - 1) + 3 * r.1.ΔAC ≤ z := by
    rw [htime] at hz
    linarith
  have hCast := honest_seat_casts hv hd.2.2.2.2.2 hd.2.2.1.2.1.2 (C.slot - 1)
    (by omega) (by rwa [show C.slot - 1 - 1 = C.slot - 2 by omega]) hDeadline
  have hAboveRun : ∀ b j, EmittedAt r b j → C.slot - 1 ≤ b.slot →
      r.2.cutTime (j + 1) ≤ t → RunExtends r l.target b.target := by
    intro b j he hbslot hjt
    have hs : l.slot < b.slot := by omega
    have hj := hjt.trans (htime ▸ hz)
    have hAbove := ballotAbove_of_slow hv hnc hd hσ hl hm hf b j he hj hs
    by_cases hp : l.target.status = .pending
    · obtain ⟨R, hR, hRr, T, -, hTr, hRT⟩ := ballotAbove_iff.mp hAbove
      have hx : l.target = ⟨R.root, .pending⟩ := by rw [hRr, ← hp]
      have ht : b.target = ⟨T.root, b.target.status⟩ := by rw [hTr]
      rw [hx, ht]
      exact runExtends_pending_of_anc (honestChildBinds hv hnc) hR hRT b.target.status
    · by_cases hHigh : HighAt r (resetHeight r g) l.target.root
      · exact hStatusCarry hHigh hp b j he hj hs hAbove
      · exact slowStatus_of_not_high hv hnc hd hσ hl hm hf hHigh b j he hj hs
  have hfg : L.node.fg = (Reads.atCut r (r.2.key C.proposer) i).node.fg := by
    dsimp only [L, t]
    have h := proposalRead_fg_eq_atCut r (r.2.key C.proposer) i (C.slot - 1)
    rw [← hPrev] at h
    exact h
  obtain ⟨D, hD, hDB⟩ := hB
  have hDH : D ∈ HonestBlocks r := by
    apply store_subset_honestBlocks hv hcut.1 hcut.2
    rw [← hfg]
    exact hD.1
  have hDr : D.root = l.target.root := (congrArg Goldilocks.Block.root hDB).trans hBr
  have hHor := (hv.in_horizon _ (List.mem_of_getElem? hC.1)).2
  change t ≤ r.2.horizon at hHor
  have hPrevHor : slotStart r (C.slot - 1) ≤ r.2.horizon := by linarith
  obtain ⟨seat, hseat, hHonest⟩ := exists_honest_seat hv hFault le_rfl hPrevHor Fintype.card_pos
  obtain ⟨b, j, he, -, hbslot⟩ := hCast seat hseat hHonest
  have hbt : r.2.cutTime (j + 1) ≤ t := by
    have ht := (emittedAt_time hv he).2
    rw [hbslot] at ht
    change r.2.cutTime (j + 1) ≤ slotStart r (C.slot - 1) + r.1.ΔAC at ht
    linarith
  have hPathRun := hAboveRun b j he hbslot.ge hbt
  have hCall := Family.tick_isCall hv hC.1
  have hDom := proposerDomain_of_viable hv hnc hAdm.2.2.1 hAdm.2.2.2 hd.2.2.2.1.1 hd.2.2.1
    hC hpos hy hCall hz hg' he hbslot hPathRun hViable hBr.symm hTop
  obtain ⟨F, -, hPath⟩ := runExtends_iff.mp hPathRun
  have hinj := (heldBlocks_coherent hv hnc).1.mono (honestBlocks_subset_held (r := r))
  have hFD : Goldilocks.Anc (HonestBlocks r)
      (Reads.atCut r (r.2.key C.proposer) i).node.fg.F D := by
    have h := hD.2
    change L.node.fg.Anc L.node.fg.F D at h
    rw [hfg] at h
    exact h.mono (store_subset_honestBlocks hv hcut.1 hcut.2)
  have hFB : ∀ a k, EmittedAt r a k → a.slot = C.slot - 1 → ∀ T ∈ HonestBlocks r,
      T.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F T := by
    intro a k ha hs T hT hTr
    have hkt := (emittedAt_time hv ha).2
    rw [hs] at hkt
    change r.2.cutTime (k + 1) ≤ slotStart r (C.slot - 1) + r.1.ΔAC at hkt
    obtain ⟨G, -, hDT⟩ := runExtends_iff.mp (hAboveRun a k ha hs.ge (by linarith))
    rw [show l.target = ⟨D.root, l.target.status⟩ by rw [hDr]] at hDT
    obtain ⟨T', hT', hT'r, hDT'⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G, ∅⟩) hinj hDH hDT
    obtain rfl : T' = T := hinj hT' hT (hT'r.trans hTr.symm)
    exact hFD.trans hDT'
  have hShape := honestTargetSlot_iff.mp (honestTargetSlot_of_run hv hnc) b j he
  have hAge : D.slot ≤ C.slot - 1 ∧ (l.target.status ≠ .pending → D.slot < C.slot - 1) := by
    rcases root_or_slot_lt hinj hPath (Φ := ⟨HonestBlocks r, F, ∅⟩) hDH hDr with
      ⟨hr, hp | heq⟩ | ⟨T, hT, hTr, hlt⟩
    · obtain ⟨h₁, -⟩ := hShape D hDH (hDr.trans hr.symm)
      exact ⟨hbslot ▸ h₁, fun hn => (hn hp).elim⟩
    · obtain ⟨h₁, h₂⟩ := hShape D hDH (hDr.trans hr.symm)
      refine ⟨hbslot ▸ h₁, fun hn => lt_of_le_of_ne (hbslot ▸ h₁) fun h => ?_⟩
      exact hn (heq ▸ h₂ (h.trans hbslot.symm))
    · have hlt' := hlt.trans_le (hShape T hT hTr).1
      exact ⟨hbslot ▸ hlt'.le, fun _ => hbslot ▸ hlt'⟩
  have hslot := congrArg Goldilocks.Block.slot hDB
  change D.slot = B.slot at hslot
  have hTarget : ∃ B ∈ Φ.tree, B.root = l.target.root ∧ B.slot < C.slot ∧
      (l.target.status ≠ .pending → B.slot + 1 < C.slot) := by
    refine ⟨B, ⟨D, hD, hDB⟩, hBr, ?_, ?_⟩
    · have := hAge.1
      omega
    · intro h
      have := hAge.2 h
      omega
  have hrs := restarts_le_of_healthy hv hd.2.2.1 (s := C.slot - 1) hg' (r.2.key C.proposer) i
  exact runExtends_of_proposerStatusCover hv hnc hC hpos hCH hcut
    (proposerStatusCover_of_casts hv hnc hd.2.2.2.1.1 hC hPrev hy hCall
      hz hrs hg' hFault hCast (fun a k ha hs _ => hFB a k ha hs)
      (fun b j he _ _ => honestTargetSlot_iff.mp (honestTargetSlot_of_run hv hnc) b j he)
      hTarget hAboveRun hDom)

end Consensus.EpbsGoldilocks

end
