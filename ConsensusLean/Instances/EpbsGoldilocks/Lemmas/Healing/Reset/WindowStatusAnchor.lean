module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowPendingAnchor
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.WarmStatusStep
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowConfDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowWarmCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowFastVotes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastLockOrigin
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SuccessorCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

/-! # The status anchor of the retained written locks in a warm window

`StatusAnchorInputIH` over the written locks of the warm floor `s₀ + k` whose effective target is
the raw target, slow only if held. An honest HEAD cast above such a lock `l` records a walk anchor
comparable with `l`'s target. Labels below the cast's batch are clipped by the unlock's half
cover: after the first successor by the preceding committee's honest votes, which extend the
target by the status carry before the cast (`StatusPrior`); at the first successor by the frozen
writer's cover when fast, and through the held source's saved rows when slow. Labels at or above
the batch come from earlier ballots of the cast slot, which extend the target by the status carry,
or from older honest writers, compared through their counted ballot or a same-slot written lock.
Demoted labels among them need no status of their own. A slow written lock that is not held
carries only its confirming regular read, not the saved rows of the slots before its own, so the
first-successor clip asks for held slow sources (`WrittenRetainedHeld`). -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **The retained written locks with held slow sources**: written locks of floor `σ` by `z`
whose effective target is the raw target, slow only if held. -/
abbrev WrittenRetainedHeld (r : (epbsSystem ep V).Run) (σ : Nat) (z : Time) :
    Lock → Nat → Prop :=
  fun l n => WrittenRetained r σ z l n ∧ (l.fast = false → HeldLock r l n)


open Classical in
/-- **The first-successor clip of a held slow lock against its target.** An older label of the
unlock comes from a live caster lock below an earlier cast-slot ballot, which extends the target
(`hcarry`), or from a lock held at the cast's cut, compared with the source through its saved rows
(`heldSlow_comparable_with_prefloor_castLock`). -/
private theorem firstClipTarget_heldSlow {g z : Time} {s₀ : Nat} (hh : HealthyRun r g)
    (hn : NetService r g z) (hg : g ≤ slotStart r s₀) {l : Lock} {n : Nat}
    (hHeld : ∃ v, n ≤ r.2.events.length ∧ r.2.point.HonestAt v (r.2.cutTime n) ∧
      l ∈ (Reads.atCut r v n).node.ac.locks) (hf : l.fast = false) (hwarm : s₀ + ep.k ≤ l.slot)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (has : a.slot = l.slot + 1)
    (hcarry : ∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → RunExtends r l.target b.target)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) {A : State (Fintype.card V)}
    (hA : CastState r (r.2.key a.signer) j q a A)
    (hOrigins : CastLockOrigins r (r.2.key a.signer) j a A)
    (hF : Extends q.frame ⟨q.frame.F.root, .pending⟩ l.target) :
    let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
    ∀ old ∈ (AC.unlock sp A q.frame q.time (AC.views sp A q.frame q.time false)
        (sp.slot q.time - 1)).locks, old.slot < sp.slot q.time - 1 →
      Extends q.frame old.target l.target ∨ Extends q.frame l.target old.target := by
  intro sp old hold hOld
  obtain ⟨v, hnL, hvL, hl⟩ := hHeld
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  have hj := emittedAt_lt_length hv ha
  obtain ⟨-, -, hslot, -, -, hInj, -⟩ := castState_iff.mp hA
  have hRoot : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) q.frame.tree := hInj
  have hqt : evtTime r j = q.time := (head_cast_sends hv hq hqa).2.1
  obtain ⟨q₀, hq₀, hqa₀, hqh₀⟩ := emittedAt_iff.mp ha
  have hHon : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (j + 1)) := by
    change r.2.point.HonestAt _ (evtTime r j)
    rwa [(head_cast_sends hv hq₀ hqa₀).2.1]
  have hTr : ∃ B ∈ q.frame.tree, B.root = l.target.root :=
    root_of_extends ⟨q.frame.F, cast_frame_F_mem r hv hq hqa, rfl⟩ hF
  -- the unlocked label comes from a live caster lock older than the source
  obtain ⟨l₀, hl₀, hs0, -, -, -, hmove⟩ := AC.unlock_locks hold
  obtain ⟨l₁, hl₁, hexp1, hr1, hs1, -, -, -, hpath1⟩ := AC.mem_live hl₀
  have hlt1 : l₁.slot < l.slot := by
    change old.slot < sp.slot q.time - 1 at hOld
    rw [← hslot] at hOld
    omega
  -- run-level facts
  have hsub := store_subset_honestBlocks hv (Nat.succ_le_of_lt hj) hHon
  have toRun {x y : Node} (h : LocalExtends (Reads.atCut r (r.2.key a.signer) (j + 1)) x y) :
      RunExtends r x y :=
    runExtends_of_local hsub (hsub (Goldilocks.Store.cache_invariants _ _ _ _
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key a.signer) (j + 1))).1).1) h
  have hc1 : NodesComparable r l.target l₁.target := by
    rcases (castLockOrigins_iff.mp hOrigins) l₁ hl₁ with ⟨b, i, hi, hb, hbs, hExt⟩ |
      ⟨-, i, p, x, hw, -, -, ⟨L0, hL0, hsL, -, hexpL, hloc⟩ | hij⟩
    · exact nodesComparable_of_common hv hnc (hcarry b i hi hb (by omega)) hExt
    · have hLive : a.slot ≤ L0.expiry := by rw [hexpL, hslot]; exact hexp1
      have hcmp := heldSlow_comparable_with_prefloor_castLock hh hn hg hnL hvL hl hf hwarm ha hjz
        (by omega) hL0 (by omega) hLive
      have h1L := toRun hloc
      rcases nodesComparable_iff.mp hcmp with h | h
      · exact nodesComparable_of_common hv hnc h h1L
      · exact nodesComparable_iff.mpr (Or.inr (runExtends_trans h1L h))
    · -- a lock written in the cast's own event has the cast's slot
      exfalso
      rw [hij] at hw
      obtain ⟨-, -, -, hp, hps, -, hc, -⟩ := writtenBy_iff.mp hw
      have hat := (emittedAt_time hv ha).1
      change 4 * r.1.ΔAC * a.slot ≤ evtTime r j at hat
      have hpt := (tally_frame_retained r.2 hv _ j hj p hp).1
      rcases Compat.confirms_iff.mp hc with ⟨hr, -⟩ | ⟨ho, -⟩
      · obtain ⟨-, -, -, -, C, hC, -⟩ := Family.regular_event hv _ hp hr
        have hpr := (AC.regTally_iff.mp hC).1
        change p.time = 4 * r.1.ΔAC * (p.slot + 1 : Nat) + 2 * r.1.ΔAC at hpr
        have hle : ((p.slot + 1 : Nat) : Int) + 1 ≤ a.slot := by
          have : p.slot + 2 ≤ a.slot := by omega
          exact_mod_cast this
        have hm := mul_le_mul_of_nonneg_left hle (show (0 : Int) ≤ 4 * r.1.ΔAC by positivity)
        rw [mul_add, mul_one] at hm
        change p.time = evtTime r j at hpt
        linarith
      · have hpo := (AC.optTally_iff.mp (Family.optimistic_event hv _ hp ho)).2.1
        change p.time < 4 * r.1.ΔAC * p.slot + 2 * r.1.ΔAC at hpo
        have hle : (p.slot : Int) + 1 ≤ a.slot := by
          exact_mod_cast (show p.slot + 1 ≤ a.slot by omega)
        have hm := mul_le_mul_of_nonneg_left hle (show (0 : Int) ≤ 4 * r.1.ΔAC by positivity)
        rw [mul_add, mul_one] at hm
        change p.time = evtTime r j at hpt
        linarith
  -- into the cast frame
  have hc1' : Extends q.frame l₁.target l.target ∨
      Extends q.frame l.target l₁.target := by
    rcases nodesComparable_iff.mp hc1 with h | h
    · exact Or.inr (runExtends_in_cast hv hnc hq hqa hj hHon h hTr hr1)
    · exact Or.inl (runExtends_in_cast hv hnc hq hqa hj hHon h hr1 hTr)
  have hc0 := comparable_of_extends hRoot hc1'.symm hpath1
  rcases hmove (by rw [← hs0]; exact hOld) with h | ⟨x, hx, -, hx0, -⟩
  · rw [h]; exact Or.inl hF
  · rw [hx]; exact (comparable_of_extends hRoot hc0 hx0).symm


/-- A label of the walk input with a writer in the slot before the cast is comparable with the
source's target: through the writer's earlier counted ballot, which extends the target by the
status carry, or through the same-slot written lock. -/
private theorem retainedTarget_of_olderWriter {g z : Time} {σ n j : Nat}
    (hh : HealthyRun r g) (hn : NetService r g z) (hzH : z ≤ r.2.horizon)
    (hCH : CommitteeHonestHalf r σ) (hσ1 : 1 ≤ σ) (hgσ : g ≤ slotStart r (σ - 1))
    {l old : Lock} (hl : WrittenAny r σ z l n)
    {a : HeadVote (Fintype.card V)} (ha : EmittedAt r a j) (hjz : evtTime r j ≤ z)
    (hla : l.slot < a.slot) (hold : old.slot + 1 = a.slot)
    {i : Nat} {p : Tally (Fintype.card V)} {x : Node}
    (hw : WrittenBy r old (j + 1) (r.2.key a.signer) i p x)
    (hgap : p.kind = .regular → old.slot + 2 ≤ a.slot)
    (hfast : p.kind = .optimistic → old.fast = true)
    (hcarry : ∀ c k, k < j → EmittedAt r c k → l.slot < c.slot → RunExtends r l.target c.target) :
    NodesComparable r l.target old.target := by
  have hv := hh.1.1
  have hnc := hh.1.2
  have hnreg : p.kind ≠ .regular := fun hp => by have := hgap hp; omega
  have hσl := hl.2.1
  have hw' : WrittenAny r σ z old (j + 1) :=
    ⟨⟨_, i, p, x, hw, hfast, fastWriter_iff.mpr fun hp => (hnreg hp).elim⟩,
      by omega, emittedAt_lt_length hv ha, hjz⟩
  have hΔ := r.1.ΔAC_pos
  have hnonneg : (0 : Time) ≤ 4 * r.1.ΔAC := by positivity
  rcases Nat.lt_or_eq_of_le (show l.slot ≤ old.slot by omega) with hs | hs
  · obtain ⟨-, b, k, -, hb, hbs, hExt, -, -⟩ :=
      writtenAny_counted hv hnc hn hzH hh.2.2 hCH hσ1 hgσ hw'
    have hkj : k < j := by
      by_contra! h
      exact (emittedAt_time_lt hv hb ha (by omega)).not_ge
        (cutTime_le hv (by omega) (emittedAt_lt_length hv hb))
    exact nodesComparable_of_common hv hnc (hcarry b k hkj hb (by omega)) hExt
  · have hgσ' : g ≤ slotStart r σ := hgσ.trans
      (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (Nat.sub_le σ 1)) hnonneg)
    have hsz : slotStart r l.slot + 3 * r.1.ΔAC ≤ z := by
      have ht := (emittedAt_time hv ha).1
      have ha' : (a.slot : Int) = (l.slot : Int) + 1 := by omega
      rw [ha', mul_add, mul_one] at ht
      change slotStart r l.slot + 4 * r.1.ΔAC ≤ evtTime r j at ht
      linarith only [ht, hjz, hΔ]
    exact writtenAny_sameSlot_nodes hv hnc hn hzH hCH hgσ' l n old (j + 1) hl hw' hs hsz

open Classical in
/-- **I4 for the retained written locks with held slow sources**: the status anchor under the
joint induction (`StatusAnchorInputIH`) for the written locks of the warm floor `s₀ + k` by
`z = ts(N) + 2Δ` whose effective target is the raw target, slow only if held. -/
theorem statusAnchorInputIH_writtenRetainedHeld {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) :
    StatusAnchorInputIH r (WrittenRetainedHeld r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC))
      (slotStart r N + 2 * r.1.ΔAC) := by
  rw [statusAnchorInputIH_iff]
  intro l n hl hst a j ha hjz hla hab P hP hPr _ hprior _ hSP q hq hqa hTroot aq dq hd
  set z := slotStart r N + 2 * r.1.ΔAC with hzdef
  have hzH : z ≤ r.2.horizon := hb
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  have : Nonempty V := ⟨r.2.key a.signer⟩
  have hnonneg : (0 : Time) ≤ 4 * r.1.ΔAC := by positivity
  have hlW : WrittenAny r (s₀ + ep.k) z l n := (writtenRetained_iff.mp hl.1).1
  -- the floor is after GST
  have hs₀ : 1 ≤ s₀ := by
    by_contra h0
    have : s₀ = 0 := by omega
    subst this
    simp only [slotStart, Nat.cast_zero, mul_zero] at hg
    have := le_max_right g 0
    linarith
  have hσ1 : 1 ≤ s₀ + ep.k := by omega
  have hgσ1 : g ≤ slotStart r (s₀ + ep.k - 1) := by
    have h1 : slotStart r (s₀ - 1) + 4 * r.1.ΔAC = slotStart r s₀ := by
      simp only [slotStart]; push_cast [Nat.cast_sub hs₀]; ring
    have h2 : slotStart r (s₀ - 1) ≤ slotStart r (s₀ + ep.k - 1) :=
      mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (by omega)) hnonneg
    have := le_max_left g 0
    linarith
  have hgσ : g ≤ slotStart r (s₀ + ep.k) := hgσ1.trans
    (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (Nat.sub_le _ 1)) hnonneg)
  have hg0 : g ≤ slotStart r s₀ := by
    have := le_max_left g 0; linarith
  have hCH : CommitteeHonestHalf r (s₀ + ep.k) := committeeHonestHalf_of_healthy_gst hv hh.2.2 hgσ
  have hσl := hlW.2.1
  have hj := emittedAt_lt_length hv ha
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  -- the status carry before the cast puts the target below the earlier ballots above it
  have hcarry : ∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot →
      RunExtends r l.target b.target := fun b j' hj' hb hbs =>
    statusPrior_iff.mp hSP l n hl hst b j' hj' hb
      ((hmono (j' + 1) (j + 1) (by omega) hj).trans hjz) hbs (hprior b j' hj' hb hbs)
  -- the caster and its cast state with lock origins
  have hqt : evtTime r j = q.time := (head_cast_sends hv hq hqa).2.1
  obtain ⟨q₀, hq₀, hqa₀, hqh₀⟩ := emittedAt_iff.mp ha
  have hHon : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (j + 1)) := by
    change r.2.point.HonestAt _ (evtTime r j)
    rwa [(head_cast_sends hv hq₀ hqa₀).2.1]
  have hqh : r.2.point.HonestAt (r.2.key a.signer) q.time := by rw [← hqt]; exact hHon
  have hjz' : evtTime r j ≤ z := hjz
  have hhalf := committeeHonestHalf_iff.mp hCH a.slot (by omega)
    ((emittedAt_time hv ha).1.trans (hjz.trans hzH))
  obtain ⟨A, hA, hOrigins⟩ := castState_lock_origins hv hq hqa hHon hhalf
  obtain ⟨-, -, hslot, -, -, hInj, hWI, -⟩ := castState_iff.mp hA
  have hRoot : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) q.frame.tree := hInj
  obtain ⟨-, -, -, -, -, -, -, hAnch⟩ := castFrame_facts hv hq hqa
  have hF : Extends q.frame ⟨q.frame.F.root, .pending⟩ l.target := hAnch _ hTroot
  obtain ⟨B, hB, hBr⟩ := hTroot
  have hcmp : Extends q.frame aq l.target ∨ Extends q.frame l.target aq := by
    refine walk_anchor_comparable_of_clipping hWI hRoot hd hF ?_ ?_
    · -- older labels: clipping
      intro old hold hOld
      rcases Nat.lt_or_ge (l.slot + 1) a.slot with hs | hs
      · exact later_unlock_comparable hh hnet hzH hCH hgσ hσl ha hjz hs hq hqa hqh hA hP hPr hB
          (hBr.trans hPr.symm) hF (fun c i hi hc hcs => ⟨hprior c i hi hc hcs,
            hcarry c i hi hc hcs⟩) old hold hOld
      have has : a.slot = l.slot + 1 := by omega
      cases hfast : l.fast with
      | false =>
        exact firstClipTarget_heldSlow hh hnet hg0 (heldLock_iff.mp (hl.2 hfast)) hfast hσl ha hjz
          has hcarry hq hqa hA hOrigins hF old hold hOld
      | true =>
        obtain ⟨⟨v, k, p, x, hW, -, hFW⟩, -, hnl, hnz⟩ := hlW
        have hWL : WrittenLock r (s₀ + ep.k) z l n := ⟨⟨v, k, p, x, hW, hFW⟩, hfast, hσl, hnl, hnz⟩
        exact writtenFast_first_unlock_comparable hh hnet hzH hCH hgσ hWL ha hjz has hq hqa hqh hA
          hP hPr hB (hBr.trans hPr.symm) hF old hold hOld
    · -- retained labels: origins
      intro old hold hkeep _ hOldRoot
      rw [← hslot] at hkeep
      have hc : NodesComparable r l.target old.target := by
        rcases (castLockOrigins_iff.mp hOrigins) old hold with ⟨b, i, hi, hb, hbs, hExt⟩ |
          ⟨hs, i, p, x, hw, hgap, hfast, -⟩
        · exact nodesComparable_of_common hv hnc (hcarry b i hi hb (by omega)) hExt
        · exact retainedTarget_of_olderWriter hh hnet hzH hCH hσ1 hgσ1 hlW
            ha hjz' hla (by omega) hw hgap hfast hcarry
      rcases nodesComparable_iff.mp hc with h | h
      · exact Or.inr (runExtends_in_cast hv hnc hq hqa hj hHon h ⟨B, hB, hBr⟩ hOldRoot)
      · exact Or.inl (runExtends_in_cast hv hnc hq hqa hj hHon h hOldRoot ⟨B, hB, hBr⟩)
  rcases hcmp with h | h
  · exact ⟨l.target, h, Or.inl .refl⟩
  · exact ⟨aq, .refl, Or.inr h⟩

end Consensus.EpbsGoldilocks

end
