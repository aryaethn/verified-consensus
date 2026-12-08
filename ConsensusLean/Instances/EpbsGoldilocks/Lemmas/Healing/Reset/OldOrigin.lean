module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Laws

public section

/-! # The old reset origin below the unanimous opening

The entry named by a reset signature before a post-drain opening is below the opening, and the
opening carries its height in every honest store (stock
`Goldilocks/Lemmas/Growing/Obligations/Healthy/OperationalReports.lean:85`,
`old_origin_below_unanimous_at`). The signature is sourced by a high joint lock of slot at most
the signature's slot; an honest seat of the opening's committee casts a HEAD of the opening slot
by the vote deadline, which the joint carry puts above the lock, and unanimity names the
opening. -/

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Goldilocks

/-- **A high signature is sourced by a high joint lock of slot at most its own slot**
(the slot argument of Joint's `highSeed_of_drained_le`, for an arbitrary signature). -/
theorem highLock_of_signAt (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    {x : V} {k : Nat} {att : FG.Att (Fintype.card V)} (hs : SignAt r x k att)
    (hx : r.2.point.HonestAt x (max (resetCut r g) (evtTime r k)))
    (hH : resetHeight r g < att.h) :
    ∃ l, HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l (k + 1) ∧
      l.slot ≤ (evtTime r k / (4 * r.1.ΔAC)).toNat ∧
      ∃ T ∈ FGProjection.RunCuts.HeldBlocks r, T.root = att.T ∧
        ∃ L ∈ FGProjection.RunCuts.HeldBlocks r, L.root = l.target.root ∧
          Goldilocks.Anc (FGProjection.RunCuts.HeldBlocks r) T L := by
  obtain ⟨t, o, hsend, ho, hm⟩ := signAt_released hs
  have hkt {t' : Time} (he : r.2.events[k]? = some (.tick x t')) : evtTime r k = t' := by
    change r.2.cutTime (k + 1) = t'
    simp only [Model.Run.cutTime, he]; rfl
  obtain ⟨pre, post, hds, he, hw, l, hl, hQ, hT⟩ :=
    highLock_of_release hv hnc (highSourceFloor_of hv hnc hD hF) hsend ho hm hH
      fun he => hkt he ▸ hx
  refine ⟨l, hQ, ?_, hT⟩
  have hta : t = evtTime r k := (hkt he).symm
  have hjl : k < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hev : r.2.events[k] = .tick x t :=
    Option.some.inj ((List.getElem?_eq_getElem hjl).symm.trans he)
  have h0 : 0 ≤ t := by
    have h := (show r.2.ExecutionValid from hv).in_horizon _ (List.getElem_mem hjl)
    rw [hev] at h
    exact h.1
  have hd : (0 : Int) < 4 * r.1.ΔAC := Int.mul_pos (by decide) r.1.ΔAC_pos
  have hts : t < 4 * r.1.ΔAC * ((evtTime r k / (4 * r.1.ΔAC)).toNat + 1 : Nat) := by
    have h1 := Int.lt_ediv_add_one_mul_self (evtTime r k) hd
    have h2 := Int.toNat_of_nonneg (Int.ediv_nonneg (hta ▸ h0) hd.le)
    push_cast
    rw [h2, hta]
    linarith
  have hT' : ∀ j < k, ∀ e, r.2.events[j]? = some e → e.node = x → e.phase ≠ 0 →
      e.time < 4 * r.1.ΔAC * ((evtTime r k / (4 * r.1.ΔAC)).toNat + 1 : Nat) := by
    intro j hj e hje _ _
    have hv' : r.2.ExecutionValid := hv
    have hjl' : j < r.2.events.length := hj.trans hjl
    have hk := List.pairwise_iff_getElem.mp hv'.sorted j k hjl' hjl hj
    rw [Option.some.inj ((List.getElem?_eq_getElem hjl').symm.trans hje), hev] at hk
    rcases hk with hlt | ⟨heq, -⟩
    · exact lt_trans hlt hts
    · exact heq ▸ hts
  have hLS := (Family.nodeStepOn_tickPre r (Family.lockSlot_lift _ _).toStep x he hw hts hds
    (Family.lockSlot_atCut r hv x hjl.le _ hT')).1
  exact ((AC.lockSlot_iff.mp hLS).2 l hl).1

/-- **An honest seat casts its HEAD by the vote deadline** (Joint's `honest_seat_casts`, with only
the deadline `ts s + Δ` inside the horizon, and the emission event bounded by it). -/
theorem honest_seat_casts_by (hv : (epbsSystem ep V).Valid r) {g : Time}
    (hawake : ∀ v t, max g 0 ≤ t → t ≤ r.2.horizon → r.2.point.HonestAt v t →
      r.1.awake v t = true)
    {s : Nat} (hs1 : 1 ≤ s) (hg : g ≤ 4 * r.1.ΔAC * (s - 1 : Nat))
    (hTH : 4 * r.1.ΔAC * s + r.1.ΔAC ≤ r.2.horizon) {k : Fin (Fintype.card V)}
    (hk : k ∈ r.2.sel (.c1 s)) (hon : r.2.point.HonestAt (r.2.key k) r.2.horizon) :
    ∃ a j, EmittedAt r a j ∧ a.signer = k ∧ a.slot = s ∧
      r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * s + r.1.ΔAC := by
  have hv' : r.2.ExecutionValid := hv
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  set v := r.2.key k with hvdef
  have hkv : r.2.ownKey v = k := r.2.key.symm_apply_apply k
  have hs' : ((s - 1 : Nat) : Int) = (s : Int) - 1 := by omega
  have hmono : ∀ t, t ≤ r.2.horizon → r.2.point.HonestAt v t :=
    fun t ht hf => hon (r.2.point.faultyAt_mono ht hf)
  have h0 : (0 : Time) ≤ 4 * r.1.ΔAC * ((s : Int) - 1) := by
    have : (0 : Int) ≤ (s : Int) - 1 := by omega
    positivity
  set T : Time := 4 * r.1.ΔAC * s + r.1.ΔAC with hTdef
  have hgT : max g 0 ≤ T := by
    rw [hs'] at hg
    refine max_le ?_ ?_ <;> rw [hTdef] <;> nlinarith
  have hwT := hawake v T hgT hTH (hmono T hTH)
  have hmem := hv'.tick_total v T (by rw [hTdef]; positivity) hTH (hmono T hTH) hwT
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
  have hB : ∀ (j : Nat) (t : Time), r.2.events[j]? = some (Model.Event.restart v t) →
      (t : WithBot Time) ≤ ((max g 0 : Time) : WithBot Time) := by
    intro j t he
    have hm := List.mem_of_getElem? he
    obtain ⟨-, haw, hasl⟩ := hv'.restart_at_wake v t hm
    have htH : t ≤ r.2.horizon := (hv'.in_horizon _ hm).2
    refine WithBot.coe_le_coe.mpr ?_
    by_contra hlt
    push Not at hlt
    have h1 : max g 0 ≤ t - 1 := Int.le_sub_one_iff.mpr hlt
    have h2 : t - 1 ≤ r.2.horizon := by linarith
    have := hawake v (t - 1) h1 h2 (hmono _ h2)
    rw [hasl] at this
    cases this
  obtain ⟨-, -, -, hrt⟩ := Compat.castReady_iff.mp (castReady_atCut hv v _ hB i)
  obtain ⟨a, j, hji, ha, hsg, has⟩ := seat_casts_by_deadline hv hi (hkv ▸ hk)
    (hrt.trans (WithBot.coe_le_coe.mpr (max_le (by rw [hs'] at hg; exact hg) h0)))
    (hmono T hTH)
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hi).1
  have hcut : r.2.cutTime (i + 1) = T := by simp only [Model.Run.cutTime, hi]; rfl
  refine ⟨a, j, ha, hsg.trans hkv, has, ?_⟩
  rw [← hcut]
  exact ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
    (j + 1) (i + 1) (by omega) hil

open Classical in
/-- An honest-majority committee has a horizon-honest seat. -/
theorem exists_honest_seat (hv : (epbsSystem ep V).Valid r) {σ s : Nat}
    (hF : CommitteeHonestHalf r σ) (hs : σ ≤ s) (hsh : 4 * r.1.ΔAC * s ≤ r.2.horizon)
    (hn : 0 < Fintype.card V) :
    ∃ k ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key k) r.2.horizon := by
  have hM := committeeHonestHalf_iff.mp hF s hs hsh
  have hcard : (r.2.sel (.c1 s)).card = min (Fintype.card V) ep.headSeats := by
    have h := (show r.2.ExecutionValid from hv).selValid (.c1 s)
    change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at h
    rw [h, min_comm]
  have hpos : 0 < min (Fintype.card V) ep.headSeats := lt_min hn ep.headSeats_pos
  by_contra! hall
  have hf : ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon) = r.2.sel (.c1 s) :=
    Finset.filter_true_of_mem hall
  rw [hf, hcard] at hM
  omega

/-- **The old reset origin is below the unanimous opening** (D3's `OldOriginBelowUnanimousAt`,
stated by its body). Inputs: Joint's named carry step `JointCarryStep` and the committee bound
`CommitteeHonestHalf` from the reset cut's slot. -/
theorem oldOriginBelowUnanimous_of_joint {g a z : Time}
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g) :
    ∀ i Q, HealthyRun r g → DrainedAt ep r g a Q.slot z → HonestProposal r i Q →
      Q ∈ HonestBlocks r →
      (∀ x k e ℓ em v, r.2.point.HonestAt x (evtTime r k) →
        e ∈ eventLog r x k → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head v →
        v.slot = Q.slot → evtTime r k ≤ z → v.target = ⟨Q.root, .pending⟩) →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r Q.slot → slotStart r Q.slot + r.1.ΔAC ≤ z →
      ∀ x k att O, r.2.point.HonestAt x (max (resetCut r g) (evtTime r k)) →
        SignAt r x k att → evtTime r k = a → evtTime r k < slotStart r Q.slot →
        O ∈ (Reads.atCut r x (k + 1)).node.fg.tree → O.root = att.T →
        ((Reads.atCut r x (k + 1)).node.fg.σ O.root).h = resetHeight r g + 1 →
        Goldilocks.Anc (HonestBlocks r) O Q ∧
        ∀ y j, HonestCut r y j → r.2.cutTime j ≤ z → Q ∈ (Reads.atCut r y j).node.fg.tree →
          resetHeight r g + 1 ≤ ((Reads.atCut r y j).node.fg.σ Q.root).h := by
  intro i Q hrun hD hQ hQHB hun hgQ hQz x k att O hx hs hka hkQ hO hOr hOh
  have hv := hrun.1.1
  have hnc := hrun.1.2
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hcoh := honestBlocks_coherent hrun.1
  have hhcoh := heldBlocks_coherent hv hnc
  have hkl : k < r.2.events.length := by obtain ⟨_, hk, _⟩ := hs; exact hk
  have hxk : r.2.point.HonestAt x (evtTime r k) :=
    fun hf => hx (r.2.faultyAt_mono (le_max_right _ _) hf)
  have hsubx : (Reads.atCut r x (k + 1)).node.fg.tree ⊆ HonestBlocks r := fun B hB =>
    ⟨x, k + 1, evtTime r k, hkl, laws.cutTime_mono 0 (k + 1) (Nat.zero_le _) hkl,
      fun m hm => laws.cutTime_mono (m + 1) (k + 1) hm hkl, hxk, hB⟩
  -- the signed height is the origin's height
  obtain ⟨q, X, hX, hXr, hXh, -⟩ := signAt_self_entry hs
  obtain ⟨hsub, hσ⟩ := fgBeforeCall_sub_atCut (r := r) (y := x) (q := q) (Nat.lt_succ_self k)
  have hXO : X = O := (Store.accepted_tree _ _ _ _ (reachable_atCut (r := r) x (k + 1))).2.1.1
    (hsub hX) hO (hXr.trans hOr.symm)
  have hatt : att.h = resetHeight r g + 1 := by
    rw [← hXh, ← hσ X hX, hXO, hOh]
  obtain ⟨l, hHL, hls, T, hT, hTr, L, hL, hLr, hTL⟩ :=
    highLock_of_signAt hv hnc hD hF hs hx (by omega)
  -- slots: the reset cut's slot ≤ the lock's ≤ the signature's < the opening's
  have hσl := jointLock_slot_ge (highLock_iff.mp hHL).1
  have hlQ : l.slot < Q.slot := by
    have hdr : drainTime ep r a ≤ Q.slot := hD.2.2.2.2.1
    unfold drainTime at hdr
    rw [hka] at hls
    omega
  -- an honest seat of the opening committee casts by the vote deadline
  have hn : 0 < Fintype.card V := Fin.pos Q.proposer
  have hQh : slotStart r Q.slot + r.1.ΔAC ≤ r.2.horizon := hQz.trans hD.2.2.2.2.2
  obtain ⟨k₀, hk₀, hk₀h⟩ := exists_honest_seat hv hF (s := Q.slot) (by omega)
    (by have h := hQh; unfold slotStart at h; linarith only [h, hΔ]) hn
  have hg : g ≤ 4 * r.1.ΔAC * (Q.slot - 1 : Nat) := by
    have h1 : ((Q.slot - 1 : Nat) : Int) = (Q.slot : Int) - 1 := by omega
    rw [h1]
    change max g 0 + 4 * r.1.ΔAC ≤ 4 * r.1.ΔAC * Q.slot at hgQ
    linarith only [hgQ, le_max_left g 0]
  obtain ⟨b, j, hb, -, hbsl, hbt⟩ := honest_seat_casts_by hv hrun.2.2.2.1.2 (s := Q.slot)
    (by omega) hg hQh hk₀ hk₀h
  have hbz : r.2.cutTime (j + 1) ≤ z := hbt.trans hQz
  obtain ⟨R, hR, hRr, D, hDHB, hDr, hRD⟩ :=
    ballotAbove_iff.mp (highCarry_of_drained hv hnc hD hF hK l (k + 1) hHL hkl
      (by change evtTime r k ≤ z; linarith only [hkQ, hQz, hΔ]) b j hb hbz (by omega))
  -- unanimity names the opening
  obtain ⟨q', hq', ha', hHon⟩ := emittedAt_iff.mp hb
  obtain ⟨⟨e, he, ℓ, hc, em, hem, hm⟩, -⟩ := Family.mem_talliesAt hv hq' ha'
  have hyj : r.2.point.HonestAt (r.2.key b.signer) (evtTime r j) :=
    (head_cast_sends hv hq' ha').2.1 ▸ hHon
  have hvQ := hun _ j e ℓ em b hyj he hc hem hm hbsl hbz
  obtain rfl : D = Q := hcoh.1 hDHB hQHB (hDr.trans (congrArg Node.root hvQ))
  -- the origin, the lock and the ballot's target lie on one line
  have hOHB : O ∈ HonestBlocks r := hsubx hO
  obtain rfl : L = R := hhcoh.1 hL (honestBlocks_subset_held hR) (hLr.trans hRr.symm)
  obtain rfl : T = O := hhcoh.1 hT (honestBlocks_subset_held hOHB) (hTr.trans hOr.symm)
  obtain ⟨w, iw, tw, hiw, htw, hbw, hww, hRw⟩ := hR
  have hOR : Goldilocks.Anc (HonestBlocks r) T L :=
    (store_anc_of_held_anc hhcoh hTL hRw).mono fun B hB => ⟨w, iw, tw, hiw, htw, hbw, hww, hB⟩
  have hOQ := hOR.trans hRD
  refine ⟨hOQ, ?_⟩
  intro y j' hj' _ hQy
  have hsuby : (Reads.atCut r y j').node.fg.tree ⊆ HonestBlocks r := fun B hB =>
    ⟨y, j', r.2.cutTime j', hj'.1, laws.cutTime_mono 0 j' (Nat.zero_le _) hj'.1,
      fun m hm => laws.cutTime_mono (m + 1) j' hm hj'.1, hj'.2, hB⟩
  have hreach := reachable_atCut (r := r) y j'
  have hOQy := ProtocolBlocks.anc_of_anc_universe hreach hcoh hsuby hOQ hQy
  have hOy : T ∈ (Reads.atCut r y j').node.fg.tree := by
    rcases Relation.ReflTransGen.cases_head hOQy with hh | ⟨Z, hOZ, -⟩
    · exact hh ▸ hQy
    · exact hOZ.1
  have hσO : (Reads.atCut r y j').node.fg.σ T.root = (Reads.atCut r x (k + 1)).node.fg.σ T.root :=
    ProtocolBlocks.σ_eq_of_mem hreach (reachable_atCut (r := r) x (k + 1)) hcoh.1 hsuby hsubx
      hOy hO
  have hle := Healing.h_le_of_store_anc hreach hOQy
  rw [hσO, hOh] at hle
  exact hle

end Consensus.EpbsGoldilocks

end
