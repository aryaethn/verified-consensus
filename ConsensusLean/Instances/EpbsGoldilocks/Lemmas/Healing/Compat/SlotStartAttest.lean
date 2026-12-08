module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteBlockInputs
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TickHeadCalls
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.NoEarlyCopyRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HeadEmitted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Attest
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The fast locks at a slot-start attest tick

At node `w`'s tick at `ts(s)`, every HEAD ballot of slot `s` in its pool is its own: older pool
entries are stamped before the slot (`PoolInv`), and the tick processes only its own HEAD ballots
(`eventLog_tick_head_own`). A fast lock of slot `s` the tick writes before its attest duty is an
optimistic write, counted by three quarters of the committee among the pooled ballots, so the
committee has one seat, held by `w`; its ballot is the honest ballot of the slot, so the lock is
below its target (`slotStartAttestLocks_of_valid`). -/

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The HEAD ballots of the slot in a node's pool after its slot-start tick are its own.** -/
theorem slotStart_pool_own (hv : (epbsSystem ep V).Valid r) {w : V} {j s : Nat}
    (he : r.2.events[j]? = some (.tick w (4 * r.1.ΔAC * (s + 1 : Nat))))
    (hw : r.2.point.HonestAt w (evtTime r j))
    {b : HeadVote (Fintype.card V)} {u : Time}
    (hb : (b, u) ∈ (Reads.atCut r w (j + 1)).node.ac.heads) (hbs : s + 1 ≤ b.slot) :
    r.2.key b.signer = w := by
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hxn : (b, u) ∉ (Reads.atCut r w j).node.ac.heads := by
    intro hin
    obtain ⟨-, hslot, hstamp⟩ := poolInv_iff.mp (poolInv hv w j)
    obtain ⟨hu0, hbu⟩ := slotOk_iff.mp hslot _ hin
    obtain ⟨e, hej, hse, hue⟩ := hstamp _ hin
    obtain ⟨τ, hev | ⟨o, hev⟩⟩ := sends_iff.mp hse
    · have hlt := events_before_slotStart r hv rfl he e hej _ hev rfl (by simp [Model.Event.phase])
      rw [evtTime_of hev] at hue
      have h1 := (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r w j)) hu0
        ((s + 1 : Nat) : Int)).not.mp (by
          change ¬ (4 * r.1.ΔAC * ((s + 1 : Nat) : Int) ≤ u)
          exact not_le.mpr (lt_of_le_of_lt hue hlt))
      exact h1 (by exact_mod_cast hbs.trans hbu)
    · have hlt := events_before_slotStart r hv rfl he e hej _ hev rfl (by simp [Model.Event.phase])
      rw [evtTime_of hev] at hue
      have h1 := (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r w j)) hu0
        ((s + 1 : Nat) : Int)).not.mp (by
          change ¬ (4 * r.1.ΔAC * ((s + 1 : Nat) : Int) ≤ u)
          exact not_le.mpr (lt_of_le_of_lt hue hlt))
      exact h1 (by exact_mod_cast hbs.trans hbu)
  obtain ⟨hsa, -⟩ := admitted_event hv w j hb hxn
  obtain ⟨ℓ, ⟨-, e, hej, hc⟩, hcase⟩ := msgCallAt_of_sendOrAdmit hv hsa
  rcases hcase with hm | hem
  · rw [eventLog_tick_head_own hv he hej hc hm]
    exact r.2.key.apply_symm_apply w
  · obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hej
    obtain ⟨q, hq, hqb, -⟩ := tally_of_honestHeadAt hv
      (honestHeadAt_iff.mpr ⟨hjl, hw, e, hp, ℓ, hc, hem⟩)
    exact emitted_signer_key hv hq hqb

/-- An optimistic selection is made at a positive slot. -/
private theorem optimisticSelect_slot_pos {sp : Goldilocks.AC.ACParams} {Φ : Frame sp.n}
    {t : Time} {jn : Prop} {ve : Node → Prop} {D : Declaration sp.n Node} {x : Node}
    (h : Confirmation.optimisticSelect sp Φ t jn ve D = some x) : 0 < sp.slot t := by
  unfold Confirmation.optimisticSelect at h
  dsimp only at h
  split at h
  · rename_i hg
    exact hg.2.1
  · cases h

/-- **`SlotStartAttestLocks` holds in every valid, unexcused run.** At a releasing tick of an
honest node from `ts(C.slot)` to before the HEAD deadline (a public time, so at `ts(C.slot)`), a
fast lock of `C`'s slot in the state the attest duty reads is a new optimistic write of the tick:
its three-quarter count among the node's own pooled ballots leaves a committee of one seat, the
node's, whose ballot is the honest ballot for `C`, so the lock's target is below `C`'s line.
Locks of earlier cuts and later slots do not reach `C`'s slot. -/
theorem slotStartAttestLocks_of_valid (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {C : Beacon (Fintype.card V)} {k : Nat} :
    SlotStartAttestLocks r C k := by
  classical
  rw [slotStartAttestLocks_iff]
  intro hCb j _ w t o hs ho a hm hwH hts htlt pre post hds l hl hf
  obtain ⟨b₀, jb, hb₀, hb₀s, -, hb₀C⟩ := hCb
  obtain ⟨he, -, haw, -, pre', post', hds', hatt⟩ :=
    FGProjection.RunCuts.released_fg_attest r.2 hs ho hm
  have hΔ := r.1.ΔAC_pos
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hevj : evtTime r j = t := evtTime_of he
  have hthor : t ≤ r.2.horizon := by
    have h := (show r.2.ExecutionValid from hv).in_horizon _ (List.getElem_mem hjl)
    rw [show r.2.events[j] = .tick w t from
      Option.some.inj ((List.getElem?_eq_getElem hjl).symm.trans he)] at h
    exact h.2
  have hwj1 : r.2.point.HonestAt w (r.2.cutTime (j + 1)) := fun hf' =>
    hwH (r.2.point.faultyAt_mono (by change evtTime r j ≤ _; rw [hevj]; exact hthor) hf')
  have hwj : r.2.point.HonestAt w (evtTime r j) := hwj1
  -- the attest duty reads a public time, so `t = ts(C.slot)`
  set s := C.slot with hsC
  have htime : t = 4 * r.1.ΔAC * (s : Int) := by
    have hpre' := nodeStepOn_tickPre r (Compat.grows_step (Reads.atCut r w j) _ (fun _ => True))
      w he haw trivial hds' (Compat.grows_refl _)
    have hpub := (FGProjection.Calls.attestsAt_iff.mp hatt).1
    have ht' := hpre'.2.2
    erw [tickPre_eq r w j t pre'] at ht'
    rw [ht'] at hpub
    change r.1.ΔAC ∣ t at hpub
    obtain ⟨m, rfl⟩ := hpub
    have h1 : 4 * (s : Int) ≤ m := by
      have : r.1.ΔAC * (4 * (s : Int)) ≤ r.1.ΔAC * m := by linarith
      exact le_of_mul_le_mul_left this hΔ
    have h2 : m < 4 * (s : Int) + 1 := by
      have : r.1.ΔAC * m < r.1.ΔAC * (4 * (s : Int) + 1) := by linarith
      exact lt_of_mul_lt_mul_left this hΔ.le
    have : m = 4 * (s : Int) := by omega
    subst this
    ring
  -- the state the attest duty reads
  set L := (tickPre r w j t pre).1.st with hL
  obtain ⟨hWM, hLc, -⟩ := nodeStepOn_tickPre r
    (Compat.wMoved_step r (Reads.atCut r w j) _ (fun _ => True)) w he haw trivial hds
    Compat.wMoved_refl
  obtain ⟨qs, hqs, hS⟩ := Compat.wMoved_iff.mp hWM
  obtain ⟨qs', hqs', -⟩ := Compat.wMoved_iff.mp (nodeStepOn_tickPost r
    (Compat.wMoved_step r L _ (fun _ => True)) w he haw trivial hds Compat.wMoved_refl)
  obtain ⟨hgrowH, hgrowT⟩ := Compat.grows_iff.mp (nodeStepOn_tickPost r
    (Compat.grows_step L _ (fun _ => True)) w he haw trivial hds (Compat.grows_refl _))
  by_cases hls : l.slot < s
  · exact Or.inl hls
  right
  push Not at hls
  rcases hS l hl with ⟨l₀, h₀, hf₀, hs₀, -⟩ | ⟨q, hq, hqs₁, -, ⟨x, hc, hx⟩, -, hheld⟩
  · -- a lock of the cut before the tick is of an earlier slot
    exfalso
    rcases Nat.eq_zero_or_pos s with hs0 | hspos
    · have ht0 : t = 0 := by rw [htime, hs0]; simp
      have hLS := lockSlot_atCut r hv w hjl.le 0 (fun i hi ev hev _ _ => by
        have h := evtTime_le_evtTime hv hi.le hjl
        rw [evtTime_of hev, hevj, ht0] at h
        push_cast
        linarith)
      have hl₀ := ((AC.lockSlot_iff.mp hLS).2 l₀ h₀).1
      obtain ⟨j', hj', q', hq', hq's, -, -, ⟨x', hc', -⟩, -⟩ := writer_atCut_fast w j l₀ h₀
      have hj'l : j' < r.2.events.length := hj'.trans hjl
      have hq'time : q'.time = evtTime r j' := (tally_frame_retained r.2 hv w j' hj'l q' hq').1
      have hle := evtTime_le_evtTime hv hj'.le hjl
      rcases Compat.confirms_iff.mp hc' with ⟨hk, -⟩ | ⟨hk, jn, ve, hsel⟩
      · obtain ⟨-, -, -, -, A, hreg, -⟩ := regular_event hv w hq' hk
        have hT := (AC.regTally_iff.mp hreg).1
        change q'.time = 4 * r.1.ΔAC * ((q'.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC at hT
        rw [hq'time, hevj, ht0] at *
        have : (0 : Int) ≤ 4 * r.1.ΔAC * ((q'.slot + 1 : Nat) : Int) := by positivity
        linarith
      · have hpos := optimisticSelect_slot_pos hsel
        have hsl := (AC.optTally_iff.mp (optimistic_event hv w hq' hk)).1
        have e1 : (params (Reads.atCut r w j')).slot q'.time =
            (params (Reads.atCut r w j)).slot q'.time := rfl
        omega
    · obtain ⟨s', hs'⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      have hLS := lockSlot_before_slotStart r hv (s := s')
        (by rw [htime, hs']) he
      have := ((AC.lockSlot_iff.mp hLS).2 l₀ h₀).1
      omega
  · -- a new write of the tick
    have hqj : q ∈ Reads.talliesAt r w j :=
      (mem_talliesAt_of_append (qs := qs' ++ qs) (by rw [hqs', hqs, List.append_assoc])).mpr
        (List.mem_append_right _ hq)
    have hqtime : q.time = t := (tally_frame_retained r.2 hv w j hjl q hqj).1.trans hevj
    rcases Compat.confirms_iff.mp hc with ⟨hk, -⟩ | ⟨hk, jn, ve, hsel⟩
    · exfalso
      obtain ⟨-, -, -, -, A, hreg, -⟩ := regular_event hv w hqj hk
      have hT := (AC.regTally_iff.mp hreg).1
      change q.time = 4 * r.1.ΔAC * ((q.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC at hT
      rw [hqtime, htime] at hT
      have : (s : Int) ≤ q.slot := by exact_mod_cast hqs₁ ▸ hls
      push_cast at hT
      nlinarith
    -- the tally's slot is the tick's slot
    have hqslot : q.slot = s := by
      have hsl := (AC.optTally_iff.mp (optimistic_event hv w hqj hk)).1
      have e1 : (params (Reads.atCut r w j)).slot q.time =
          (params (Reads.atCut r w (j + 1))).slot q.time := rfl
      rw [hqtime, htime] at hsl e1
      have h0 : (0 : Time) ≤ 4 * r.1.ΔAC * (s : Int) := by positivity
      have hlo := (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r w (j + 1))) h0
        (s : Int)).mp le_rfl
      have hhi := (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r w (j + 1))) h0
        ((s + 1 : Nat) : Int)).not.mp (by
          change ¬ (4 * r.1.ΔAC * ((s + 1 : Nat) : Int) ≤ 4 * r.1.ΔAC * (s : Int))
          push_cast
          linarith)
      omega
    have hpos : 0 < s := by
      have h := optimisticSelect_slot_pos hsel
      have hsl : q.slot = (params L).slot q.time :=
        (AC.optTally_iff.mp (optimistic_event hv w hqj hk)).1
      rw [← hqslot, hsl]
      exact h
    obtain ⟨s', hs'⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have he' : r.2.events[j]? = some (.tick w (4 * r.1.ΔAC * (s' + 1 : Nat))) := by
      rw [he, htime, hs']
    -- every supporter of the selection is the node itself
    let act := Confirmation.actual q.frame {q.heads with held := q.heads.support} x
    have hmem : ∀ c ∈ act, ∃ b ∈ q.heads.support, b.signer = c ∧ Extends q.frame x b.target ∧
        ∃ u, (b, u) ∈ (Reads.atCut r w (j + 1)).node.ac.heads ∧ r.2.key b.signer = w ∧
          b.slot = s := by
      intro c hc'
      obtain ⟨b, hb, rfl, hxb, -⟩ := Compat.mem_actual hc'
      obtain ⟨hbs, u, hu⟩ := hheld b (Finset.mem_union_right _ hb)
      have hu' := hgrowH hu
      exact ⟨b, hb, rfl, hxb, u, hu', slotStart_pool_own hv he' hwj hu'
        (by rw [hbs, hqslot, hs']), hbs.trans hqslot⟩
    have hcard1 : act.card ≤ 1 := Finset.card_le_one.mpr fun c₁ h₁ c₂ h₂ => by
      obtain ⟨b₁, -, rfl, -, -, -, hk₁, -⟩ := hmem c₁ h₁
      obtain ⟨b₂, -, rfl, -, -, -, hk₂, -⟩ := hmem c₂ h₂
      exact r.2.key.injective (hk₁.trans hk₂.symm)
    have hquo := Confirmation.actual_quorum_of_optimisticSelect hsel .refl
    change 3 * (params L).committeeSize ≤ 4 * act.card at hquo
    have hsel_card : (r.2.sel (.c1 s)).card = (params L).committeeSize := by
      rw [(hv : r.2.ExecutionValid).selValid (.c1 s), min_comm]
      rfl
    have hb₀sel : b₀.signer ∈ r.2.sel (.c1 s) := hb₀s ▸ emittedAt_seated hv hb₀
    have hcs : (params L).committeeSize ≤ 1 := by omega
    obtain ⟨c, hc'⟩ : act.Nonempty := by
      rw [← Finset.card_pos]
      have := Finset.card_pos.mpr ⟨_, hb₀sel⟩
      omega
    obtain ⟨b, -, rfl, hxb, u, hu, hkb, hbs⟩ := hmem c hc'
    have hbsel : b.signer ∈ r.2.sel (.c1 s) :=
      hbs ▸ (Compat.seated_iff.mp (Compat.seated_atCut hv w (j + 1))).2 _ hu
    have hle1 : (r.2.sel (.c1 s)).card ≤ 1 := by omega
    have hsig : b.signer = b₀.signer := Finset.card_le_one.mp hle1 _ hbsel _ hb₀sel
    obtain ⟨jb', -, hbE⟩ := pool_ballot_emitted hv (Nat.succ_le_of_lt hjl) hu (hkb ▸ hwj1)
    have hbb : b = b₀ := honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) b b₀ jb' jb hbE hb₀
      hsig (hbs.trans hb₀s.symm)
    subst hbb
    -- the lock lies below the ballot in the run
    have hsub : L.node.fg.tree ⊆ HonestBlocks r :=
      hgrowT.trans (store_subset_honestBlocks hv (Nat.succ_le_of_lt hjl) hwj1)
    have hF : L.node.fg.F ∈ L.node.fg.tree :=
      (Goldilocks.Store.cache_invariants _ _ _ _ (AC.nodeChain_iff.mp hLc).1).1
    have h1 : RunExtends r l.target b.target :=
      runExtends_trans (runExtends_of_local hsub (hsub hF) hx)
        (runExtends_of_tally hv hjl hwj1 hqj hxb)
    obtain ⟨X, hX, hXr⟩ := (AC.nodeChain_iff.mp hLc).2.2.1 l hl
    have h2 := rootsComparable_of_runExtends hv hnc ⟨X, hsub hX, hXr⟩ h1
    rw [hb₀C] at h2
    exact h2

end Consensus.EpbsGoldilocks

end
