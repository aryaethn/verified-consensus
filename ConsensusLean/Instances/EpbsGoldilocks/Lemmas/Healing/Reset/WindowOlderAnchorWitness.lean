module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowWarmCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SuccessorCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- The older-writer arm of `CastLockOrigins` supplies a counted-writer input above the warm
floor. Use the actual held lock to recover the fast threshold; downward clips preserve it.
The same-event writer alternative is impossible for a strictly older slot. -/
theorem writtenAny_of_older_cast_origin (hv : (epbsSystem ep V).Valid r)
    {z : Time} {σ : Nat} {y : V} {j : Nat} {q : Tally (Fintype.card V)}
    {a : HeadVote (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a)
    (hy : r.2.point.HonestAt y (r.2.cutTime (j + 1))) (hjz : evtTime r j ≤ z)
    {l : Lock} (hσ : σ ≤ l.slot)
    (hOrigin : l.slot < a.slot ∧ ∃ i p x, WrittenBy r l (j + 1) y i p x ∧
      (p.kind = .regular → l.slot + 2 ≤ a.slot) ∧ (p.kind = .optimistic → l.fast = true) ∧
      ((∃ l₀ ∈ (Reads.atCut r y j).node.ac.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧
        l₀.expiry = l.expiry ∧ LocalExtends (Reads.atCut r y (j + 1)) l.target l₀.target) ∨
        i = j)) :
    WrittenAny r σ z l (j + 1) := by
  obtain ⟨e, he, -⟩ := cast_event r hv hq hqa
  have hj := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨hlt, i, p, x, hw, hgap, _, hsrc⟩ := hOrigin
  rcases hsrc with ⟨l₀, hl₀, hs, hf, _, hpath⟩ | rfl
  · have hy' : r.2.point.HonestAt y (r.2.cutTime j) := fun hbad =>
      hy (r.2.point.faultyAt_mono (cutTime_le hv (Nat.le_succ j) hj) hbad)
    obtain ⟨v, t, P, X, hw₀, hopt, hfast⟩ := lock_writer_atCut_fast hv hj.le hy' hl₀
    have hsub := store_subset_honestBlocks hv (Nat.succ_le_of_lt hj) hy
    have hF := (Goldilocks.Store.cache_invariants _ _ _ _
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))).1).1
    have hL := runExtends_of_local hsub (hsub hF) hpath
    obtain ⟨ht, htlen, hHon, hP, hPs, hpool, hX, hExt⟩ := writtenBy_iff.mp hw₀
    refine ⟨⟨v, t, P, X, writtenBy_iff.mpr ⟨by omega, htlen, hHon, hP, hPs.trans hs, hpool,
      hX, runExtends_trans hL hExt⟩, fun ho => hf ▸ hopt ho, fastWriter_iff.mpr ?_⟩, hσ,
      Nat.succ_le_of_lt hj, hjz⟩
    intro hk htfast
    obtain ⟨f, x', hlf, hfx, hcon, hscore, hroot, hne⟩ :=
      fastWriter_iff.mp hfast hk (hf.trans htfast)
    exact ⟨f, x', runExtends_trans hL hlf, hfx, hcon, hscore, hroot, hne⟩
  · obtain ⟨_, _, _, hp, hps, _, hX, _⟩ := writtenBy_iff.mp hw
    have ht := (tally_frame_retained r.2 hv y i hj p hp).1
    obtain ⟨-, -, hlo, -⟩ := head_cast_sends hv hq hqa
    change 4 * r.1.ΔAC * a.slot ≤ r.2.cutTime (i + 1) at hlo
    have hΔ := r.1.ΔAC_pos
    have hΔ' : 0 ≤ 4 * r.1.ΔAC := by positivity
    rcases Compat.confirms_iff.mp hX with ⟨hk, -⟩ | ⟨hk, -⟩
    · obtain ⟨-, -, -, -, A, hA, -⟩ := Family.regular_event hv y hp hk
      have hR := (AC.regTally_iff.mp hA).1
      change p.time = 4 * r.1.ΔAC * (p.slot + 1 : Nat) + 2 * r.1.ΔAC at hR
      have hle : (p.slot : Int) + 2 ≤ a.slot := by have := hgap hk; omega
      have hm := mul_le_mul_of_nonneg_left hle hΔ'
      push_cast at hR
      rw [mul_add] at hm hR
      linarith only [ht, hR, hlo, hm, hΔ]
    · have hO := (AC.optTally_iff.mp (Family.optimistic_event hv y hp hk)).2.1
      change p.time < 4 * r.1.ΔAC * p.slot + 2 * r.1.ΔAC at hO
      have hle : (p.slot : Int) + 1 ≤ a.slot := by omega
      have hm := mul_le_mul_of_nonneg_left hle hΔ'
      rw [mul_add, mul_one] at hm
      linarith only [ht, hO, hlo, hm, hΔ]

/-- A counted ballot of an older written label supplies a binding witness if its beacon root
is strictly later. Otherwise a retained EMPTY label may use its actual chooser. The floor is
explicit: an older writer alone does not put its source slot inside the served window. -/
theorem olderWritten_anchorWitness_warm {g z lo hi : Time} {M σ : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hn : NetService r g z)
    (hzH : z ≤ r.2.horizon) (hW : FrameWindow r lo hi M top J)
    (hCH : CommitteeHonestHalf r σ) (hσ : 1 ≤ σ) (hg : g ≤ slotStart r (σ - 1))
    (hlo : lo ≤ slotStart r σ) (hzhi : z ≤ hi)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j) (hjz : evtTime r j ≤ z)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) {l : Lock} (hl : WrittenAny r σ z l (j + 1))
    (hlt : l.slot < a.slot) (hroot : ∃ P ∈ q.frame.tree, P.root = l.target.root)
    (hCase : (∃ b k, EmittedAt r b k ∧ b.slot = l.slot ∧ RunExtends r l.target b.target ∧
      l.target.root ≠ b.target.root) ∨ (l.target.status = .empty ∧ SupportersChoseTarget r l)) :
    ∃ b k p, EmittedAt r b k ∧ b.slot = l.slot ∧ k < j ∧ g ≤ slotStart r b.slot ∧
      lo ≤ evtTime r k ∧ evtTime r k ≤ hi ∧ p < (eventLog r (r.2.key b.signer) k).length ∧
      ∃ W ∈ (fgBeforeCall r (r.2.key b.signer) k p).tree,
        (fgBeforeCall r (r.2.key b.signer) k p).IsViable W ∧
        (Extends q.frame l.target ⟨W.root, .pending⟩ ∨ l.target = ⟨W.root, .empty⟩) := by
  have hv := hh.1.1
  have hmono : Monotone (slotStart r) := fun _ _ h =>
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (by have := r.1.ΔAC_pos; positivity)
  have hjl := hlo.trans ((hmono (hl.2.1.trans hlt.le)).trans (emittedAt_time hv ha).1)
  have source {b k} (hb : EmittedAt r b k) (hbs : b.slot = l.slot) :
      k < j ∧ g ≤ slotStart r b.slot ∧ lo ≤ evtTime r k ∧ evtTime r k ≤ hi := by
    have htime := emittedAt_time_lt hv hb ha (hbs.trans_lt hlt)
    have hkj : k < j := by
      by_contra! h
      exact htime.not_ge (cutTime_le hv (by omega) (emittedAt_lt_length hv hb))
    have hσb : σ ≤ b.slot := hbs ▸ hl.2.1
    exact ⟨hkj, hg.trans (hmono ((Nat.sub_le _ _).trans hσb)),
      hlo.trans ((hmono hσb).trans (emittedAt_time hv hb).1), htime.le.trans (hjz.trans hzhi)⟩
  have fetch : ∃ b k p, EmittedAt r b k ∧ b.slot = l.slot ∧
      p < (eventLog r (r.2.key b.signer) k).length ∧
      ∃ W ∈ (fgBeforeCall r (r.2.key b.signer) k p).tree,
        (fgBeforeCall r (r.2.key b.signer) k p).IsViable W ∧
        (RunExtends r l.target ⟨W.root, .pending⟩ ∨ l.target = ⟨W.root, .empty⟩) := by
    rcases hCase with ⟨b, k, hb, hbs, hExt, hne⟩ | ⟨hempty, hChosen⟩
    · obtain ⟨_, _, hkl, hkh⟩ := source hb hbs
      obtain ⟨p, hp, W, hWt, hV, hBind⟩ :=
        cast_binding_witness_of_strict_support hh hW hb hkl hkh hExt hne
      exact ⟨b, k, p, hb, hbs, hp, W, hWt, hV, Or.inl hBind⟩
    · obtain ⟨⟨R, hR, hRr⟩, c, t, -, hc, hcs, hExt, -, -⟩ :=
        writtenAny_counted hv hh.1.2 hn hzH hh.2.2 hCH hσ hg hl
      obtain ⟨_, _, hcl, hch⟩ := source hc hcs
      obtain ⟨b, k, p, hb, hbs, hp, W, hWt, hV, hBind | hBind⟩ :=
        cast_witness_of_kept_empty hh hW hChosen hempty hR hRr hc hcs hExt hcl hch
      · exact ⟨b, k, p, hb, hbs, hp, W, hWt, hV, Or.inr (by rw [hBind, ← hempty])⟩
      · exact ⟨b, k, p, hb, hbs, hp, W, hWt, hV, Or.inl hBind⟩
  obtain ⟨b, k, p, hb, hbs, hp, W, hWt, hV, hBind⟩ := fetch
  obtain ⟨hkj, hbg, hkl, hkh⟩ := source hb hbs
  refine ⟨b, k, p, hb, hbs, hkj, hbg, hkl, hkh, hp, W, hWt, hV, ?_⟩
  refine hBind.imp_left fun hBind => ?_
  obtain ⟨hHeight, -, t, htj, hWt', -⟩ := viableWitness_stored_before_cast_freeze hh hn hW
    hb ha (hbs.trans_lt hlt) hbg hjz hkl hkh hjl (hjz.trans hzhi) hp hWt hV
  obtain ⟨d, hd, hda, hhon⟩ := emittedAt_iff.mp ha
  have hjhon := (head_cast_sends hv hd hda).2.1 ▸ hhon
  obtain ⟨p', -, hfr, hV'⟩ := fgAtCast_of_frameWindow hv hW hh.1 hHeight
    (horizon_faults_below_intersection hh.2.2.2.1.1) hq hqa hjhon hjl (hjz.trans hzhi)
  have hWst := (fgBeforeCall_tree_bounds _ j p').1 (Family.fg_blocks_mono hv _ htj hWt')
  have hWfr : ∃ B ∈ q.frame.tree, B.root = W.root := by
    rw [hfr]
    exact ⟨eraseBlock W, ⟨W, ⟨hWst, (hV' hWst).2.2.1⟩, rfl⟩, rfl⟩
  exact runExtends_in_cast hv hh.1.2 hq hqa (emittedAt_lt_length hv ha) hjhon hBind hroot hWfr

end Consensus.EpbsGoldilocks

end
