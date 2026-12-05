module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Liveness
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Safety
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.Finalized
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Healthy liveness: ingress, a timely anchor, and the output-specific read -/

public section

namespace Consensus.EpbsGoldilocks

open Blocks Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

namespace Correct

open Goldilocks FGProjection.RunCuts in
/-- The fourth acceptance covers the fixed first anchor at every later ready
read, using the reader's actual deadline call and the drained horizon. -/
private theorem final_read_of_window {r : (epbsSystem ep V).Run} {g a z T : Time}
    {u i j : Nat} {y : V} {A D : Beacon (Fintype.card V)} (run : HealthyRun r g)
    (dr : DrainedAt ep r g a u z) (prop : HonestProposal r i D)
    (accept : AcceptAt r (r.2.key D.proposer) i D)
    (hstart : max g 0 ≤ slotStart r D.slot) (hgen : D.root ≠ ep.genesisRoot)
    (span : D.slot ≤ A.slot + ep.timeout)
    (call : IsCall r y j) (ht : evtTime r j = slotStart r D.slot + r.1.ΔAC)
    (hz : evtTime r j ≤ z) (hT : evtTime r j ≤ T) (ready : ReadyRead ep r y T)
    (hanc : ((Reads.atCut r (r.2.key D.proposer) (i+1)).node.fg).Anc A D)
    (hheight : let st := (Reads.atCut r (r.2.key D.proposer) (i+1)).node.fg
      (st.σ A.root).h + 3 ≤ (st.σ D.root).h) :
    ∃ status, OnChain ep r .finalized y T (eraseBlock A) status := by
  have hi : evtTime r i = slotStart r D.slot := proposed_time prop.1
  have hij : evtTime r i ≤ evtTime r j := by linarith only [hi, ht, r.1.ΔAC_pos]
  have hy : r.2.point.HonestAt y (evtTime r j) :=
    fun hf => ready.2.2.1 (r.2.faultyAt_mono hT hf)
  have hx : r.2.point.HonestAt (r.2.key D.proposer) (evtTime r i) :=
    fun hf => prop.2 (r.2.faultyAt_mono (hi ▸ le_add_of_nonneg_right r.1.ΔAC_pos.le) hf)
  have hn : 0 < (pubOf r.1).n := Fin.pos D.proposer
  have hnorm := final_relay_deadline_eq r dr run call hy hz (hi.symm ▸ hstart) (hi.symm ▸ ht)
  have hbound : (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V :=
    run.2.2.2.1.1
  have hnat : 3 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
    exact_mod_cast (show (3 : ℚ) * r.2.point.faultCount r.2.horizon < Fintype.card V by
      linarith only [hbound])
  have hfaults : ((honestAt r.2 (max (evtTime r i) T))ᶜ : Set (Fin (Fintype.card V))).ncard <
      2 * (sp ep r.1 hn).toParams.fg.q - Fintype.card V := by
    rw [max_eq_right (hij.trans hT)]
    have heq : (honestAt r.2 T)ᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt T) : Set V) := by
      ext k
      simp [mem_honestAt]
      rfl
    rw [heq, Set.ncard_preimage_of_injective_subset_range r.2.key.injective, Set.ncard_coe_finset]
    · have hmon := Finset.card_le_card (r.2.faultyAt_mono ready.2.1)
      change (r.2.point.faultyAt T).card ≤ r.2.point.faultCount r.2.horizon at hmon
      change (r.2.point.faultyAt T).card < 2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V
      omega
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  exact finalized_window_onChain hn run.1 dr.2.2.2.1.1 accept hx
    ((le_max_left g 0).trans (hi.symm ▸ hstart)) call hz hT (hi.symm ▸ ht) hnorm ready
    hfaults hgen hanc hheight span

set_option backward.isDefEq.respectTransparency false in
theorem healthyLive_of_readPoint (htimeout : 3 * ep.fgSlots ≤ ep.timeout)
    (healing : ACHealing ep V) (healthy : HealthyReadPoint ep V)
    (localRead : LocalReadPoint ep V) :
    HealthyLive ep V := by
  intro cap out hout X g r hv ⟨hs, hp⟩
  change ℕ+ at X
  by_cases hc : (epbsSystem ep V).Excuse r
  · exact Or.inr hc
  left
  have clean : CleanRun r := ⟨hv.1, hc⟩
  have run : HealthyRun r g := ⟨clean, hv.2, hs⟩
  intro x t d hx hd hh v hv'
  let S := epbsSystem ep V
  let K := epbsContract ep
  let heal := S.heal K cap X g r
  let first := max t heal
  have hΔ := r.1.ΔAC_pos
  have hK : max g 0 + 19 * r.1.ΔAC + 1 ≤ heal := by
    change max g 0 + 19 * r.1.ΔAC + 1 ≤ max g 0 +
      (↑(40 * ep.k + 28 * ep.timeout + 44 * (X : Nat) + 75) : Time) * r.1.ΔAC
    have hΔ1 : (1 : Time) ≤ r.1.ΔAC := hΔ
    have hcoef : (20 : Time) ≤ (↑(40 * ep.k + 28 * ep.timeout + 44 * (X : Nat) + 75) : Time) :=
      Int.ofNat_le.mpr (show (20 : Nat) ≤ 40 * ep.k + 28 * ep.timeout + 44 * (X : Nat) + 75 by
        omega)
    linarith [mul_le_mul_of_nonneg_right hcoef hΔ.le]
  have hfirst : max (S.ready K g r) 0 ≤ first := by
    have hheal : 0 ≤ heal := by linarith [le_max_right g 0]
    exact (max_le (by exact hK) hheal).trans (le_max_right t heal)
  have hlat : 0 ≤ S.lat K cap X r := mul_nonneg (Int.natCast_nonneg _) hΔ.le
  change first + r.1.ΔAC + S.lat K cap X r ≤ d at hd
  change d ≤ r.2.horizon at hh
  have henv : r.2.point.env.ΔAC = r.1.ΔAC := rfl
  have hvread : ReadyRead ep r v d := ⟨by linarith [le_max_right g 0, le_max_right t heal], hh, hv'⟩
  have hgh : g ≤ first := by linarith [le_max_left g 0, le_max_right t heal]
  have hx' : r.2.point.SubmittedToSome x first := by
    obtain ⟨w, u, hu, hut, hhon, haw, hm⟩ := hx
    exact ⟨w, u, hu, hut.trans (le_max_left t heal), hhon, haw, hm⟩
  by_cases hf : cap = .final
  · subst cap
    have ho : out = .finalized := (Option.some.inj hout).symm
    subst out
    let G : TimeGrid := ⟨4 * r.1.ΔAC, Int.mul_pos (by decide) hΔ⟩
    let p : Pattern := ⟨[0, ep.fgSlots, 2*ep.fgSlots, 3*ep.fgSlots], by simp⟩
    have hprog := hp
    change PatternRecurrence r.2.point r.2.key (fun s => r.2.sel (.proposer s)) G
      ⟨p, X, 1⟩ (S.cDur K r) (S.ready K g r) r.2.horizon at hprog
    have hgrid (j : Nat) : G.slotTime j = slotStart r j := by
      simp only [TimeGrid.slotTime, G, slotStart, mul_comm (↑j : Time) (4 * r.1.ΔAC)]
    have hlen : (⟨p, X, 1⟩ : Recurrence).len = (X : Nat) + 3*ep.fgSlots := by
      simp only [Recurrence.len, Pattern.span, p, List.foldr_cons, List.foldr_nil]
      omega
    have hbound :
        first + r.1.ΔAC + (↑((X : Nat) + 3*ep.fgSlots) : Time)*G.slotLen + r.1.ΔAC ≤ d := by
      change first + r.1.ΔAC + (↑(4*((X : Nat) + 3*ep.fgSlots) + 1) : Time)*r.1.ΔAC ≤ d at hd
      change first + r.1.ΔAC + (↑((X : Nat) + 3*ep.fgSlots) : Time)*(4*r.1.ΔAC) + r.1.ΔAC ≤ d
      push_cast at hd ⊢
      linarith only [hd]
    have hfit :
        first + r.1.ΔAC + (↑(⟨p, X, 1⟩ : Recurrence).len : Time)*G.slotLen ≤ r.2.horizon := by
      rw [hlen]
      linarith
    obtain ⟨s, hgt, hle, hgood⟩ := hprog (first+r.1.ΔAC) (by linarith) hfit hfit
    have hslot : 0 < s := by
      apply Nat.pos_of_ne_zero
      intro he
      rw [he, hgrid, slotStart, Nat.cast_zero, mul_zero] at hgt
      linarith [le_max_right g 0, le_max_right t heal]
    have hlast : slotStart r (s+3*ep.fgSlots) + r.1.ΔAC ≤ d := by
      rw [hgrid] at hle
      simp only [slotStart, G] at hle ⊢
      change first + r.1.ΔAC + (↑((X : Nat) + 3*ep.fgSlots) : Time)*(4*r.1.ΔAC) +
        r.1.ΔAC ≤ d at hbound
      push_cast at hbound ⊢
      linarith only [hle, hbound]
    rw [hgrid] at hgt
    obtain ⟨i, B, hB, hBs, _, hready, hread⟩ := healthy.finalized r g X htimeout run hp s hslot
      (by linarith [le_max_right t heal])
      (by intro j hj; simpa only [hgrid, Nat.cast_one, one_mul, henv] using hgood j hj)
      d hlast hh
    obtain ⟨status, hm⟩ := hread v hvread
    have ht : evtTime r i = slotStart r s := by rw [proposed_time hB, hBs]; rfl
    have hBpos : 0 < B.slot := hBs ▸ hslot
    apply tx_mem_readAt_of_onChain (B := eraseBlock B) hBpos hm
    change x ∈ decodeTxs B.input
    rw [proposed_input hB hBpos, ht]
    exact tx_mem_mempool_of_ready hs.1 hx' hgh hgt hready
  · have hcap : cap = .available ∨ cap = .stable := by cases cap <;> simp_all
    have ho : out = .confirmed := by
      rcases hcap with rfl | rfl <;> exact (Option.some.inj hout).symm
    subst out
    have hh' : heal ≤ r.2.horizon := by linarith [le_max_right t heal]
    have hprogress : S.prog (epbsProgress ep V) K cap X (S.ready K g r) heal r :=
      (epbsProgress ep V).mono le_rfl hh' hp
    obtain ⟨a, _, _, _, hdrained, _, j, C, hC, hCs, _, _, hCb⟩ :=
      healing.reset r g cap X hcap htimeout run hprogress hh'
    obtain ⟨i, B, hB, hpos, ht, hready, hmargin, hinput⟩ :=
      nonfinal_proposal_window r hcap X hv.1 hp
        (hfirst.trans (le_add_of_nonneg_right hΔ.le)) hd hh
    have htime : evtTime r i = slotStart r B.slot := proposed_time hB.1
    have hslot : C.slot ≤ B.slot := by
      apply Nat.le_of_not_gt
      intro hlt
      have h := mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr hlt)
        (show (0 : Time) < 4*r.1.ΔAC by linarith)
      change slotStart r B.slot < slotStart r C.slot at h
      change slotStart r C.slot + 6*r.1.ΔAC + 2 ≤ heal at hCb
      linarith [le_max_right t heal]
    have hdr := hdrained B.slot d (hCs.trans hslot) (by linarith) hh
    have he := healthy.proposal r g a i B d clean hv.2 hB hready hdr
      (by linarith [le_max_right t heal]) v d hmargin le_rfl hvread
    obtain ⟨status, hm⟩ := confirmed_proposal_onChain localRead clean hB.1 hvread he
    apply tx_mem_readAt_of_onChain hpos hm
    rw [hinput]
    exact tx_mem_mempool_of_ready hs.1 hx' hgh ht hready

end Correct
end Consensus.EpbsGoldilocks

end
