module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.SelectedReadRelay
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.ServedSteps
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Timing
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Selected read head heldness

The actual service call and held-store geometry transport an accepted honest
head to the observation. The equal-time branch uses whole-state stuttering.
-/

namespace Consensus.Goldilocks.Generic

open AC (ACParams Payload)

variable {sp : ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
  {horizon : Time} {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  {ownOrigin : Fin sp.n → Nat → AC.Blk sp.n (List (FG.Att sp.n)) → Prop}

/-- A service-call witness suffices for head delivery; its finalized tip is
derived below the current finalized tip, not assumed below the record. -/
theorem selected_head_in_frame_at_read
    (G : HeldStoreGeometry horizon tr H) (S : SelectedSourceCalls tr H horizon)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {y x : Fin sp.n} {i jc L k : Nat} {t a : Time}
    (ht0 : 0 ≤ t) (htb : t ≤ horizon) (hy : y ∈ H t) (hx : x ∈ H t)
    (hle : ∀ q < i, tr.time q ≤ t)
    {ell : ACLabel (goldilocksNode sp)}
    (hc : tr.projAC.CallAt y jc ell)
    (htc : tr.time jc = sp.ts L + 2 * sp.Δ) (hTt : sp.ts L + 2 * sp.Δ ≤ t)
    (hcut : jc ≤ i ∨ tr.state y jc = tr.state y i)
    (hres : ∀ r, tr.RestartAt y r → tr.time r ≤ t → tr.time r ≤ sp.ts L)
    (hsync : SyncACWindowBefore (H t) ((tr.upTo t).HonestBlocks (H t)) a t (tr.projAC.upTo t))
    (hcatch : CatchACWindowBefore (tr.projAC.upTo t) (H t)
      ((tr.upTo t).HonestBlocks (H t)) a (2 * sp.Δ) t) (ha : a ≤ sp.ts L)
    {e : AC.Em sp (List (FG.Att sp.n))} (hv : AC.VoteAt (tr.projAC.upTo t) x k e)
    (hes : e.msg.slot = L)
    {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hB : B ∈ (tr.upTo t).HonestBlocks (H t)) (hBr : B.root = e.msg.head)
    (hF : Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F B) :
    B ∈ (Node.frame (tr.state y i)).tree ∧ (tr.state y i).ac.blockStamp B.root < ⊤ := by
  have hr := hac.upTo ht0
  have hU := hr.localRun.coherent
  have hΔ := sp.toParams.hΔ
  have hjt : tr.time jc ≤ t := htc.trans_le hTt
  have hjb : ∀ q < jc, tr.time q ≤ t := fun q hq => (hrun.time_mono hq.le).trans hjt
  have hcp := (Trace.upTo_callAt_of_le tr.projAC hjt).mpr hc
  have hfr := S.frame y jc ell (hrun.antitone hjt hy) (hjt.trans htb)
    (Compose.projAC_callAt.mp hc)
  have hFj : Anc (tr.HonestBlocksAt H) ell.frame.F B := by
    rw [hfr]
    rcases hcut with hcut | hs
    · exact (G.F_mono y i t ht0 htb hle hy jc hcut).trans hF
    · change Anc (tr.HonestBlocksAt H) (tr.state y jc).fg.F B
      rwa [hs]
  have hres' : ∀ r, ACTrace.RestartAt (tr.projAC.upTo t) y r →
      (tr.projAC.upTo t).time r ≤ t → (tr.projAC.upTo t).time r ≤ sp.ts L := by
    intro r hr hrt
    exact hres r (Compose.projAC_restartAt.mp (ACTrace.upTo_restartAt.mp hr).2) hrt
  have hWU := tr.honestBlocks_upTo_subset (H := H) hrun.time_mono ht0
  have hW : ∀ X ∈ (tr.upTo t).HonestBlocks (H t),
      Anc ((tr.upTo t).HonestBlocks (H t))
        (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload) X := by
    rintro X ⟨z, hz, q, hX⟩
    obtain ⟨q', _, hb, hs⟩ := Trace.upTo_state_exists tr hrun.time_mono z q
    have hX' : X ∈ (tr.state z q').fg.tree := hs ▸ hX
    have hgen := (G.genesis z q' t ht0 htb hb hz).2.2.2.2 X hX'
    exact hgen.mono fun Z hZ => ⟨z, hz, q', by
      rw [Trace.upTo_state tr z hb]; exact hZ⟩
  have hacc := selected_head_accepted_before_service_in hr hWU
    (g := sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload)
    (by rfl) hW hy hx hTt hcp htc hres' hsync hcatch ha hv hes hB hBr hFj
  have hBtree : B ∈ (tr.state y jc).fg.tree := by
    rcases hacc with hg | ⟨q, hq, hqt⟩
    · have hgen := (G.genesis y jc t ht0 htb hjb hy).1
      have hgenU : sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload ∈
          tr.HonestBlocksAt H := ⟨y, jc, t, ht0, hjb, hy, hgen⟩
      have heq := hU.1 (hWU hB) hgenU hg
      simpa only [heq] using hgen
    · have hqjc : q ≤ jc := by
        by_contra hn
        have hm := hrun.time_mono (Nat.le_of_not_ge hn)
        change tr.time q < _ at hqt
        linarith
      obtain ⟨ellq, hcq, heq⟩ := hq
      have hmem := (AC.accept_newU sp hr.localRun.toU hy ⟨ellq, hcq, heq⟩).1 ellq hcq
      have hq0 := (Trace.upTo_callAt tr.projAC).mp hcq
      have hqfr := S.frame y q ellq (hrun.antitone hq0.1 hy) (hq0.1.trans htb)
        (Compose.projAC_callAt.mp hq0.2)
      rw [hqfr] at hmem
      exact G.tree_mono y jc t ht0 htb hjb hy q hqjc hmem.1
  have hBframe : B ∈ (Node.frame (tr.state y jc)).tree := by
    refine ⟨hBtree, ?_⟩
    have hgen := (G.genesis y jc t ht0 htb hjb hy).2.2.2.2
    exact Compose.anc_of_anc_superset hU
      (fun Z hZ => ⟨y, jc, t, ht0, hjb, hy, hZ⟩) (by rfl) hgen
      (by rw [hfr] at hFj; exact hFj) hBtree
  have hstamp := AC.blockStamp_lt_of_acceptedBeforeU sp hr.localRun.toU hr.vstart hy hcp
    (hfr ▸ hBframe) hacc
    (fun q hq hrq => (hres' q hrq ((hrun.time_mono hq).trans hjt)).trans_lt (by linarith))
    (Or.inl htc.ge)
  have hstj := selected_read_ac_state hrun ht0 hjb hy
  have hsti := selected_read_ac_state hrun ht0 hle hy
  have hfinite : (tr.state y jc).ac.blockStamp B.root < ⊤ := by
    rw [hstj] at hstamp
    exact hstamp.trans (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _))
  rcases hcut with hcut | hs
  · refine ⟨⟨G.tree_mono y i t ht0 htb hle hy jc hcut hBtree, ?_⟩, ?_⟩
    · exact Compose.anc_of_anc_superset hU
        (fun Z hZ => ⟨y, i, t, ht0, hle, hy, hZ⟩) (by rfl)
        (G.genesis y i t ht0 htb hle hy).2.2.2.2 hF
        (G.tree_mono y i t ht0 htb hle hy jc hcut hBtree)
    · rw [← hsti]
      apply Compose.blockStamp_finite hr.localRun hy hcut _ (hstj.symm ▸ hfinite)
      intro r hjr hri hrr
      have hb := hres' r hrr (hle r hri)
      change tr.time r ≤ sp.ts L at hb
      have hm := hrun.time_mono hjr
      rw [htc] at hm
      linarith
  · exact ⟨hs ▸ hBframe, hs ▸ hfinite⟩

end Consensus.Goldilocks.Generic

end
