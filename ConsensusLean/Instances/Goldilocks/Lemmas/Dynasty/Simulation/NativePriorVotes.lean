module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeHealthyPrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeFinalizedHead
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Confirmed
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.CarryPrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Timing
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Prior native votes force the receiving head walk -/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Actual prior-slot votes are transported to the receiver's own honest
prefix before invoking the shared AC carry argument. -/
theorem projectedTrace_honest_prefix_of_prior_votes
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {g b : Time} (hnet : rho.log.PSync rho.point g) (hb : b ≤ rho.horizon)
    (hboot : ∀ v t, max g 0 ≤ t → t ≤ rho.horizon →
      t ≤ max g 0 + E.ΔAC - 1 → v ∉ rho.faultyAt t → E.awake v t = true)
    (hawake : ∀ y t, rho.key y ∉ rho.faultyAt t → AC.gbar g ≤ t → t ≤ b →
      (projectedTrace S epochOf rho hn).awake y t)
    (hf : ∀ t, 0 ≤ t → t ≤ b →
      3 * ({x | rho.key x ∉ rho.faultyAt t}ᶜ : Set (Fin (Fintype.card V))).ncard ≤
        Fintype.card V - 1)
    (hcs : ∀ t, 0 ≤ t → t ≤ b → ∀ s : Nat,
      AC.gbar g ≤ (S.params (pubOf E) hn).ts s → (S.params (pubOf E) hn).ts s ≤ t →
      2 * ((voteK S epochOf rho).committee s ∩ {x | rho.key x ∉ rho.faultyAt t}ᶜ).ncard <
        (S.params (pubOf E) hn).committeeSize)
    (hnr : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).projAC.RestartAt y j →
      (projectedTrace S epochOf rho hn).time j ≤ b →
      (projectedTrace S epochOf rho hn).time j ≤ AC.gbar g)
    {s : Nat} (hm : AC.gbar g + 4 * (S.params (pubOf E) hn).Δ ≤
      (S.params (pubOf E) hn).ts s)
    (hmb : (S.params (pubOf E) hn).ts (s + 1 : Nat) + (S.params (pubOf E) hn).Δ ≤ b)
    {B : Blk (S.params (pubOf E) hn)}
    (hheads : ∀ x j ev, rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      AC.VoteAt (projectedTrace S epochOf rho hn).projAC x j ev → ev.msg.slot = s →
      AC.VoteExtends ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {x | rho.key x ∉ rho.faultyAt t})) ev.msg B)
    {y : Fin (Fintype.card V)} {i : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hc : AC.CastAt (projectedTrace S epochOf rho hn).projAC y i ell e)
    (hes : e.msg.slot = s + 1)
    (hB : B ∈ ell.frame.viableTree
      (AC.voterBlockTree (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)))
    (haB : ell.frame.Anc (AC.getAnchor (S.params (pubOf E) hn) e.readPoint ell.frame
      ((projectedTrace S epochOf rho hn).time i)) B) :
    ell.frame.Anc B (AC.getHead (S.params (pubOf E) hn) e.readPoint ell.frame
      ((projectedTrace S epochOf rho hn).time i)
      (ell.frame.viableTree
        (AC.voterBlockTree (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)))
      (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)) s) := by
  let sp := S.params (pubOf E) hn
  let tr := projectedTrace S epochOf rho hn
  let H := fun t => {x | rho.key x ∉ rho.faultyAt t}
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hr := hac.localRun
  have hd := hr.time_nonneg i
  change 0 ≤ tr.time i at hd
  have hci := (Trace.upTo_callAt _).mpr ⟨le_rfl, hc.1⟩
  have hri := (hac.upTo hd).localRun
  have hcast : AC.CastAt (tr.projAC.upTo (tr.time i)) y i ell e := ⟨hci, hc.2⟩
  have hslot := (AC.castAt_specU hri.toU hy hcast).2.1.symm.trans hes
  change sp.slot (tr.time i) = s + 1 at hslot
  have ht := AC.vote_time_leU hri.toU hy ⟨ell, hcast⟩
  change tr.time i ≤ sp.ts (sp.slot (tr.time i)) + sp.Δ at ht
  rw [hslot] at ht
  have hstart : sp.ts (s + 1 : Nat) ≤ tr.time i :=
    (AC.ts_le_iff_le_slot sp hd _).2 (by rw [hslot])
  have hstep : sp.ts (s + 1 : Nat) = sp.ts s + 4 * sp.Δ := AC.ts_succ s
  have hS := projectedTrace_healthyBaseUpTo S epochOf rho hn hv hcol hnet hd
    ((ht.trans hmb).trans hb) hboot
    (fun x hx t hgt htd => hawake x t (hr.antitone htd hx) hgt (htd.trans (ht.trans hmb)))
    (hf _ hd (ht.trans hmb)) (hcs _ hd (ht.trans hmb))
  have hPhi := AC.frameIn_of_callAt hS.run.localRun hy hci
  have hsub := RunTrace.honestBlocks_upTo_subset (H := H) hr.time_mono hd
  have hheads' : ∀ x ∈ H (tr.time i), ∀ j ev,
      AC.VoteAt (tr.projAC.upTo (tr.time i)) x j ev → ev.msg.slot = s →
      AC.VoteExtends ((tr.upTo (tr.time i)).HonestBlocks (H (tr.time i))) ev.msg B := by
    intro x hx j ev hvote hs
    obtain ⟨ellx, hcx, hex⟩ := hvote
    obtain ⟨hjd, hcx'⟩ := (Trace.upTo_callAt _).mp hcx
    obtain ⟨R, hR, hRr, _⟩ := AC.honest_headU hS.run.toU hx ⟨ellx, hcx, hex⟩
    obtain ⟨R', hR', hR'r, hBR⟩ :=
      hheads x j ev (hr.antitone hjd hx) ⟨ellx, hcx', hex⟩ hs
    have he : R' = R := hr.coherent.1 hR' (hsub hR) (hR'r.trans hRr.symm)
    exact ⟨R, hR, hRr,
      projectedTrace_anc_upTo_of_right S epochOf rho hn hv hcol hd hR (he ▸ hBR)⟩
  have hrestarts : ∀ x ∈ H (tr.time i), ∀ q,
      ACTrace.RestartAt (tr.projAC.upTo (tr.time i)) x q → tr.time q ≤ AC.gbar g := by
    intro x hx q hq
    obtain ⟨hqd, hq⟩ := ACTrace.upTo_restartAt.mp hq
    exact hnr x q (hr.antitone hqd hx) hq (hqd.trans (ht.trans hmb))
  have hcarry := AC.honest_batch_carry_before hS hy hcast hes hm
    (by change sp.ts s + 2 * sp.Δ ≤ tr.time i
        rw [hstep] at hstart; linarith [sp.toParams.hΔ]) le_rfl
    (fun k _ t _ => by
      apply Compose.ac_deadline_le_of_restarts (a := sp.ts s)
      intro r _ hrs
      have := hrestarts y hy r hrs
      change tr.time r ≤ _
      linarith [sp.toParams.hΔ])
    (fun k _ hrs => by
      have := hrestarts y hy k hrs
      change tr.time k < _
      linarith [sp.toParams.hΔ])
    (fun x hx j ev hvote hs R hR hRr => by
      obtain ⟨R', hR', hR'r, hBR⟩ := hheads' x hx j ev hvote hs
      have he : R' = R := hS.run.localRun.coherent.1 hR' hR (hR'r.trans hRr.symm)
      exact (Anc.mono hPhi.2 (hPhi.1.rooted.2 B (Frame.viableTree_subset hB).1)).trans
        (he ▸ hBR))
  have hex := AC.honest_votes_in_slot_before hS hm
    (by change sp.ts s + sp.Δ ≤ tr.time i
        rw [hstep] at hstart; linarith [sp.toParams.hΔ])
    (fun x hx r _ hrs => by
      have := hrestarts x hx r hrs
      rw [AC.ts_sub_one]
      change tr.time r ≤ _
      linarith [sp.toParams.hΔ])
  rw [← AC.viableTree_voteDomain_eq_of_viable ⟨B, hB⟩]
  exact AC.honest_prefix_of_carry sp hS.run (voteK S epochOf rho) hS.hT hS.hsize
    (hS.cs2 s (by linarith [sp.toParams.hΔ])
      (by change sp.ts s ≤ tr.time i; linarith [sp.toParams.hΔ])) hy hcast hes
    hheads' (fun x hx hxK => by
      obtain ⟨j, ev, hvote, hs, _⟩ := hex x hx hxK
      exact ⟨j, ev, hvote, hs⟩)
    hcarry (AC.viableTree_voterBlockTree_subset_voteDomain hB) haB

end Consensus.Goldilocks.Dynasty.Simulation

end
