module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.PSync
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.CorrectLocal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Batch
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Pool
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Prefix

public section

/-! # Pool evidence after timely processing

A compromised voter can fill both of its pool places before its genuine vote arrives.
Processing therefore gives membership or equivocation evidence, and both survive until
the joined updater's read. No honesty of the voter after its cast is used.
-/

namespace Consensus.Goldilocks.Simulation

open AC (ACParams)

private theorem pool_evidence_at_update {sp : ACParams} {FGP : Type}
    {H : Set (Fin sp.n)} {U : Set (AC.Blk sp.n FGP)}
    {tr : AC.GTrace sp FGP} {ini : Fin sp.n → AC.ACState sp.n}
    (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U tr ini)
    {w : Fin sp.n} (hw : w ∈ H) {c m : Nat} {ℓ}
    (hu : AC.UpdateAt tr w c m ℓ) {k : Nat} {v : AC.Vote sp.n}
    (hkc : k ≤ c) (hlo : sp.ts m ≤ tr.time k)
    (hhi : tr.time k < sp.ts m + 2 * sp.Δ)
    (hp : tr.ProcessAt w k v) (hslot : v.slot = m) :
    v ∈ (tr.state w c).pool m ∨
      v.val ∈ AC.equivocators {a | a ∈ (tr.state w c).pool m} := by
  have hΔ := sp.toParams.hΔ
  have htc : tr.time c = sp.ts m + 6 * sp.Δ := hu.2.2.1
  have hkc' : k < c := lt_of_le_of_ne hkc (by rintro rfl; linarith)
  have hts : sp.ts (m + 1 : Nat) = sp.ts m + 4 * sp.Δ := by
    simp only [ACParams.ts]; push_cast; ring
  have hsk : sp.slot (tr.time k) = m :=
    AC.slot_of_mem sp m hlo (by rw [hts]; linarith)
  have hrs := Compose.update_restarts hr hw hu
  have hnr : ∀ r, k + 1 ≤ r → r < c → ¬ tr.RestartAt w r := by
    rintro r hrk hrc ⟨ℓr, hcr, hrr⟩
    obtain ⟨u, -, hu', -, hprev⟩ := hr.sleep_of_restart w hw r ℓr hcr hrr
    obtain ⟨ℓ', hc', -⟩ := hp
    have h₁ := hprev k (by omega) ℓ' hc'
    have h₂ := hrs r hrc.le ⟨ℓr, hcr, hrr⟩
    linarith
  have hm := AC.pool_mono hr hw (show k + 1 ≤ c by omega) hnr m
  have h := AC.held_of_processAtU hr.toU hw hp (by rw [hslot, hsk]; omega) (by rw [hslot, hsk])
  rw [hslot] at h
  exact AC.backed_mono (P := {u | u ∈ (tr.state w (k + 1)).pool m})
    (Q := {u | u ∈ (tr.state w c).pool m}) (fun _ hu => hm hu) h

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State}

private theorem pool_evidence_at_update_with
    {law : OnBlockLaw sp.toParams (AC.Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)}
    (run : Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {w : Fin sp.n} {c m : Nat} {ℓ}
    (hw : w ∈ H (tr.time c))
    (hu : AC.UpdateAt tr.projAC w c m ℓ)
    {k : Nat} {v : AC.Vote sp.n} (hkc : k ≤ c)
    (hlo : sp.ts m ≤ tr.time k)
    (hhi : tr.time k < sp.ts m + 2 * sp.Δ)
    (hp : tr.projAC.ProcessAt w k v) (hslot : v.slot = m) :
    v ∈ (tr.state w c).ac.pool m ∨
      v.val ∈ AC.equivocators {a | a ∈ (tr.state w c).ac.pool m} := by
  have hm := run.time_mono
  have hst : (tr.projAC.upTo (tr.time c)).state w c = (tr.state w c).ac := by
    rw [Trace.upTo_state tr.projAC w (fun q hq => hm hq.le)]
    exact Compose.Growing.SleepyKernel.projAC_state_at run hw
  have he := pool_evidence_at_update (acRun.upTo (run.time_nonneg c)).localRun hw
    ((AC.upTo_updateAt hm).mpr ⟨le_rfl, hu⟩) hkc hlo hhi
    ((ACTrace.upTo_processAt (A := AC.goldilocksAC sp _)).mpr ⟨hm hkc, hp⟩) hslot
  rwa [hst] at he

/-- A slot vote reaches a joined updater as the vote itself or as evidence that its
validator equivocated, on any Goldilocks run under any execution law, from its growing AC run.
Honesty at the cast does not prohibit later forged
votes. The only network input is the message service of post-stop service. -/
theorem outage_pool_delivery_with
    {law : OnBlockLaw sp.toParams (AC.Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)}
    (run : Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini) {g : Time}
    (hs : Generic.PostStopService tr H g) :
    ∀ w c m ℓ, w ∈ H (tr.time c) → AC.UpdateAt tr.projAC w c m ℓ →
      g ≤ sp.ts m + sp.Δ →
      ∀ x i e, x ∈ H (tr.time i) → AC.VoteAt tr.projAC x i e → e.msg.slot = m →
        e.msg ∈ (tr.state w c).ac.pool m ∨
          e.msg.val ∈ AC.equivocators {v | v ∈ (tr.state w c).ac.pool m} := by
  intro w c m ℓ hw hu hstop x i e hx hvote hes
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have htc : tr.time c = sp.ts m + 6 * sp.Δ := hu.2.2.1
  have hr := (acRun.upTo (run.time_nonneg c)).localRun
  have hu' : AC.UpdateAt (tr.projAC.upTo (tr.time c)) w c m ℓ :=
    (AC.upTo_updateAt run.time_mono).mpr ⟨le_rfl, hu⟩
  have hrsy : ∀ r ≤ c, tr.RestartAt w r → tr.time r ≤ sp.ts m := by
    intro r hrc hrs
    exact Compose.update_restarts hr hw hu' r hrc
      (ACTrace.upTo_restartAt.mpr ⟨run.time_mono hrc, Compose.projAC_restartAt.mpr hrs⟩)
  have hrx := (acRun.upTo (run.time_nonneg i)).localRun
  have hv' : AC.VoteAt (tr.projAC.upTo (tr.time i)) x i e := AC.upTo_voteAt.mpr ⟨le_rfl, hvote⟩
  have hsl := (AC.vote_signer_slot hrx hx hv').2
  have hτ := AC.vote_time_leU hrx.toU hx hv'
  change tr.time i ≤ sp.ts (sp.slot (tr.time i)) + sp.Δ at hτ
  change e.msg.slot = sp.slot (tr.time i) at hsl
  rw [← hsl, hes] at hτ
  have hmτ : sp.ts m ≤ tr.time i :=
    (AC.ts_le_iff_le_slot sp (run.time_nonneg i) m).mpr (by rw [← hsl, hes])
  have hdl : ∀ k ≤ c, tr.deadline w k (max (tr.time i) g) sp.Δ ≤ sp.ts m + 2 * sp.Δ := by
    intro k hk
    have h := Compose.deadline_le_of_restarts
      (fun k' hk' hr' => hrsy k' (hk'.trans hk) hr')
      (max (tr.time i) g) sp.Δ
    have h₁ : max (max (tr.time i) g) (sp.ts m) ≤ sp.ts m + sp.Δ :=
      max_le (max_le hτ hstop) (by linarith)
    linarith
  have hj : tr.IsCall w c := ⟨_, Compose.projAC_callAt.mp hu.1⟩
  have hi : tr.SendOrAdmitAt x i e.msg := by
    obtain ⟨l, hc, he⟩ := hvote
    exact ⟨l, Compose.projAC_callAt.mp hc, Or.inl ⟨e, he, rfl⟩⟩
  obtain ⟨k, hkc, hik, hp, hkdl⟩ := hs.message x i e.msg hx hi w c hw hj
    (by linarith [hdl c le_rfl])
  have hpA : tr.projAC.ProcessAt w k e.msg := by
    rcases hp with ⟨l, hc, hm⟩ | ⟨l, hc, hm⟩
    · exact ⟨l, Compose.projAC_callAt.mpr hc, Or.inl hm⟩
    · exact ⟨l, Compose.projAC_callAt.mpr hc, Or.inr hm⟩
  exact pool_evidence_at_update_with run acRun hw hu hkc (hmτ.trans hik)
    (hkdl.trans_le (hdl k hkc)) hpA hes

/-- A slot vote reaches a joined updater as the vote itself or as evidence that its
validator equivocated, on any Goldilocks run. Honesty at the cast does not prohibit later forged
votes. The only network input is the message service of post-stop service. -/
theorem outage_pool_delivery_at (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {g : Time} (hs : Generic.PostStopService tr H g) :
    ∀ w c m ℓ, w ∈ H (tr.time c) → AC.UpdateAt tr.projAC w c m ℓ →
      g ≤ sp.ts m + sp.Δ →
      ∀ x i e, x ∈ H (tr.time i) → AC.VoteAt tr.projAC x i e → e.msg.slot = m →
        e.msg ∈ (tr.state w c).ac.pool m ∨
          e.msg.val ∈ AC.equivocators {v | v ∈ (tr.state w c).ac.pool m} :=
  outage_pool_delivery_with hrun (Compose.Growing.goldilocks_ac_projection_from hrun hnc) hs

end Consensus.Goldilocks.Simulation
