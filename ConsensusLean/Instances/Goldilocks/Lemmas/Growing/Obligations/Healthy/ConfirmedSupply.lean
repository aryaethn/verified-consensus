module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Frame
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.UpdateReadAfter
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.ReportCover
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.OperationalUnanimous
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.UpdateCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectionCover
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.Seed
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Constant
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation

public section

/-! # The operational proposal's fresh locks and reads under growing faults

After the drain, the operational proposal of a slot reaches every honest reader's confirmed read:

* `operational_update_fresh_lock_at`: every update of the post-drain operational proposal `P` of
  slot `u`, by a node honest at it, writes the fresh fast lock `(P, u, true, e)`, `e ≥ u + 2`;
* `operational_proposal_read_after_at`: with those locks, every reader honest at `t_u + 6Δ` holds
  `P` under its confirmed read at the first cut after it (`operational_update_read_after_at`).

Each node is honest at its own cut or read; ancestry is in the blocks held while honest. -/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g ΔF a b : Time}
variable {hold : Time}

/-- The frame of a node honest at a cut is well formed. -/
private theorem frameOK_state_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini) {y : Fin sp.n}
    {i : Nat} (hy : y ∈ H (tr.time i)) : FrameOK (Node.frame (tr.state y i)) := by
  have h := Compose.frameOK_state (hrun.upTo (hrun.time_nonneg i)).toLocalRun hy i
  rwa [RunTrace.upTo_state_of_le hrun.time_mono le_rfl] at h

/-- A fast update writes its fast lock with an expiry of at least `u + 2` (`s + k` or
`fastExpiry`), so it is live at every `t` of slot at most `u + 2`. -/
private theorem fastLock_mem_updateConfirmation_floor {FGP : Type} {A : AC.ACState sp.n}
    {Φ : AC.Frm sp.n FGP} {t : Time} {u : Nat} {P : AC.Blk sp.n FGP} (hPt : P ∈ Φ.tree)
    (hva : Φ.viableAncestor P = P) (hconf : AC.getConfirmation sp A Φ u = some P)
    (hnv : ¬ AC.conflictsWithLock sp A.locks Φ t P) (hfast : AC.fastSelect sp A Φ u P = some P)
    (hage : sp.slot t ≤ u + 2)
    (hcap : ∀ l ∈ A.locks, l.expiry ≤ l.slot + sp.k) (hu : u ≤ sp.slot t) :
    ∃ e, u + 2 ≤ e ∧
      (⟨P.root, u, true, e⟩ : AC.Lock) ∈ (AC.updateConfirmation sp A Φ t u).locks := by
  have hD := Obligations.UpTo.deepest_of_subset (S := {B | B ∈ {B | B ∈
      AC.confirmationPath sp Φ P ∧ ¬ AC.conflictsWithLock sp A.locks Φ t B} ∧
      AC.FastTest sp A Φ u B}) hfast
    (fun B hB => ⟨hB.1.1, hB.2⟩)
    ⟨⟨(AC.deepest_mem hfast).1.1, hnv⟩, (AC.deepest_mem hfast).1.2⟩
  unfold AC.updateConfirmation
  simp only [hconf]
  rw [ite_eq_right hnv]
  rw [AC.updateLatestConfirmed_keeps_locks]
  exact ⟨_, AC.le_fastExpiry sp _ _ _ _ hcap hu, ⟨P.root, u, true, _⟩,
    Or.inr ⟨_, Or.inl ⟨P, hD, rfl⟩, rfl⟩, P, hPt, rfl,
    hage.trans (AC.le_fastExpiry sp _ _ _ _ hcap hu), by rw [hva]⟩

/-- **The fresh fast lock at an actual update.** Every update of slot `u` after the drain, by a
node honest at it, writes `(P, u, true, e)` for the actual designated proposal `P` of slot `u`,
whose proposer is honest through `t_u + Δ`, with an expiry `e ≥ u + 2`. -/
theorem operational_update_fresh_lock_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {p : Fin sp.n} {k u : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hhold : p ∈ H (sp.ts u + sp.Δ)) (hdesignated : p = proposer u)
    (hactual : tr.ProposesAt p k P) (hPs : P.slot = u) (hR : drainTime sp a ≤ sp.ts u)
    (hgu : AC.gbar g + 4 * sp.Δ ≤ sp.ts u) (hTb : sp.ts u + 6 * sp.Δ ≤ b)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j)) {ell : ACLabel (goldilocksNode sp)}
    (hup : AC.UpdateAt tr.projAC y j u ell) :
    ∃ e, u + 2 ≤ e ∧ (⟨P.root, u, true, e⟩ : AC.Lock) ∈ (tr.projAC.post j).locks := by
  have hΔ := sp.toParams.hΔ
  have ht : tr.time j = sp.ts u + 6 * sp.Δ := hup.2.2.1
  obtain ⟨hPt, hconf, hnv, hfast, hpost, -⟩ :=
    operational_update_selection_proof_at hp hhold hdesignated hactual hPs hR hgu hTb hy hup
  have hframe := Compose.Growing.frame_of_projAC_at hp.run hy hup.1
  have hPj : P ∈ (Node.frame (tr.state y j)).tree := hframe ▸ hPt
  have hPU : P ∈ tr.HonestBlocksAt H :=
    ⟨y, j, tr.time j, hp.run.time_nonneg j, fun q hq => hp.run.time_mono hq.le, hy, hPj.1⟩
  have hun0 := hp.operational_unanimous_at hhold hdesignated hactual hPs hR
    (show sp.ts u ≤ b by linarith only [hTb, hΔ])
  have hun : ∀ z q e, z ∈ H (tr.time q) → AC.VoteAt tr.projAC z q e → tr.time q ≤ b →
      e.msg.slot = u → e.msg.head = P.root :=
    fun z q e hz hv hqb hs => hun0 z q e hz hv hs hqb
  have hRnext := hR.trans ((AC.ts_le_iff sp).mpr
    (show (u : Int) ≤ (u + 1 : Nat) by exact_mod_cast Nat.le_succ u))
  have hu : 0 < u := by
    rw [drainTime_eq] at hR
    have := (AC.ts_le_iff sp).mp hR
    exact (Nat.succ_pos _).trans_le (by exact_mod_cast this)
  obtain ⟨v, r, m, S, hseed, hrb, -, hrt⟩ := hp.reset_seed_before_slot_at hRnext
  have hSP := high_origins_before_next_slot_below_at hp hPU hun hgu hRnext
    (by linarith only [hTb, hΔ]) hseed hrt hrb
  have hjb : tr.time j ≤ b := ht ▸ hTb
  have hslot : sp.slot (tr.time j) = u + 1 := by
    rw [ht]
    apply AC.slot_of_mem sp (u + 1)
    · simp only [AC.ACParams.ts]; push_cast; linarith only [hΔ]
    · simp only [AC.ACParams.ts]; push_cast; linarith only [hΔ]
  have hva : (Node.frame (tr.state y j)).viableAncestor P = P := by
    apply AC.viableAncestor_self (frameOK_state_at hp.run hy) hPj
    exact (hp.held_target_ancestor_candidate_at_state_covered_at (hp.run.time_nonneg j)
      (fun q hq => hp.run.time_mono hq.le) hy hjb hPj hseed hrb hSP
      (Healing.Growing.ResetPremisesUpTo.compatibleWithOrigins_iff.2
        ⟨fun x q l B hqe ho => (high_origin_compatible_before_update_at hp hPU hPs hu hun
          hgu hRnext hTb ho ((hp.run.time_mono hqe.le).trans ht.le)).symm,
        fun hc D l hD hl =>
          (Healing.Growing.healed_member_compatible_before_update_at hp hc hPU hPs hu hun
            hgu hRnext hTb D l hD.healedOrigin (by omega)).symm⟩)).symm
  rw [hpost]
  have hr := (Compose.goldilocks_ac_projection_from
    (hp.run.upTo (hp.run.time_nonneg j)) (hp.noColl.upTo (tr.time j))).localRun
  rw [RunTrace.upTo_projAC] at hr
  have hwf := AC.locksWF_state hr hp.run.vstart hy j
  rw [Trace.upTo_state tr.projAC y (fun _ hq => hp.run.time_mono hq.le)] at hwf
  exact fastLock_mem_updateConfirmation_floor hPt (hframe ▸ hva) hconf hnv hfast
    (by rw [hslot]; exact Nat.le_succ _)
    (fun l hl => hwf.cap hl) (by omega)

/-- **Every reader honest at `t_u + 6Δ` holds the operational proposal** under its confirmed read
at the first cut after `t_u + 6Δ`, when every update of slot `u` by a node honest at it writes the
fresh fast lock. -/
theorem operational_proposal_read_after_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {p : Fin sp.n} {k u : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hhold : p ∈ H (sp.ts u + sp.Δ)) (hdesignated : p = proposer u)
    (hactual : tr.ProposesAt p k P) (hPs : P.slot = u) (hR : drainTime sp a ≤ sp.ts u)
    (hgu : AC.gbar g + 4 * sp.Δ ≤ sp.ts u) (hTb : sp.ts u + 6 * sp.Δ ≤ b)
    (hlocks : ∀ y j (ell : ACLabel (goldilocksNode sp)), y ∈ H (tr.time j) →
      AC.UpdateAt tr.projAC y j u ell →
      ∃ e, u + 2 ≤ e ∧ (⟨P.root, u, true, e⟩ : AC.Lock) ∈ (tr.projAC.post j).locks) :
    ∀ y J, y ∈ H (sp.ts u + 6 * sp.Δ) → Regimes.CutAfter tr J (sp.ts u + 6 * sp.Δ) →
      Anc (tr.HonestBlocksAt H) P (Regimes.readAfter tr y J (sp.ts u + 6 * sp.Δ)) := by
  intro y J hy hJ
  have hstart : sp.ts (sp.slot (AC.gbar g) + 1 : Nat) ≤ sp.ts u := by
    have hg := (AC.ts_le_iff_le_slot sp (AC.gbar_nonneg g) (sp.slot (AC.gbar g))).mpr le_rfl
    have hbound : sp.ts (sp.slot (AC.gbar g) + 1 : Nat) =
        sp.ts (sp.slot (AC.gbar g)) + 4 * sp.Δ := by
      simp only [AC.ACParams.ts]; push_cast; ring
    rw [hbound]
    linarith
  obtain ⟨j, ell, hup⟩ := hp.update_call_of_awake hy hstart hTb
  have ht : tr.time j = sp.ts u + 6 * sp.Δ := hup.2.2.1
  exact operational_update_read_after_at hp hhold hdesignated hactual hPs hR hgu hTb hy hup
    (hlocks y j ell (ht ▸ hy) hup) hJ

end Consensus.Goldilocks.Healing.Growing

end
