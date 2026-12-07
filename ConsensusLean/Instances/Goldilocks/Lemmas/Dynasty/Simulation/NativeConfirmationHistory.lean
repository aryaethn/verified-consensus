module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeHealthyPrefix
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.FGProjection
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.DrivenProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ACSync
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FreshUpdate
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

local notation "sp" => (S.params (pubOf E) hn)
local notation "tr" => (projectedTrace S P rho hn)
local notation "H" => (fun (t : Time) =>
  Set.ofPred (fun (x : Fin (Fintype.card V)) => rho.key x ∉ rho.faultyAt t))

variable (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
  {g b : Time} (hnet : rho.log.PSync rho.point g) (hb : b ≤ rho.horizon)
  (hboot : ∀ v t, max g 0 ≤ t → t ≤ rho.horizon →
    t ≤ max g 0 + E.ΔAC - 1 → v ∉ rho.faultyAt t → E.awake v t = true)
  (hawake : ∀ y t, rho.key y ∉ rho.faultyAt t → AC.gbar g ≤ t → t ≤ b →
    (projectedTrace S P rho hn).awake y t)
  (hf : ∀ d, 0 ≤ d → d ≤ b →
    3 * ({x | rho.key x ∉ rho.faultyAt d}ᶜ : Set (Fin (Fintype.card V))).ncard ≤ Fintype.card V - 1)
  (hcs : ∀ d, 0 ≤ d → d ≤ b → ∀ s : Nat,
    AC.gbar g ≤ (S.params (pubOf E) hn).ts s → (S.params (pubOf E) hn).ts s ≤ d →
    2 * ((voteK S P rho).committee s ∩ {x | rho.key x ∉ rho.faultyAt d}ᶜ).ncard <
      (S.params (pubOf E) hn).committeeSize)
  {u : Nat} (hmargin : AC.gbar g + 2 * (S.params (pubOf E) hn).Δ ≤ (S.params (pubOf E) hn).ts u)
  (hnr : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time j) →
    (projectedTrace S P rho hn).projAC.RestartAt y j →
      (projectedTrace S P rho hn).time j ≤ AC.gbar g)
  (hjoin : ∀ x, rho.key x ∉ rho.faultyAt
      ((S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ) →
    AC.JoinedAt (projectedTrace S P rho hn).projAC x
      ((S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ))
  {B : Blk (S.params (pubOf E) hn)} (hBs : B.slot = u)
  {z : Fin (Fintype.card V)} {q a : Nat}
  (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
    (projectedTrace S P rho hn) z q a B)
  (hz : rho.key z ∉ rho.faultyAt ((projectedTrace S P rho hn).time a))
  (hta : (projectedTrace S P rho hn).time a = (S.params (pubOf E) hn).ts u)
  (hun : ∀ x i e, rho.key x ∉ rho.faultyAt ((projectedTrace S P rho hn).time i) →
    AC.VoteAt (projectedTrace S P rho hn).projAC x i e →
    e.msg.slot = u → e.msg.head = B.root)

include hv hcol hnet hb hboot hawake hf hcs in
private theorem healthy_prefix {k : Nat} (hkb : (tr).time k ≤ b) :
    AC.HealthyBaseUpTo (voteK S P rho) ((tr).projAC.upTo ((tr).time k)) (H ((tr).time k))
      (((tr).upTo ((tr).time k)).HonestBlocks (H ((tr).time k)))
      (NodeAsChainShape.CanonicalTrace.runProposer rho hn) g ((tr).time k) := by
  have hac := projectedTrace_acRun S P rho hn hv rfl hcol
  exact projectedTrace_healthyBaseUpTo S P rho hn hv hcol hnet
    (hac.localRun.time_nonneg k) (hkb.trans hb) hboot
    (fun y hy t hgt htk => hawake y t (hac.localRun.antitone htk hy) hgt (htk.trans hkb))
    (hf _ (hac.localRun.time_nonneg k) hkb)
    (hcs _ (hac.localRun.time_nonneg k) hkb)

include hv hcol hnet hb hboot hawake hf hcs hmargin hnr hjoin hBs ho hz hta hun in
private theorem early_pool {y : Fin (Fintype.card V)} {k : Nat}
    (hy : y ∈ H ((tr).time k)) {ell : ACLabel (goldilocksNode sp)}
    (hu : AC.UpdateAt (tr).projAC y k u ell) (hkb : (tr).time k ≤ b)
    (hB : B ∈ ell.frame.tree) :
    ∀ x ∈ H ((tr).time k), x ∈ (voteK S P rho).committee u →
      ∃ v ∈ ((tr).projAC.state y k).pool u, v.val = x ∧ v.head = B.root ∧
        AC.resolutionTime ((tr).projAC.state y k) ell.frame v <
          AC.ETime.of ((sp).ts u + 2 * (sp).Δ) ∧
        ∀ v' ∈ ((tr).projAC.state y k).pool u, v'.val = x → v' = v := by
  have hac := projectedTrace_acRun S P rho hn hv rfl hcol
  have hS := healthy_prefix S P rho hn hv hcol hnet hb hboot hawake hf hcs hkb
  have hΔ := (sp).toParams.hΔ
  have hkt : (tr).time k = (sp).ts u + 6 * (sp).Δ := hu.2.2.1
  have hlate : (sp).ts u + 2 * (sp).Δ ≤ (tr).time k := by linarith
  have hgu : AC.gbar g ≤ (sp).ts u := by linarith
  have hsync := nativeACTrace_syncACAt S P rho hn hv hcol hnet
  rw [← projectedTrace_projAC] at hsync
  have hsync' : SyncACAt (goldilocksNode sp) H ((tr).HonestBlocksAt H) g ((sp).ts u)
      (tr).projAC := by
    constructor
    · intro x i m hx hi hgi hit y j lr hy hj ht
      exact hsync.1 x i m hx hi hgi (hit.trans (by linarith)) y j lr hy hj ht
    · intro x i C hx hi hgi hit y j lr hy hj ht hF
      exact hsync.2 x i C hx hi hgi (hit.trans (by linarith)) y j lr hy hj ht hF
  obtain ⟨_, _, _, _, _, ha, _, _⟩ := (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho
  obtain ⟨ha', hat⟩ := projected_accept_ac_next S P rho hn ha
  have hza : z ∈ H ((tr).time (a + 1)) := by rwa [hat]
  have hbs := Healing.Growing.blockStamp_early_of_historical_acceptance_atWith
    hac hsync' hgu hza ha' (hat.trans hta) hy hu.1 hlate (fun j hj h =>
      hnr y j (hac.localRun.antitone (hac.localRun.time_mono hj) hy) h) hB
  have hvotes := AC.honest_votes_of_joined_before hS hgu
    (show (sp).ts u + (sp).Δ ≤ (tr).time k by linarith) (fun x hx j hj ht => by
      have hj' := (ACTrace.upTo_restartAt.mp hj).2
      exact hjoin x (hac.localRun.antitone (by linarith) hx) j hj' ht)
  apply Healing.Growing.unanimous_early_pool_of_blockStamp_atWith hac hS hmargin hBs
    hun hy hu.1 hlate (fun j hj h =>
      hnr y j (hac.localRun.antitone (hac.localRun.time_mono hj) hy) h) hB hbs
  intro x hx hxK
  obtain ⟨i, e, hi, hs, hit⟩ := hvotes x hx hxK
  exact ⟨i, e, (AC.upTo_voteAt.mp hi).2, hs, hit.trans (by linarith)⟩

include hv hcol hnet hb hboot hawake hf hcs hmargin hnr hjoin hBs ho hz hta hun in
/-- The native receiver has at least half the committee in honest pooled
validators, charged at its actual update clock. -/
theorem projectedTrace_received_honest_majority_of_unanimous_votes
    {y : Fin (Fintype.card V)} {k : Nat} (hy : y ∈ H ((tr).time k))
    {ell : ACLabel (goldilocksNode sp)} (hu : AC.UpdateAt (tr).projAC y k u ell)
    (hkb : (tr).time k ≤ b) (hB : B ∈ ell.frame.tree) :
    (sp).committeeSize ≤ 2 * {x | x ∈ H ((tr).time k) ∧
      ∃ v ∈ ((tr).projAC.state y k).pool u, v.val = x}.ncard := by
  have hp := early_pool S P rho hn hv hcol hnet hb hboot hawake hf hcs hmargin hnr
    hjoin hBs ho hz hta hun hy hu hkb hB
  have hS := healthy_prefix S P rho hn hv hcol hnet hb hboot hawake hf hcs hkb
  have hncard := Set.ncard_le_ncard (s := (voteK S P rho).committee u ∩ H ((tr).time k))
    (t := {x | x ∈ H ((tr).time k) ∧ ∃ v ∈ ((tr).projAC.state y k).pool u, v.val = x})
    (fun x hx => by
      obtain ⟨v, hv, hval, _⟩ := hp x hx.2 hx.1
      exact ⟨hx.2, v, hv, hval⟩)
  have hsplit : ((voteK S P rho).committee u ∩ H ((tr).time k)).ncard +
      ((voteK S P rho).committee u ∩ (H ((tr).time k))ᶜ).ncard = (sp).committeeSize := by
    rw [← hS.hsize u]
    exact Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _ (Set.toFinite _)
  have hkt : (tr).time k = (sp).ts u + 6 * (sp).Δ := hu.2.2.1
  have hΔ := (sp).toParams.hΔ
  have hhalf := hS.cs2 u (by linarith) (by linarith)
  omega

include hv hcol hnet hb hboot hawake hf hcs hmargin hnr hjoin hBs ho hz hta hun in
/-- Every pooled vote honest at the actual update clock has strict early
resolution, including votes admitted by a different path from the batch. -/
theorem projectedTrace_resolution_before_of_unanimous_votes
    {y : Fin (Fintype.card V)} {k : Nat} (hy : y ∈ H ((tr).time k))
    {ell : ACLabel (goldilocksNode sp)} (hu : AC.UpdateAt (tr).projAC y k u ell)
    (hkb : (tr).time k ≤ b) (hB : B ∈ ell.frame.tree) :
    ∀ v ∈ ((tr).projAC.state y k).pool u, v.val ∈ H ((tr).time k) →
      AC.resolutionTime ((tr).projAC.state y k) ell.frame v <
        AC.ETime.of ((sp).ts u + 2 * (sp).Δ) := by
  have hp := early_pool S P rho hn hv hcol hnet hb hboot hawake hf hcs hmargin hnr
    hjoin hBs ho hz hta hun hy hu hkb hB
  intro v hvp hx
  obtain ⟨w, hw, hval, _, hres, huniq⟩ := hp v.val hx
    (nativeACTrace_pool_member S P rho hn hv y k u v (by
      rwa [projectedTrace_projAC] at hvp))
  have heq : v = w := huniq v hvp rfl
  simpa only [heq] using hres

include hv hcol hnet hb hboot hawake hf hcs hmargin hnr hjoin hBs ho hz hta hun in
/-- All earlier actual updates of the same slot confirm the unanimous block.
Frame membership is the interval supplier, not a confirmation premise. -/
theorem projectedTrace_confirmation_history_of_unanimous_votes
    {y : Fin (Fintype.card V)} {k : Nat} (hy : y ∈ H ((tr).time k))
    (hkb : (tr).time k ≤ b)
    (hB : ∀ j ≤ k, ∀ lr, AC.UpdateAt (tr).projAC y j u lr → B ∈ lr.frame.tree) :
    ∀ j ≤ k, ∀ lr, AC.UpdateAt (tr).projAC y j u lr →
      AC.getConfirmation sp ((tr).projAC.state y j) lr.frame u = some B := by
  have hac := projectedTrace_acRun S P rho hn hv rfl hcol
  intro j hj lr hu
  have ht := hac.localRun.time_mono hj
  have hyj := hac.localRun.antitone ht hy
  have hjb := ht.trans hkb
  have hS := healthy_prefix S P rho hn hv hcol hnet hb hboot hawake hf hcs hjb
  have hp := early_pool S P rho hn hv hcol hnet hb hboot hawake hf hcs hmargin hnr
    hjoin hBs ho hz hta hun hyj hu hjb (hB j hj lr hu)
  have hs := Trace.upTo_state (tr).projAC y (i := j) (d := (tr).time j)
    (fun i hi => hac.localRun.time_mono hi.le)
  have hPhi := AC.frameIn_of_callAt hS.run.localRun hyj
    ((Trace.upTo_callAt _).mpr ⟨le_rfl, hu.1⟩)
  have hPg : B.root ≠ (sp).genesisRoot := by
    obtain ⟨_, _, _, _, _, ha, _, _⟩ := (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho
    obtain ⟨ha', hat⟩ := projected_accept_ac_next S P rho hn ha
    have hza : z ∈ H ((tr).time (a + 1)) := by rwa [hat]
    exact AC.accept_ne_genesisU sp (hac.upTo (hac.localRun.time_nonneg (a + 1))).localRun.toU hza
      (ACTrace.upTo_acceptAt.mpr ⟨le_rfl, ha'⟩)
  apply (AC.confirmation_of_unanimous_early_pool hPhi.1 (hB j hj lr hu) hPg
    (voteK S P rho) (hS.hsize u) ?_ ?_ ?_ hp).1
  · intro v hvp
    exact nativeACTrace_pool_member S P rho hn hv y j u v (by
      rwa [projectedTrace_projAC] at hvp)
  · have hkt : (tr).time j = (sp).ts u + 6 * (sp).Δ := hu.2.2.1
    have hΔ := (sp).toParams.hΔ
    exact hS.cs2 u (by linarith) (by linarith)
  · intro v hvp
    exact AC.state_pool_slotU sp hS.run.localRun.toU hS.run.vstart hyj j u v
      (hs.symm ▸ hvp)

end Consensus.Goldilocks.Dynasty.Simulation

end
