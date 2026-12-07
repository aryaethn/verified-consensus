module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.ProposalCore
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.ServiceCarry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Next
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.PivotBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Service.PivotOld
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Propagating an AC prefix through a slot

The caller supplies viability at the reading call, or shows the frame's finality already
extends the prefix. Cast induction is independent of the transfer rule: a unanimous batch,
an optimistic selection, or a regular result can supply the transfer above finality.
-/

namespace Consensus.Goldilocks.Healing.Growing.UnanimousStep

open AC (ACParams Payload gbar)
open Compose.Growing (acRun_upTo castAt_spec_at cast_head_fcRoot_at)

variable {sp : ACParams} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ini : Fin sp.n → (goldilocksNode sp).State}
  {g ΔF b hold : Time} {m : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}

/-- A historical witness in the early part of the previous slot reaches the next read before
freeze, whether the read is a cast or a proposal. -/
theorem relay_before_freeze_atWith {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    (hsync : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H)
      g (sp.ts m + 2 * sp.Δ) tr.projAC)
    (hcatch : ∀ w kw B, w ∈ H (tr.time kw) → tr.projAC.AcceptAt w kw B →
      tr.time kw < gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, tr.projAC.AcceptAt y k B ∧ tr.time k < gbar g + 2 * sp.Δ)
    (hm : gbar g ≤ sp.ts m) {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ell)
    (hti : sp.ts (m + 1 : Nat) ≤ tr.time i)
    (hrs : ∀ k ≤ i, tr.projAC.RestartAt y k → tr.time k ≤ sp.ts m)
    (hPU : P ∈ tr.HonestBlocksAt H)
    (hsource : P.root = sp.genesisRoot ∨ ∃ z q, z ∈ H (tr.time q) ∧
      tr.projAC.AcceptAt z q P ∧ tr.time q < sp.ts m + 2 * sp.Δ)
    (hFP : Anc (tr.HonestBlocksAt H) ell.frame.F P) :
    P ∈ ell.frame.tree ∧ (P.root = sp.genesisRoot ∨
      ∃ k ≤ i, tr.projAC.AcceptAt y k P ∧ tr.time k < sp.ts m + 3 * sp.Δ) := by
  have hr := (hac.upTo (hac.localRun.time_nonneg i)).localRun
  have hc' := (Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩
  have hΔ := sp.toParams.hΔ
  have hts := AC.ts_succ m (sp := sp)
  rcases hsource with hg | ⟨z, q, hz, hq, hqt⟩
  · obtain ⟨G, hG, hGr, hGp⟩ := AC.genesis_mem_of_callU sp hr.toU hy i ell hc'
    have hPG : P = G := hac.localRun.coherent.1 hPU hG (hg.trans hGr.symm)
    have hpar : P.parent = none := hPG ▸ hGp
    have hFP' : ell.frame.F = P := by
      rcases hFP.cases_tail with he | ⟨X, _, hXP⟩
      · exact he.symm
      · have hp := hXP.2.2
        rw [hpar] at hp
        cases hp
    exact ⟨hFP' ▸ (AC.frameIn_of_callAt hr hy hc').1.rooted.1, Or.inl hg⟩
  have hdl : ∀ k ≤ i, tr.projAC.deadline y k (tr.time q) < sp.ts m + 3 * sp.Δ := by
    intro k hk
    have h := Compose.ac_deadline_le_of_restarts (T := tr.projAC) (c := k)
      (fun r hri hrr => hrs r (hri.trans hk) hrr) (tr.time q)
    change tr.projAC.deadline y k (tr.time q) ≤ max (tr.time q) (sp.ts m) + sp.Δ at h
    have hm' : max (tr.time q) (sp.ts m) < sp.ts m + 2 * sp.Δ := max_lt hqt (by linarith)
    linarith
  obtain ⟨k, hki, hk, hkt⟩ : ∃ k ≤ i, tr.projAC.AcceptAt y k P ∧
      tr.time k < sp.ts m + 3 * sp.Δ := by
    by_cases hqg : gbar g ≤ tr.time q
    · obtain ⟨k, hki, hk, hkt⟩ := hsync.2 z q P hz hq
        ((AC.le_gbar g).trans hqg) hqt.le y i ell hy hc
        (by change tr.projAC.deadline y i (tr.time q) ≤ tr.time i
            have := hdl i le_rfl
            linarith) hFP
      exact ⟨k, hki, hk, hkt.trans (hdl k hki)⟩
    · obtain ⟨k, hki, hk, hkt⟩ := hcatch z q P hz hq
        (lt_of_not_ge hqg) y i ell hy hc (by linarith) hFP
      exact ⟨k, hki, hk, by linarith⟩
  exact ⟨AC.mem_tree_of_acceptAtU sp hr.toU hy
    (ACTrace.upTo_acceptAt.mpr ⟨hac.localRun.time_mono hki, hk⟩) hki hc' hFP,
    Or.inr ⟨k, hki, hk, hkt⟩⟩

/-- Stock service supplies the native historical witness relay. -/
theorem relay_before_freeze_at
    (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : Compose.NoCollRun dg tr)
    (hsvc : ResetService tr H g ΔF b hold) (hcatch : CatchRun tr H g (2 * sp.Δ))
    (hm : gbar g ≤ sp.ts m) {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ell)
    (hti : sp.ts (m + 1 : Nat) ≤ tr.time i)
    (hrs : ∀ k ≤ i, tr.projAC.RestartAt y k → tr.time k ≤ sp.ts m)
    (hPU : P ∈ tr.HonestBlocksAt H)
    (hsource : P.root = sp.genesisRoot ∨ ∃ z q, z ∈ H (tr.time q) ∧
      tr.projAC.AcceptAt z q P ∧ tr.time q < sp.ts m + 2 * sp.Δ)
    (hFP : Anc (tr.HonestBlocksAt H) ell.frame.F P) :
    P ∈ ell.frame.tree ∧ (P.root = sp.genesisRoot ∨
      ∃ k ≤ i, tr.projAC.AcceptAt y k P ∧ tr.time k < sp.ts m + 3 * sp.Δ) :=
  relay_before_freeze_atWith (Compose.Growing.goldilocks_ac_projection_from hrun hnc)
    (KernelProof.service_syncACAt hrun hsvc le_rfl)
    (fun _ _ _ hw ha ht _ _ _ hy hc hi hanc =>
      KernelProof.service_catch_at hrun hcatch hw ha ht hy hc hi hanc)
    hm hy hc hti hrs hPU hsource hFP

/-- A successful proposal extends the finalized root of its call frame. -/
theorem proposal_extends_finalized_atWith {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ell)
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hd : (AC.acProposal sp (tr.projAC.state y i) ell.frame (tr.time i)).2 = some (d, pay)) :
    Anc (tr.HonestBlocksAt H) ell.frame.F d.head := by
  have hr := (hac.upTo (hac.localRun.time_nonneg i)).localRun
  obtain ⟨hΦ, hΦU⟩ := AC.frameIn_of_callAt hr hy
    ((Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩)
  obtain ⟨hs, hh⟩ := Compose.acProposal_start_anc_head hΦ hd
  exact Anc.mono hΦU (Relation.ReflTransGen.trans (hΦ.rooted.2 _ hs) hh)

/-- A successful native proposal has been joined since the previous slot boundary. -/
theorem proposal_call_restarts_atWith {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ell)
    (hcall : ell.call = .proposal)
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hd : (AC.acProposal sp (tr.projAC.state y i) ell.frame (tr.time i)).2 = some (d, pay)) :
    ∀ k ≤ i, tr.projAC.RestartAt y k →
      tr.time k ≤ sp.ts ((sp.slot (tr.time i) : Int) - 1) := by
  have hr := (hac.upTo (hac.localRun.time_nonneg i)).localRun
  have hc' := (Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩
  have hstate : (tr.projAC.upTo (tr.time i)).state y i = tr.projAC.state y i :=
    Trace.upTo_state tr.projAC y fun _ hk => hac.localRun.time_mono hk.le
  have hx := hr.exec i ell hc'.2 (hc'.1 ▸ hy)
  rw [hc'.1, hcall] at hx
  have hpost : (tr.projAC.upTo (tr.time i)).post i =
      (AC.acProposal sp (tr.projAC.state y i) ell.frame (tr.time i)).1 := by
    rw [← hstate]
    exact (congrArg Prod.fst hx).symm
  have hj : AC.joined sp ((tr.projAC.upTo (tr.time i)).post i) (tr.time i) := by
    rw [hpost]
    exact (AC.acProposal_joined_post sp _ _ _).2 (AC.acProposal_joined hd)
  intro k hk hrestart
  exact (AC.joined_awakeU sp _ _ _ _ hr.toU y hy i ell hc' hj).2 k hk
    (ACTrace.upTo_restartAt.mpr ⟨hac.localRun.time_mono hk, hrestart⟩)

/-- Actual historical releases and guarded block service supply a proposal's held-vote premise. -/
theorem proposal_held_of_service_atWith {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    (hsync : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H)
      g (sp.ts m + 2 * sp.Δ) tr.projAC)
    (hcatch : ∀ w kw B, w ∈ H (tr.time kw) → tr.projAC.AcceptAt w kw B →
      tr.time kw < gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, tr.projAC.AcceptAt y k B ∧ tr.time k < gbar g + 2 * sp.Δ)
    (hg : gbar g ≤ sp.ts m)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ell)
    (hcall : ell.call = .proposal) (hti : tr.time i = sp.ts (m + 1 : Nat))
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hd : (AC.acProposal sp (tr.projAC.state y i) ell.frame (tr.time i)).2 = some (d, pay))
    {v : AC.Vote sp.n} (hvs : v.slot = m)
    {x : Fin sp.n} {k : Nat} (hx : x ∈ H (tr.time k))
    (hmsg : tr.projAC.SendOrAdmit x k v)
    (hlo : sp.ts m ≤ tr.time k) (hhi : tr.time k < sp.ts m + 2 * sp.Δ)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hBU : B ∈ tr.HonestBlocksAt H)
    (hBr : B.root = v.head) (hFB : Anc (tr.HonestBlocksAt H) ell.frame.F B)
    (hsource : B.root = sp.genesisRoot ∨ ∃ w q, w ∈ H (tr.time q) ∧
      tr.projAC.AcceptAt w q B ∧ tr.time q < sp.ts m + 2 * sp.Δ) :
    AC.HeldAtProposal (tr.projAC.state y i) ell.frame m v := by
  have hΔ := sp.toParams.hΔ
  have ht := AC.ts_succ m (sp := sp)
  have hrs : ∀ q ≤ i, tr.projAC.RestartAt y q → tr.time q ≤ sp.ts m := by
    have h := proposal_call_restarts_atWith hac hy hc hcall hd
    have hs : sp.slot (tr.time i) = m + 1 := by
      rw [hti]
      simpa using (AC.slot_arithmetic sp (m + 1)).1 0 (by omega)
    simpa only [hs, show ((m + 1 : Nat) : Int) - 1 = m by omega] using h
  have hp := AC.Growing.sync_forward hac.localRun hsync hx hmsg
    ((AC.le_gbar g).trans (hg.trans hlo)) hhi.le hy hc
    (fun q hq hqr => (hrs q hq hqr).trans hlo)
    (by change tr.time k + sp.Δ ≤ tr.time i; rw [hti, ht]; linarith)
    (fun t ht1 ht2 => by
      change tr.time k ≤ t at ht1
      change t < tr.time k + sp.Δ at ht2
      rw [AC.CompatibleSides.slot_of_lt (s := m) (hlo.trans ht1) (by linarith), hvs]
      omega)
  obtain ⟨hBt, hacc⟩ := relay_before_freeze_atWith hac hsync hcatch hg hy hc
    hti.ge hrs hBU hsource hFB
  have hr := (hac.upTo (hac.localRun.time_nonneg i)).localRun
  have hc' := (Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩
  have hstamp := AC.blockStamp_lt_of_acceptedBeforeU sp hr.toU hac.vstart hy hc' hBt
    (hacc.imp_right fun ⟨q, hqi, hq, hqt⟩ =>
      ⟨q, ACTrace.upTo_acceptAt.mpr ⟨hac.localRun.time_mono hqi, hq⟩, hqt⟩)
    (fun q hq hqr => lt_of_le_of_lt (hrs q hq (ACTrace.upTo_restartAt.mp hqr).2)
      (by linarith : sp.ts m < sp.ts m + 3 * sp.Δ))
    (Or.inl (by change sp.ts m + 3 * sp.Δ ≤ tr.time i; rw [hti, ht]; linarith))
  have hstate : (tr.projAC.upTo (tr.time i)).state y i = tr.projAC.state y i :=
    Trace.upTo_state tr.projAC y fun _ hq => hac.localRun.time_mono hq.le
  change ((tr.projAC.upTo (tr.time i)).state y i).blockStamp B.root < _ at hstamp
  rw [hstate] at hstamp
  apply AC.heldAtProposal_iff.mpr
  rw [hvs] at hp
  exact ⟨hp, B, hBt, hBr, hstamp.trans (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _))⟩

/-- Proposal-time locks have earlier labels when no same-slot optimistic write precedes them. -/
theorem proposal_locks_slot_atWith {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    {y : Fin sp.n} {i s : Nat} (hy : y ∈ H (tr.time i))
    (hti : tr.time i = sp.ts s)
    (hno : ∀ k < i, ∀ C CV, ¬ AC.OptimisticLockAt tr.projAC y k s C CV) :
    ∀ l ∈ (tr.projAC.state y i).locks, l.slot < s := by
  have hr := (hac.upTo (hac.localRun.time_nonneg i)).localRun
  have hstate : (tr.projAC.upTo (tr.time i)).state y i = tr.projAC.state y i :=
    Trace.upTo_state tr.projAC y fun _ hk => hac.localRun.time_mono hk.le
  intro l hl
  obtain ⟨_, _, _, _, _, k, hki, CV, hR | hO⟩ :=
    AC.lock_below_originU hr.toU hac.vstart hy i l (hstate.symm ▸ hl)
  · obtain ⟨_, ⟨_, _, htk, _⟩, _⟩ := hR
    have ht : tr.time k ≤ tr.time i := hac.localRun.time_mono hki.le
    change tr.time k = sp.ts l.slot + 6 * sp.Δ at htk
    have hs := Compose.ts_add_two_le (sp := sp) (m := l.slot) (s := s)
      (by linarith only [htk, ht, hti, sp.toParams.hΔ])
    omega
  · obtain ⟨_, hopt⟩ := (AC.upTo_optimisticLockAt hac.localRun.time_mono).mp hO
    obtain ⟨ell, A, hpt, hsl, hsel, hCV⟩ := hopt
    change sp.slot (tr.time k) = l.slot at hsl
    have hsi : sp.slot (tr.time i) = s := by
      rw [hti]
      simpa using (AC.slot_arithmetic sp s).1 0 (by omega)
    have hle := AC.slot_mono sp (hac.localRun.time_nonneg k)
      (hac.localRun.time_mono hki.le)
    change sp.slot (tr.time k) ≤ sp.slot (tr.time i) at hle
    rw [hsl, hsi] at hle
    rcases Nat.lt_or_ge l.slot s with h | h
    · exact h
    have heq : l.slot = s := by omega
    have hop : AC.OptimisticLockAt tr.projAC y k l.slot _ CV :=
      ⟨ell, A, hpt, hsl, hsel, hCV⟩
    exact (hno k hki _ CV (heq ▸ hop)).elim

/-- A unanimous previous-slot batch controls the high locks at a native proposal. -/
theorem proposal_high_locks_compatible_atWith {acini : Fin sp.n → AC.ACState sp.n}
    {K : AC.CommitteeDict sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    (hPK : AC.CommitteePAt K tr.projAC H)
    {y : Fin sp.n} {i m : Nat} (hy : y ∈ H (tr.time i))
    (hti : tr.time i = sp.ts (m + 1 : Nat))
    (hno : ∀ k < i, ∀ C CV, ¬ AC.OptimisticLockAt tr.projAC y k (m + 1) C CV)
    (hf : 2 * (K.committee m ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize)
    {X : AC.Blk sp.n (List (FG.Att sp.n))}
    (hG : ∀ x j e, x ∈ H (tr.time j) → AC.VoteAt tr.projAC x j e →
      tr.time j ≤ tr.time i → e.msg.slot = m →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg X) :
    AC.HighLocksCompatible (tr.HonestBlocksAt H)
      (tr.projAC.state y i) (tr.time i) m X := by
  have hr := hac.upTo (hac.localRun.time_nonneg i)
  have hstate : (tr.projAC.upTo (tr.time i)).state y i = tr.projAC.state y i :=
    Trace.upTo_state tr.projAC y fun _ hk => hac.localRun.time_mono hk.le
  apply AC.highLocksCompatible_iff.mpr
  intro l hl _ hlm L hL hLr
  have hls := proposal_locks_slot_atWith hac hy hti hno l hl
  have heq : l.slot = m := by omega
  rw [← hstate] at hl
  obtain ⟨O, hLO, k, CV, hopt⟩ := AC.proposal_high_lockU hr.localRun.toU hac.vstart hy
    hti hl hlm hL hLr
  rw [heq] at hopt
  have hcompat := AC.optimisticLock_compatibleU hr.toU K
    (AC.CommitteePAt.upTo hac.localRun.time_mono hac.localRun.antitone hPK _) hy hopt hf
    (fun x hx j e hv hs => by
      obtain ⟨hj, hv⟩ := AC.upTo_voteAt.mp hv
      exact hG x j e (hac.localRun.antitone hj hx) hv hj hs)
  exact hcompat.elim (fun h => Or.inl (hLO.trans h))
    (fun h => AC.anc_total hac.localRun.coherent hLO h)

/-- The stock projection instantiates native proposal ancestry above finality. -/
theorem proposal_extends_finalized_at
    (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : Compose.NoCollRun dg tr)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ell)
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hd : (AC.acProposal sp (tr.projAC.state y i) ell.frame (tr.time i)).2 = some (d, pay)) :
    Anc (tr.HonestBlocksAt H) ell.frame.F d.head :=
  proposal_extends_finalized_atWith (Compose.Growing.goldilocks_ac_projection_from hrun hnc)
    hy hc hd

/-- All historically honest preceding-slot votes are carried to the next cast, provided they
extend `P` and `P` extends the receiver's frame finality. -/
theorem carry_votes_of_extending_atWith {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    (hsync : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H)
      g (sp.ts m + 2 * sp.Δ) tr.projAC)
    (hcatch : ∀ w kw B, w ∈ H (tr.time kw) → tr.projAC.AcceptAt w kw B →
      tr.time kw < gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, tr.projAC.AcceptAt y k B ∧ tr.time k < gbar g + 2 * sp.Δ)
    (hext : ∀ x j e, x ∈ H (tr.time j) → AC.VoteAt tr.projAC x j e → tr.time j ≤ b →
      e.msg.slot = m → AC.VoteExtends (tr.HonestBlocksAt H) e.msg P)
    (hg : gbar g ≤ sp.ts m) {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hs : e.msg.slot = m + 1) (hib : tr.time i ≤ b)
    (hFP : Anc (tr.HonestBlocksAt H) ell.frame.F P) :
    AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y i e m (Compose.Growing.honestVotes tr H m) := by
  have hΔ := sp.toParams.hΔ
  have hr₀ := (hac.upTo (hac.localRun.time_nonneg i)).localRun
  have hc₀ := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hslot := (AC.castAt_specU hr₀.toU hy hc₀).2.1
  change e.msg.slot = sp.slot (tr.time i) at hslot
  have hti : sp.ts (m + 1 : Nat) ≤ tr.time i :=
    (AC.ts_le_iff_le_slot sp (hac.localRun.time_nonneg i) _).2
      (by change ((m + 1 : Nat) : Int) ≤ (sp.slot (tr.time i) : Int)
          rw [← hslot, hs])
  have ht := AC.ts_succ (sp := sp) m
  have hU := hac.localRun.coherent
  apply KernelProof.carry_of_service_senders_atWith hac hsync hcatch hg hy hc hs
  rintro v ⟨x, j, e', hx, ⟨ell', hv⟩, rfl, hj⟩
  have hd := hac.localRun.time_nonneg j
  have hr := (hac.upTo hd).localRun
  have hv' := AC.upTo_castAt.mpr ⟨le_rfl, hv⟩
  obtain ⟨⟨D, hD, hDr, -⟩, hhi⟩ := Compose.cast_head_fcRoot hr hac.vstart hx hv'
  change tr.time j ≤ sp.ts e'.msg.slot + sp.Δ at hhi
  rw [hj] at hhi
  have hjs := (AC.castAt_specU hr.toU hx hv').2.1
  change e'.msg.slot = sp.slot (tr.time j) at hjs
  have hlo : sp.ts m ≤ tr.time j := (AC.ts_le_iff_le_slot sp hd _).2
    (by change (m : Int) ≤ (sp.slot (tr.time j) : Int)
        rw [← hjs, hj])
  have hDU := (AC.frameIn_of_callAt hr hx hv'.1).2 hD
  obtain ⟨D', hD', hD'r, hPD⟩ := hext x j e' hx ⟨ell', hv⟩ (by linarith) hj
  have he : D = D' := hU.1 hDU hD' (hDr.trans hD'r.symm)
  rw [← he] at hPD
  refine ⟨hj, ⟨x, j, hx, ⟨ell', hv.1, Or.inl ⟨e', hv.2, rfl⟩⟩, hlo, by linarith⟩,
    D, hDr, hFP.trans hPD, ?_⟩
  exact (Compose.frame_anc_acceptedU hr.toU hx j ell' hv'.1 D hD D .refl).imp_right
    fun ⟨k, hkj, ha⟩ =>
      ⟨x, k, hac.localRun.antitone (hac.localRun.time_mono hkj) hx,
        (ACTrace.upTo_acceptAt.mp ha).2,
        lt_of_le_of_lt (hac.localRun.time_mono hkj)
          (show tr.time j < sp.ts m + 2 * sp.Δ by linarith)⟩

/-- The stock service supplies native contracts for the historically honest vote batch. -/
theorem carry_votes_of_extending
    (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : Compose.NoCollRun dg tr)
    (hsvc : ResetService tr H g ΔF b hold) (hcatch : CatchRun tr H g (2 * sp.Δ))
    (hext : ∀ x j e, x ∈ H (tr.time j) → AC.VoteAt tr.projAC x j e → tr.time j ≤ b →
      e.msg.slot = m → AC.VoteExtends (tr.HonestBlocksAt H) e.msg P)
    (hg : gbar g ≤ sp.ts m) {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hs : e.msg.slot = m + 1) (hib : tr.time i ≤ b)
    (hFP : Anc (tr.HonestBlocksAt H) ell.frame.F P) :
    AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y i e m (Compose.Growing.honestVotes tr H m) :=
  carry_votes_of_extending_atWith (Compose.Growing.goldilocks_ac_projection_from hrun hnc)
    (KernelProof.service_syncACAt hrun hsvc le_rfl)
    (fun _ _ _ hw ha ht _ _ _ hy hc hi hanc =>
      KernelProof.service_catch_at hrun hcatch hw ha ht hy hc hi hanc) hext hg hy hc hs hib hFP

/-- Exact-head unanimity is the reflexive case of carry. -/
theorem carry_votes_of_unanimous
    (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : Compose.NoCollRun dg tr)
    (hsvc : ResetService tr H g ΔF b hold) (hcatch : CatchRun tr H g (2 * sp.Δ))
    (hP : P ∈ tr.HonestBlocksAt H)
    (hun : ∀ x j e, x ∈ H (tr.time j) → AC.VoteAt tr.projAC x j e → tr.time j ≤ b →
      e.msg.slot = m → e.msg.head = P.root)
    (hg : gbar g ≤ sp.ts m) {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hs : e.msg.slot = m + 1) (hib : tr.time i ≤ b)
    (hFP : Anc (tr.HonestBlocksAt H) ell.frame.F P) :
    AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y i e m (Compose.Growing.honestVotes tr H m) :=
  carry_votes_of_extending hrun hnc hsvc hcatch
    (fun x j e hx hv hj hs' => ⟨P, hP, (hun x j e hx hv hj hs').symm, .refl⟩) hg hy hc hs hib hFP

/-- The batch transfer at a cast where the prefix is viable and above finality. Counting only
nodes still honest at this cut is sufficient; carry itself includes historically honest votes. -/
theorem next_vote_of_batch_atWith {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    (hsync : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H)
      g (sp.ts m + 2 * sp.Δ) tr.projAC)
    (hcatch : ∀ w kw B, w ∈ H (tr.time kw) → tr.projAC.AcceptAt w kw B →
      tr.time kw < gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, tr.projAC.AcceptAt y k B ∧ tr.time k < gbar g + 2 * sp.Δ)
    (hext : ∀ x j e, x ∈ H (tr.time j) → AC.VoteAt tr.projAC x j e → tr.time j ≤ b →
      e.msg.slot = m → AC.VoteExtends (tr.HonestBlocksAt H) e.msg P)
    (hg : gbar g ≤ sp.ts m) {K : AC.CommitteeDict sp.n}
    (hPK : AC.CommitteePAt K tr.projAC H) (hTK : AC.CommitteeTAt K tr.projAC H)
    (hsize : ∀ s, (K.committee s).ncard = sp.committeeSize)
    {y : Fin sp.n} {i : Nat} {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time i)) (hc : AC.CastAt tr.projAC y i ell e) (hs : e.msg.slot = m + 1)
    (hib : tr.time i ≤ b)
    (hvotes : ∀ x ∈ K.committee m ∩ H (tr.time i), ∃ q e',
      AC.VoteAt tr.projAC x q e' ∧ e'.msg.slot = m ∧ tr.time q ≤ sp.ts m + sp.Δ)
    (hf : AC.FaultBoundK K m tr.projAC (H (tr.time i)) (tr.time i))
    (hf1 : 2 * (K.committee (m + 1) ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize)
    (hFP : Anc (tr.HonestBlocksAt H) ell.frame.F P) (hV : AC.ViableAtVote ell e (m + 1) P)
    (ih : AC.EarlierVotesExtendAt tr.projAC H (tr.HonestBlocksAt H) i (m + 1) P) :
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg P := by
  have hΔ := sp.toParams.hΔ
  have ht := AC.ts_succ (sp := sp) m
  have hr := (hac.upTo (hac.localRun.time_nonneg i)).localRun
  have hc' := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hslot := (AC.castAt_specU hr.toU hy hc').2.1
  change e.msg.slot = sp.slot (tr.time i) at hslot
  have hti : sp.ts (m + 1 : Nat) ≤ tr.time i :=
    (AC.ts_le_iff_le_slot sp (hac.localRun.time_nonneg i) _).2
      (by change ((m + 1 : Nat) : Int) ≤ (sp.slot (tr.time i) : Int)
          rw [← hslot, hs])
  have hhalf : sp.committeeSize ≤ 2 * {x | x ∈ H (tr.time i) ∧ ∃ q e', x ∈ H (tr.time q) ∧
      AC.VoteAt tr.projAC x q e' ∧ e'.msg.slot = m}.ncard := by
    have hsub : K.committee m ∩ H (tr.time i) ⊆ {x | x ∈ H (tr.time i) ∧ ∃ q e',
        x ∈ H (tr.time q) ∧ AC.VoteAt tr.projAC x q e' ∧ e'.msg.slot = m} := by
      intro x hx
      obtain ⟨q, e', hv, hvs, hq⟩ := hvotes x hx
      exact ⟨hx.2, q, e', hac.localRun.antitone (by linarith) hx.2, hv, hvs⟩
    have hle := Set.ncard_le_ncard hsub
    have hready := Set.ncard_le_ncard (s := K.committee m ∩ {x | x ∈ H (tr.time i) ∧
        tr.projAC.awake x (tr.time i) ∧ AC.JoinedAt tr.projAC x (tr.time i)})
      (t := K.committee m ∩ H (tr.time i)) (fun _ hx => ⟨hx.1, hx.2.1⟩)
    have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard (K.committee m) (H (tr.time i))
      (Set.toFinite _)
    rw [hsize m, Set.sdiff_eq_compl_inter, Set.inter_comm (H (tr.time i))ᶜ] at hsplit
    unfold AC.FaultBoundK at hf
    omega
  refine AC.Growing.next_transfer_from hac
    K hPK hTK hsize hy hc hs ?_ hhalf
    (carry_votes_of_extending_atWith hac hsync hcatch hext hg hy hc hs hib hFP) hf hf1 hV ih
  intro x q e' hx hv hvs
  obtain ⟨ell', hc'⟩ := hv
  have hp := hac.upTo (hac.localRun.time_nonneg q)
  have hq := (Compose.cast_head_fcRoot hp.localRun hp.vstart hx
    (AC.upTo_castAt.mpr ⟨le_rfl, hc'⟩)).2
  change tr.time q ≤ sp.ts e'.msg.slot + sp.Δ at hq
  rw [hvs] at hq
  exact hext x q e' hx ⟨ell', hc'⟩ (by linarith) hvs

/-- The stock service instantiates the native honest-batch transfer. -/
theorem next_vote_of_batch
    (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : Compose.NoCollRun dg tr)
    (hsvc : ResetService tr H g ΔF b hold) (hcatch : CatchRun tr H g (2 * sp.Δ))
    (hext : ∀ x j e, x ∈ H (tr.time j) → AC.VoteAt tr.projAC x j e → tr.time j ≤ b →
      e.msg.slot = m → AC.VoteExtends (tr.HonestBlocksAt H) e.msg P)
    (hg : gbar g ≤ sp.ts m) {K : AC.CommitteeDict sp.n}
    (hPK : AC.CommitteePAt K tr.projAC H) (hTK : AC.CommitteeTAt K tr.projAC H)
    (hsize : ∀ s, (K.committee s).ncard = sp.committeeSize)
    {y : Fin sp.n} {i : Nat} {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time i)) (hc : AC.CastAt tr.projAC y i ell e) (hs : e.msg.slot = m + 1)
    (hib : tr.time i ≤ b)
    (hvotes : ∀ x ∈ K.committee m ∩ H (tr.time i), ∃ q e',
      AC.VoteAt tr.projAC x q e' ∧ e'.msg.slot = m ∧ tr.time q ≤ sp.ts m + sp.Δ)
    (hf : AC.FaultBoundK K m tr.projAC (H (tr.time i)) (tr.time i))
    (hf1 : 2 * (K.committee (m + 1) ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize)
    (hFP : Anc (tr.HonestBlocksAt H) ell.frame.F P) (hV : AC.ViableAtVote ell e (m + 1) P)
    (ih : AC.EarlierVotesExtendAt tr.projAC H (tr.HonestBlocksAt H) i (m + 1) P) :
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg P :=
  next_vote_of_batch_atWith (Compose.Growing.goldilocks_ac_projection_from hrun hnc)
    (KernelProof.service_syncACAt hrun hsvc le_rfl)
    (fun _ _ _ hw ha ht _ _ _ hy hc hi hanc =>
      KernelProof.service_catch_at hrun hcatch hw ha ht hy hc hi hanc)
    hext hg hPK hTK hsize hy hc hs hib hvotes hf hf1 hFP hV ih

/-- Propagate through the next-slot casts by cut induction. A prefix already below finality
needs no transfer. Otherwise the caller supplies viable read-point geometry and selects the
transfer rule for its source of support. Both may use the earlier next-slot votes. -/
theorem next_votes_extend_of_viable_atWith {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    (hviable : ∀ y i ell e, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ell e →
      e.msg.slot = m + 1 → tr.time i ≤ b →
      AC.EarlierVotesExtendAt tr.projAC H (tr.HonestBlocksAt H) i (m + 1) P →
      Anc (tr.HonestBlocksAt H) P ell.frame.F ∨
        (Anc (tr.HonestBlocksAt H) ell.frame.F P ∧ AC.ViableAtVote ell e (m + 1) P))
    (htransfer : ∀ y i ell e, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ell e →
      e.msg.slot = m + 1 → tr.time i ≤ b → Anc (tr.HonestBlocksAt H) ell.frame.F P →
      AC.ViableAtVote ell e (m + 1) P →
      AC.EarlierVotesExtendAt tr.projAC H (tr.HonestBlocksAt H) i (m + 1) P →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg P) :
    ∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e → tr.time i ≤ b →
      e.msg.slot = m + 1 → AC.VoteExtends (tr.HonestBlocksAt H) e.msg P := by
  suffices ∀ i, ∀ y e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e → tr.time i ≤ b →
      e.msg.slot = m + 1 → AC.VoteExtends (tr.HonestBlocksAt H) e.msg P from fun y i => this i y
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rintro y e hy ⟨ell, hc⟩ hib hs
    have hearlier : AC.EarlierVotesExtendAt tr.projAC H (tr.HonestBlocksAt H) i (m + 1) P :=
      fun x j hji hx e' hv hj => ih j hji x e' hx hv
        ((hac.localRun.time_mono hji.le).trans hib) hj
    rcases hviable y i ell e hy hc hs hib hearlier with hPF | ⟨hFP, hV⟩
    · have hp := hac.upTo (hac.localRun.time_nonneg i)
      have hc' := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
      obtain ⟨D, hD, hDr, hroot⟩ := (Compose.cast_head_fcRoot hp.localRun hp.vstart hy hc').1
      obtain ⟨hΦ, hΦU⟩ := AC.frameIn_of_callAt hp.localRun hy hc'.1
      exact ⟨D, hΦU hD, hDr, hPF.trans (Anc.mono hΦU hroot)⟩
    · exact htransfer y i ell e hy hc hs hib hFP hV hearlier

/-- The stock projection instantiates native cast induction. -/
theorem next_votes_extend_of_viable
    (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : Compose.NoCollRun dg tr)
    (hviable : ∀ y i ell e, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ell e →
      e.msg.slot = m + 1 → tr.time i ≤ b →
      AC.EarlierVotesExtendAt tr.projAC H (tr.HonestBlocksAt H) i (m + 1) P →
      Anc (tr.HonestBlocksAt H) P ell.frame.F ∨
        (Anc (tr.HonestBlocksAt H) ell.frame.F P ∧ AC.ViableAtVote ell e (m + 1) P))
    (htransfer : ∀ y i ell e, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ell e →
      e.msg.slot = m + 1 → tr.time i ≤ b → Anc (tr.HonestBlocksAt H) ell.frame.F P →
      AC.ViableAtVote ell e (m + 1) P →
      AC.EarlierVotesExtendAt tr.projAC H (tr.HonestBlocksAt H) i (m + 1) P →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg P) :
    ∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e → tr.time i ≤ b →
      e.msg.slot = m + 1 → AC.VoteExtends (tr.HonestBlocksAt H) e.msg P :=
  next_votes_extend_of_viable_atWith (Compose.Growing.goldilocks_ac_projection_from hrun hnc)
    hviable htransfer

/-- A base vote batch propagates through later slots; a proposal in the base slot itself is not
needed. The successor callbacks can use the previous slot's votes to establish viability. -/
theorem later_heads_of_step {s N : Nat}
    (hbase : ∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e → tr.time i ≤ b →
      e.msg.slot = s → AC.VoteExtends (tr.HonestBlocksAt H) e.msg P)
    (hstep : ∀ m, s ≤ m → m + 1 ≤ N →
      (∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e → tr.time i ≤ b →
        e.msg.slot = m → AC.VoteExtends (tr.HonestBlocksAt H) e.msg P) →
      (∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e → tr.time i ≤ b →
        e.msg.slot = m + 1 → AC.VoteExtends (tr.HonestBlocksAt H) e.msg P) ∧
      (∀ y i ell, y ∈ H (tr.time i) → tr.projAC.CallAt y i ell → ell.call = .proposal →
        tr.time i = sp.ts (m + 1 : Nat) → tr.time i ≤ b → ∀ d pay,
        (AC.acProposal sp (tr.projAC.state y i) ell.frame (tr.time i)).2 = some (d, pay) →
          Anc (tr.HonestBlocksAt H) P d.head)) :
    ∀ r, s ≤ r → r ≤ N →
      (∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e → tr.time i ≤ b →
        e.msg.slot = r → AC.VoteExtends (tr.HonestBlocksAt H) e.msg P) ∧
      (s < r → ∀ y i ell, y ∈ H (tr.time i) → tr.projAC.CallAt y i ell → ell.call = .proposal →
        tr.time i = sp.ts r → tr.time i ≤ b → ∀ d pay,
        (AC.acProposal sp (tr.projAC.state y i) ell.frame (tr.time i)).2 = some (d, pay) →
          Anc (tr.HonestBlocksAt H) P d.head) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hsr hrN
    by_cases h : r = s
    · subst r
      exact ⟨hbase, fun h => (lt_irrefl _ h).elim⟩
    · cases r with
      | zero => omega
      | succ m =>
        obtain ⟨hv, hp⟩ := hstep m (by omega) hrN (ih m (by omega) (by omega) (by omega)).1
        exact ⟨hv, fun _ => hp⟩

end Consensus.Goldilocks.Healing.Growing.UnanimousStep

end
