module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Weighted.SelectedCounts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.SelectedReadCommittee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.CommitteeFaults
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Selected healthy committee participation

Actual selected ticks and the native AC run produce honest slot votes. Healthy
awake participation and committee fault bounds supply the numerical transfer
inputs at the consuming cast, without stock FG execution.
-/

public section
namespace Consensus.Goldilocks.Generic

variable {sp : AC.ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
  {law : OnBlockLaw sp.toParams (AC.Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  {ownOrigin : Fin sp.n → Nat → AC.Blk sp.n (List (FG.Att sp.n)) → Prop}

/-- Honest committee members produce at least half the committee's slot votes
after the reset cut, charged at any later bounded time. -/
theorem selected_half_committee_votes_of_awake
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    (calendar : Compose.TickCalendar labels)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {g b : Time}
    (hawake : ∀ y t, y ∈ H t → AC.gbar g ≤ t → t ≤ b → tr.awake y t)
    {K : AC.CommitteeDict sp.n} (hK : Compose.Growing.CommitteeFacts tr H K)
    {m : Nat} (hm : Healing.cutZ sp.toParams g ≤ sp.ts m)
    {t : Time} (hmt : sp.ts m + sp.Δ ≤ t) (htb : t ≤ b)
    (hf : 2 * (K.committee m ∩ (H t)ᶜ).ncard < sp.committeeSize) :
    sp.committeeSize ≤ 2 * {z | z ∈ H t ∧ ∃ q e, z ∈ H (tr.time q) ∧
      AC.VoteAt tr.projAC z q e ∧ e.msg.slot = m}.ncard := by
  have hΔ := sp.toParams.hΔ
  have hgt : AC.gbar g ≤ sp.ts m + sp.Δ := by have := Healing.lt_cutZ sp g; linarith
  have hd0 : 0 ≤ sp.ts m + sp.Δ := (AC.gbar_nonneg g).trans hgt
  have hdb : sp.ts m + sp.Δ ≤ b := hmt.trans htb
  have hsl : sp.slot (sp.ts m + sp.Δ) = m :=
    AC.slot_of_mem sp m (by linarith) (by simp only [AC.ACParams.ts]; push_cast; linarith)
  have hm3 : sp.slot (AC.gbar g) + 3 ≤ m := by
    have h := (AC.ts_le_iff sp).mp ((Healing.cutZ_eq sp g) ▸ hm)
    exact_mod_cast h
  have hsub : K.committee m ∩ H t ⊆ {z | z ∈ H t ∧ ∃ q e,
      z ∈ H (tr.time q) ∧ AC.VoteAt tr.projAC z q e ∧ e.msg.slot = m} := by
    rintro z ⟨hzK, hz⟩
    have hzd : z ∈ H (sp.ts m + sp.Δ) := hrun.antitone hmt hz
    have hj : tr.JoinedAt z (sp.ts m + sp.Δ) := fun k hk hkt => by
      change 0 < sp.slot (sp.ts m + sp.Δ) ∧
        tr.time k ≤ sp.toParams.slotTime (sp.slot (sp.ts m + sp.Δ) - 1)
      rw [hsl, sp.slotTime_eq]
      exact ⟨by omega, (selected_restart_le_before hrun calendar hawake
        (hrun.antitone (hkt.trans hmt) hz) hk (hkt.trans hdb)).trans
        ((AC.ts_le_iff sp).mpr (by exact_mod_cast (show sp.slot (AC.gbar g) + 1 ≤ m - 1 by
          omega)))⟩
    obtain ⟨q, e, hzq, hv, he, _⟩ := selected_vote_of_awake_joined hrun calendar hac hzd
      (fun i hi => (hK.hGate _ hd0 z hzd i hi m).mpr hzK)
      (hawake z _ hzd hgt hdb)
      ((Compose.projAC_joinedAt_iff hrun.time_nonneg z _).mp hj)
    exact ⟨hz, q, e, hzq, hv, he⟩
  have hle := Set.ncard_le_ncard hsub
  have hsplit : (K.committee m ∩ H t).ncard +
      (K.committee m ∩ (H t)ᶜ).ncard = sp.committeeSize := by
    rw [← hK.hsize m]
    exact Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _ (Set.toFinite _)
  omega

/-- A later actual cast supplies the window bounds needed for every intermediate
committee participation bound and the preceding slot's actual-vote count. -/
theorem selected_transfer_participation_of_awake
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    (calendar : Compose.TickCalendar labels)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {g b : Time}
    (hawake : ∀ y t, y ∈ H t → AC.gbar g ≤ t → t ≤ b → tr.awake y t)
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hcf : CommitteeFaultsUpTo (P := sp.toParams) βK cm H g b)
    (hβ : βK ≤ 1 / 2) (hpos : 0 < sp.committeeSize)
    (hK : Compose.Growing.CommitteeFacts tr H (dictOfTime sp cm))
    {j k : Nat} {y : Fin sp.n}
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hcut : Healing.cutZ sp.toParams g ≤ sp.ts j)
    (hy : y ∈ H (tr.time k)) (hc : AC.CastAt tr.projAC y k ell e)
    (hkb : tr.time k ≤ b) (hj : j < e.msg.slot) :
    (∀ m, j ≤ m → m < e.msg.slot →
      AC.FaultBoundK (dictOfTime sp cm) m tr.projAC (H (tr.time k)) (tr.time k)) ∧
    2 * ((dictOfTime sp cm).committee e.msg.slot ∩ (H (tr.time k))ᶜ).ncard <
      sp.committeeSize ∧
    ∀ m, j < m → e.msg.slot = m + 1 →
      sp.committeeSize ≤ 2 * {z | z ∈ H (tr.time k) ∧ ∃ q e', z ∈ H (tr.time q) ∧
        AC.VoteAt tr.projAC z q e' ∧ e'.msg.slot = m}.ncard := by
  have hr := hac.localRun.upTo (hrun.time_nonneg k)
  have hs := (AC.castAt_specU hr.toU hy (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)).2.1
  change e.msg.slot = sp.slot (tr.time k) at hs
  have hts : sp.ts e.msg.slot ≤ tr.time k :=
    (AC.ts_le_iff_le_slot sp (hrun.time_nonneg k) _).mpr (by rw [hs])
  have hcutm : ∀ m, j ≤ m → Healing.cutZ sp.toParams g ≤ sp.ts m := by
    intro m hm
    exact hcut.trans ((AC.ts_le_iff sp).mpr (by exact_mod_cast hm))
  have hck : Healing.cutZ sp.toParams g ≤ tr.time k := (hcutm _ hj.le).trans hts
  have hf : ∀ m, j ≤ m → m ≤ e.msg.slot →
      2 * ((dictOfTime sp cm).committee m ∩ (H (tr.time k))ᶜ).ncard < sp.committeeSize := by
    intro m hjm hme
    exact hcf.committee_cs2_at hβ hpos (hK.hsize m)
      (by have := Healing.lt_cutZ sp g; have := hcutm m hjm; linarith [sp.toParams.hΔ])
      ((((AC.ts_le_iff sp).mpr (by exact_mod_cast hme)).trans hts).trans hkb)
      (hrun.time_nonneg k) hkb
  refine ⟨?_, hf _ hj.le le_rfl, ?_⟩
  · intro m hjm hme
    exact selected_faultBoundK_of_awake hrun calendar hawake (hK.hsize m)
      hck le_rfl hkb (hf m hjm hme.le)
  · intro m hjm hm
    apply selected_half_committee_votes_of_awake hrun calendar hac hawake hK
      (hcutm m hjm.le) (htb := hkb) (hf := hf m hjm.le (by omega))
    have hn : sp.ts (m + 1 : Nat) = sp.ts m + 4 * sp.Δ := by
      simp only [AC.ACParams.ts]; push_cast; ring
    rw [hm, hn] at hts
    linarith [sp.toParams.hΔ]

/-- Bounded native AC synchrony supplies every transfer window, whose upper
endpoint is bounded by the actual consuming cast. -/
theorem selected_transfer_service_of_awake
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    (calendar : Compose.TickCalendar labels)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {g b : Time}
    (hawake : ∀ y t, y ∈ H t → AC.gbar g ≤ t → t ≤ b → tr.awake y t)
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hcf : CommitteeFaultsUpTo (P := sp.toParams) βK cm H g b)
    (hβ : βK ≤ 1 / 2) (hpos : 0 < sp.committeeSize)
    (hK : Compose.Growing.CommitteeFacts tr H (dictOfTime sp cm))
    (hsync : SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
      (tr.HonestBlocksAt H) g b tr.projAC)
    {j k : Nat} {y : Fin sp.n}
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hcut : Healing.cutZ sp.toParams g ≤ sp.ts j)
    (hy : y ∈ H (tr.time k)) (hc : AC.CastAt tr.projAC y k ell e)
    (hkb : tr.time k ≤ b) (hj : j < e.msg.slot) :
    (∀ m, j ≤ m → m < e.msg.slot →
      SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H (tr.HonestBlocksAt H)
        g (sp.ts m + 2 * sp.Δ) tr.projAC) ∧
    SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H (tr.HonestBlocksAt H)
      (sp.ts j) (tr.time k) tr.projAC ∧
    (∀ m, j ≤ m → m < e.msg.slot →
      AC.FaultBoundK (dictOfTime sp cm) m tr.projAC (H (tr.time k)) (tr.time k)) ∧
    2 * ((dictOfTime sp cm).committee e.msg.slot ∩ (H (tr.time k))ᶜ).ncard <
      sp.committeeSize ∧
    ∀ m, j < m → e.msg.slot = m + 1 →
      sp.committeeSize ≤ 2 * {z | z ∈ H (tr.time k) ∧ ∃ q e', z ∈ H (tr.time q) ∧
        AC.VoteAt tr.projAC z q e' ∧ e'.msg.slot = m}.ncard := by
  have hr := hac.localRun.upTo (hrun.time_nonneg k)
  have hs := (AC.castAt_specU hr.toU hy (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)).2.1
  change e.msg.slot = sp.slot (tr.time k) at hs
  have hts : sp.ts e.msg.slot ≤ tr.time k :=
    (AC.ts_le_iff_le_slot sp (hrun.time_nonneg k) _).mpr (by rw [hs])
  have hswin : ∀ lo hi, g ≤ lo → hi ≤ b →
      SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
        (tr.HonestBlocksAt H) lo hi tr.projAC := by
    intro lo hi hlo hhi
    exact ⟨fun x i m hx hm hai hib => hsync.1 x i m hx hm (hlo.trans hai) (hib.trans hhi),
      fun x i B hx ha hai hib => hsync.2 x i B hx ha (hlo.trans hai) (hib.trans hhi)⟩
  refine ⟨?_, hswin _ _ ?_ hkb,
    selected_transfer_participation_of_awake hrun calendar hac hawake hcf hβ hpos hK
      hcut hy hc hkb hj⟩
  · intro m _ hme
    apply hswin _ _ le_rfl
    have hmn : m + 1 ≤ e.msg.slot := hme
    have hn : sp.ts (m + 1 : Nat) = sp.ts m + 4 * sp.Δ := by
      simp only [AC.ACParams.ts]; push_cast; ring
    have hle := (AC.ts_le_iff sp).mpr (show (m + 1 : Nat) ≤ (e.msg.slot : Int) by
      exact_mod_cast hmn)
    rw [hn] at hle
    linarith [sp.toParams.hΔ]
  · linarith [Healing.lt_cutZ sp g, AC.le_gbar g, sp.toParams.hΔ]

end Consensus.Goldilocks.Generic
end
