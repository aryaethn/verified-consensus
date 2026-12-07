module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HighRowMember
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.SlowLock
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Foundation
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.Components
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Family

public section

/-! # Selected high-row source classification

The AC source split is shared by stock and selected execution. The finalized
fallback retains its actual report frame; no FG quorum or stock replay is used.
-/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload)

/-- After the drain, a report source lies below an earlier lock write or is
the non-genesis finalized block of its actual report frame. -/
theorem selected_source_lock_after_drain_at
    {sp : ACParams} {tr : AC.GTrace sp (List (FG.Att sp.n))}
    {H : Set (Fin sp.n)} {U : Set (AC.Blk sp.n (List (FG.Att sp.n)))} {ini}
    (hr : ACLocalRun (AC.goldilocksAC sp (List (FG.Att sp.n))) H U tr ini)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (ini y))
    {a : Time} {v : Fin sp.n} {j : Nat}
    {ell : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))}
    {src : AC.Blk sp.n (List (FG.Att sp.n))} (hv : v ∈ H)
    (hΦ : FrameOK ell.frame) (hΦU : ell.frame.tree ⊆ U)
    (hto : (AC.acToFG sp (tr.state v j) ell.frame (tr.time j)).2 = some src)
    (hk : Healing.drainTime sp a ≤ tr.time j) :
    src ∈ ell.frame.tree ∧
      ((∃ c < j, ∃ l D, Healing.Growing.healedLockFloor sp a ≤ l ∧
        ((∃ CV, AC.FastLockAt tr v c l D CV) ∨ AC.SlowLockAt tr v c l D) ∧
        Anc U src D) ∨
        src = ell.frame.F ∧
          AC.highestLiveLock sp (tr.state v j).locks ell.frame (tr.time j) = none ∧
          src.root ≠ sp.genesisRoot) := by
  obtain ⟨hsrc, hlock | ⟨hnone, Dd, _, hdeep⟩⟩ :=
    AC.toFG_source_below_lock_or_finalized hΦ hto
  swap
  · exact ⟨hsrc.1, Or.inr
      ⟨hdeep.2.1.antisymm hΦ.coherent (hΦ.rooted.2 _ hsrc.1), hnone, hdeep.2.2.1⟩⟩
  obtain ⟨A, ⟨hAt, l, hl, hlA⟩, hsA⟩ := hlock
  have hwf := AC.locksWF_stateU hr.toU hini hv j
  have hfloor := Healing.drain_live_locks hwf hk l hl
  obtain ⟨l, hl, B, hB, hBr, _, rfl⟩ := hl
  obtain ⟨hV, hVB⟩ := AC.viableAncestor_anc hΦ hB
  obtain rfl : A = ell.frame.viableAncestor B := hΦ.coherent.1 hAt hV hlA.symm
  have hsrcB := Anc.mono hΦU (hsA.trans hVB)
  refine ⟨hsrc.1, Or.inl ?_⟩
  cases hf : l.fast
  · obtain ⟨c, hcj, D, hsl, L, hL, hLr, hLD⟩ :=
      AC.slow_lock_provenance hr hini hv j l hl hf
    obtain rfl : L = B := hr.coherent.1 hL (hΦU hB) (hLr.trans hBr.symm)
    exact ⟨c, hcj, l.slot, D, hfloor, Or.inr hsl, hsrcB.trans hLD⟩
  · obtain ⟨c, hcj, D, CV, hfl, L, hL, hLr, hLD⟩ :=
      AC.fast_lock_provenance hr hini hv j l hl hf
    obtain rfl : L = B := hr.coherent.1 hL (hΦU hB) (hLr.trans hBr.symm)
    exact ⟨c, hcj, l.slot, D, hfloor, Or.inl ⟨CV, hfl⟩, hsrcB.trans hLD⟩

variable {sp : ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
  {horizon : Time} {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  {ownOrigin : Fin sp.n → Nat → AC.Blk sp.n (List (FG.Att sp.n)) → Prop}

/-- The shared report classification at the actual predecessor of a selected
signature. The cache alternative retains the strictly earlier cut. -/
theorem selected_signed_source_lock_after_drain
    (G : Generic.HeldStoreGeometry horizon tr H)
    (S : Generic.SelectedSourceCalls tr H horizon)
    (hrun : Goldilocks.Growing.LocalRunWith law labels proposer dg H
      (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : Goldilocks.Growing.ACLocalRun (goldilocksNode sp) H
      (tr.HonestBlocksAt H) tr.projAC acIni)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (acIni y))
    {a : Time} {v : Fin sp.n} {k : Nat} {src : AC.Blk sp.n (List (FG.Att sp.n))}
    {att : FG.Att sp.n} (hv : v ∈ H (tr.time k)) (hkb : tr.time k ≤ horizon)
    (hs : tr.CallAt v k (.fg (.attest src (some att))))
    (hk : Healing.drainTime sp a ≤ tr.time k) :
    src ∈ (tr.state v k).fg.tree ∧
      ((∃ c < k, ∃ l D, Healing.Growing.healedLockFloor sp a ≤ l ∧
        ((∃ CV, AC.FastLockAt tr.projAC v c l D CV) ∨ AC.SlowLockAt tr.projAC v c l D) ∧
        Anc (tr.HonestBlocksAt H) src D) ∨
        ∃ j, k = j + 1 ∧ src = (tr.state v j).fg.F ∧ src.root ≠ sp.genesisRoot) := by
  obtain ⟨j, hjk, hR, ht, hfg⟩ := S.source v k src att hv hkb hs
  obtain ⟨ell, hc, _, hreport⟩ := hR
  have hvj : v ∈ H (tr.time j) := ht ▸ hv
  have hjb : tr.time j ≤ horizon := ht ▸ hkb
  have hfr := S.frame v j ell hvj hjb hc
  have hΦ : FrameOK ell.frame := hfr ▸ G.frameOK v j (tr.time j)
    (hrun.time_nonneg j) hjb (fun _ h => hrun.time_mono h.le) hvj
  have hΦU : ell.frame.tree ⊆ tr.HonestBlocksAt H := by
    intro B hB
    rw [hfr] at hB
    exact ⟨v, j, tr.time j, hrun.time_nonneg j,
      fun _ h => hrun.time_mono h.le, hvj, hB.1⟩
  have hst : (tr.projAC.upTo (tr.time j)).state v j = (tr.state v j).ac := by
    rw [Trace.upTo_state tr.projAC v (fun _ h => hrun.time_mono h.le)]
    exact Generic.selected_ac_state_at hrun (hrun.time_nonneg j)
      (fun _ h => hrun.time_mono h.le) hvj
  obtain ⟨hsrc, hlock | ⟨heq, _, hng⟩⟩ := selected_source_lock_after_drain_at
    (hac.upTo (hrun.time_nonneg j)) hini hvj hΦ hΦU
    (by rw [hst]; exact hreport) (ht ▸ hk)
  · refine ⟨?_, Or.inl ?_⟩
    · rw [hfg]
      rw [hfr] at hsrc
      exact hsrc.1
    · obtain ⟨c, hcj, l, D, hfloor, hfl, hDC⟩ := hlock
      refine ⟨c, by omega, l, D, hfloor, ?_, hDC⟩
      rcases hfl with hfast | ⟨ell', C, hu, hC, hD⟩
      · exact Or.inl (hfast.imp fun _ h => ((AC.upTo_fastLockAt hrun.time_mono).mp h).2)
      · obtain ⟨hct, hu⟩ := (AC.upTo_updateAt hrun.time_mono).mp hu
        have hst' := Trace.upTo_state tr.projAC v
          (fun q hq => (hrun.time_mono hq.le).trans hct)
        exact Or.inr ⟨ell', C, hu, by rwa [hst'] at hC,
          by simpa only [hst', Trace.upTo_time] using hD⟩
  · refine ⟨?_, Or.inr ⟨j, hjk, ?_, hng⟩⟩
    · rw [hfr] at hsrc
      rw [hfg]
      exact hsrc.1
    · simpa only [hfr, Node.frame, Store.toFrame] using heq

/-- A source naming a separately held root extends that block. Root identity
is global; entry ancestry is supplied by the source holder's native store. -/
theorem selected_source_link_of_geometry
    (G : Generic.HeldStoreGeometry horizon tr H)
    (hU : Coherent (tr.HonestBlocksAt H))
    {v w : Fin sp.n} {p q : Nat} {t u : Time}
    (ht : 0 ≤ t) (hp : ∀ i < p, tr.time i ≤ t) (hv : v ∈ H t)
    (hu : 0 ≤ u) (hub : u ≤ horizon) (hq : ∀ i < q, tr.time i ≤ u) (hw : w ∈ H u)
    {D D' : AC.Blk sp.n (List (FG.Att sp.n))}
    (hD : D ∈ (tr.state v p).fg.tree) (hD' : D' ∈ (tr.state w q).fg.tree)
    (hroot : ((tr.state w q).fg.σ D'.root).Th = D.root) :
    Anc (tr.HonestBlocksAt H) D D' := by
  obtain ⟨⟨E, hE, hEr, hED', _, _⟩, _⟩ := G.entry w q u hu hub hq hw D' hD'
  have he : E = D := hU.1 ⟨w, q, u, hu, hq, hw, hE⟩
    ⟨v, p, t, ht, hp, hv, hD⟩ (hEr.trans hroot)
  subst E
  exact hED'.mono fun _ h => ⟨w, q, u, hu, hq, hw, h⟩

/-- The source split shared by stock and native high-row suppliers. The
pre-drain route is independent of the finalized cache's quorum interface. -/
theorem high_row_classify_of_sources
    {g d : Time} {rL rO h₀ : Nat}
    (anti : Antitone H) (mono : Monotone tr.time)
    (Pre : Nat → Prop)
    (pre : ∀ v k a, v ∈ H d → tr.time k ≤ d → tr.SignAt v k a → h₀ ≤ a.h → Pre k →
      ∃ q < k, ∃ l O, HealedOrigin tr H g rL rO O l (tr.time q) ∧
        ∃ D, D ∈ (tr.state v q).fg.tree ∧ ((tr.state v q).fg.σ D.root).Th = a.T ∧
          Anc (tr.HonestBlocksAt H) D O ∧
          ∃ C CV, (AC.ResultAt tr.projAC v q l C CV ∨
            AC.OptimisticLockAt tr.projAC v q l C CV) ∧ Anc (tr.HonestBlocksAt H) O C)
    (post : ∀ v k a, v ∈ H d → tr.time k ≤ d → tr.SignAt v k a → ¬ Pre k →
      ∃ D ∈ (tr.state v k).fg.tree, ((tr.state v k).fg.σ D.root).Th = a.T ∧
        ((∃ c < k, ∃ l C, rL ≤ l ∧
          ((∃ CV, AC.FastLockAt tr.projAC v c l C CV) ∨ AC.SlowLockAt tr.projAC v c l C) ∧
          Anc (tr.HonestBlocksAt H) D C) ∨
          ∃ j < k, D = (tr.state v j).fg.F ∧ D.root ≠ sp.genesisRoot))
    (lock : ∀ v c l C, v ∈ H d → tr.time c ≤ d →
      ((∃ CV, AC.FastLockAt tr.projAC v c l C CV) ∨ AC.SlowLockAt tr.projAC v c l C) →
      ∃ O OV, (AC.ResultAt tr.projAC v c l O OV ∨
        AC.OptimisticLockAt tr.projAC v c l O OV) ∧ Anc (tr.HonestBlocksAt H) C O)
    (cache : ∀ v k a D j, v ∈ H d → tr.time k ≤ d → tr.SignAt v k a → h₀ ≤ a.h →
      D ∈ (tr.state v k).fg.tree → ((tr.state v k).fg.σ D.root).Th = a.T → j < k →
      D = (tr.state v j).fg.F → D.root ≠ sp.genesisRoot →
      ∃ Z ∈ (tr.state v j).fg.tree, ∃ b ∈ Z.fgPayload,
        b.val ∈ H d ∧ b.T = D.root ∧ h₀ ≤ b.h) :
    ∀ v k a, v ∈ H d → tr.time k ≤ d → tr.SignAt v k a → h₀ ≤ a.h →
      ∃ D, (∃ q ≤ k, D ∈ (tr.state v q).fg.tree ∧
        ((tr.state v q).fg.σ D.root).Th = a.T) ∧
        ((∃ c < k, ∃ C l O OV, HealedOrigin tr H g rL rO C l (tr.time c) ∧
          (∃ z, z ∈ H d ∧ z ∈ H (tr.time c) ∧
            (AC.ResultAt tr.projAC z c l O OV ∨ AC.OptimisticLockAt tr.projAC z c l O OV)) ∧
          Anc (tr.HonestBlocksAt H) D C ∧ Anc (tr.HonestBlocksAt H) C O) ∨
          ∃ j < k, ∃ Z ∈ (tr.state v j).fg.tree, ∃ b ∈ Z.fgPayload,
            b.val ∈ H d ∧ b.T = D.root ∧ h₀ ≤ b.h) := by
  intro v k a hv hkd hs hh
  classical
  by_cases hp : Pre k
  · obtain ⟨q, hqk, l, O, hO, D, hD, hDT, hDO, C, CV, hC, hOC⟩ :=
      pre v k a hv hkd hs hh hp
    exact ⟨D, ⟨q, hqk.le, hD, hDT⟩, Or.inl
      ⟨q, hqk, O, l, C, CV, hO, ⟨v, hv, anti ((mono hqk.le).trans hkd) hv, hC⟩,
        hDO, hOC⟩⟩
  · obtain ⟨D, hD, hDT, hlock | ⟨j, hjk, hDF, hng⟩⟩ := post v k a hv hkd hs hp
    · obtain ⟨c, hck, l, C, hl, hC, hDC⟩ := hlock
      obtain ⟨O, OV, hO, hCO⟩ := lock v c l C hv ((mono hck.le).trans hkd) hC
      have hvc := anti ((mono hck.le).trans hkd) hv
      exact ⟨D, ⟨k, le_rfl, hD, hDT⟩, Or.inl ⟨c, hck, C, l, O, OV,
        .of_lock hl (lockWithin_iff.mpr ⟨v, c, hvc, le_rfl, hC⟩),
        ⟨v, hv, hvc, hO⟩, hDC, hCO⟩⟩
    · obtain ⟨Z, hZ, b, hb, hbv, hbT, hbh⟩ := cache v k a D j hv hkd hs hh hD hDT hjk hDF hng
      exact ⟨D, ⟨k, le_rfl, hD, hDT⟩, Or.inr ⟨j, hjk, Z, hZ, b, hb, hbv, hbT, hbh⟩⟩

/-- Bounded selected stores instantiate high-row provenance. Cache honesty is
supplied by the native quorum producer, not a stock cardinality calculation. -/
theorem selected_high_row_member_of_geometry
    (G : Generic.HeldStoreGeometry horizon tr H)
    (S : Generic.SelectedSourceCalls tr H horizon)
    (hU : Coherent (tr.HonestBlocksAt H))
    (pairing : EventPairing labels)
    (hrun : Goldilocks.Growing.LocalRunWith law labels proposer dg H
      (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : Goldilocks.Growing.ACLocalRun (goldilocksNode sp) H
      (tr.HonestBlocksAt H) tr.projAC acIni)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (acIni y))
    {g a T d : Time} {c : Nat}
    (hd : 0 ≤ d) (hdb : d ≤ horizon) (hzd : Healing.cutZ sp.toParams g ≤ d)
    (hz0 : 0 ≤ Healing.cutZ sp.toParams g)
    (hsnap : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (hpre : ∀ k, tr.time k ≤ T →
      Healing.Growing.ResetPremisesUpTo.InQuarantine sp g (tr.time k))
    (hdrain : Healing.drainTime sp a ≤ T)
    (hcache : ∀ v j, (∀ q < j, tr.time q ≤ d) → v ∈ H d →
      (tr.state v j).fg.F.root ≠ sp.genesisRoot →
      ∃ Z ∈ (tr.state v j).fg.tree, ∃ b ∈ Z.fgPayload,
        b.val ∈ H d ∧ b.T = (tr.state v j).fg.F.root)
    {y : Fin sp.n} {i : Nat} (hi : ∀ q < i, tr.time q ≤ d) (hy : y ∈ H d)
    {X : AC.Blk sp.n (List (FG.Att sp.n))} (hX : X ∈ (tr.state y i).fg.tree)
    {att : FG.Att sp.n} (ha : att ∈ X.fgPayload) (hav : att.val ∈ H d)
    (hah : Healing.Growing.HZ tr H g + 1 ≤ att.h) :
    ∃ m < i, tr.AcceptAt y m X ∧ ∃ k < m, tr.SignAt att.val k att ∧
      ∃ D, (∃ q ≤ k, D ∈ (tr.state att.val q).fg.tree ∧
        ((tr.state att.val q).fg.σ D.root).Th = att.T) ∧
      ∃ w < k, ∃ C l O OV,
        HealedOrigin tr H g (Healing.Growing.healedLockFloor sp a)
          (Healing.Growing.healedOriginFloor sp a) C l (tr.time w) ∧
        (∃ z, z ∈ H d ∧ z ∈ H (tr.time w) ∧
          (AC.ResultAt tr.projAC z w l O OV ∨ AC.OptimisticLockAt tr.projAC z w l O OV)) ∧
        Anc (tr.HonestBlocksAt H) D C ∧ Anc (tr.HonestBlocksAt H) C O := by
  have frame v k (hv : v ∈ H d) (hkd : tr.time k ≤ d) ell
      (hc : tr.projAC.CallAt v k ell) : ell.frame.tree ⊆ tr.HonestBlocksAt H := by
    have hfr := S.frame v k ell (hrun.antitone hkd hv) (hkd.trans hdb)
      (projAC_callAt.mp hc)
    intro B hB
    rw [hfr] at hB
    exact ⟨v, k, tr.time k, hrun.time_nonneg k, fun _ h => hrun.time_mono h.le,
      hrun.antitone hkd hv, hB.1⟩
  have held_sign y i (hle : ∀ q < i, tr.time q ≤ d) (hy : y ∈ H d) X
      (hX : X ∈ (tr.state y i).fg.tree) b (hb : b ∈ X.fgPayload) (hbv : b.val ∈ H d) :
      ∃ m < i, tr.AcceptAt y m X ∧ ∃ k < m, tr.SignAt b.val k b := by
    have hXt : X ∈ ((tr.upTo d).state y i).fg.tree := by
      rw [Trace.upTo_state tr y hle]; exact hX
    rcases tree_casesWith (hrun.upTo hd) hy hXt with rfl | ⟨m, hm, hA⟩
    · cases hb
    · have hA' := ((RunTrace.upTo_acceptAt tr).mp hA).2
      exact ⟨m, hm, hA', hrun.att_unforgeable y m b (hrun.antitone (hle m hm) hy)
        (Or.inr ⟨X, ⟨true, hA'⟩, hb⟩) (hrun.antitone (hle m hm) hbv)⟩
  apply high_row_member_of_sources (g := g)
    (rL := Healing.Growing.healedLockFloor sp a)
    (rO := Healing.Growing.healedOriginFloor sp a)
    (h₀ := Healing.Growing.HZ tr H g + 1) held_sign ?_ ?_ y i hi hy X hX att ha hav hah
  · intro v k b hvb hv hkd hs hh
    subst v
    apply high_row_classify_of_sources hrun.antitone hrun.time_mono
      (fun q => tr.time q ≤ T) ?_ ?_ ?_ ?_ b.val k b hv hkd hs hh
    · intro v k b hv hkd hs hh hp
      obtain ⟨q, hqk, l, O, ho, D, hD, hDr, hDO, _⟩ :=
        Generic.selected_high_signed_entry_origin_of_geometry G S pairing hrun hac hini
          hz0 (hzd.trans hdb) hsnap (hrun.antitone (max_le hzd hkd) hv)
          hs (hkd.trans hdb) hh (hpre k hp)
      have hqb := (hrun.time_mono hqk.le).trans (hkd.trans hdb)
      obtain ⟨_, C, CV, _, hfl, hOC⟩ := Generic.selected_highOrigin_raw_head_at G S hrun ho hqb
      obtain ⟨W, WV, hW, hCW⟩ := SleepyKernel.lock_below_origin
        (frame v q hv ((hrun.time_mono hqk.le).trans hkd)) (Or.inl ⟨CV, hfl⟩)
      have hDT : ((tr.state v q).fg.σ D.root).Th = b.T := by
        have hvk := hrun.antitone hkd hv
        obtain ⟨src, hc⟩ := hs
        obtain ⟨p, _, hR, ht, hfg⟩ := S.source v k src b hvk (hkd.trans hdb) hc
        have hsrc : src ∈ (tr.state v k).fg.tree := by
          rw [hfg]
          exact Generic.selected_report_held_of_geometry G S (hrun.time_nonneg p)
            (ht.trans_le (hkd.trans hdb)) (fun _ h => hrun.time_mono h.le) (ht ▸ hvk) hR
        obtain ⟨E, hE, hEr, _, _, hET⟩ := Generic.selected_signed_entry_of_geometry
          G hrun hvk (hkd.trans hdb) hc hsrc
        have hDk := G.tree_mono v k (tr.time k) (hrun.time_nonneg k) (hkd.trans hdb)
          (fun _ h => hrun.time_mono h.le) hvk q hqk.le hD
        have he : E = D := hU.1
          ⟨v, k, tr.time k, hrun.time_nonneg k, fun _ h => hrun.time_mono h.le, hvk, hE⟩
          ⟨v, k, tr.time k, hrun.time_nonneg k, fun _ h => hrun.time_mono h.le, hvk, hDk⟩
          (hEr.trans hDr.symm)
        subst E
        rw [G.shared_state v q (tr.time q) v k (tr.time k)
          (hrun.time_nonneg q) hqb (fun _ h => hrun.time_mono h.le)
          (hrun.antitone ((hrun.time_mono hqk.le).trans hkd) hv)
          (hrun.time_nonneg k) (hkd.trans hdb) (fun _ h => hrun.time_mono h.le) hvk D hD hDk]
        exact hET.trans hDr
      exact ⟨q, hqk, l, O, .of_high le_rfl ho, D, hD, hDT, hDO,
        W, WV, hW, hOC.trans hCW⟩
    · intro v k b hv hkd hs hp
      obtain ⟨src, hc⟩ := hs
      obtain ⟨hsrc, hlock | ⟨j, hjk, hDF, hng⟩⟩ := selected_signed_source_lock_after_drain
        G S hrun hac hini (hrun.antitone hkd hv) (hkd.trans hdb) hc
          (hdrain.trans (not_le.mp hp).le)
      all_goals
        obtain ⟨_, hT⟩ := Healing.Store.createAtt_eq (hrun.cutLaw v k _ hc
          (hrun.antitone hkd hv)).1
        obtain ⟨⟨E, _, hEr, _, _, hET⟩, _⟩ := G.entry v k (tr.time k)
          (hrun.time_nonneg k) (hkd.trans hdb) (fun _ h => hrun.time_mono h.le)
          (hrun.antitone hkd hv) src hsrc
        change b.T = ((tr.state v k).fg.σ ((tr.state v k).fg.σ src.root).Th).Th at hT
        rw [← hEr, hET] at hT
      · exact ⟨src, hsrc, hT.symm, Or.inl hlock⟩
      · exact ⟨src, hsrc, hT.symm, Or.inr ⟨j, by omega, hDF, hng⟩⟩
    · intro v q l C hv hqd hC
      exact SleepyKernel.lock_below_origin (frame v q hv hqd) hC
    · intro v k b D j hv hkd hs hh hD hDT hjk hDF hng
      have hjd : ∀ q < j, tr.time q ≤ d := fun _ h => (hrun.time_mono (by omega)).trans hkd
      obtain ⟨Z, hZ, row, hrow, hrv, hrT⟩ := hcache v j hjd hv (hDF ▸ hng)
      have hF := (G.cache v j d hd hdb hjd hv).1
      obtain ⟨q, hqj, hsign, _, hFq, hrowh, hheight⟩ :=
        Generic.selected_observed_row_entry_of_geometry G S hU hrun hd le_rfl hdb hjd hv
          hF hZ hrow hrT hrv
      obtain ⟨src, hc⟩ := hs
      have hvk := hrun.antitone hkd hv
      obtain ⟨E, hE, hEr, _, hEh, _⟩ := Generic.selected_signed_entry_of_geometry
        G hrun hvk (hkd.trans hdb) hc (by
          obtain ⟨p, _, hR, ht, hfg⟩ := S.source v k src b hvk (hkd.trans hdb) hc
          rw [hfg]
          exact Generic.selected_report_held_of_geometry G S (hrun.time_nonneg p)
            (ht.trans_le (hkd.trans hdb)) (fun _ h => hrun.time_mono h.le) (ht ▸ hvk) hR)
      obtain ⟨⟨E', hE', hEr', _, hEh', _⟩, _⟩ := G.entry v k (tr.time k)
        (hrun.time_nonneg k) (hkd.trans hdb) (fun _ h => hrun.time_mono h.le) hvk D hD
      have he : E' = E := hU.1
        ⟨v, k, tr.time k, hrun.time_nonneg k, fun _ h => hrun.time_mono h.le, hvk, hE'⟩
        ⟨v, k, tr.time k, hrun.time_nonneg k, fun _ h => hrun.time_mono h.le, hvk, hE⟩
        (hEr'.trans (hDT.trans hEr.symm))
      have hstate := G.shared_state v k (tr.time k) v j d
        (hrun.time_nonneg k) (hkd.trans hdb) (fun _ h => hrun.time_mono h.le) hvk
        hd hdb hjd hv D hD (hDF ▸ hF)
      have hDh : ((tr.state v j).fg.σ D.root).h = b.h := by
        rw [← hstate, ← hEh', he, hEh]
      refine ⟨Z, hZ, row, hrow, hrv, hrT.trans (congrArg (·.root) hDF.symm), ?_⟩
      rw [← hrowh, hheight, ← hDF, hDh]
      exact hh
  · intro v k b D j Z row q D' hv hkd _ hD hjk _ _ hrv hrT hqj hD'
    obtain ⟨p, hpk, hD, _⟩ := hD
    obtain ⟨r, hrq, hD', hrT'⟩ := hD'
    exact selected_source_link_of_geometry G hU hd
      (fun _ h => (hrun.time_mono (by omega)).trans hkd) hv hd hdb
      (fun _ h => (hrun.time_mono (by omega)).trans hkd) hrv hD hD' (hrT'.trans hrT)

end Consensus.Goldilocks.Compose.Growing

end
