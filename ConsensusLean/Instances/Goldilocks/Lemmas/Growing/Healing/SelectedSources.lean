module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SelectedSourceCalls
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HeldStoreGeometry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.Effective
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.Growing.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingRounds
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Prefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Timing
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.Components
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.Compose.Retention
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Held entries at selected source calls

Actual report frames and signing cuts identify held self-entries without stock FG reachability.
Source coverage and healing conclusions are derived separately.
-/

namespace Consensus.Goldilocks.Generic

variable {sp : AC.ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
  {horizon : Time} {law : OnBlockLaw sp.toParams (AC.Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  {ownOrigin : Fin sp.n → Nat → AC.Blk sp.n (List (FG.Att sp.n)) → Prop}

/-- A successful selected attestation names its actual held self-entry. -/
theorem selected_signed_entry_of_geometry
    (G : HeldStoreGeometry horizon tr H)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {v : Fin sp.n} {q : Nat} {C : AC.Blk sp.n (List (FG.Att sp.n))}
    {att : FG.Att sp.n} (hv : v ∈ H (tr.time q)) (hqb : tr.time q ≤ horizon)
    (hc : tr.CallAt v q (.fg (.attest C (some att))))
    (hC : C ∈ (tr.state v q).fg.tree) :
    ∃ B ∈ (tr.state v q).fg.tree, B.root = att.T ∧ (tr.state v q).fg.Anc B C ∧
      ((tr.state v q).fg.σ B.root).h = att.h ∧
      ((tr.state v q).fg.σ B.root).Th = B.root := by
  obtain ⟨⟨B, hB, hBr, hBC, hBh, hBT⟩, _⟩ :=
    G.entry v q (tr.time q) (hrun.time_nonneg q) hqb
      (fun _ hk => hrun.time_mono hk.le) hv C hC
  obtain ⟨hh, hT⟩ := Healing.Store.createAtt_eq (hrun.cutLaw v q _ hc hv).1
  change att.h = ((tr.state v q).fg.σ ((tr.state v q).fg.σ C.root).Th).h at hh
  change att.T = ((tr.state v q).fg.σ ((tr.state v q).fg.σ C.root).Th).Th at hT
  rw [← hBr] at hh hT
  exact ⟨B, hB, (hT.trans (hBT.trans hBr.symm)).symm,
    hBC, hh.symm, hBT.trans hBr.symm⟩

/-- Actual report frames and shared geometry give source heldness. -/
theorem selected_report_held_of_geometry
    (G : HeldStoreGeometry horizon tr H) (S : SelectedSourceCalls tr H horizon)
    {y : Fin sp.n} {i : Nat} {C : AC.Blk sp.n (List (FG.Att sp.n))}
    (ht : 0 ≤ tr.time i) (htb : tr.time i ≤ horizon)
    (hle : ∀ q < i, tr.time q ≤ tr.time i) (hy : y ∈ H (tr.time i))
    (hR : ReportAt tr y i C) : C ∈ (tr.state y i).fg.tree := by
  obtain ⟨ell, hc, _, hr⟩ := hR
  have hfr := S.frame y i ell hy htb hc
  have hok : FrameOK ell.frame := hfr ▸ G.frameOK y i (tr.time i) ht htb hle hy
  have hm := (AC.toFG_source hok hr).1.1
  rw [hfr] at hm
  exact hm.1

/-- Signing provenance retains the preceding report's exact entry and root. -/
theorem selected_sign_from_report_of_geometry
    (G : HeldStoreGeometry horizon tr H) (S : SelectedSourceCalls tr H horizon)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {v : Fin sp.n} {q : Nat} {C : AC.Blk sp.n (List (FG.Att sp.n))}
    {att : FG.Att sp.n} (hv : v ∈ H (tr.time q)) (hqb : tr.time q ≤ horizon)
    (hc : tr.CallAt v q (.fg (.attest C (some att)))) :
    ∃ i < q, ReportAt tr v i C ∧ tr.time i = tr.time q ∧
      ∃ B ∈ (tr.state v i).fg.tree, B.root = att.T ∧ (tr.state v i).fg.Anc B C ∧
        ((tr.state v i).fg.σ B.root).h = att.h ∧
        ((tr.state v i).fg.σ B.root).Th = B.root := by
  obtain ⟨i, rfl, hR, ht, hfg⟩ := S.source v q C att hv hqb hc
  have hvi : v ∈ H (tr.time i) := ht ▸ hv
  have hib : tr.time i ≤ horizon := ht ▸ hqb
  have hC := selected_report_held_of_geometry G S (hrun.time_nonneg i) hib
    (fun _ hk => hrun.time_mono hk.le) hvi hR
  obtain ⟨B, hB, hBr, hBC, hBh, hBT⟩ :=
    selected_signed_entry_of_geometry G hrun hv hqb hc (hfg ▸ hC)
  rw [hfg] at hB hBC hBh hBT
  exact ⟨i, Nat.lt_succ_self i, hR, ht, B, hB, hBr, hBC, hBh, hBT⟩

/-- A row observed in an honest store retains its exact earlier honest signing entry. -/
theorem selected_observed_row_entry_of_geometry
    (G : HeldStoreGeometry horizon tr H) (S : SelectedSourceCalls tr H horizon)
    (hU : Coherent (tr.HonestBlocksAt H))
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {y : Fin sp.n} {i : Nat} {t d : Time}
    (ht : 0 ≤ t) (htd : t ≤ d) (hdb : d ≤ horizon)
    (hle : ∀ q < i, tr.time q ≤ t) (hy : y ∈ H t)
    {B W : AC.Blk sp.n (List (FG.Att sp.n))} {att : FG.Att sp.n}
    (hB : B ∈ (tr.state y i).fg.tree) (hW : W ∈ (tr.state y i).fg.tree)
    (ha : att ∈ W.fgPayload) (haT : att.T = B.root) (hav : att.val ∈ H d) :
    ∃ q < i, tr.SignAt att.val q att ∧ att.val ∈ H (tr.time q) ∧
      B ∈ (tr.state att.val q).fg.tree ∧
      ((tr.state att.val q).fg.σ B.root).h = att.h ∧
      ((tr.state att.val q).fg.σ B.root).h = ((tr.state y i).fg.σ B.root).h := by
  obtain ⟨q, hq, hs⟩ := held_att_signed_at_with
    hrun ht hle hy ⟨W, hW, ha⟩ (hrun.antitone htd hav)
  have hqt := hle q hq
  have hq0 := hrun.time_nonneg q
  have hv := hrun.antitone (hqt.trans htd) hav
  obtain ⟨C, hc⟩ := hs
  have hheld : C ∈ (tr.state att.val q).fg.tree := by
    obtain ⟨r, hr, hR, htime, hfg⟩ := S.source att.val q C att hv
      (hqt.trans (htd.trans hdb)) hc
    subst q
    rw [hfg]
    exact selected_report_held_of_geometry G S (hrun.time_nonneg r)
      (htime.trans_le (hqt.trans (htd.trans hdb))) (fun _ hk => hrun.time_mono hk.le)
      (htime ▸ hv) hR
  obtain ⟨X, hX, hXT, _, hXh, _⟩ :=
    selected_signed_entry_of_geometry G hrun hv (hqt.trans (htd.trans hdb)) hc hheld
  have hsub : (tr.state att.val q).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ h => ⟨att.val, q, tr.time q, hq0, fun _ hk => hrun.time_mono hk.le, hv, h⟩
  have he : X = B := hU.1 (hsub hX) ⟨y, i, t, ht, hle, hy, hB⟩ (hXT.trans haT)
  subst X
  exact ⟨q, hq, ⟨C, hc⟩, hv, hX, hXh,
    congrArg FG.ChainState.h (G.shared_state att.val q (tr.time q) y i t hq0
      (hqt.trans (htd.trans hdb)) (fun _ hk => hrun.time_mono hk.le) hv
      ht (htd.trans hdb) hle hy B hX hB)⟩

/-- A stored fast lock retains its raw head and viable image at the actual write cut. -/
theorem selected_stored_fast_lock_of_geometry
    (G : HeldStoreGeometry horizon tr H) (S : SelectedSourceCalls tr H horizon)
    {x : Fin sp.n} {i j : Nat} {B : AC.Blk sp.n (List (FG.Att sp.n))}
    {CV : Set (AC.Vote sp.n)} (ht : 0 ≤ tr.time i) (htb : tr.time i ≤ horizon)
    (hle : ∀ q < i, tr.time q ≤ tr.time i) (hx : x ∈ H (tr.time i))
    (hw : Compose.StoredFastLockAt tr x i j B CV) :
    B ∈ (tr.state x i).fg.tree ∧ ∃ D,
      AC.FastLockAt tr.projAC x i j D CV ∧ D ∈ (tr.state x i).fg.tree ∧
      Anc (tr.HonestBlocksAt H) B D := by
  obtain ⟨ell, D, hc, hf, rfl⟩ := hw
  obtain ⟨ell', hc', hD⟩ := Healing.fastLock_mem hf
  obtain rfl : ell = ell' := Option.some.inj (hc.2.symm.trans hc'.2)
  have hfr := S.frame x i ell hx htb (Compose.projAC_callAt.mp hc)
  have hok : FrameOK ell.frame := hfr ▸ G.frameOK x i (tr.time i) ht htb hle hx
  obtain ⟨hB, hBD⟩ := AC.viableAncestor_anc hok hD
  have hsub : ell.frame.tree ⊆ (tr.state x i).fg.tree := by
    rw [hfr]
    exact fun _ h => h.1
  exact ⟨hsub hB, D, hf, hsub hD,
    hBD.mono (fun W hW => ⟨x, i, tr.time i, ht, hle, hx, hsub hW⟩)⟩

/-- Historical height comparison bounds both separately honest observations. -/
theorem selected_height_le_of_ancestor_geometry
    (G : HeldStoreGeometry horizon tr H)
    {x y : Fin sp.n} {i j : Nat} {t u : Time}
    (ht : 0 ≤ t) (htb : t ≤ horizon) (hle : ∀ q < i, tr.time q ≤ t) (hx : x ∈ H t)
    (hu : 0 ≤ u) (hub : u ≤ horizon) (hle' : ∀ q < j, tr.time q ≤ u) (hy : y ∈ H u)
    {B C : AC.Blk sp.n (List (FG.Att sp.n))}
    (hB : B ∈ (tr.state x i).fg.tree) (hC : C ∈ (tr.state y j).fg.tree)
    (hBC : Anc (tr.HonestBlocksAt H) B C) :
    ((tr.state x i).fg.σ B.root).h ≤ ((tr.state y j).fg.σ C.root).h := by
  have hBC' := G.lift_anc y j u hu hub hle' hy B C hBC hC
  have hBy : B ∈ (tr.state y j).fg.tree := by
    by_cases he : B = C
    · exact he ▸ hC
    · exact (Anc.mem hBC' he).1
  rw [G.shared_state x i t y j u ht htb hle hx hu hub hle' hy B hB hBy]
  exact (G.height y j u hu hub hle' hy B C hBC').1

/-- A bounded high origin supplies heldness at its own honest write, not stock reachability. -/
theorem selected_high_origin_mem_of_geometry
    (G : HeldStoreGeometry horizon tr H) (S : SelectedSourceCalls tr H horizon)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {g : Time} {x : Fin sp.n} {i j : Nat} {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : Healing.Growing.HighOrigin tr H g x i j B) (hib : tr.time i ≤ horizon) :
    B ∈ (tr.state x i).fg.tree := by
  obtain ⟨CV, hw⟩ := ho.2.2.1
  exact (selected_stored_fast_lock_of_geometry G S (hrun.time_nonneg i) hib
    (fun _ hk => hrun.time_mono hk.le) (hrun.antitone (le_max_right _ _) ho.1) hw).1

/-- Descendants of bounded high origins keep their height across honest observations. -/
theorem selected_high_of_ancestor_geometry
    (G : HeldStoreGeometry horizon tr H) (S : SelectedSourceCalls tr H horizon)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {g : Time} {x y : Fin sp.n} {i j k : Nat} {t : Time}
    {B C : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : Healing.Growing.HighOrigin tr H g x i j B) (hib : tr.time i ≤ horizon)
    (ht : 0 ≤ t) (htb : t ≤ horizon) (hle : ∀ q < k, tr.time q ≤ t) (hy : y ∈ H t)
    (hC : C ∈ (tr.state y k).fg.tree) (hBC : Anc (tr.HonestBlocksAt H) B C) :
    Healing.Growing.HZ tr H g + 1 ≤ ((tr.state y k).fg.σ C.root).h := by
  exact ho.2.2.2.trans (selected_height_le_of_ancestor_geometry G
    (hrun.time_nonneg i) hib (fun _ hk => hrun.time_mono hk.le)
    (hrun.antitone (le_max_right _ _) ho.1) ht htb hle hy
    (selected_high_origin_mem_of_geometry G S hrun ho hib) hC hBC)

/-- A high held block cannot precede the actual snapshot, including equal-time cuts. -/
theorem selected_snapshot_lt_of_high_geometry
    (G : HeldStoreGeometry horizon tr H)
    {g : Time} {z : Fin sp.n} {k c : Nat}
    (hm : Monotone tr.time) (hz0 : 0 ≤ Healing.cutZ sp.toParams g)
    (hzb : Healing.cutZ sp.toParams g ≤ horizon)
    (hsnap : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (hz : z ∈ H (Healing.cutZ sp.toParams g))
    {W : AC.Blk sp.n (List (FG.Att sp.n))} (hW : W ∈ (tr.state z k).fg.tree)
    (hh : Healing.Growing.HZ tr H g + 1 ≤ ((tr.state z k).fg.σ W.root).h) :
    Healing.cutZ sp.toParams g < tr.time k := by
  by_contra hn
  have hkz : tr.time k ≤ Healing.cutZ sp.toParams g := not_lt.mp hn
  have hkc : k ≤ c := by
    by_contra h
    exact (not_lt_of_ge hkz) (hsnap.2.trans_le (hm (by omega)))
  have hle : ∀ q < k, tr.time q ≤ Healing.cutZ sp.toParams g :=
    fun _ hq => (hm hq.le).trans hkz
  have hWc := G.tree_mono z c (Healing.cutZ sp.toParams g) hz0 hzb hsnap.1 hz k hkc hW
  have he := G.shared_state z k (Healing.cutZ sp.toParams g)
    z c (Healing.cutZ sp.toParams g) hz0 hzb hle hz hz0 hzb hsnap.1 hz W hW hWc
  have hb := (G.cache z c (Healing.cutZ sp.toParams g) hz0 hzb hsnap.1 hz).2.2.2.2.1 W hWc
  have hmax : (tr.state z c).fg.hmax ≤ Healing.Growing.HZ tr H g := by
    refine le_csSup (((Set.finite_range fun v => (tr.state v c).fg.hmax).subset ?_).bddAbove)
      ⟨z, hz, c, hsnap, rfl⟩
    rintro _ ⟨v, _, c', hc', rfl⟩
    obtain rfl := hc'.unique hsnap
    exact ⟨v, rfl⟩
  rw [he] at hh
  omega

/-- A completed event at the snapshot cannot already hold a subsequently high block. -/
theorem selected_high_not_held_before_snapshot_geometry
    (G : HeldStoreGeometry horizon tr H)
    {g : Time} {z : Fin sp.n} {r c : Nat}
    (hm : Monotone tr.time) (hz0 : 0 ≤ Healing.cutZ sp.toParams g)
    (hzb : Healing.cutZ sp.toParams g ≤ horizon)
    (hsnap : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (hz : z ∈ H (Healing.cutZ sp.toParams g))
    (hr0 : 0 ≤ tr.time r) (hrb : tr.time r ≤ horizon) (hzr : z ∈ H (tr.time r))
    {W : AC.Blk sp.n (List (FG.Att sp.n))} (hW : W ∈ (tr.state z r).fg.tree)
    (hh : Healing.Growing.HZ tr H g + 1 ≤ ((tr.state z r).fg.σ W.root).h) :
    ∀ k, tr.time k ≤ Healing.cutZ sp.toParams g → W ∉ (tr.state z (k + 1)).fg.tree := by
  intro k hk hWk
  have hkc : k + 1 ≤ c := by
    by_contra hn
    exact (not_lt_of_ge hk) (hsnap.2.trans_le (hm (by omega)))
  have hWc := G.tree_mono z c (Healing.cutZ sp.toParams g) hz0 hzb hsnap.1 hz
    (k + 1) hkc hWk
  have he := G.shared_state z r (tr.time r) z c (Healing.cutZ sp.toParams g)
    hr0 hrb (fun _ hq => hm hq.le) hzr hz0 hzb hsnap.1 hz W hW hWc
  have hb := (G.cache z c (Healing.cutZ sp.toParams g) hz0 hzb hsnap.1 hz).2.2.2.2.1 W hWc
  have hmax : (tr.state z c).fg.hmax ≤ Healing.Growing.HZ tr H g := by
    refine le_csSup (((Set.finite_range fun v => (tr.state v c).fg.hmax).subset ?_).bddAbove)
      ⟨z, hz, c, hsnap, rfl⟩
    rintro _ ⟨v, _, c', hc', rfl⟩
    obtain rfl := hc'.unique hsnap
    exact ⟨v, rfl⟩
  rw [he] at hh
  omega

/-- AC projection state equality uses only the selected run's honest cut law. -/
theorem selected_ac_state_at
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t)
    (hle : ∀ q < i, tr.time q ≤ t) (hy : y ∈ H t) :
    tr.projAC.state y i = (tr.state y i).ac := by
  have he := Compose.projAC_stateWith (hrun.upTo ht) hy i
  rw [RunTrace.upTo_projAC, Trace.upTo_state tr.projAC y hle,
    Trace.upTo_state tr y hle] at he
  exact he

/-- A late held block has a late AC stamp under the selected execution law.
Event pairing identifies the actual notification after its accepted FG cut. -/
theorem selected_cut_lt_blockStamp_of_late
    (hp : Compose.EventPairing labels)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : Growing.ACLocalRun (goldilocksNode sp) H (tr.HonestBlocksAt H) tr.projAC acIni)
    {z : Fin sp.n} {r : Nat} {ell : ACLabel (goldilocksNode sp)}
    (hz : z ∈ H (tr.time r)) (hc : tr.projAC.CallAt z r ell) (htofg : ell.call = .toFG)
    {C : AC.Blk sp.n (List (FG.Att sp.n))} (hC : C ∈ (tr.state z r).fg.tree)
    (hg : C.root ≠ sp.genesisRoot) {c : Time}
    (hlate : ∀ k < r, tr.time k ≤ c → C ∉ (tr.state z (k + 1)).fg.tree) :
    AC.ETime.of c < (tr.state z r).ac.blockStamp C.root := by
  have hd := hrun.time_nonneg r
  have hr := hrun.upTo hd
  have hpre : ∀ k < r, tr.time k ≤ tr.time r := fun _ hk => hrun.time_mono hk.le
  have hCr : C ∈ ((tr.upTo (tr.time r)).state z r).fg.tree := by
    rwa [Trace.upTo_state tr z hpre]
  rcases Compose.tree_casesWith hr hz hCr with rfl | ⟨k, hkr, hA⟩
  · exact absurd rfl hg
  have hkt := hrun.time_mono hkr.le
  have hAt : tr.AcceptAt z k C := ((Trace.upTo_callAt tr).mp hA).2
  obtain ⟨ell', hcall, hb, ht⟩ := Compose.accept_nextWith hp hr hz hA
  have hcallt := ((Trace.upTo_callAt tr).mp hcall).2
  have hk1 : k + 1 < r := by
    rcases (Nat.succ_le_of_lt hkr).lt_or_eq with h | h
    · exact h
    · subst r
      have he := hc.2.symm.trans (Compose.projAC_callAt.mpr hcallt).2
      have he' := Option.some.inj he
      rw [he', hb] at htofg
      cases htofg
  have hCk : C ∈ (tr.state z (k + 1)).fg.tree := by
    have ha := (hrun.cutLaw z k _ hAt (hrun.antitone hkt hz)).2.1
    obtain ⟨pr, cs, _, _, _, _, _, he⟩ := law.accept_shape _ _ _ ha
    rw [tr.state_succ_of_call hAt, he]
    obtain ⟨atts, he'⟩ := Store.addAtts_eq
      (Store.updateFinality
        { (tr.state z k).fg with
          blocks := Function.update (tr.state z k).fg.blocks C.root (some C),
          σ := Function.update (tr.state z k).fg.σ C.root cs } cs) C.fgPayload
    rw [he']
    change (Store.updateFinality _ cs).blocks C.root = some C
    rw [(Store.updateFinality_spec _ _).1]
    simp only [Function.update_self]
  have hck : c < tr.time k := by
    by_contra hn
    exact hlate k hkr (not_lt.mp hn) hCk
  have haccept' : ACTrace.AcceptAt (tr.projAC.upTo (tr.time r)) z (k + 1) C :=
    ⟨ell', (Trace.upTo_callAt tr.projAC).mpr
      ⟨hrun.time_mono hk1.le, Compose.projAC_callAt.mpr hcallt⟩, hb⟩
  have hstamp := Compose.blockStamp_ge_of_accept (hac.upTo hd) hz haccept' hg r
    (Nat.succ_le_of_lt hk1)
  rw [Trace.upTo_time, Trace.upTo_state tr.projAC z hpre,
    selected_ac_state_at hrun hd hpre hz] at hstamp
  change AC.ETime.of (tr.time (k + 1)) ≤ (tr.state z r).ac.blockStamp C.root at hstamp
  change tr.time (k + 1) = tr.time k at ht
  rw [ht] at hstamp
  exact lt_of_lt_of_le (AC.etime_of_lt_of.mpr hck) hstamp

/-- High selected reports cannot use the deep fallback during its quarantine.
Snapshot exclusion and actual acceptance stamps replace stock FG reachability. -/
theorem selected_high_toFG_fast_of_geometry
    (G : HeldStoreGeometry horizon tr H) (S : SelectedSourceCalls tr H horizon)
    (hp : Compose.EventPairing labels)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : Growing.ACLocalRun (goldilocksNode sp) H (tr.HonestBlocksAt H) tr.projAC acIni)
    {g : Time} {z : Fin sp.n} {r c : Nat}
    (hz0 : 0 ≤ Healing.cutZ sp.toParams g) (hzb : Healing.cutZ sp.toParams g ≤ horizon)
    (hsnap : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (hzz : z ∈ H (max (Healing.cutZ sp.toParams g) (tr.time r)))
    {ell : ACLabel (goldilocksNode sp)} {C : AC.Blk sp.n (List (FG.Att sp.n))}
    (hrep : AC.ToFGAt tr.projAC z r ell C) (hrb : tr.time r ≤ horizon)
    (hhC : Healing.Growing.HZ tr H g + 1 ≤ ((tr.state z r).fg.σ C.root).h)
    (hq : Healing.Growing.ResetPremisesUpTo.InQuarantine sp g (tr.time r)) :
    C ∈ AC.toFGCandidates sp (tr.state z r).ac ell.frame (tr.time r) := by
  have hz := hrun.antitone (le_max_right _ _) hzz
  have hzc := hrun.antitone (le_max_left _ _) hzz
  have hd := hrun.time_nonneg r
  have hpre : ∀ k < r, tr.time k ≤ tr.time r := fun _ hk => hrun.time_mono hk.le
  obtain ⟨hc, hcall, hC⟩ := hrep
  rw [selected_ac_state_at hrun hd hpre hz] at hC
  have hfr := S.frame z r ell hz hrb (Compose.projAC_callAt.mp hc)
  have hok : FrameOK ell.frame := hfr ▸ G.frameOK z r (tr.time r) hd hrb hpre hz
  obtain ⟨_, hfast | ⟨D, hD, _, hdeep⟩⟩ := AC.toFG_source hok hC
  · exact hfast
  exfalso
  have hCt : C ∈ (tr.state z r).fg.tree := by
    have hmem := hdeep.1.1
    rw [hfr] at hmem
    exact hmem.1
  have hlate := selected_high_not_held_before_snapshot_geometry G hrun.time_mono
    hz0 hzb hsnap hzc hd hrb hz hCt hhC
  have hstamp := selected_cut_lt_blockStamp_of_late hp hrun hac hz hc hcall hCt
    hdeep.2.2.1 (fun k _ hk => hlate k hk)
  have hup := hdeep.2.2.2
  have hcz := Healing.cutZ_eq (sp := sp) g
  have htr := hq D hD
  have hle : sp.ts ((sp.slot (tr.time r) : Int) - D) ≤ Healing.cutZ sp.toParams g := by
    rw [hcz]
    apply (AC.ts_le_iff sp).2
    have h1 : tr.time r < sp.ts ((sp.slot (AC.gbar g) + 3 + D + 1 : Nat) : Int) := by
      have he : sp.ts ((sp.slot (AC.gbar g) + 3 + D + 1 : Nat) : Int) =
          Healing.cutZ sp.toParams g + 4 * D * sp.Δ + 4 * sp.Δ := by
        rw [hcz]; simp only [AC.ACParams.ts]; push_cast; ring
      have hΔ := sp.toParams.hΔ
      linarith
    have h2 : (sp.slot (tr.time r) : Int) < (sp.slot (AC.gbar g) + 3 + D + 1 : Nat) := by
      by_contra hn
      have := ((AC.ts_le_iff_le_slot sp hd) _).2 (not_lt.mp hn)
      linarith
    push_cast at h2 ⊢
    omega
  exact not_lt_of_ge hle (AC.etime_of_lt_of.mp (lt_of_lt_of_le hstamp hup))

/-- A selected fast report retains the stored viable image of its earlier fast-lock write.
The candidate is supplied separately from quarantine exclusion, and no stock FG run is used. -/
theorem selected_fast_report_stored_origin_of_geometry
    (G : HeldStoreGeometry horizon tr H) (S : SelectedSourceCalls tr H horizon)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    (hU : Coherent (tr.HonestBlocksAt H))
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : Growing.ACLocalRun (goldilocksNode sp) H (tr.HonestBlocksAt H) tr.projAC acIni)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (acIni y))
    {z : Fin sp.n} {r : Nat} {ell : ACLabel (goldilocksNode sp)}
    {C : AC.Blk sp.n (List (FG.Att sp.n))}
    (hz : z ∈ H (tr.time r)) (hrb : tr.time r ≤ horizon)
    (hc : tr.projAC.CallAt z r ell)
    (hC : C ∈ AC.toFGCandidates sp (tr.state z r).ac ell.frame (tr.time r)) :
    ∃ i < r, ∃ j O D CV, Compose.StoredFastLockAt tr z i j O CV ∧
      AC.FastLockAt tr.projAC z i j D CV ∧
      O ∈ (tr.state z i).fg.tree ∧ Anc (tr.HonestBlocksAt H) C O ∧
      Anc (tr.HonestBlocksAt H) O D ∧
      ((tr.state z r).fg.σ C.root).h ≤ ((tr.state z i).fg.σ O.root).h := by
  have hd := hrun.time_nonneg r
  have hr := hac.upTo hd
  have hpre : ∀ q < r, tr.time q ≤ tr.time r := fun _ hq => hrun.time_mono hq.le
  have hst := selected_ac_state_at hrun hd hpre hz
  rw [← hst, ← Trace.upTo_state tr.projAC z hpre] at hC
  obtain ⟨hCv, l, hl, hlb, hlf, _⟩ := hC
  obtain ⟨l₀, hl₀, B₀, hB₀, hB₀r, _, rfl⟩ := hl
  obtain ⟨i, hir, CV, ellw, D, hcw, hfl, L, hL, hLr, hLO⟩ :=
    Healing.stored_fast_lock_provenance hr hini hz r l₀ hl₀ hlf
  have hc' := (Trace.upTo_callAt tr.projAC).mpr ⟨le_rfl, hc⟩
  obtain ⟨hPhi, hPhiU⟩ := AC.frameIn_of_callAt hr hz hc'
  obtain ⟨hPhiw, hPhiwU⟩ := AC.frameIn_of_callAt hr hz hcw
  obtain ⟨hvat, hva⟩ := AC.viableAncestor_anc hPhi hB₀
  obtain rfl : C = ell.frame.viableAncestor B₀ :=
    hU.1 (hPhiU hCv.1) (hPhiU hvat) hlb.symm
  obtain rfl : L = B₀ := hU.1 hL (hPhiU hB₀) (hLr.trans hB₀r.symm)
  have hior := hrun.time_mono hir.le
  have hzi := hrun.antitone hior hz
  have hcwt := ((Trace.upTo_callAt tr.projAC).mp hcw).2
  have hflt : AC.FastLockAt tr.projAC z i l₀.slot D CV := by
    exact ((AC.upTo_fastLockAt hrun.time_mono).mp hfl).2
  have hw : Compose.StoredFastLockAt tr z i l₀.slot (ellw.frame.viableAncestor D) CV :=
    ⟨ellw, D, hcwt, hflt, rfl⟩
  have hheld := selected_stored_fast_lock_of_geometry G S (hrun.time_nonneg i)
    (hior.trans hrb) (fun _ hq => hrun.time_mono hq.le) hzi hw
  have hCO := (hva.mono hPhiU).trans hLO
  have hCr : ell.frame.viableAncestor L ∈ (tr.state z r).fg.tree := by
    have hfr := S.frame z r ell hz hrb (Compose.projAC_callAt.mp hc)
    have hmem := hvat
    rw [hfr] at hmem
    simpa only [hfr] using hmem.1
  have hDw : D ∈ ellw.frame.tree := by
    obtain ⟨ell', hc'', hD⟩ := Healing.fastLock_mem hflt
    obtain rfl : ellw = ell' := Option.some.inj (hcwt.2.symm.trans hc''.2)
    exact hD
  exact ⟨i, hir, l₀.slot, ellw.frame.viableAncestor D, D, CV, hw, hflt,
    hheld.1, hCO, (AC.viableAncestor_anc hPhiw hDw).2.mono hPhiwU,
    selected_height_le_of_ancestor_geometry G hd hrb hpre hz
      (hrun.time_nonneg i) (hior.trans hrb) (fun _ hq => hrun.time_mono hq.le) hzi
      hCr hheld.1 hCO⟩

/-- An actual selected AC call preserves the FG frame and exposes its post-record. -/
theorem selected_effective_record_after_ac_call_at
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y j ell)
    {O : AC.Blk sp.n (List (FG.Att sp.n))}
    (hO : Anc (tr.HonestBlocksAt H) O
      ((AC.lookup ell.frame (tr.projAC.post j).latestConfirmed).getD ell.frame.F)) :
    Anc (tr.HonestBlocksAt H) O
      ((AC.lookup (Node.frame (tr.state y (j + 1)))
        (tr.state y (j + 1)).ac.latestConfirmed).getD (tr.state y (j + 1)).fg.F) := by
  have hcall := Compose.projAC_callAt.mp hc
  have hlaw := hrun.cutLaw y j _ hcall hy
  have hframe : Node.frame (tr.state y (j + 1)) = ell.frame := by
    rw [tr.state_succ_of_call hcall, hlaw.1]
    exact congrArg Store.toFrame hlaw.2.2.1
  have hstate : tr.projAC.post j = (tr.state y (j + 1)).ac := by
    have h := selected_ac_state_at hrun (hrun.time_nonneg j)
      (i := j + 1) (fun k hk => hrun.time_mono (by omega)) hy
    rw [tr.projAC.state_succ_of_call hc] at h
    exact h
  change Anc (tr.HonestBlocksAt H) O
    ((AC.lookup (Node.frame (tr.state y (j + 1)))
      (tr.state y (j + 1)).ac.latestConfirmed).getD (Node.frame (tr.state y (j + 1))).F)
  rw [hframe, ← hstate]
  exact hO

/-- Actual selected AC calls supply guarded record writes over a bounded interval.
Only the AC local run is used; its native supplier need not supply FG reachability. -/
theorem selected_effective_record_interval_of_candidates_at
    (S : SelectedSourceCalls tr H horizon)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : Growing.ACLocalRun (goldilocksNode sp) H (tr.HonestBlocksAt H) tr.projAC acIni)
    {y : Fin sp.n} {i j : Nat} {t : Time}
    (ht : 0 ≤ t) (htb : t ≤ horizon) (hle : ∀ q < j, tr.time q ≤ t) (hy : y ∈ H t)
    {O : AC.Blk sp.n (List (FG.Att sp.n))}
    (hcandidates : ∀ q, i ≤ q → q < j → ∀ D s CV,
      AC.ResultAt tr.projAC y q s D CV ∨ AC.OptimisticLockAt tr.projAC y q s D CV →
      Compatible (tr.HonestBlocksAt H) O D)
    (hframes : ∀ q, i ≤ q → q < j →
      Compatible (tr.HonestBlocksAt H) (tr.state y (q + 1)).fg.F O) :
    Obligations.Growing.EffectiveRecordIntervalAt tr H y i j O := by
  refine ⟨fun q hiq hqj => Or.inl ?_⟩
  have hpre : ∀ k < q, tr.time k ≤ t := fun k hk => hle k (by omega)
  have hpost : ∀ k < q + 1, tr.time k ≤ t := fun k hk => hle k (by omega)
  have hq := hle q hqj
  have hyq := hrun.antitone hq hy
  refine ⟨(fun D => ∃ s CV, AC.ResultAt tr.projAC y q s D CV ∨
    AC.OptimisticLockAt tr.projAC y q s D CV), ?_,
    fun D ⟨s, CV, hD⟩ => hcandidates q hiq hqj D s CV hD, hframes q hiq hqj⟩
  have hst := selected_ac_state_at hrun ht hpre hy
  have hst' := selected_ac_state_at hrun ht hpost hy
  by_cases hcall : ∃ ell, tr.projAC.CallAt y q ell
  · obtain ⟨ell, hc⟩ := hcall
    have hc' : (tr.projAC.upTo t).CallAt y q ell :=
      (Trace.upTo_callAt _).mpr ⟨hq, hc⟩
    have hw := Compose.call_writes (hac.upTo ht) hy hc'
    rw [← (tr.projAC.upTo t).state_succ_of_call hc',
      Trace.upTo_state tr.projAC y hpre, Trace.upTo_state tr.projAC y hpost,
      hst, hst', S.frame y q ell hyq (hq.trans htb) (Compose.projAC_callAt.mp hc)] at hw
    refine hw.mono ?_
    rintro D ⟨s, CV, hD | hD⟩
    · exact ⟨s, CV, Or.inl ((AC.upTo_resultAt hrun.time_mono).mp hD).2⟩
    · exact ⟨s, CV, Or.inr ((AC.upTo_optimisticLockAt hrun.time_mono).mp hD).2⟩
  · apply Compose.Writes.of_eq
    rw [← hst, ← hst', tr.projAC.state_succ_of_not (fun ell hc => hcall ⟨ell, hc⟩)]

/-- Guarded writes and retained shared-store frames preserve an earlier effective record.
Only candidate and floor compatibility are required; no read or record conclusion is supplied. -/
theorem selected_effective_record_of_interval_at
    (G : HeldStoreGeometry horizon tr H) (hU : Coherent (tr.HonestBlocksAt H))
    {y : Fin sp.n} {i j : Nat} {t : Time}
    (ht : 0 ≤ t) (htb : t ≤ horizon) (hle : ∀ q < j, tr.time q ≤ t)
    (hy : y ∈ H t) (hij : i ≤ j)
    {O : AC.Blk sp.n (List (FG.Att sp.n))}
    (hint : Obligations.Growing.EffectiveRecordIntervalAt tr H y i j O)
    (hO : Anc (tr.HonestBlocksAt H) O ((AC.lookup (Node.frame (tr.state y i))
      (tr.state y i).ac.latestConfirmed).getD (tr.state y i).fg.F)) :
    Anc (tr.HonestBlocksAt H) O ((AC.lookup (Node.frame (tr.state y j))
      (tr.state y j).ac.latestConfirmed).getD (tr.state y j).fg.F) := by
  have sub : ∀ q ≤ j, (Node.frame (tr.state y q)).tree ⊆ tr.HonestBlocksAt H := by
    intro q hq W hW
    exact ⟨y, q, t, ht, fun k hk => hle k (by omega), hy, hW.1⟩
  have step : ∀ q, i ≤ q → q ≤ j → Anc (tr.HonestBlocksAt H) O
      ((AC.lookup (Node.frame (tr.state y q)) (tr.state y q).ac.latestConfirmed).getD
        (tr.state y q).fg.F) := by
    intro q hiq
    induction q, hiq using Nat.le_induction with
    | base => exact fun _ => hO
    | succ q hiq ih =>
      intro hqj
      have hq : q ≤ j := by omega
      have hpre : ∀ k < q, tr.time k ≤ t := fun k hk => hle k (by omega)
      have hpost : ∀ k < q + 1, tr.time k ≤ t := fun k hk => hle k (by omega)
      rcases hint.step q hiq (by omega) with ⟨New, hw, hnew, hF⟩ | hreset
      · have hwritten := Obligations.effective_record_writes_of_compatible hU
          (G.frameOK y q t ht htb hpre hy) (sub q hq) hw hnew (ih hq)
        apply Obligations.effective_record_frame_of_compatible hU
          (G.frameOK y (q + 1) t ht htb hpost hy) (sub q hq) (sub (q + 1) hqj)
          (G.F_mono y (q + 1) t ht htb hpost hy q (Nat.le_succ q)) hF ?_ hwritten
        intro C hC hFC
        have hC' := G.tree_mono y (q + 1) t ht htb hpost hy q (Nat.le_succ q) hC.1
        exact ⟨hC', G.lift_anc y (q + 1) t ht htb hpost hy _ C hFC hC'⟩
      · exact hreset
  exact step j hij le_rfl

end Consensus.Goldilocks.Generic

end
