module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.SleepyLayer1
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.FrameViability
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Client
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.FGProjection
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Handlers
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Ancestry
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Provenance

public section

/-! # Sleepy frame geometry and provenance

FG cache certificates and signed rows anchor the run's own frames. Viability
remains conditional on compatibility of the supplied confirmation events.
-/

namespace Consensus.Goldilocks.Generic.SleepyLayer1

private theorem held_row_signed {P : Params} {A : NodeAC P} {proposer : Nat → Fin P.n}
    {dg : Digest (List (FG.Att P.n)) A.Payload} {H : Time → Set (Fin P.n)}
    {sg : A.Msg → Fin P.n} {tr : RunTrace A} {ini : Fin P.n → A.State}
    (hr : Growing.LocalRun proposer dg H sg tr ini) {y i t} (ht : 0 ≤ t)
    (hi : ∀ m < i, tr.time m ≤ t) (hy : y ∈ H t) {Z : A.Blk}
    (hZ : Z ∈ ((tr.upTo t).state y i).fg.tree) {a : FG.Att P.n} (ha : a ∈ Z.fgPayload)
    (hav : a.val ∈ H t) : ∃ k, k < i ∧ tr.time k ≤ t ∧ tr.SignAt a.val k a := by
  rcases Compose.tree_cases (hr.upTo ht) hy hZ with rfl | ⟨m, hmi, hacc⟩
  · cases ha
  · have hmt := hi m hmi
    have hcall := ((Trace.upTo_callAt tr).1 hacc).2
    obtain ⟨k, hkm, hsign⟩ := hr.att_unforgeable y m a (hr.antitone hmt hy)
      (Or.inr ⟨Z, ⟨true, hcall⟩, ha⟩) (hr.antitone hmt hav)
    exact ⟨k, hkm.trans hmi, hi k (hkm.trans hmi), hsign⟩

theorem cache_provenance {P : Params} {A : NodeAC P} {sg : A.Msg → Fin P.n}
    {fgHold : Time} (C : ACCorrectLocal A sg fgHold) (D : Data A) : CacheProvenance C D := by
  intro cm proposer dg H tr b hrun hnc y i t hread hf hrows
  obtain ⟨hy, ⟨hi, -⟩, ht0, htb⟩ := hread
  have hr := C.run.run_local hrun
  have hs := Trace.upTo_state tr y hi
  have hcoh := Compose.Growing.honest_blocks_coherent_local hr hnc
  have hR := hs ▸ Compose.fg_reachable (hr.upTo ht0) hy i
  have hcache : ∀ X ∈ ({(tr.state y i).fg.J, (tr.state y i).fg.F} : Set A.Blk),
      X ∈ (tr.state y i).fg.tree → Anchored D tr H b t X := by
    intro X hX hXt
    rcases Compose.cache_quorum hR X hX with hg | ⟨Q, hQ, hv⟩
    · exact Or.inl hg
    have honest : ∃ v ∈ Q, v ∈ H t := by
      by_contra hn
      simp only [not_exists, not_and] at hn
      have hcard : (Q : Set (Fin P.n)).ncard ≤ (H t)ᶜ.ncard :=
        Set.ncard_le_ncard (fun v hv => hn v hv) (Set.toFinite _)
      rw [Set.ncard_coe_finset] at hcard
      have hq : P.fg.q = (2 * P.n + 2) / 3 := rfl
      omega
    obtain ⟨v, hvQ, hvH⟩ := honest
    obtain ⟨Z, hZ, a, ha, hav, haT⟩ := hv v hvQ
    have hva : a.val ∈ H t := hav ▸ hvH
    obtain ⟨k, hki, hkt, hsign⟩ := held_row_signed hr ht0 hi hy (hs.symm ▸ hZ) ha hva
    obtain ⟨E, hE, hEr, hanchor⟩ := hrows a.val k a hki (hr.antitone hkt hva) hsign
      (hkt.trans htb)
    have hXH : X ∈ tr.HonestBlocksAt H := ⟨y, i, t, ht0, hi, hy, hXt⟩
    obtain rfl : X = E := hcoh.1 hXH hE (haT.symm.trans hEr.symm)
    rcases hanchor with hg | ⟨B, he, hEB⟩
    · exact Or.inl hg
    · obtain ⟨x, j, s, hx, hjk, hjb, hevent⟩ := he
      exact Or.inr ⟨B, ⟨x, j, s, hx, hjk.trans hkt, hjb, hevent⟩, hEB⟩
  obtain ⟨hF, hJ, -⟩ := Store.cache_invariants _ _ _ _ hR
  exact ⟨hcache _ (Or.inr rfl) hF, hcache _ (Or.inl rfl) hJ⟩

theorem row_provenance {P : Params} {A : NodeAC P} {sg : A.Msg → Fin P.n}
    {fgHold : Time} (C : ACCorrectLocal A sg fgHold) (D : Data A) : RowProvenance C D := by
  intro hcache hsource cm proposer dg H tr b hrun hnc x k a hx hs hkb hf hrows
  have hr := C.run.run_local hrun
  have hd := hr.time_nonneg k
  have hret := hr.upTo hd
  obtain ⟨src, hc⟩ := hs
  obtain ⟨j, hk, ℓ, hj, hto, ht, hsrc, hfg⟩ :=
    Compose.attest_source hret hx ((Trace.upTo_callAt _).2 ⟨le_rfl, hc⟩)
  have state : ∀ m, m ≤ k → (tr.upTo (tr.time k)).state x m = tr.state x m :=
    fun m hm => RunTrace.upTo_state_of_le hr.time_mono (hr.time_mono hm)
  have hjk : j < k := by omega
  have hj' := ((Trace.upTo_callAt _).1 hj).2
  change tr.time j = tr.time k at ht
  rw [state j hjk.le] at hsrc
  rw [state k le_rfl, state j hjk.le] at hfg
  have hreport : ReportAt tr x j src := ⟨ℓ, hj', hto, hsrc⟩
  have hxj : x ∈ H (tr.time j) := ht ▸ hx
  have hheld := (C.healing.report_in_frame hrun hxj hreport).1
  have hst : src ∈ (tr.state x k).fg.tree := hfg ▸ hheld
  have hR := Compose.fg_reachable hret hx k
  rw [state k le_rfl] at hR
  obtain ⟨⟨E, hE, hEr, hEC, -, hET⟩, -⟩ :=
    Store.entry_state_of_source _ _ _ _ hR src hst
  have hcut := (hr.cutLaw x k _ hc hx).1
  have hT := Compose.createAtt_T hcut
  have hTE : a.T = E.root := by rw [hT, ← hEr, hET, hEr]
  have hsub : (tr.state x k).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun X hX => ⟨x, k, tr.time k, hd, fun m hm => hr.time_mono hm.le, hx, hX⟩
  have hECU := hEC.mono hsub
  refine ⟨j, src, E, hjk, ht, hreport, hc, hE, hTE.symm, hEr, hECU, ?_⟩
  rcases hsource cm proposer dg H tr b hrun hnc x j src hxj (ht ▸ hkb) hreport with
    hg | hsrcF | ⟨m, s, B, hmj, hxm, hmb, hevent, hsrcB⟩
  · have hcoh := Compose.Growing.honest_blocks_coherent_local hr hnc
    have hgen : P.genesisBlock A.genesisPayload ∈ tr.HonestBlocksAt H := by
      have hG := (Store.accepted_tree _ _ _ _ hR).2.2.1
      exact hsub hG
    obtain rfl : src = P.genesisBlock A.genesisPayload := hcoh.1 (hsub hst) hgen hg
    have hEs : E = P.genesisBlock A.genesisPayload := by
      cases hECU with
      | refl => rfl
      | tail h hp => cases hp.2.2
    exact Or.inl (hEs ▸ rfl)
  · have hread : HonestReadPoint tr H b x j (tr.time k) :=
      ⟨hx, ⟨(fun m hm => (hr.time_mono hm.le).trans ht.le), ht.ge⟩, hd, hkb⟩
    have hF := (hcache cm proposer dg H tr b hrun hnc x j (tr.time k) hread hf
      (fun z m a hm => hrows z m a (hm.trans hjk))).1
    have hEF := hECU.trans hsrcF
    have hcoh := Compose.Growing.honest_blocks_coherent_local hr hnc
    have hgen : P.genesisBlock A.genesisPayload ∈ tr.HonestBlocksAt H :=
      hsub (Store.accepted_tree _ _ _ _ hR).2.2.1
    rcases hF with hg | ⟨B, hevent, hFB⟩
    · have hFmem : (tr.state x j).fg.F ∈ tr.HonestBlocksAt H := by
        have hRj := Compose.fg_reachable hret hx j
        rw [state j hjk.le] at hRj
        exact ⟨x, j, tr.time k, hd, fun m hm => (hr.time_mono hm.le).trans ht.le,
          hx, (Store.cache_invariants _ _ _ _ hRj).1⟩
      have hFG : (tr.state x j).fg.F = P.genesisBlock A.genesisPayload :=
        hcoh.1 hFmem hgen hg
      rw [hFG] at hEF
      cases hEF with
      | refl => exact Or.inl rfl
      | tail h hp => cases hp.2.2
    · exact Or.inr ⟨B, hevent, hEF.trans hFB⟩
  · exact Or.inr ⟨B, ⟨x, m, s, hxm, (hr.time_mono hmj).trans ht.le, hmb, hevent⟩,
      hECU.trans hsrcB⟩

theorem conditional_viability {P : Params} {A : NodeAC P} {sg : A.Msg → Fin P.n}
    {fgHold : Time} (C : ACCorrectLocal A sg fgHold) (D : Data A) : ConditionalViability C D := by
  intro cm proposer dg H tr b hrun hnc y i t hread hf hrows hcompare B hB hBc
  obtain ⟨hy, ⟨hi, -⟩, ht0, htb⟩ := hread
  have hr := C.run.run_local hrun
  have hs := Trace.upTo_state tr y hi
  have hlocal := hr.upTo ht0
  have hfg := Compose.fg_projection_from
    (fun z _ => C.run.run_requirements hrun z) (C.run.run_root hrun) hlocal (hnc.upTo _)
  have hcoh := Compose.Growing.honest_blocks_coherent_local hr hnc
  have hsub := RunTrace.honestBlocks_upTo_subset (H := H) hr.time_mono ht0
  let G : A.Blk → Prop := fun X =>
    X ∈ (tr.upTo t).HonestBlocks (H t) ∧ Anchored D tr H b t X
  have hsrc : Compose.FrameGeometry.RowsAbove (tr.upTo t) (H t) G y i
      ((tr.upTo t).state y i).fg.hj := by
    apply Compose.FrameGeometry.rowsAbove_iff.2
    intro X hX a ha hav hE hh
    obtain ⟨k, _, hkt, hsign⟩ := held_row_signed hr ht0 hi hy hX ha hav
    obtain ⟨E, hEU, hEr, hanchor⟩ := hrows a.val k a (hr.antitone hkt hav) hsign hkt
      (hkt.trans htb)
    obtain ⟨src, hc⟩ := hsign
    have hcut := (hr.cutLaw a.val k _ hc (hr.antitone hkt hav)).1
    have hT := Compose.createAtt_T hcut
    have hkstate := Trace.upTo_state tr a.val (fun j hj => (hr.time_mono hj.le).trans hkt)
    have hR := Compose.fg_reachable hlocal hav k
    rw [hkstate] at hR
    obtain ⟨j, hjk, ℓ, hj, hto, ht, hsrc, hfgstate⟩ :=
      Compose.attest_source hlocal hav ((Trace.upTo_callAt _).2 ⟨hkt, hc⟩)
    have hjt : tr.time j ≤ t := ((Trace.upTo_callAt _).1 hj).1
    have hjstate := Trace.upTo_state tr a.val (fun m hm => (hr.time_mono hm.le).trans hjt)
    rw [hjstate] at hsrc
    rw [hkstate, hjstate] at hfgstate
    have hheld : src ∈ (tr.state a.val k).fg.tree := by
      rw [hfgstate]
      exact (C.healing.report_in_frame hrun (hr.antitone hjt hav)
        ⟨ℓ, ((Trace.upTo_callAt _).1 hj).2, hto, hsrc⟩).1
    obtain ⟨⟨E', hE', hE'r, -, -, hE'T⟩, -⟩ :=
      Store.entry_state_of_source _ _ _ _ hR src hheld
    have hE'U : E' ∈ tr.HonestBlocksAt H :=
      ⟨a.val, k, t, ht0, fun j hj => (hr.time_mono hj.le).trans hkt, hav, hE'⟩
    have hTE' : a.T = E'.root := by
      rw [← hE'r, hE'T] at hT
      exact hT.trans hE'r.symm
    have heq : E' = E := hcoh.1 hE'U hEU (hTE'.symm.trans hEr.symm)
    subst E'
    refine ⟨E, ?_, Compose.FrameGeometry.isHonestSource_iff.2 ⟨a.val, hav, k, ?_, ?_⟩⟩
    · refine ⟨⟨a.val, hav, k, by rwa [hkstate]⟩, ?_⟩
      rcases hanchor with hg | ⟨W, ⟨z, j, s, hz, hjk, hjb, he⟩, hEW⟩
      · exact Or.inl hg
      · exact Or.inr ⟨W, ⟨z, j, s, hz, hjk.trans hkt, hjb, he⟩, hEW⟩
    · rwa [hkstate]
    · rw [hkstate]
      exact (hE'T.trans hE'r.symm).trans hTE'.symm
  have hGG : ∀ X Y, G X → G Y → Compatible ((tr.upTo t).HonestBlocks (H t)) X Y := by
    intro X Y ⟨hXU, hX⟩ ⟨hYU, hY⟩
    have gen : ∀ Z, Z ∈ (tr.upTo t).HonestBlocks (H t) →
        Anc (tr.HonestBlocksAt H) (P.genesisBlock A.genesisPayload) Z :=
      fun Z hZ => ((Compose.FrameGeometry.honest_genesis_anc hlocal hZ).2).mono hsub
    have hgen := hsub (Compose.FrameGeometry.honest_genesis_anc hlocal hXU).1
    have hglobal : Compatible (tr.HonestBlocksAt H) X Y := by
      rcases hX with hg | ⟨W, hW, hXW⟩
      · obtain rfl : X = P.genesisBlock A.genesisPayload := hcoh.1 (hsub hXU) hgen hg
        exact Or.inl (gen Y hYU)
      rcases hY with hg | ⟨W', hW', hYW'⟩
      · obtain rfl : Y = P.genesisBlock A.genesisPayload := hcoh.1 (hsub hYU) hgen hg
        exact Or.inr (gen X hXU)
      rcases hcompare W W' hW hW' with h | h
      · exact Anc.total hcoh (hXW.trans h) hYW'
      · exact Anc.total hcoh hXW (hYW'.trans h)
    rcases hglobal with h | h
    · exact Or.inl (RunTrace.anc_upTo_of_right hr hnc ht0 hYU h)
    · exact Or.inr (RunTrace.anc_upTo_of_right hr hnc ht0 hXU h)
  have hBU : B ∈ (tr.upTo t).HonestBlocks (H t) := ⟨y, hy, i, by rw [hs]; exact hB.1⟩
  have hGB : ∀ X, G X → Compatible ((tr.upTo t).HonestBlocks (H t)) X B := by
    intro X ⟨hXU, hX⟩
    have hglobal : Compatible (tr.HonestBlocksAt H) X B := by
      rcases hX with hg | ⟨W, hW, hXW⟩
      · have hgU := (Compose.FrameGeometry.honest_genesis_anc hlocal hBU).1
        obtain rfl : X = P.genesisBlock A.genesisPayload := hcoh.1 (hsub hXU) (hsub hgU) hg
        exact Or.inl ((Compose.FrameGeometry.honest_genesis_anc hlocal hBU).2.mono hsub)
      rcases hBc W hW with h | h
      · exact Anc.total hcoh hXW h
      · exact Or.inl (hXW.trans h)
    rcases hglobal with h | h
    · exact Or.inl (RunTrace.anc_upTo_of_right hr hnc ht0 hBU h)
    · exact Or.inr (RunTrace.anc_upTo_of_right hr hnc ht0 hXU h)
  have hBt : B ∈ (Node.frame ((tr.upTo t).state y i)).tree := by rwa [hs]
  have hv := Compose.FrameGeometry.held_viable_of hlocal hfg hf hy hsrc hGG hGB hBt
  rwa [hs] at hv

end Consensus.Goldilocks.Generic.SleepyLayer1

end
