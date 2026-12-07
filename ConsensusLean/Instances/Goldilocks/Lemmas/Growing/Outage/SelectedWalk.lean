module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedSupport
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedSources
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Frame
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedRowOrder
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.SelectedLateDelivery
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Client
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Recursive selected-certificate source support

The finalized fallback follows a retained honest cache row to an earlier report.
The reader's honesty horizon stays fixed throughout the recursion. Lock support
is a separate intermediate obligation, not a primitive run assumption.
-/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload Vote)

variable {sp : ACParams} {ι : Type} {Kfg : QuorumFamily ι sp.n}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {horizon : Time}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  (D : OutageLockPremisesWith Kfg law labels horizon tr H proposer dg ini)

include D

/-- A signed row retains its preceding report and held semantic source at the
observation horizon, even when that report is far earlier than the read. -/
private theorem signed_row_source_at_signing {t : Time} (ht0 : 0 ≤ t) (hth : t ≤ horizon)
    {a : FG.Att sp.n} (hav : a.val ∈ H t) {k : Nat}
    (hkt : tr.time k ≤ t) (hsg : tr.SignAt a.val k a) :
    ∃ j < k, ∃ ℓ S, AC.ToFGAt tr.projAC a.val j ℓ S ∧
      S ∈ (tr.state a.val k).fg.tree ∧
        ((tr.state a.val k).fg.σ S.root).Th = a.T := by
  obtain ⟨S, hsign⟩ := hsg
  have hr := D.hrun.upTo ht0
  obtain ⟨j, rfl, ℓ, hj, hcl, _, hC, hfg⟩ :=
    attest_sourceWith (D.signingSources t ht0) hav
      ((Trace.upTo_callAt tr).mpr ⟨hkt, hsign⟩)
  obtain ⟨hjt, hj⟩ := (Trace.upTo_callAt tr).mp hj
  have beforej : ∀ q < j, tr.time q ≤ t :=
    fun q hq => (D.hrun.time_mono (show q ≤ j + 1 by omega)).trans hkt
  have beforej1 : ∀ q < j + 1, tr.time q ≤ t :=
    fun q hq => (D.hrun.time_mono hq.le).trans hkt
  rw [Trace.upTo_state tr a.val beforej] at hC
  rw [Trace.upTo_state tr a.val beforej1, Trace.upTo_state tr a.val beforej] at hfg
  have hvj := D.hrun.antitone hjt hav
  have hproj := projAC_stateWith hr.toLocalRun hav j
  rw [RunTrace.upTo_projAC, Trace.upTo_state tr.projAC a.val beforej,
    Trace.upTo_state tr a.val beforej] at hproj
  have hto : AC.ToFGAt tr.projAC a.val j ℓ S := by
    refine ⟨projAC_callAt.mpr hj, hcl, ?_⟩
    rw [hproj]
    exact hC
  have hframe := (D.hrun.cutLaw a.val j _ hj hvj).1
  have hΦ := D.geometry.frameOK a.val j t ht0 hth beforej hav
  have hSt : S ∈ (tr.state a.val (j + 1)).fg.tree := by
    have h := (AC.toFG_source (hframe ▸ hΦ) hC).1.1
    rw [hframe] at h
    rw [hfg]
    exact h.1
  have hT := createAtt_T
    (D.hrun.cutLaw a.val (j + 1) _ hsign (D.hrun.antitone hkt hav)).1
  obtain ⟨⟨E, _, hEr, _, _, hET⟩, _⟩ :=
    D.geometry.entry a.val (j + 1) t ht0 hth beforej1 hav S hSt
  rw [← hEr, hET] at hT
  exact ⟨j, by omega, ℓ, S, hto, hSt, hT.symm⟩

/-- A signed row retains a held source at the reader's honesty horizon. -/
theorem signed_row_source_with {t : Time} (ht0 : 0 ≤ t) (hth : t ≤ horizon)
    {a : FG.Att sp.n} (hav : a.val ∈ H t) {k : Nat}
    (hkt : tr.time k ≤ t) (hsg : tr.SignAt a.val k a) :
    ∃ j < k, ∃ ℓ S, AC.ToFGAt tr.projAC a.val j ℓ S ∧
      IsHonestSourceAt tr H S a.T t := by
  obtain ⟨j, hjk, ℓ, S, hrep, hSt, hT⟩ :=
    signed_row_source_at_signing D ht0 hth hav hkt hsg
  exact ⟨j, hjk, ℓ, S, hrep, isHonestSourceAt_iff.mpr
    ⟨a.val, k, hav, fun p hp => (D.hrun.time_mono hp.le).trans hkt, hSt, hT⟩⟩

/-- Earlier reports have extending supporters once their live locks do. The
finalized branch needs only `cache_honest`, not a quorum intersection. Each reporter
is honest at its own later signing, not at one fixed reading horizon. -/
theorem reports_supported_with {tb : Time} (htb : tb ≤ horizon)
    {bound q : Nat} (hbound : tr.time bound ≤ tb)
    (hlocks : ∀ c ≤ bound, ∀ z,
      (∃ d ≤ bound, c < d ∧ z ∈ H (tr.time d) ∧ ∃ a, tr.SignAt z d a) →
      ∀ l ∈ (tr.state z c).ac.locks,
      ∃ L ∈ tr.HonestBlocksAt H, L.root = l.block ∧
        ∃ x k e, HVoteAt tr H x k e ∧ e.msg.slot ≤ q ∧
          AC.VoteExtends (tr.HonestBlocksAt H) e.msg L) :
    ∀ c ≤ bound, ∀ z ℓ S, AC.ToFGAt tr.projAC z c ℓ S →
      (∃ d ≤ bound, c < d ∧ z ∈ H (tr.time d) ∧ ∃ a, tr.SignAt z d a) →
      ∃ x k e, HVoteAt tr H x k e ∧ e.msg.slot ≤ q ∧
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg S := by
  intro c
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro hcb z ℓ S hrep hsigning
    obtain ⟨d, hdb, hcd, hz, -⟩ := id hsigning
    obtain ⟨t, htd⟩ : ∃ t, t = tr.time d := ⟨_, rfl⟩
    rw [← htd] at hz
    have ht0 : 0 ≤ t := htd ▸ D.hrun.time_nonneg d
    have hth : t ≤ horizon := htd ▸ ((D.hrun.time_mono hdb).trans hbound).trans htb
    have hct : tr.time c ≤ t := htd ▸ D.hrun.time_mono hcd.le
    have hzc := D.hrun.antitone hct hz
    have beforec : ∀ k < c, tr.time k ≤ t :=
      fun k hk => (D.hrun.time_mono hk.le).trans hct
    have hfr := (D.hrun.cutLaw z c _ (projAC_callAt.mp hrep.1) hzc).1
    have hΦ : FrameOK ℓ.frame := hfr ▸ D.geometry.frameOK z c t ht0 hth beforec hz
    have hΦU : ℓ.frame.tree ⊆ tr.HonestBlocksAt H := by
      rw [hfr]
      exact fun X hX => ⟨z, c, t, ht0, beforec, hz, hX.1⟩
    have hp := projAC_stateWith (D.hrun.upTo ht0).toLocalRun hz c
    rw [RunTrace.upTo_projAC, Trace.upTo_state tr.projAC z beforec,
      Trace.upTo_state tr z beforec] at hp
    have hsource := hrep.2.2
    rw [hp] at hsource
    obtain ⟨_, hlock | ⟨_, dep, _, hdeep⟩⟩ :=
      AC.toFG_source_below_lock_or_finalized hΦ hsource
    · obtain ⟨a, ⟨haT, l, ⟨l₀, hl₀, B, hB, hBr, _, rfl⟩, hla⟩, hsa⟩ := hlock
      obtain ⟨hVt, hva⟩ := AC.viableAncestor_anc hΦ hB
      have heq : a = ℓ.frame.viableAncestor B := hΦ.coherent.1 haT hVt hla.symm
      rw [heq] at hsa
      obtain ⟨L, hLU, hLr, x, k, e, hv, hs, V, hVU, hVr, hLV⟩ :=
        hlocks c hcb z hsigning l₀ hl₀
      have heq : L = B := D.coherent.1 hLU (hΦU hB) (hLr.trans hBr.symm)
      rw [heq] at hLV
      exact ⟨x, k, e, hv, hs, V, hVU, hVr, (Anc.mono hΦU (hsa.trans hva)).trans hLV⟩
    · have hSF : Anc (tr.HonestBlocksAt H) S (tr.state z c).fg.F := by
        have h := hdeep.2.1.mono hΦU
        rwa [hfr] at h
      rcases D.cacheSigned z c t ht0 hth beforec hz _ (Or.inr rfl) with
        hg | ⟨Z, hZ, row, hrow, hrowF, k', hk'c, hsign, hv⟩
      · have hroot := congrArg (·.root)
          (Anc.antisymm hΦ.coherent hdeep.2.1 (hΦ.rooted.2 S hdeep.1.1))
        exact (hdeep.2.2.1 (hroot.trans (by rw [hfr]; exact hg))).elim
      have hk't := beforec _ hk'c
      have hs0 := D.hrun.time_nonneg k'
      have hsh := hk't.trans hth
      obtain ⟨c', hc'k, ℓ', S', hrep', hS', hT⟩ :=
        signed_row_source_at_signing D hs0 hsh hv le_rfl hsign
      obtain ⟨x, k, e, hvote, hs, V, hVU, hVr, hSV⟩ :=
        ih c' (hc'k.trans hk'c) (by omega) row.val ℓ' S' hrep'
          ⟨k', by omega, hc'k, hv, row, hsign⟩
      have hdt : ∀ p < k', tr.time p ≤ tr.time k' := fun p hp => D.hrun.time_mono hp.le
      obtain ⟨⟨E, hE, hEr, hES, _, _⟩, _⟩ :=
        D.geometry.entry row.val k' _ hs0 hsh hdt hv S' hS'
      have hsub : (tr.state row.val k').fg.tree ⊆ tr.HonestBlocksAt H :=
        fun X hX => ⟨row.val, k', _, hs0, hdt, hv, hX⟩
      have hF := (D.geometry.cache z c t ht0 hth beforec hz).1
      have heq : (tr.state z c).fg.F = E :=
        D.coherent.1 ⟨z, c, t, ht0, beforec, hz, hF⟩ (hsub hE)
          (hrowF.symm.trans (hEr.trans hT).symm)
      exact ⟨x, k, e, hvote, hs, V, hVU, hVr,
        (hSF.trans (heq ▸ (hES.mono hsub))).trans hSV⟩

private theorem optimistic_before_signed_row_excluded
    {i m bound : Nat} {y : Fin sp.n} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e)
    {W : AC.Blk sp.n (List (FG.Att sp.n))} (hA : tr.AcceptAt y m W)
    (hmi : m < i) (hbm : bound < m)
    {z : Fin sp.n} {d r : Nat} (hzd : z ∈ H (tr.time d))
    (hdb : d ≤ bound) {a : FG.Att sp.n} (hsign : tr.SignAt z d a) (hrd : r < d)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)} :
    ¬ AC.OptimisticLockAt tr.projAC z r e.msg.slot B CV := by
  intro hopt
  have hm := D.hrun.time_mono
  have hdi : d < i := by omega
  obtain ⟨jt, x, due, hg, hnomsg, hpre⟩ := D.eventLaws.signing z d a hzd hsign
  obtain ⟨c, hpublic⟩ := D.hrun.tick_public z jt (tr.time d) hzd ⟨x, due, hg.1⟩
  have hkt := (cast_head_fcRoot_at_with D hy hc).2
  have hrt : sp.ts e.msg.slot ≤ tr.time r := by
    obtain ⟨_, _, _, hsl, _⟩ := hopt
    change sp.slot (tr.time r) = e.msg.slot at hsl
    exact (AC.ts_le_iff_le_slot sp (D.hrun.time_nonneg r) _).mpr (by rw [hsl])
  have hΔ : (0 : Time) < sp.Δ := sp.toParams.hΔ
  have hts : sp.ts e.msg.slot = sp.Δ * (4 * (e.msg.slot : Int)) := by
    simp only [AC.ACParams.ts]; ring
  have h₁ := hm hrd.le
  have h₂ := hm (show d ≤ m by omega)
  have h₃ := hm hmi.le
  have hc₁ : 4 * (e.msg.slot : Int) ≤ c :=
    le_of_mul_le_mul_left (show sp.Δ * (4 * (e.msg.slot : Int)) ≤ sp.Δ * c by
      linarith only [hrt, hpublic, hts, h₁]) hΔ
  have hc₂ : c ≤ 4 * (e.msg.slot : Int) + 1 :=
    le_of_mul_le_mul_left (show sp.Δ * c ≤ sp.Δ * (4 * (e.msg.slot : Int) + 1) by
      rw [mul_add, mul_one]; linarith only [hkt, hpublic, hts, h₂, h₃]) hΔ
  have hcases : c = 4 * (e.msg.slot : Int) ∨ c = 4 * (e.msg.slot : Int) + 1 := by omega
  rcases hcases with hzero | hone
  · have hdt : tr.time d = sp.ts e.msg.slot := by rw [hpublic, hzero, hts]
    exact Generic.selected_slot_start_row_exclusion D.hrun.toLocalRun D.acRun D.facts
      hzd hy hc hdi hdt hrd hnomsg
      (fun q hq ell hc ht => hpre q hq ell hc (ht.trans hdt.symm)) hopt
  · have hdt : tr.time d = sp.ts e.msg.slot + sp.Δ := by
      rw [hpublic, hone, hts]; ring
    exact Healing.Growing.KernelProof.selected_vote_before_late_delivery
      D.hrun.toLocalRun D.acRun D.calendar D.eventLaws hy hc hA hmi
      (le_antisymm (by linarith only [hkt, h₃]) (by linarith only [h₂, hdt]))

private theorem lock_supported_before_row
    {i m bound q : Nat} {y : Fin sp.n} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hs : e.msg.slot = q + 1)
    {W : AC.Blk sp.n (List (FG.Att sp.n))} (hA : tr.AcceptAt y m W)
    (hmi : m < i) (hbm : bound < m)
    {c : Nat} {z : Fin sp.n}
    (hsigning : ∃ d ≤ bound, c < d ∧ z ∈ H (tr.time d) ∧ ∃ a, tr.SignAt z d a)
    {l : AC.Lock} (hl : l ∈ (tr.state z c).ac.locks) :
    ∃ L ∈ tr.HonestBlocksAt H, L.root = l.block ∧
      ∃ x k e', HVoteAt tr H x k e' ∧ e'.msg.slot ≤ q ∧
        AC.VoteExtends (tr.HonestBlocksAt H) e'.msg L := by
  have hm := D.hrun.time_mono
  obtain ⟨d₀, -, hcd₀, hzd₀, -⟩ := id hsigning
  have hzc := D.hrun.antitone (hm hcd₀.le) hzd₀
  have hΔ : (0 : Time) < sp.Δ := sp.toParams.hΔ
  have hti : tr.time i ≤ sp.ts q + 5 * sp.Δ := by
    have h := (cast_head_fcRoot_at_with D hy hc).2
    rw [hs] at h
    simp only [ACParams.ts] at h ⊢
    push_cast at h
    linarith only [h]
  cases hlf : l.fast
  · obtain ⟨L, hLU, hLr, r, hrc, hrt, w, k, ew, hvw, hws, hext⟩ :=
      slowLock_extending_vote_at_with D hzc hl hlf
    refine ⟨L, hLU, hLr, w, k, ew, hvw, hws.trans ?_, hext⟩
    by_contra hlt
    push Not at hlt
    have ht := hm (show r ≤ i by omega)
    have hts := ts_le_ts (sp := sp) hlt.le
    linarith only [hrt, ht, hts, hti, hΔ]
  · obtain ⟨r, hrc, B, CV, hfl, hzr, L, hLU, hLr, hLB⟩ :=
      fastLock_provenance_at_with D (D.hrun.time_nonneg c) (fun k hk => hm hk.le)
        hzc hl hlf
    obtain ⟨w, k, ew, hvw, hws, V, hVU, hVr, hBV⟩ :=
      fastLock_extending_vote_at_with D hzr hfl
    refine ⟨L, hLU, hLr, w, k, ew, hvw, ?_, V, hVU, hVr, hLB.trans hBV⟩
    rw [hws]
    have hri := hm (show r ≤ i by omega)
    by_contra hlt
    push Not at hlt
    rcases hfl with ⟨ell', _, hu, _⟩ | hopt
    · have hrt : tr.time r = sp.ts l.slot + 6 * sp.Δ := hu.2.2.1
      have hts := ts_le_ts (sp := sp) hlt
      have htq : sp.ts (q + 1 : Nat) = sp.ts q + 4 * sp.Δ := by
        simp only [ACParams.ts]; push_cast; ring
      linarith only [hrt, hts, htq, hri, hti, hΔ]
    · rcases Nat.lt_or_ge l.slot (q + 2) with hsmall | hlarge
      · have heq : l.slot = e.msg.slot := by omega
        rw [heq] at hopt
        obtain ⟨d, hdb, hcd, hzd, a, hsign⟩ := hsigning
        exact optimistic_before_signed_row_excluded D hy hc hA hmi hbm hzd hdb hsign
          (hrc.trans hcd) hopt
      · obtain ⟨_, _, _, hslot, _⟩ := hopt
        change sp.slot (tr.time r) = l.slot at hslot
        have hrt : sp.ts (l.slot : Int) ≤ tr.time r :=
          (AC.ts_le_iff_le_slot sp (D.hrun.time_nonneg r) _).mpr (by rw [hslot])
        have hts := ts_le_ts (sp := sp) hlarge
        have htq : sp.ts (q + 2 : Nat) = sp.ts q + 8 * sp.Δ := by
          simp only [ACParams.ts]; push_cast; ring
        change sp.ts (l.slot : Nat) ≤ tr.time r at hrt
        linarith only [hrt, hts, htq, hri, hti, hΔ]

/-- Every held row at a restored vote, signed while honest, has a compatible source at its
signing time supported by an honest vote from an earlier slot. No signer need be honest at the
read; historical certificate facts stay explicit in `D`. -/
theorem rows_supported_at_with {i : Nat} (hinv : OutageLockInvWith D i)
    {y : Fin sp.n} (hy : y ∈ H (tr.time i)) {ell : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hc : AC.CastAt tr.projAC y i ell e) {q : Nat}
    (hs : e.msg.slot = q + 1) :
    HonestRowsSourcedSigned tr H (fun S => Compatible (tr.HonestBlocksAt H) S D.P ∧
      ∃ x k e', HVoteAt tr H x k e' ∧ e'.msg.slot ≤ q ∧
        AC.VoteExtends (tr.HonestBlocksAt H) e'.msg S) y i := by
  have ht0 := D.hrun.time_nonneg i
  have hth := D.call_le_horizon y i ⟨_, projAC_callAt.mp hc.1⟩
  have hm := D.hrun.time_mono
  have beforei : ∀ k < i, tr.time k ≤ tr.time i := fun k hk => hm hk.le
  refine honestRowsSourcedSigned_iff.2 fun W hW a ha d hdi hsignd havd => ?_
  have hr := D.hrun.upTo ht0
  have hW' : W ∈ ((tr.upTo (tr.time i)).state y i).fg.tree := by
    rwa [Trace.upTo_state tr y beforei]
  rcases tree_casesWith hr.toLocalRun hy hW' with rfl | ⟨m, hmi, hA⟩
  · simp [Params.genesisBlock] at ha
  have hA := ((Trace.upTo_callAt tr).mp hA).2
  -- A signing cut before the acceptance: `d` itself, or one given by unforgeability at `d`.
  obtain ⟨k, hkm, hkd, hsign, hav⟩ : ∃ k < m, k ≤ d ∧ tr.SignAt a.val k a ∧
      a.val ∈ H (tr.time k) := by
    by_cases hdm : d < m
    · exact ⟨d, hdm, le_rfl, hsignd, havd⟩
    have hd0 := D.hrun.time_nonneg d
    have hrd := D.hrun.upTo hd0
    have hyd := D.hrun.antitone (hm hdi.le) hy
    have hAd : ((tr.upTo (tr.time d)).AcceptAt y m W) :=
      (Trace.upTo_callAt tr).mpr ⟨hm (by omega), hA⟩
    obtain ⟨k, hkm, hsk⟩ := hrd.att_unforgeable y hyd m a (Or.inr ⟨W, ⟨true, hAd⟩, ha⟩) havd
    have hsk := ((RunTrace.upTo_signAt tr).mp hsk).2
    exact ⟨k, hkm, by omega, hsk, D.hrun.antitone (hm (by omega)) havd⟩
  have hkt : tr.time k ≤ tr.time k := le_rfl
  have hk0 := D.hrun.time_nonneg k
  have hkh : tr.time k ≤ horizon := (hm (show k ≤ i by omega)).trans hth
  obtain ⟨j, hjk, ell', S, hrep, hSt, hT⟩ :=
    signed_row_source_at_signing D hk0 hkh hav hkt hsign
  have hji : j < i := by omega
  have hjhon := D.hrun.antitone (hm hjk.le) hav
  have hcomp := hinv.sources a.val j hji hjhon ell' S hrep
  have hsupport := reports_supported_with D hth (bound := k) (q := q)
    (hm (show k ≤ i by omega))
    (fun c _ z hsg l hl => lock_supported_before_row D hy hc hs hA hmi hkm hsg hl)
    j hjk.le a.val ell' S hrep ⟨k, le_rfl, hjk, hav, a, hsign⟩
  refine ⟨S, ⟨hcomp, hsupport⟩, isHonestSourceAt_iff.2 ?_⟩
  exact ⟨a.val, k, havd, fun p hp => hm (by omega), hSt, hT⟩

end Consensus.Goldilocks.Compose.Growing

end
