module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedPremises
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Candidate
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Requirements
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Client

public section

/-! # Bounded selected-certificate source geometry for outage recovery

Cache and crossing extraction use one honest member of the retained certificate.
The observation horizon is explicit; no current membership table or stock replay
is used to recover the historical source.
-/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload)

variable {sp : ACParams} {ι : Type} {Kfg : QuorumFamily ι sp.n}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {horizon : Time}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  (D : OutageLockPremisesWith Kfg law labels horizon tr H proposer dg ini)

include D

/-- Source compatibility depends on the AC frame, not the selected FG transition. -/
theorem source_compatible_with {y : Fin sp.n} {k : Nat} (hy : y ∈ H (tr.time k))
    {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hlocks : ∀ l ∈ (tr.state y k).ac.locks, ∃ L ∈ (tr.state y k).fg.tree,
      L.root = l.block ∧ Compatible (tr.HonestBlocksAt H) L B)
    (hfinal : Compatible (tr.HonestBlocksAt H) (tr.state y k).fg.F B)
    {ℓ : ACLabel (goldilocksNode sp)} {C : AC.Blk sp.n (List (FG.Att sp.n))}
    (hc : AC.ToFGAt tr.projAC y k ℓ C) : Compatible (tr.HonestBlocksAt H) C B := by
  have ht0 := D.hrun.time_nonneg k
  have hth := D.call_le_horizon y k ⟨_, projAC_callAt.mp hc.1⟩
  have ht : ∀ q < k, tr.time q ≤ tr.time k := fun q hq => D.hrun.time_mono hq.le
  have hfr := (D.hrun.cutLaw y k _ (projAC_callAt.mp hc.1) hy).1
  have hΦ : FrameOK ℓ.frame := hfr ▸ D.geometry.frameOK y k (tr.time k) ht0 hth ht hy
  have hΦU : ℓ.frame.tree ⊆ tr.HonestBlocksAt H := by
    rw [hfr]
    exact fun X hX => ⟨y, k, tr.time k, ht0, ht, hy, hX.1⟩
  have hproj := projAC_stateWith (D.hrun.upTo ht0).toLocalRun hy k
  rw [RunTrace.upTo_projAC, Trace.upTo_state tr.projAC y ht,
    Trace.upTo_state tr y ht] at hproj
  have hC := hc.2.2
  rw [hproj] at hC
  obtain ⟨_, hs⟩ := AC.toFG_source_below_lock_or_finalized hΦ hC
  rcases hs with ⟨a, ha, hCa⟩ | ⟨_, dep, _, hdeep⟩
  · obtain ⟨l, hl, L, hL, hLr, _, rfl⟩ := AC.mem_liveLockBlocks hΦ ha
    obtain ⟨_, hva⟩ := AC.viableAncestor_anc hΦ hL
    obtain ⟨L', hL', hL'r, hLB⟩ := hlocks l hl
    have hL'U : L' ∈ tr.HonestBlocksAt H := ⟨y, k, tr.time k, ht0, ht, hy, hL'⟩
    obtain rfl : L = L' := D.coherent.1 (hΦU hL) hL'U (hLr.trans hL'r.symm)
    have hCL : Anc (tr.HonestBlocksAt H) C L :=
      (show ℓ.frame.Anc C L from hCa.trans hva).mono hΦU
    rcases hLB with h | h
    · exact Or.inl (hCL.trans h)
    · exact Anc.total D.coherent hCL h
  · have hCF := hdeep.2.1.mono hΦU
    rw [hfr] at hCF
    rcases hfinal with h | h
    · exact Or.inl (hCF.trans h)
    · exact Anc.total D.coherent hCF h

/-- The rows of `y`'s tree at cut `i`, each signed at a cut `k < i` by a validator honest at
that signing time, are sourced at that time by blocks satisfying `G`. -/
def HonestRowsSourcedSigned (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n))
    (G : AC.Blk sp.n (List (FG.Att sp.n)) → Prop) (y : Fin sp.n) (i : Nat) : Prop :=
  ∀ X ∈ (tr.state y i).fg.tree, ∀ a ∈ X.fgPayload, ∀ k < i, tr.SignAt a.val k a →
    a.val ∈ H (tr.time k) → ∃ S, G S ∧ IsHonestSourceAt tr H S a.T (tr.time k)

omit D in
theorem honestRowsSourcedSigned_iff {G : AC.Blk sp.n (List (FG.Att sp.n)) → Prop}
    {y : Fin sp.n} {i : Nat} : HonestRowsSourcedSigned tr H G y i ↔
      ∀ X ∈ (tr.state y i).fg.tree, ∀ a ∈ X.fgPayload, ∀ k < i, tr.SignAt a.val k a →
        a.val ∈ H (tr.time k) → ∃ S, G S ∧ IsHonestSourceAt tr H S a.T (tr.time k) :=
  Iff.rfl

/-- Signing-source provenance and earlier source compatibility supply every row at its own
signing time; no validator need be honest at the read. -/
theorem rows_sourced_signed_with (y : Fin sp.n) {i : Nat} {t : Time}
    (hth : t ≤ horizon) (ht : ∀ k < i, tr.time k ≤ t)
    {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hsrc : ∀ x k, k < i → x ∈ H (tr.time k) → ∀ ℓ S,
      AC.ToFGAt tr.projAC x k ℓ S → Compatible (tr.HonestBlocksAt H) S B) :
    HonestRowsSourcedSigned tr H (fun S => Compatible (tr.HonestBlocksAt H) S B) y i := by
  refine honestRowsSourcedSigned_iff.2 fun _ _ a _ k hki hsg hav => ?_
  have hs0 := D.hrun.time_nonneg k
  have hsh := (ht k hki).trans hth
  have hr := D.hrun.upTo hs0
  obtain ⟨S, hsign⟩ := hsg
  have hsigned := (Trace.upTo_callAt tr).mpr ⟨le_rfl, hsign⟩
  obtain ⟨j, rfl, ℓ, hj, hcl, _, hC, hfg⟩ :=
    attest_sourceWith (D.signingSources _ hs0) hav hsigned
  obtain ⟨hjt, hj⟩ := (Trace.upTo_callAt tr).mp hj
  have beforej : ∀ q < j, tr.time q ≤ tr.time (j + 1) :=
    fun q hq => D.hrun.time_mono (by omega)
  have beforej1 : ∀ q < j + 1, tr.time q ≤ tr.time (j + 1) :=
    fun q hq => D.hrun.time_mono (by omega)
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
  have hΦ := D.geometry.frameOK a.val j (tr.time j) (D.hrun.time_nonneg j)
    (D.call_le_horizon a.val j ⟨_, hj⟩) (fun q hq => D.hrun.time_mono hq.le) hvj
  have hSt : S ∈ (tr.state a.val (j + 1)).fg.tree := by
    have h := (AC.toFG_source (hframe ▸ hΦ) hC).1.1
    rw [hframe] at h
    rw [hfg]
    exact h.1
  have hT := createAtt_T (D.hrun.cutLaw a.val (j + 1) _ hsign hav).1
  obtain ⟨⟨E, _, hEr, _, _, hET⟩, _⟩ :=
    D.geometry.entry a.val (j + 1) _ hs0 hsh beforej1 hav S hSt
  rw [← hEr, hET] at hT
  refine ⟨S, hsrc a.val j (by omega) hvj ℓ S hto, isHonestSourceAt_iff.2 ?_⟩
  exact ⟨a.val, j + 1, hav, beforej1, hSt, hT.symm⟩

/-- Source-entry ancestry is immutable once witnessed in an honest held store. -/
theorem source_entry_compatible_with {t : Time} (ht0 : 0 ≤ t) (hth : t ≤ horizon)
    {S B : AC.Blk sp.n (List (FG.Att sp.n))} {root : Nat}
    (hsource : IsHonestSourceAt tr H S root t)
    (hSB : Compatible (tr.HonestBlocksAt H) S B) :
    ∃ E ∈ tr.HonestBlocksAt H, E.root = root ∧
      Compatible (tr.HonestBlocksAt H) E B := by
  obtain ⟨x, k, hx, hk, hS, hT⟩ := isHonestSourceAt_iff.1 hsource
  obtain ⟨⟨E, hE, hEr, hES, _, _⟩, _⟩ := D.geometry.entry x k t ht0 hth hk hx S hS
  have hsub : (tr.state x k).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun X hX => ⟨x, k, t, ht0, hk, hx, hX⟩
  refine ⟨E, hsub hE, hEr.trans hT, ?_⟩
  rcases hSB with h | h
  · exact Or.inl ((hES.mono hsub).trans h)
  · exact Anc.total D.coherent (hES.mono hsub) h

/-- Both caches are compatible: each non-genesis cache is named by a row signed while honest,
whose source at that signing time is a `G`-block. -/
theorem caches_compatible_with {y : Fin sp.n} {i : Nat} {t : Time}
    (ht0 : 0 ≤ t) (hth : t ≤ horizon) (ht : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hgenesis : ∀ X ∈ ({(tr.state y i).fg.J, (tr.state y i).fg.F} :
      Set (AC.Blk sp.n (List (FG.Att sp.n)))),
      X.root = sp.genesisRoot → Compatible (tr.HonestBlocksAt H) X B)
    {G : AC.Blk sp.n (List (FG.Att sp.n)) → Prop}
    (hsrc : HonestRowsSourcedSigned tr H G y i)
    (hGB : ∀ S, G S → Compatible (tr.HonestBlocksAt H) S B) :
    Compatible (tr.HonestBlocksAt H) (tr.state y i).fg.F B ∧
      Compatible (tr.HonestBlocksAt H) (tr.state y i).fg.J B := by
  have hcache := D.geometry.cache y i t ht0 hth ht hy
  have all : ∀ X ∈ ({(tr.state y i).fg.J, (tr.state y i).fg.F} :
      Set (AC.Blk sp.n (List (FG.Att sp.n)))),
      X ∈ (tr.state y i).fg.tree → Compatible (tr.HonestBlocksAt H) X B := by
    intro X hX hheld
    rcases D.cacheSigned y i t ht0 hth ht hy X hX with hg | ⟨Z, hZ, a, ha, haT, k, hki, hsg, hak⟩
    · exact hgenesis X hX hg
    obtain ⟨S, hS, hs⟩ := honestRowsSourcedSigned_iff.1 hsrc Z hZ a ha k hki hsg hak
    obtain ⟨E, hE, hEr, hEB⟩ := source_entry_compatible_with D (D.hrun.time_nonneg k)
      ((ht k hki).trans hth) hs (hGB S hS)
    obtain rfl : X = E :=
      D.coherent.1 ⟨y, i, t, ht0, ht, hy, hheld⟩ hE (haT.symm.trans hEr.symm)
    exact hEB
  exact ⟨all _ (Or.inr rfl) hcache.1, all _ (Or.inl rfl) hcache.2.1⟩

/-- A retained crossing certificate has a source at the signing time of a row naming it. -/
theorem crossing_source_with {y : Fin sp.n} {i : Nat} {t : Time}
    (ht0 : 0 ≤ t) (hth : t ≤ horizon) (ht : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    {G : AC.Blk sp.n (List (FG.Att sp.n)) → Prop}
    (hsrc : HonestRowsSourcedSigned tr H G y i)
    {W : AC.Blk sp.n (List (FG.Att sp.n))} (hW : W ∈ (tr.state y i).fg.tree)
    {j : Nat} (hj1 : 1 ≤ j) (hj2 : j < ((tr.state y i).fg.σ W.root).h) :
    ∃ E ∈ (tr.state y i).fg.tree, (tr.state y i).fg.Anc E W ∧
      ((tr.state y i).fg.σ E.root).h = j ∧ ((tr.state y i).fg.σ E.root).Th = E.root ∧
      ∃ s, 0 ≤ s ∧ s ≤ t ∧ ∃ S, G S ∧ IsHonestSourceAt tr H S E.root s := by
  obtain ⟨E, hE, hEW, hEh, hET, X, hX, a, ha, haT, k, hki, hsg, hak⟩ :=
    D.crossing y i t ht0 hth ht hy W hW j hj1 hj2
  obtain ⟨S, hS, hs⟩ := honestRowsSourcedSigned_iff.1 hsrc X hX a ha k hki hsg hak
  exact ⟨E, hE, hEW, hEh, hET, tr.time k, D.hrun.time_nonneg k, ht k hki, S, hS, haT ▸ hs⟩

end Consensus.Goldilocks.Compose.Growing

end
