module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedPremises
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Candidate
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedRows
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees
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

/-- Held honest rows retain a signing cut under the selected execution law. -/
theorem held_row_signed_with {y : Fin sp.n} {i : Nat} {t : Time}
    (ht0 : 0 ≤ t) (ht : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    {X : AC.Blk sp.n (List (FG.Att sp.n))} (hX : X ∈ (tr.state y i).fg.tree)
    {a : FG.Att sp.n} (ha : a ∈ X.fgPayload) (hav : a.val ∈ H t) :
    ∃ k < i, tr.SignAt a.val k a := by
  have hr := D.hrun.upTo ht0
  have hX' : X ∈ ((tr.upTo t).state y i).fg.tree := by
    rwa [Trace.upTo_state tr y ht]
  rcases tree_casesWith hr.toLocalRun hy hX' with rfl | ⟨m, hm, hacc⟩
  · simp [Params.genesisBlock] at ha
  · obtain ⟨k, hkm, hs⟩ := hr.att_unforgeable y hy m a
      (Or.inr ⟨X, ⟨true, hacc⟩, ha⟩) hav
    exact ⟨k, hkm.trans hm, ((RunTrace.upTo_signAt tr).mp hs).2⟩

/-- Signing-source provenance and earlier source compatibility supply the read's rows. -/
theorem rows_sourced_with {y : Fin sp.n} {i : Nat} {t : Time}
    (ht0 : 0 ≤ t) (hth : t ≤ horizon) (ht : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hsrc : ∀ x k, k < i → x ∈ H (tr.time k) → ∀ ℓ S,
      AC.ToFGAt tr.projAC x k ℓ S → Compatible (tr.HonestBlocksAt H) S B) :
    HonestRowsSourcedBy tr H (fun S => Compatible (tr.HonestBlocksAt H) S B) y i t := by
  have hr := D.hrun.upTo ht0
  refine honestRowsSourcedBy_iff.2 fun X hX a ha hav => ?_
  obtain ⟨k, hki, S, hsign⟩ := held_row_signed_with D ht0 ht hy hX ha hav
  have hsigned := (Trace.upTo_callAt tr).mpr ⟨ht k hki, hsign⟩
  obtain ⟨j, rfl, ℓ, hj, hcl, _, hC, hfg⟩ :=
    attest_sourceWith (D.signingSources t ht0) hav hsigned
  obtain ⟨hjt, hj⟩ := (Trace.upTo_callAt tr).mp hj
  have beforej : ∀ q < j, tr.time q ≤ t := fun q hq => ht q (by omega)
  have beforej1 : ∀ q < j + 1, tr.time q ≤ t := fun q hq => ht q (by omega)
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
  have hT := createAtt_T (D.hrun.cutLaw a.val (j + 1) _ hsign
    (D.hrun.antitone (ht _ hki) hav)).1
  obtain ⟨⟨E, _, hEr, _, _, hET⟩, _⟩ :=
    D.geometry.entry a.val (j + 1) t ht0 hth beforej1 hav S hSt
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

/-- Both caches are compatible using their own selected naming certificates. -/
theorem caches_compatible_with {y : Fin sp.n} {i : Nat} {t : Time}
    (ht0 : 0 ≤ t) (hth : t ≤ horizon) (ht : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hgenesis : ∀ X ∈ ({(tr.state y i).fg.J, (tr.state y i).fg.F} :
      Set (AC.Blk sp.n (List (FG.Att sp.n)))),
      X.root = sp.genesisRoot → Compatible (tr.HonestBlocksAt H) X B)
    {G : AC.Blk sp.n (List (FG.Att sp.n)) → Prop}
    (hsrc : HonestRowsSourcedBy tr H G y i t)
    (hGB : ∀ S, G S → Compatible (tr.HonestBlocksAt H) S B) :
    Compatible (tr.HonestBlocksAt H) (tr.state y i).fg.F B ∧
      Compatible (tr.HonestBlocksAt H) (tr.state y i).fg.J B := by
  have hcache := D.geometry.cache y i t ht0 hth ht hy
  have all : ∀ X ∈ ({(tr.state y i).fg.J, (tr.state y i).fg.F} :
      Set (AC.Blk sp.n (List (FG.Att sp.n)))),
      X ∈ (tr.state y i).fg.tree → Compatible (tr.HonestBlocksAt H) X B := by
    intro X hX hheld
    apply Healing.Growing.selected_cache_compatible D.factsFG ht0 ht hy
      (fun cfg Q root j hc => D.cacheBudget y i t t cfg Q root j ht0 ht hy le_rfl hth hc)
      D.coherent (fun Z hZ => ⟨y, i, t, ht0, ht, hy, hZ⟩) hX hheld (hgenesis X hX)
    intro Z hZ a ha hav
    obtain ⟨S, hS, hs⟩ := honestRowsSourcedBy_iff.1 hsrc Z hZ a ha hav
    exact source_entry_compatible_with D ht0 hth hs (hGB S hS)
  exact ⟨all _ (Or.inr rfl) hcache.1, all _ (Or.inl rfl) hcache.2.1⟩

/-- A retained crossing certificate has a compatible source at the bounded read. -/
theorem crossing_source_with {y : Fin sp.n} {i : Nat} {t : Time}
    (ht0 : 0 ≤ t) (hth : t ≤ horizon) (ht : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    {G : AC.Blk sp.n (List (FG.Att sp.n)) → Prop}
    (hsrc : HonestRowsSourcedBy tr H G y i t)
    {W : AC.Blk sp.n (List (FG.Att sp.n))} (hW : W ∈ (tr.state y i).fg.tree)
    {j : Nat} (hj1 : 1 ≤ j) (hj2 : j < ((tr.state y i).fg.σ W.root).h) :
    ∃ E ∈ (tr.state y i).fg.tree, (tr.state y i).fg.Anc E W ∧
      ((tr.state y i).fg.σ E.root).h = j ∧ ((tr.state y i).fg.σ E.root).Th = E.root ∧
      ∃ S, G S ∧ IsHonestSourceAt tr H S E.root t := by
  obtain ⟨E, hE, hEW, hEh, hET, cfg, Q, hc, hrows⟩ :=
    D.crossing y i t ht0 hth ht hy W hW j hj1 hj2
  obtain ⟨v, hv, hvH⟩ := D.factsFG.cache_honest y i cfg Q E.root j t hc
    (D.cacheBudget y i t t cfg Q E.root j ht0 ht hy le_rfl hth hc)
  obtain ⟨X, hX, _, a, ha, rfl, haT⟩ := hrows v hv
  obtain ⟨S, hS, hs⟩ := honestRowsSourcedBy_iff.1 hsrc X hX a ha hvH
  exact ⟨E, hE, hEW, hEh, hET, S, hS, haT ▸ hs⟩

end Consensus.Goldilocks.Compose.Growing

end
