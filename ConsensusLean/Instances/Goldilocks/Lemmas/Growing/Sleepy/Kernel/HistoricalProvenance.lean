module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.HistoricalFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.RecordLocks
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Service
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Kernel.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Chain
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolFacts
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Components
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Client

public section

/-! # Provenance through actual historical signing cuts -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel.Historical

open AC (ACParams Payload)

variable {sp : ACParams} {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}

/-- Genesis or an ancestor of an actual historically honest origin. -/
def Before (i : Nat) (B : (goldilocksNode sp).Blk) : Prop :=
  B.root = sp.genesisRoot ∨
    ∃ C s, OriginBefore tr H C s i ∧ Anc (tr.HonestBlocksAt H) B C

theorem before_iff {i : Nat} {B : (goldilocksNode sp).Blk} :
    Before (tr := tr) (H := H) i B ↔ B.root = sp.genesisRoot ∨
      ∃ C s, OriginBefore tr H C s i ∧ Anc (tr.HonestBlocksAt H) B C := by rfl

theorem before_mono {i j : Nat} {B : (goldilocksNode sp).Blk}
    (hij : i ≤ j) (h : Before (tr := tr) (H := H) i B) :
    Before (tr := tr) (H := H) j B := by
  rw [before_iff] at h ⊢
  rcases h with hg | ⟨C, s, hC, hBC⟩
  · exact Or.inl hg
  · obtain ⟨x, k, CV, hk, hx, ho⟩ := originBefore_iff.1 hC
    exact Or.inr ⟨C, s, originBefore_iff.2 ⟨x, k, CV, hk.trans_le hij, hx, ho⟩, hBC⟩

variable {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {b : Time}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- Cache recursion follows the actual signature, retaining the original
trace and historical block universe at every recursive observation. -/
theorem provenance_at (facts : HistoricalFacts law labels b proposer dg H tr ini) (i : Nat) :
    (∀ t, 0 ≤ t → t ≤ b → (∀ q < i, tr.time q ≤ t) → ∀ y ∈ H t,
      Before (tr := tr) (H := H) i (tr.state y i).fg.F ∧
      Before (tr := tr) (H := H) i (tr.state y i).fg.J) ∧
    (∀ t, 0 ≤ t → t ≤ b → (∀ q < i, tr.time q ≤ t) → ∀ y ∈ H t,
      y ∈ H (tr.time i) →
      ∀ ℓ C, AC.ToFGAt tr.projAC y i ℓ C → Before (tr := tr) (H := H) i C) ∧
    (∀ x ∈ H (tr.time i), tr.time i ≤ b → ∀ a, tr.SignAt x i a →
      ∃ E ∈ tr.HonestBlocksAt H, E.root = a.T ∧ Before (tr := tr) (H := H) i E) := by
  let Reader := fun k => {p : Time × Fin sp.n //
    0 ≤ p.1 ∧ p.1 ≤ b ∧ (∀ q < k, tr.time q ≤ p.1) ∧ p.2 ∈ H p.1}
  have result := SourceProvenance.causal_provenance (tr := tr) facts.coherent
    (Before (tr := tr) (H := H)) (fun h => before_mono h)
    (fun _ _ h => before_iff.2 (Or.inl h)) Reader (fun _ r => r.val.2)
    (fun k x => x ∈ H (tr.time k) ∧ tr.time k ≤ b)
    (fun k r C => r.val.2 ∈ H (tr.time k) ∧ ∃ ℓ, AC.ToFGAt tr.projAC r.val.2 k ℓ C)
    (by
      intro k r X hX
      obtain ⟨⟨t, y⟩, ht, htb, hi, hy⟩ := r
      have h := facts.store.cache y k t ht htb hi hy
      have hXt : X ∈ (tr.state y k).fg.tree := by
        rcases hX with rfl | rfl
        exacts [h.2.1, h.1]
      exact ⟨y, k, t, ht, hi, hy, hXt⟩)
    (by
      intro k r X hX
      obtain ⟨⟨t, y⟩, ht, htb, hi, hy⟩ := r
      rcases facts.cacheSigned y k t ht htb hi hy X hX with
        hg | ⟨Z, hZ, a, ha, haT, j, hj, hs, hv⟩
      · exact Or.inl hg
      · exact Or.inr ⟨a, haT, j, hj, ⟨hv, (hi j hj).trans htb⟩, hs⟩)
    (by
      intro i r hF C h
      obtain ⟨⟨t, y⟩, ht, htb, hi, hy⟩ := r
      obtain ⟨hyi, ℓ, h⟩ := h
      obtain ⟨hpc, _, hC⟩ := h
      have hfr := frame_of_projAC_at facts.run hyi hpc
      have hΦ : FrameOK ℓ.frame := hfr ▸ facts.store.frameOK y i t ht htb hi hy
      have sub : ℓ.frame.tree ⊆ tr.HonestBlocksAt H := by
        rw [hfr]
        exact fun _ h => ⟨y, i, t, ht, hi, hy, h.1⟩
      rw [projAC_state_at facts.run hyi] at hC
      obtain ⟨hCv, hs⟩ := AC.toFG_source_below_lock_or_finalized hΦ hC
      rcases hs with ⟨a, ha, hCa⟩ | ⟨_, D, _, hdeep⟩
      · obtain ⟨l, hl, B, hB, hBr, _, rfl⟩ := AC.mem_liveLockBlocks hΦ ha
        have good := RecordLocks.good_iff.1
          (held_good_state facts.run facts.coherent facts.store ht htb hi hy)
        obtain ⟨L, hL, hLr, C', hC', hLC'⟩ := RecordLocks.lockOK_iff.1 (good.2 l hl)
        obtain rfl : B = L := facts.coherent.1 (sub hB) ⟨y, i, t, ht, hi, hy, hL⟩
          (hBr.trans hLr.symm)
        exact before_iff.2 (Or.inr ⟨C', l.slot, originBefore_of_upTo facts.run hC',
          ((hCa.mono sub).trans ((AC.viableAncestor_anc hΦ hB).2.mono sub)).trans
            (hLC'.mono (RunTrace.honestBlocks_upTo_subset facts.run.time_mono ht))⟩)
      · obtain rfl : C = ℓ.frame.F := Anc.antisymm hΦ.coherent hdeep.2.1 hCv.2.1
        rw [hfr]
        exact hF)
    (by
      intro i x hx a ha
      obtain ⟨hx, hib⟩ := hx
      have ht := facts.run.time_nonneg i
      have hr := facts.run.upTo ht
      have hai := (RunTrace.upTo_signAt tr).2 ⟨le_rfl, ha⟩
      obtain ⟨src, hc⟩ := hai
      obtain ⟨j, hji, ℓ, hcj, hcall, _, hsrc, hfg⟩ := attest_sourceWith (facts.sources _ ht) hx hc
      have hjlt : j < i := by omega
      have times : ∀ q < i, tr.time q ≤ tr.time i := fun q hq => facts.run.time_mono hq.le
      have st : ∀ y, (tr.upTo (tr.time i)).state y i = tr.state y i :=
        fun y => Trace.upTo_state tr y times
      have hfr := (hr.cutLaw x hx j _ hcj).1
      have hΦ : FrameOK ℓ.frame := by
        rw [hfr, Trace.upTo_state tr x (fun q hq => times q (by omega))]
        exact facts.store.frameOK x j _ ht hib (fun q hq => times q (by omega)) hx
      have hsrcT : src ∈ (tr.state x i).fg.tree := by
        have h := (AC.toFG_source hΦ hsrc).1.1
        rw [hfr] at h
        rw [← st x, hfg]
        exact h.1
      obtain ⟨⟨E, hE, hEr, hED, _, hT⟩, _⟩ := facts.store.entry x i _ ht hib times hx src hsrcT
      have haT : a.T = E.root := by
        have h := createAtt_T (hr.cutLaw x hx i _ hc).1
        rw [st x, ← hEr, hT] at h
        exact h.trans hEr.symm
      have hxj := facts.run.antitone (times j hjlt) hx
      have hsource : AC.ToFGAt tr.projAC x j ℓ src :=
        ⟨projAC_callAt.2 ((Trace.upTo_callAt tr).1 hcj).2, hcall, by
          rw [projAC_state_at facts.run hxj]
          have h := hsrc
          rw [Trace.upTo_state tr x (fun q hq => times q (by omega))] at h
          exact h⟩
      have hg := (facts.store.genesis x i _ ht hib times hx).1
      refine ⟨j, hjlt, ⟨(tr.time i, x), ht, hib, (fun q hq => times q (by omega)), hx⟩,
        src, E, ⟨hxj, ℓ, hsource⟩, ⟨x, i, tr.time i, ht, times, hx, hE⟩, haT.symm, ?_⟩
      intro hb
      exact before_iff.2 (chain_of_anc facts.coherent
        ⟨x, i, tr.time i, ht, times, hx, hg⟩ ⟨x, i, tr.time i, ht, times, hx, hE⟩
        (hED.mono (fun _ h => ⟨x, i, tr.time i, ht, times, hx, h⟩))
        (before_iff.1 (before_mono hjlt.le hb)))) i
  exact ⟨fun t ht htb hi y hy => result.1 ⟨(t, y), ht, htb, hi, hy⟩,
    fun t ht htb hi y hy hyi ℓ C h =>
      result.2.1 ⟨(t, y), ht, htb, hi, hy⟩ C ⟨hyi, ℓ, h⟩,
    fun x hx hib a ha => result.2.2 x ⟨hx, hib⟩ a ha⟩

/-- Cached blocks remain below actual origins even if their signers have
been compromised since the retained signatures. -/
theorem held_caches_on_chain (facts : HistoricalFacts law labels b proposer dg H tr ini)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t) :
    OnOriginChainWithin tr H (tr.state y i).fg.F b ∧
      OnOriginChainWithin tr H (tr.state y i).fg.J b := by
  have convert {B} (h : Before (tr := tr) (H := H) i B) :
      OnOriginChainWithin tr H B b := by
    rw [onOriginChainWithin_iff]
    rcases before_iff.1 h with hg | ⟨C, s, hC, hBC⟩
    · exact Or.inl hg
    · exact Or.inr ⟨C, s, hC.within (fun k hk => (hi k hk).trans htb), hBC⟩
  have h := (provenance_at facts i).1 t ht htb hi y hy
  exact ⟨convert h.1, convert h.2⟩

/-- A real signature is read at its own honest cut, not at a later holder's cut. -/
theorem signed_row_before (facts : HistoricalFacts law labels b proposer dg H tr ini)
    {x : Fin sp.n} {k : Nat} (hkb : tr.time k ≤ b) (hx : x ∈ H (tr.time k))
    {a : FG.Att sp.n} (ha : tr.SignAt x k a) :
    ∃ E ∈ tr.HonestBlocksAt H, E.root = a.T ∧
      (E.root = sp.genesisRoot ∨
        ∃ C s, OriginBefore tr H C s k ∧ Anc (tr.HonestBlocksAt H) E C) := by
  obtain ⟨E, hE, hr, hB⟩ := (provenance_at facts k).2.2 x hx hkb a ha
  exact ⟨E, hE, hr, before_iff.1 hB⟩

/-- The source store and entry belong to the actual historically honest
signing call. Later readers need no continuing honesty of its signer. -/
theorem signed_source_entry (facts : HistoricalFacts law labels b proposer dg H tr ini)
    {x : Fin sp.n} {k : Nat} (hkb : tr.time k ≤ b) (hx : x ∈ H (tr.time k))
    {a : FG.Att sp.n} (ha : tr.SignAt x k a) :
    ∃ D E, D ∈ (tr.state x k).fg.tree ∧ E ∈ (tr.state x k).fg.tree ∧
      E.root = a.T ∧ (tr.state x k).fg.Anc E D ∧
      ((tr.state x k).fg.σ E.root).h = ((tr.state x k).fg.σ D.root).h ∧
      ((tr.state x k).fg.σ E.root).Th = E.root ∧
      ((tr.state x k).fg.σ D.root).Th = a.T ∧
      (D.root = sp.genesisRoot ∨
        ∃ C s, OriginBefore tr H C s k ∧ Anc (tr.HonestBlocksAt H) D C) := by
  have ht := facts.run.time_nonneg k
  have hr := facts.run.upTo ht
  obtain ⟨D, hc⟩ := (RunTrace.upTo_signAt tr).2 ⟨le_rfl, ha⟩
  obtain ⟨j, hkj, ℓ, hcj, hcall, _, hsrc, hfg⟩ :=
    attest_sourceWith (facts.sources _ ht) hx hc
  have hjk : j < k := by omega
  have times : ∀ q < k, tr.time q ≤ tr.time k := fun q hq => facts.run.time_mono hq.le
  have st : ∀ y, (tr.upTo (tr.time k)).state y k = tr.state y k :=
    fun y => Trace.upTo_state tr y times
  have hfr := (hr.cutLaw x hx j _ hcj).1
  have hΦ : FrameOK ℓ.frame := by
    rw [hfr, Trace.upTo_state tr x (fun q hq => times q (by omega))]
    exact facts.store.frameOK x j _ ht hkb (fun q hq => times q (by omega)) hx
  have hD : D ∈ (tr.state x k).fg.tree := by
    have hd := (AC.toFG_source hΦ hsrc).1.1
    rw [hfr] at hd
    rw [← st x, hfg]
    exact hd.1
  obtain ⟨⟨E, hE, hEr, hED, hh, hT⟩, _⟩ := facts.store.entry x k _ ht hkb times hx D hD
  have haT : a.T = E.root := by
    have h := createAtt_T (hr.cutLaw x hx k _ hc).1
    rw [st x, ← hEr, hT] at h
    exact h.trans hEr.symm
  have hxj := facts.run.antitone (times j hjk) hx
  have hbefore := (provenance_at facts j).2.1 _ ht hkb
    (fun q hq => times q (by omega)) x hx hxj ℓ D
    ⟨projAC_callAt.2 ((Trace.upTo_callAt tr).1 hcj).2, hcall, by
      rw [projAC_state_at facts.run hxj]
      rwa [Trace.upTo_state tr x (fun q hq => times q (by omega))] at hsrc⟩
  exact ⟨D, E, hD, hE, haT.symm, hED, hh, hT.trans hEr.symm,
    hEr.symm.trans haT.symm, before_iff.1 (before_mono hjk.le hbefore)⟩

end Consensus.Goldilocks.Compose.Growing.SleepyKernel.Historical
end
