module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Facts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.SourceProvenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.HistoricalProvenance
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingLeaves
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Service
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.RecordLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Client

public section

/-! # Provenance at bounded honest observations

Restriction retains the selected law and original origin supplier. Cache
honesty is charged at the same bounded horizon as the prefix.
-/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload)

variable {sp : ACParams} {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {b : Time}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- The shared cut induction at an explicit bounded observation, for all
holders and signers honest at that observation. -/
theorem held_provenance_prefix (facts : Facts law labels b proposer dg H tr ini)
    {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ k < i, tr.time k ≤ t) :
    (∀ y ∈ H t,
      SourceProvenance.Before (tr := tr.upTo t) (H := H t) i (tr.state y i).fg.F ∧
      SourceProvenance.Before (tr := tr.upTo t) (H := H t) i (tr.state y i).fg.J) ∧
    (∀ y ∈ H t, ∀ ℓ C, AC.ToFGAt (tr.upTo t).projAC y i ℓ C →
      SourceProvenance.Before (tr := tr.upTo t) (H := H t) i C) ∧
    (∀ x ∈ H t, ∀ a, (tr.upTo t).SignAt x i a →
      ∃ E ∈ (tr.upTo t).HonestBlocks (H t), E.root = a.T ∧
        SourceProvenance.Before (tr := tr.upTo t) (H := H t) i E) := by
  have state (y : Fin sp.n) {k : Nat} (hk : k ≤ i) :
      (tr.upTo t).state y k = tr.state y k :=
    Trace.upTo_state tr y (fun q hq => hi q (hq.trans_le hk))
  have times (k : Nat) (hk : k ≤ i) : ∀ q < k, tr.time q ≤ t :=
    fun q hq => hi q (hq.trans_le hk)
  have h := SourceProvenance.provenance_at (facts.run.upTo ht)
    (facts.coherent.mono (RunTrace.honestBlocks_upTo_subset facts.run.time_mono ht))
    (facts.sources t ht) (bound := i)
    (fun y hy k hk => by
      rw [state y hk]
      exact facts.store.frameOK y k t ht htb (times k hk) hy)
    (fun y hy => by
      rw [state y (Nat.zero_le i)]
      exact (facts.store.genesis y 0 t ht htb (times 0 (Nat.zero_le i)) hy).1)
    (fun y hy k hk => by
      rw [state y hk]
      have h := facts.store.cache y k t ht htb (times k hk) hy
      exact ⟨h.1, h.2.1⟩)
    (fun y hy k hk X hX => by
      rw [state y hk] at hX ⊢
      exact facts.cacheHonest y k t t ht (times k hk) hy le_rfl htb X hX)
    (fun y hy k hk B hB => by
      rw [state y hk] at hB ⊢
      obtain ⟨⟨E, hE, hr, hEB, _, hT⟩, _, _⟩ :=
        facts.store.entry y k t ht htb (times k hk) hy B hB
      exact ⟨E, hE, hr, hEB, hT⟩) le_rfl
  simpa only [state _ le_rfl] using h

/-- A signed row before a bounded observation names genesis or an ancestor
of an actual growing-run origin before the signing cut. -/
theorem signed_row_before (facts : Facts law labels b proposer dg H tr ini)
    {x : Fin sp.n} {k : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hk : tr.time k ≤ t) (hx : x ∈ H t) {a : FG.Att sp.n} (ha : tr.SignAt x k a) :
    ∃ E ∈ tr.HonestBlocksAt H, E.root = a.T ∧
      (E.root = sp.genesisRoot ∨
        ∃ C s, OriginBefore tr H C s k ∧ Anc (tr.HonestBlocksAt H) E C) := by
  have _ht := ht
  exact Historical.signed_row_before facts.historical (hk.trans htb)
    (facts.run.antitone hk hx) ha

/-- Cache provenance in the original historical universe, with the held
observation and the origin horizon kept separate. -/
theorem held_caches_on_chain (facts : Facts law labels b proposer dg H tr ini)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t) :
    OnOriginChainWithin tr H (tr.state y i).fg.F b ∧
      OnOriginChainWithin tr H (tr.state y i).fg.J b := by
  exact Historical.held_caches_on_chain facts.historical ht htb hi hy

/-- The held record names genesis or an actual earlier origin, without
changing the selected run's origin supplier. -/
theorem held_record_origin (facts : Facts law labels b proposer dg H tr ini)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t) :
    ∃ C ∈ (tr.state y i).fg.tree, C.root = (tr.state y i).ac.latestConfirmed ∧
      (C.root = sp.genesisRoot ∨ ∃ s, OriginWithin tr H C s b) := by
  have h := RecordLocks.good_iff.1
    (held_good_state facts.run facts.coherent facts.store ht htb hi hy)
  obtain ⟨C, hC, hr, hO⟩ := RecordLocks.recOK_iff.1 h.1
  refine ⟨C, hC, hr, hO.imp_right ?_⟩
  rintro ⟨s, hs⟩
  exact ⟨s, (originBefore_of_upTo facts.run hs).within
    (fun k hk => (hi k hk).trans htb)⟩

/-- Held locks lie below actual origins before the held cut. -/
theorem held_locks_on_chain (facts : Facts law labels b proposer dg H tr ini)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    {l : AC.Lock} (hl : l ∈ (tr.state y i).ac.locks) :
    ∃ L ∈ (tr.state y i).fg.tree, L.root = l.block ∧ OnOriginChainWithin tr H L b := by
  have h := RecordLocks.good_iff.1
    (held_good_state facts.run facts.coherent facts.store ht htb hi hy)
  obtain ⟨L, hL, hr, C, hC, hLC⟩ := RecordLocks.lockOK_iff.1 (h.2 l hl)
  exact ⟨L, hL, hr, onOriginChainWithin_iff.2 (Or.inr
    ⟨C, l.slot, (originBefore_of_upTo facts.run hC).within
      (fun k hk => (hi k hk).trans htb),
      hLC.mono (RunTrace.honestBlocks_upTo_subset facts.run.time_mono ht)⟩)⟩

/-- Source calls may follow the horizon: only their held state is bounded,
and the caller is honest at the actual call. -/
theorem source_on_chain (facts : Facts law labels b proposer dg H tr ini) (hb : 0 ≤ b)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    (hi : ∀ k < i, tr.time k ≤ b)
    {ℓ : ACLabel (goldilocksNode sp)} {C : (goldilocksNode sp).Blk}
    (h : AC.ToFGAt tr.projAC y i ℓ C) : OnOriginChainWithin tr H C b := by
  let t := min (tr.time i) b
  have ht : 0 ≤ t := le_min (facts.run.time_nonneg i) hb
  have htb : t ≤ b := min_le_right _ _
  have hit : ∀ k < i, tr.time k ≤ t := fun k hk =>
    le_min (facts.run.time_mono hk.le) (hi k hk)
  have hyt : y ∈ H t := facts.run.antitone (min_le_left _ _) hy
  obtain ⟨hc, _, hC⟩ := h
  have hfr := frame_of_projAC_at facts.run hy hc
  have hΦ : FrameOK ℓ.frame := hfr ▸ facts.store.frameOK y i t ht htb hit hyt
  have hsub : ℓ.frame.tree ⊆ tr.HonestBlocksAt H := by
    rw [hfr]
    exact fun _ h => ⟨y, i, t, ht, hit, hyt, h.1⟩
  rw [projAC_state_at facts.run hy] at hC
  obtain ⟨hCv, hs⟩ := AC.toFG_source_below_lock_or_finalized hΦ hC
  rcases hs with ⟨a, ha, hCa⟩ | ⟨_, D, _, hdeep⟩
  · obtain ⟨l, hl, B, hB, hBr, _, rfl⟩ := AC.mem_liveLockBlocks hΦ ha
    have hva := (AC.viableAncestor_anc hΦ hB).2
    have good := RecordLocks.good_iff.1
      (held_good_state facts.run facts.coherent facts.store ht htb hit hyt)
    obtain ⟨L, hL, hLr, C', hC', hLC'⟩ := RecordLocks.lockOK_iff.1 (good.2 l hl)
    obtain rfl : B = L := facts.coherent.1 (hsub hB) ⟨y, i, t, ht, hit, hyt, hL⟩
      (hBr.trans hLr.symm)
    exact onOriginChainWithin_iff.2 (Or.inr ⟨C', l.slot,
      (originBefore_of_upTo facts.run hC').within (fun k hk => hi k hk),
      ((hCa.mono hsub).trans (hva.mono hsub)).trans
        (hLC'.mono (RunTrace.honestBlocks_upTo_subset facts.run.time_mono ht))⟩)
  · obtain rfl : C = ℓ.frame.F := Anc.antisymm hΦ.coherent hdeep.2.1 hCv.2.1
    rw [hfr]
    exact (held_caches_on_chain facts ht htb hit hyt).1

/-- Bounded source geometry names an actual entry in the source's held
store, rather than an unbounded static honest-source witness. -/
theorem held_source_entry (facts : Facts law labels b proposer dg H tr ini)
    {x : Fin sp.n} {k : Nat} {u : Time} (hu : 0 ≤ u) (hub : u ≤ b)
    (hk : ∀ q < k, tr.time q ≤ u) (hx : x ∈ H u)
    {D E : (goldilocksNode sp).Blk} (hD : D ∈ (tr.state x k).fg.tree)
    (hE : E ∈ tr.HonestBlocksAt H)
    (hr : E.root = ((tr.state x k).fg.σ D.root).Th) :
    E ∈ (tr.state x k).fg.tree ∧ (tr.state x k).fg.Anc E D ∧
      ((tr.state x k).fg.σ E.root).h = ((tr.state x k).fg.σ D.root).h ∧
      ((tr.state x k).fg.σ E.root).Th = E.root := by
  obtain ⟨⟨E', hE', hr', hED, hh, hT⟩, _⟩ :=
    facts.store.entry x k u hu hub hk hx D hD
  obtain rfl : E' = E := facts.coherent.1 ⟨x, k, u, hu, hk, hx, hE'⟩ hE
    (hr'.trans hr.symm)
  exact ⟨hE', hED, hh, hT.trans hr.symm⟩

/-- A signed row retains its actual bounded source store and named entry.
The source is genesis or below an origin preceding the signing cut. -/
theorem signed_source_entry (facts : Facts law labels b proposer dg H tr ini)
    {x : Fin sp.n} {k : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hk : tr.time k ≤ t) (hx : x ∈ H t) {a : FG.Att sp.n} (ha : tr.SignAt x k a) :
    ∃ D E, D ∈ (tr.state x k).fg.tree ∧ E ∈ (tr.state x k).fg.tree ∧
      E.root = a.T ∧ (tr.state x k).fg.Anc E D ∧
      ((tr.state x k).fg.σ E.root).h = ((tr.state x k).fg.σ D.root).h ∧
      ((tr.state x k).fg.σ E.root).Th = E.root ∧
      ((tr.state x k).fg.σ D.root).Th = a.T ∧
      (D.root = sp.genesisRoot ∨
        ∃ C s, OriginBefore tr H C s k ∧ Anc (tr.HonestBlocksAt H) D C) := by
  have _ht := ht
  exact Historical.signed_source_entry facts.historical (hk.trans htb)
    (facts.run.antitone hk hx) ha

/-- Every actual honest held row retains the signer's source store, target
and an origin preceding the reader's cut. -/
theorem held_row_source (facts : Facts law labels b proposer dg H tr ini)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ q < i, tr.time q ≤ t) (hy : y ∈ H t)
    {X : (goldilocksNode sp).Blk} (hX : X ∈ (tr.state y i).fg.tree)
    {a : FG.Att sp.n} (ha : a ∈ X.fgPayload) (hav : a.val ∈ H t) :
    ∃ k < i, ∃ D E, D ∈ (tr.state a.val k).fg.tree ∧ E ∈ (tr.state a.val k).fg.tree ∧
      E.root = a.T ∧ (tr.state a.val k).fg.Anc E D ∧
      ((tr.state a.val k).fg.σ E.root).h = ((tr.state a.val k).fg.σ D.root).h ∧
      ((tr.state a.val k).fg.σ E.root).Th = E.root ∧
      ((tr.state a.val k).fg.σ D.root).Th = a.T ∧
      (D.root = sp.genesisRoot ∨
        ∃ C s, OriginBefore tr H C s i ∧ Anc (tr.HonestBlocksAt H) D C) := by
  obtain ⟨k, hki, hs⟩ := Generic.held_att_signed_at_with facts.run.toLocalRun ht hi hy
    ⟨X, hX, ha⟩ hav
  obtain ⟨D, E, hD, hE, hr, hED, hh, hT, hDT, ho⟩ :=
    signed_source_entry facts ht htb (hi k hki) hav hs
  refine ⟨k, hki, D, E, hD, hE, hr, hED, hh, hT, hDT, ho.imp_right ?_⟩
  rintro ⟨C, s, hC, hDC⟩
  obtain ⟨z, q, CV, hqk, hz, hO⟩ := originBefore_iff.1 hC
  exact ⟨C, s, originBefore_iff.2 ⟨z, q, CV, hqk.trans hki, hz, hO⟩, hDC⟩

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
