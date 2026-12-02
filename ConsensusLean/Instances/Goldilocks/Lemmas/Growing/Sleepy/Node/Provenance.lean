module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.LiftFrame
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Chain
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Run
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries

public section

/-! # Goldilocks under `Sleepy` with growing faults: provenance of records, sources, rows, caches

The growing-fault forms of the provenance part of S1 (`Compose/Sleepy/Provenance`), each the
static lemma on the prefix through one time:

* `record_origin_at` (state read at `t`, the node honest at `t`): the record names a block of the
  node's tree that is genesis or an origin within `b ≥ t`;
* `source_on_chain_at` (the node honest at its cut, `2 f_b < n`): every FG source is on the chain
  of the origins within `b`, tracing a finalized fallback through strictly earlier signed rows;
* `caches_on_chain_at` (state read at `t`, the node honest at `t`, `2 f_t < n`): `Σ.F` and `Σ.J`
  are on the chain of the origins within `b ≥ t`. The quorum count is charged at the reading time
  `t`: a target quorum has a member honest at `t` (`f_t < n/2 < q`), whose attestation, signed
  before `t`, is honest. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}

/-- A block on the chain of the origins (within `b'`) of the prefix through `d` is on the chain of
the origins within `b'` of the run. -/
private theorem onOriginChainWithin_of_upTo {ini}
    (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    {d b' : Time}
    (hd : 0 ≤ d) {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (h : Compose.OnOriginChainWithin (tr.upTo d) (H d) B b') : OnOriginChainWithin tr H B b' := by
  rcases Compose.onOriginChainWithin_iff.1 h with hg | ⟨C, s, hC, hBC⟩
  · exact onOriginChainWithin_iff.2 (Or.inl hg)
  · exact onOriginChainWithin_iff.2
      (Or.inr ⟨C, s, originWithin_of_upTo hrun hC, hBC.mono (upTo_subset hrun hd)⟩)

/-- **The record names genesis or an origin**: the state of `y` before cut `i`, read at a time
`t ∈ [0, b]` at or after every earlier cut, with `y` honest at `t`. -/
theorem record_origin_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    {y : Fin sp.n} {i : Nat} {t b : Time} (ht0 : 0 ≤ t) (hi : ∀ k < i, tr.time k ≤ t)
    (htb : t ≤ b) (hy : y ∈ H t) :
    ∃ C ∈ (tr.state y i).fg.tree, C.root = (tr.state y i).ac.latestConfirmed ∧
      (C.root = sp.genesisRoot ∨ ∃ s, OriginWithin tr H C s b) := by
  have hst := Trace.upTo_state tr y hi
  obtain ⟨C, hC, hCr, h⟩ := Compose.record_origin_before (hrun.upTo ht0) (hnc.upTo _) hy i
  rw [hst] at hC hCr
  refine ⟨C, hC, hCr, h.imp_right fun ⟨s, hs⟩ => ⟨s, ?_⟩⟩
  exact (originBefore_of_upTo hrun hs).within fun k hk => (hi k hk).trans htb

/-- **Every FG source is on the chain of the origins within `b`**, for a node honest at its cut,
whose earlier cuts are at times `≤ b`. -/
theorem source_on_chain_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    {y : Fin sp.n} {i : Nat} {b : Time} (hf : 2 * (H b)ᶜ.ncard < sp.n) (hb : 0 ≤ b)
    (hy : y ∈ H (tr.time i)) (hi : ∀ k < i, tr.time k ≤ b)
    {ℓ : ACLabel (goldilocksNode sp)} {C : AC.Blk sp.n (List (FG.Att sp.n))}
    (h : AC.ToFGAt tr.projAC y i ℓ C) : OnOriginChainWithin tr H C b := by
  let d := min (tr.time i) b
  have hd : 0 ≤ d := le_min (hrun.time_nonneg i) hb
  have hdi : d ≤ tr.time i := min_le_left _ _
  have hid : ∀ k < i, tr.time k ≤ d := fun k hk =>
    le_min (hrun.time_mono hk.le) (hi k hk)
  have hfd : 2 * (H d)ᶜ.ncard < sp.n := by
    have hn : (H d)ᶜ.ncard ≤ (H b)ᶜ.ncard := Set.ncard_le_ncard
      (Set.compl_subset_compl.mpr (hrun.antitone (min_le_right _ _))) (Set.toFinite _)
    omega
  obtain ⟨hc, hcall, hC⟩ := h
  obtain ⟨hΦ, hΦU⟩ := frameIn_at hrun hnc hy hc
  rw [projAC_state_at hrun hy] at hC
  obtain ⟨hCv, hs⟩ := AC.toFG_source_below_lock_or_finalized hΦ hC
  rcases hs with ⟨a, ha, hCa⟩ | ⟨-, D, -, hdeep⟩
  · obtain ⟨l₀, hl₀, B, hB, hBr, -, rfl⟩ := AC.mem_liveLockBlocks hΦ ha
    have hva := (AC.viableAncestor_anc hΦ hB).2
    obtain ⟨L, hL, hLr, C', hC', hLC'⟩ := lock_write_at hrun hnc hd hid
      (hrun.antitone hdi hy) l₀ hl₀
    obtain rfl : B = L := (honestBlocksAt_coherent hrun hnc).1 (hΦU hB)
      ⟨y, i, d, hd, hid, hrun.antitone hdi hy, hL⟩ (hBr.trans hLr.symm)
    obtain ⟨E, hE, hC'E⟩ := hC'.below_origin hrun hnc
    exact onOriginChainWithin_iff.2 (Or.inr ⟨E, l₀.slot, hE.mono (min_le_right _ _),
      ((hCa.mono hΦU).trans (hva.mono hΦU)).trans (hLC'.trans hC'E)⟩)
  · obtain rfl : C = ℓ.frame.F := Anc.antisymm hΦ.coherent hdeep.2.1 hCv.2.1
    rw [(hrun.cutLaw y i _ (projAC_callAt.mp hc) hy).1]
    have hcache := Compose.caches_on_chain_of_two (hrun.upTo hd) (hnc.upTo _) hfd
      (hrun.antitone hdi hy) (b := b) hi
    rw [Trace.upTo_state tr y hid] at hcache
    exact onOriginChainWithin_of_upTo hrun hd hcache.1

/-- **`Σ.F` and `Σ.J` are on the chain of the origins within `b`**: the state of `y` before cut
`i`, read at `t ∈ [0, b]` at or after every earlier cut, with `y` honest at `t` and `2 f_t < n`
(a target quorum has a member honest at `t`, Lemma Q at the reading time). -/
theorem caches_on_chain_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    {y : Fin sp.n} {i : Nat} {t b : Time} (ht0 : 0 ≤ t) (hi : ∀ k < i, tr.time k ≤ t)
    (htb : t ≤ b) (hy : y ∈ H t) (hf : 2 * (H t)ᶜ.ncard < sp.n) :
    OnOriginChainWithin tr H (tr.state y i).fg.F b ∧
      OnOriginChainWithin tr H (tr.state y i).fg.J b := by
  have hst := Trace.upTo_state tr y hi
  have h := Compose.caches_on_chain_of_two (hrun.upTo ht0) (hnc.upTo _) hf hy (b := t) hi
  rw [hst] at h
  have hmono : ∀ {B}, OnOriginChainWithin tr H B t → OnOriginChainWithin tr H B b := by
    intro B hB
    rcases onOriginChainWithin_iff.1 hB with hg | ⟨C, s, hC, hBC⟩
    · exact onOriginChainWithin_iff.2 (Or.inl hg)
    · exact onOriginChainWithin_iff.2 (Or.inr ⟨C, s, hC.mono htb, hBC⟩)
  exact ⟨hmono (onOriginChainWithin_of_upTo hrun ht0 h.1),
    hmono (onOriginChainWithin_of_upTo hrun ht0 h.2)⟩

end Consensus.Goldilocks.Compose.Growing

end
