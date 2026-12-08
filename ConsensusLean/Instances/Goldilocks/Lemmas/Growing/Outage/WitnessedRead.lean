module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Sources
public import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Witnessed.Frame
public import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Witnessed.Embed
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local

public section

/-! # Outage under growing faults: OB-F and (VA) through the witnessed frame argument

The stores of the outage run read as witnessed stores (`KStore.ofStore`, `K = Σ.T`) at a read
time `t` (`witnessedRead_by`: honesty and the fault bound at `t`, cuts `≤ n` with every cut before
`n` at a time `≤ t`, `U = tr.HonestBlocksAt H`), and the rows sourced with their signing records
(`rows_sourced_signed_by`). From them:

* **OB-F** (`caches_compatible_witnessed_by`): `Σ.F` and `Σ.J` of a reader are compatible with a
  block compatible with every FG source before `n` (`KStore.caches_compatible_of_rows`: the
  justification quorum's target rows, not the crossing rows);
* **(VA)** (`held_candidate_witnessed_by`): a block of the reader's frame below such a block is a
  viable-ancestor candidate (`KStore.held_candidate_of_rows_below`: the top frame through `Σ.J`,
  a wider frame through the named block of the honest crossing row at `h_max − 1`).

With Stage A's `K` in the trace, `ofStore` becomes the trace's store and the `occurrence` field of
`WitnessedRead` is Stage A's bridge; the rest reads only trees. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- **The universe bridge at a read time.** The stores of the run at cuts `≤ n`, every cut before
`n` at a time `≤ t`, read as witnessed stores, with honesty at `t` and `U = tr.HonestBlocksAt H`;
every `K` is a tree, so `occurrence` is the coherence of `U`. -/
theorem witnessedRead_by (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {n : Nat} {t : Time} (ht0 : 0 ≤ t) (ht : ∀ k < n, tr.time k ≤ t) :
    KStore.WitnessedRead (goldilocksNode sp).genesisPayload
      (fun x k => KStore.ofStore (tr.state x k).fg) (H t) n (tr.HonestBlocksAt H) := by
  have hU := honestBlocksAt_coherent hrun hnc
  have hsub : ∀ x ∈ H t, ∀ k ≤ n,
      (KStore.ofStore (tr.state x k).fg).tree ⊆ tr.HonestBlocksAt H :=
    fun x hx k hk B hB => ⟨x, k, t, ht0, fun k' hk' => ht k' (by omega), hx, hB⟩
  have hK : KStore.HonestKept (fun x k => KStore.ofStore (tr.state x k).fg) (H t) n ⊆
      tr.HonestBlocksAt H := by
    intro B hB
    obtain ⟨x, hx, k, hk, hBK⟩ := KStore.mem_honestKept.1 hB
    rw [KStore.ofStore_keptSet] at hBK
    exact hsub x hx k hk hBK
  refine ⟨fun x hx k hk => KStore.wReachable_ofStore
      (Healing.Growing.fg_reachable_at hrun ht0 (fun k' hk' => ht k' (by omega)) hx),
    hsub, hU, fun B hB => (honestAt_genesis_anc hrun hB).2, fun B hB C hC he => ?_⟩
  exact hU.1 (hB.elim id fun h => hK h) (hC.elim id fun h => hK h) he

/-- The rows of a reader's tree, sourced with their signing records by blocks compatible with
`B`, as the witnessed source premise. -/
private theorem rows_sourced_witnessed_by
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {B : AC.Blk sp.n (List (FG.Att sp.n))} {n : Nat}
    (hsrc : ∀ x k, k < n → x ∈ H (tr.time k) → ∀ ℓ C, AC.ToFGAt tr.projAC x k ℓ C →
      Compatible (tr.HonestBlocksAt H) C B)
    {y : Fin sp.n} {t : Time} (ht0 : 0 ≤ t) (ht : ∀ k < n, tr.time k ≤ t) (hy : y ∈ H t) :
    KStore.HonestRowsSourcedW (fun x k => KStore.ofStore (tr.state x k).fg) (H t) n
      (fun D => Compatible (tr.HonestBlocksAt H) D B) y n := by
  refine KStore.honestRowsSourcedW_iff.2 fun X hX a ha hav => ?_
  obtain ⟨src, hc, k, hk, hst, hT, hh⟩ :=
    rows_sourced_signed_by hrun hnc hsrc ht0 ht hy X hX a ha hav
  exact ⟨src, hc, KStore.rowSource_iff.2 ⟨k, hk.le, hst, hT, hh⟩⟩

/-- **OB-F at a read time, through the witnessed frame argument**: at a cut `n` of a node honest
at a time `t ≥ 0` after every cut before `n`, with `2 f_t < n`, and every FG source before `n` (of
a node honest at its cut) compatible with a block `B` held while honest, `Σ.F` and `Σ.J` are
compatible with `B`. -/
theorem caches_compatible_witnessed_by
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {y : Fin sp.n} {n : Nat} {t : Time} (ht0 : 0 ≤ t)
    (ht : ∀ k < n, tr.time k ≤ t) (hy : y ∈ H t) (hf : 2 * (H t)ᶜ.ncard < sp.n)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hBU : B ∈ tr.HonestBlocksAt H)
    (hsrc : ∀ x k, k < n → x ∈ H (tr.time k) → ∀ ℓ C, AC.ToFGAt tr.projAC x k ℓ C →
      Compatible (tr.HonestBlocksAt H) C B) :
    Compatible (tr.HonestBlocksAt H) (tr.state y n).fg.F B ∧
      Compatible (tr.HonestBlocksAt H) (tr.state y n).fg.J B :=
  KStore.caches_compatible_of_rows (witnessedRead_by hrun hnc ht0 ht) hf hy le_rfl
    (rows_sourced_witnessed_by hrun hnc hsrc ht0 ht hy) (fun _ h => h) hBU

/-- **(VA) at a read time, through the witnessed frame argument**: at a cut `n` of a node honest
at a time `t ≥ 0` after every cut before `n`, with `2 f_t < n`, and every FG source before `n`
compatible with `P`, a block of the frame below `P` is below `fc_root` or in the full viable
tree. -/
theorem held_candidate_witnessed_by
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {y : Fin sp.n} {n : Nat} {t : Time} (ht0 : 0 ≤ t)
    (ht : ∀ k < n, tr.time k ≤ t) (hy : y ∈ H t) (hf : 2 * (H t)ᶜ.ncard < sp.n)
    {P B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hsrc : ∀ x k, k < n → x ∈ H (tr.time k) → ∀ ℓ C, AC.ToFGAt tr.projAC x k ℓ C →
      Compatible (tr.HonestBlocksAt H) C P)
    (hBP : Anc (tr.HonestBlocksAt H) B P) (hBt : B ∈ (Node.frame (tr.state y n)).tree) :
    (Node.frame (tr.state y n)).Anc B (Node.frame (tr.state y n)).F ∨
      B ∈ (Node.frame (tr.state y n)).viableTree (Node.frame (tr.state y n)).tree :=
  KStore.held_candidate_of_rows_below (witnessedRead_by hrun hnc ht0 ht) hf hy le_rfl
    (rows_sourced_witnessed_by hrun hnc hsrc ht0 ht hy) (fun _ h => h) hBP hBt

end Consensus.Goldilocks.Compose.Growing

end
