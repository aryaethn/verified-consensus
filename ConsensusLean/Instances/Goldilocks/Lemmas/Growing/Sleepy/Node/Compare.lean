module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.CompatibleSides
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Batch
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Carry
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Timing
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.WriterCompatible
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.OriginSupport

public section

/-! # Goldilocks under `Sleepy` with growing faults: origins of one label, and `P_{s+1}`

The growing-fault forms of the comparison part of `Compose/Sleepy/Compare`. Two origins of one
label `s` within `b` are compatible (`same_label_compatible_at`), each side read at its own cut:

* **result / result, result / optimistic** (relay only): a writer of a result honest at its
  update (`t_s + 6Δ`) counts more than half of its pool's voters, without equivocation, for its
  result; every vote the other writer released while honest (in `[t_s, t_s + 2Δ)`) reaches it,
  so the other side's validators are voters there and none counts for an incompatible result;
* **optimistic / optimistic**: the optimistic voters of each check number at least three quarters
  of the committee size (`3 · committeeSize ≤ 4 · |optimisticVoters|`) and are members of the
  slot-`s` committee `K s` (P), so the two sets share at least half of `K s`; fewer than half of
  `K s` are compromised by the later check `d` (`2 · |K s ∩ (H d)ᶜ| < |K s|`), so they share a
  validator honest at `d`, whose one slot-`s` vote is in both pools.

`origins_below_succ_at`: `P_s` and `V_s` up to `b` give `P_{s+1}` up to `b` over the healed
family, through the honest supporter of a member's origin (`honest_supporter_at`), for a label `s`
whose slot count and service are available. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}

/-- **A result and an optimistic selection of one label are compatible** (relay only), the writer
honest at its update within `b`, the checker honest at its check. -/
theorem result_optimistic_compatible_at
    {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b) {s : Nat}
    (ha : a ≤ sp.ts s)
    {X x : Fin sp.n} {i i' : Nat} (hX : X ∈ H (tr.time i)) (hib : tr.time i ≤ b)
    (hx : x ∈ H (tr.time i')) {C C' : AC.Blk sp.n (List (FG.Att sp.n))}
    {CV CV' : Set (Vote sp.n)} (hR : AC.ResultAt tr.projAC X i s C CV)
    (hO : AC.OptimisticLockAt tr.projAC x i' s C' CV') :
    Compatible (tr.HonestBlocksAt H) C C' := by
  by_contra hncp
  have hac := goldilocks_ac_projection_from hrun hnc
  obtain ⟨ℓ, S, hc, ht, hrs, hmaj, -, hS⟩ := AC.Growing.result_side hac hX hR
  obtain ⟨ℓo, Ao, -, -, h34, hT⟩ := AC.Growing.optimistic_seats hac hx hO
  have hsvc : AC.Growing.ServiceWindowBefore H (tr.HonestBlocksAt H) a b tr.projAC :=
    ⟨hsync.message, hsync.acRelay⟩
  have := AC.Growing.relayed_against_window hac.localRun hsvc ha hX hc ht hib hrs hS hT
    fun h => hncp (Or.symm h)
  have := Set.ncard_le_ncard (s := AC.voters {v | v ∈ (tr.projAC.state X i).pool s})
    (t := K.committee s) fun _ ⟨v, hv, hvu⟩ => hvu ▸
      hKB.hP.1 _ X hX i (fun k hk => hrun.time_mono hk.le) s v hv
  rw [hKB.hsize s] at this
  omega

/-- **Two origins within `b` of one label `s ≥ σ₀` are compatible** (RR, RO, OO), each read at its
own cut; the shared validator of two optimistic selections is honest at the later check. -/
theorem same_label_compatible_at
    {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b) {σ₀ : Nat}
    (hBK : CommitteeBoundsFrom tr H K σ₀ b) {C C' : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat}
    (hs₀ : σ₀ ≤ s) (ha : a ≤ sp.ts s) (hC : OriginWithin tr H C s b)
    (hC' : OriginWithin tr H C' s b) :
    Compatible (tr.HonestBlocksAt H) C C' := by
  have hU := honestBlocksAt_coherent hrun hnc
  obtain ⟨X, i, CV, hX, hi, hR | hO⟩ := originWithin_iff.1 hC <;>
    obtain ⟨X', i', CV', hX', hi', hR' | hO'⟩ := originWithin_iff.1 hC'
  · -- RR: each side's counted validators reach the other writer, where none supports it
    by_contra hncp
    have hac := goldilocks_ac_projection_from hrun hnc
    obtain ⟨ℓ, S, hc, ht, hrs, hmaj, hSF, hS⟩ := AC.Growing.result_side hac hX hR
    obtain ⟨ℓ', S', hc', ht', hrs', hmaj', hSF', hS'⟩ := AC.Growing.result_side hac hX' hR'
    have hsvc : AC.Growing.ServiceWindowBefore H (tr.HonestBlocksAt H) a b tr.projAC :=
      ⟨hsync.message, hsync.acRelay⟩
    have h1 := AC.Growing.relayed_against_window hac.localRun hsvc ha hX hc ht hi hrs hS hSF'
      fun h => hncp (Or.symm h)
    have h2 := AC.Growing.relayed_against_window hac.localRun hsvc ha hX' hc' ht' hi' hrs'
      hS' hSF hncp
    omega
  · exact result_optimistic_compatible_at hrun hnc hKB hsync ha hX hi hX' hR hO'
  · exact Or.symm (result_optimistic_compatible_at hrun hnc hKB hsync ha hX' hi' hX hR' hO)
  · -- OO: a validator honest at the later check is in both voter sets, with one slot-`s` vote
    set d := max (tr.time i) (tr.time i')
    obtain ⟨ht0, ht2⟩ := optimistic_time_at hrun hO
    obtain ⟨-, ht2'⟩ := optimistic_time_at hrun hO'
    have hf := hBK.twoK s d hs₀ (ht0.trans (le_max_left _ _)) (max_le hi hi')
      (max_le ht2.le ht2'.le)
    rw [hKB.hsize s] at hf
    exact SleepyKernel.optimistic_sources_compatible_at
      (goldilocks_ac_projection_from hrun hnc) hKB.hP hKB.hsize hX hX' hf hO hO'

/-- Two blocks below the head of one vote are compatible. -/
private theorem compatible_of_voteExtends (hU : Coherent (tr.HonestBlocksAt H)) {v : Vote sp.n}
    {C C' : AC.Blk sp.n (List (FG.Att sp.n))} (h : AC.VoteExtends (tr.HonestBlocksAt H) v C)
    (h' : AC.VoteExtends (tr.HonestBlocksAt H) v C') :
    Compatible (tr.HonestBlocksAt H) C C' := by
  obtain ⟨Hd, hHd, hHdr, hC⟩ := h
  obtain ⟨Hd', hHd', hHd'r, hC'⟩ := h'
  obtain rfl : Hd = Hd' := hU.1 hHd hHd' (hHdr.trans hHd'r.symm)
  exact Anc.total hU hC hC'

/-- **Extending the healed frontier up to `b`**: `P_s` and `V_s` up to `b` give `P_{s+1}` up to
`b`, for a label `s` whose slot count and service are available (`σ₀ ≤ s`, `a ≤ t_s`). Each member
of label `s` is below an origin of its label (`HealedOrigin.below_origin`); a member of label
`s` and one of a label `j < s` are both below the head of that origin's honest supporter
(`honest_supporter_at`, then `V_s`); members of label `s` compare through their origins
(`same_label_compatible_at`). -/
theorem origins_below_succ_at
    {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : NoCollRun dg tr)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b) {σ₀ : Nat}
    (hBK : CommitteeBoundsFrom tr H K σ₀ b) {g : Time} {rL rO s : Nat} (hs : σ₀ ≤ s)
    (ha : a ≤ sp.ts s)
    (hP : HealedOriginsBelow tr H g rL rO s b) (hV : HealedVotesBelow tr H g rL rO s b) :
    HealedOriginsBelow tr H g rL rO (s + 1) b := by
  have hU := honestBlocksAt_coherent hrun hnc
  rw [healedOriginsBelow_iff] at hP ⊢
  have hnew : ∀ C C' j, j < s → HealedOrigin tr H g rL rO C s b →
      HealedOrigin tr H g rL rO C' j b → Compatible (tr.HonestBlocksAt H) C C' := by
    intro C C' j hj hC hC'
    obtain ⟨O, hO, hCO⟩ := hC.below_origin hrun hnc
    obtain ⟨x, i, e, hv, hib, hes, hext⟩ := honest_supporter_at hrun hnc hKB hsync hBK hs ha hO
    exact compatible_of_voteExtends hU (voteExtends_of_anc hext hCO)
      (healedVotesBelow_iff.1 hV C' j hC' x i e hv hib (by omega) (by omega))
  intro C j C' j' hj hj' hC hC'
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl <;>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
  · exact hP C j C' j' hj hj' hC hC'
  · exact Or.symm (hnew C' C j hj hC' hC)
  · exact hnew C C' j' hj' hC hC'
  · obtain ⟨O, hO, hCO⟩ := hC.below_origin hrun hnc
    obtain ⟨O', hO', hC'O'⟩ := hC'.below_origin hrun hnc
    exact compatible_of_anc_both hU hCO hC'O'
      (same_label_compatible_at hrun hnc hKB hsync hBK hs ha hO hO')

end Consensus.Goldilocks.Compose.Growing

end
