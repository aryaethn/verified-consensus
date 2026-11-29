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

/-- **An optimistic selection's seats**, at the check of a node honest then: three quarters of the
committee size are optimistic voters of the selection, all members of the slot-`s` committee
(P), released by the checker while honest; an optimistic voter honest at the check has its one
slot-`s` vote there. -/
private theorem optimistic_side_at
    {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {K : AC.CommitteeDict sp.n} (hP : AC.CommitteePAt K tr.projAC H)
    {X : Fin sp.n} {k s : Nat} (hX : X ∈ H (tr.time k))
    {D : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hfl : AC.OptimisticLockAt tr.projAC X k s D CV) :
    ∃ (ℓ : ACLabel (goldilocksNode sp)) (A : AC.ACState sp.n),
      ℓ.frame.tree ⊆ tr.HonestBlocksAt H ∧
      3 * sp.committeeSize ≤ 4 * (AC.optimisticVoters sp A ℓ.frame s D).ncard ∧
      AC.optimisticVoters sp A ℓ.frame s D ⊆ K.committee s ∧
      AC.optimisticVoters sp A ℓ.frame s D ⊆
        AC.Growing.Relayed tr.projAC H (tr.HonestBlocksAt H) X s D ∧
      ∀ v ∈ A.pool s, v.val ∈ H (tr.time k) →
        v.slot = s ∧ ∃ j ≤ k, ∃ e, HVoteAt tr H v.val j e ∧ e.msg = v := by
  have hac := goldilocks_ac_projection_from hrun hnc
  obtain ⟨ℓ, A, hpt, hU, h34, hfwd⟩ := AC.Growing.optimistic_seats hac hX hfl
  have hp := (AC.upTo_optimisticPoint hrun.time_mono).2 ⟨le_rfl, hpt⟩
  have hPk := AC.CommitteePAt.upTo hrun.time_mono hrun.antitone hP (tr.time k)
  refine ⟨ℓ, A, hU, h34, fun _ ⟨v, hv, hvu, _⟩ => hvu ▸ hPk.2 X hX k ℓ A hp s v hv,
    hfwd, fun v hv hvH => ?_⟩
  obtain ⟨hvs, j, hj, e, hve, rfl⟩ :=
    AC.optimisticPoint_pool_voteU (hac.upTo (hrun.time_nonneg k)).toU hX hp hv hvH
  obtain ⟨hjd, hve⟩ := AC.upTo_voteAt.mp hve
  exact ⟨hvs, j, hj, e, hVoteAt_iff.2 ⟨hrun.antitone hjd hvH, hve⟩, rfl⟩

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
    by_contra hncp
    set d := max (tr.time i) (tr.time i')
    obtain ⟨ht0, ht2⟩ := optimistic_time_at hrun hO
    obtain ⟨-, ht2'⟩ := optimistic_time_at hrun hO'
    have hf := hBK.twoK s d hs₀ (ht0.trans (le_max_left _ _)) (max_le hi hi')
      (max_le ht2.le ht2'.le)
    rw [hKB.hsize s] at hf
    obtain ⟨ℓ, A, hΦU, h34, hOK, -, hpool⟩ := optimistic_side_at hrun hnc hKB.hP hX hO
    obtain ⟨ℓ', A', hΦU', h34', hOK', -, hpool'⟩ := optimistic_side_at hrun hnc hKB.hP hX' hO'
    have hI := Set.ncard_inter_add_ncard_union (AC.optimisticVoters sp A ℓ.frame s C)
      (AC.optimisticVoters sp A' ℓ'.frame s C')
    have := Set.ncard_le_ncard (Set.union_subset hOK hOK')
    rw [hKB.hsize s] at this
    obtain ⟨u, ⟨hu, hu'⟩, huH⟩ :=
      Set.exists_mem_notMem_of_ncard_lt_ncard (s := K.committee s ∩ (H d)ᶜ)
        (t := AC.optimisticVoters sp A ℓ.frame s C ∩ AC.optimisticVoters sp A' ℓ'.frame s C')
        (by omega)
    have huH : u ∈ H d := by_contra fun h => huH ⟨hOK hu, h⟩
    obtain ⟨v, hv, rfl, R, hR, hRr, hBR⟩ := hu
    obtain ⟨v', hv', hv'u, R', hR', hR'r, hBR'⟩ := hu'
    obtain ⟨hvs, j₁, -, e₁, he₁, rfl⟩ :=
      hpool v hv (hrun.antitone (le_max_left _ _) huH)
    obtain ⟨hv's, j₂, -, e₂, he₂, rfl⟩ :=
      hpool' v' hv' (hv'u ▸ hrun.antitone (le_max_right _ _) huH)
    rw [hv'u] at he₂
    obtain ⟨-, rfl⟩ := one_vote_per_slot_at hrun hnc he₁ he₂ (hvs.trans hv's.symm)
    obtain rfl : R = R' := hU.1 (hΦU hR) (hΦU' hR') (hRr.trans hR'r.symm)
    exact hncp (Anc.total hU (Anc.mono hΦU hBR) (Anc.mono hΦU' hBR'))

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
