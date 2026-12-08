module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Service.Adopt
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Later
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Adopt
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockGeometry
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Committee

public section

/-! # Goldilocks under `Sleepy` with growing faults: a later update adopts the proposal

The growing-fault form of `Compose/Service/Later`: after the update of any slot `s' ≥ s` (at
`d = t_{s'} + 6Δ`) of a node honest then, through `b`, its record names a block extending the
proposal `P` of slot `s` (by a proposer honest at `t_s + Δ`), or its `Σ.F` extends `P`.

* `update_of_awake_joined_at`: a validator honest, awake and joined at `t_s + 6Δ` runs the update
  of slot `s` there;
* `update_adopts_origin_at` (`s' > s`, `P` an origin of label `s`): the slot-`s'` voters still
  honest at `d` extend `P` (S2), are held and resolved at the update, and outnumber the validators
  compromised by `d` (the slot count at `d`, the double-count channel), so the result extends `P`;
* `later_update_adopts_gt_at`: `P` is an origin, the result of the update of slot `s` of a node
  honest, awake and joined at `t_s + 6Δ = t_{s+1} + 2Δ` (the `2Δ` slot-point count,
  `SleepyBoundsFrom.late`);
* `later_update_adopts_at`: both cases. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}

/-- **A validator honest, awake and joined at `t_s + 6Δ` runs the update of slot `s` there** (the
static `update_of_awake_joined` on the prefix through `t_s + 6Δ`). -/
theorem update_of_awake_joined_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    {x : Fin sp.n}
    {s : Nat} (hx : x ∈ H (sp.ts s + 6 * sp.Δ)) (hw : tr.awake x (sp.ts s + 6 * sp.Δ))
    (hj : tr.JoinedAt x (sp.ts s + 6 * sp.Δ)) :
    ∃ k ℓ, AC.UpdateAt tr.projAC x k s ℓ := by
  have hd : (0 : Time) ≤ sp.ts s + 6 * sp.Δ := by
    have := ts_natCast_nonneg (sp := sp) s
    linarith [sp.toParams.hΔ]
  obtain ⟨k, ℓ, hu⟩ := Compose.update_of_awake_joined (hrun.upTo hd) hx ⟨hw, le_rfl⟩
    (joinedAt_upTo hj)
  rw [RunTrace.upTo_projAC] at hu
  exact ⟨k, ℓ, ((AC.upTo_updateAt hrun.time_mono).1 hu).2⟩

/-- **A later update adopts a block `P` extended by its slot's honest votes** (`s' > slot P`),
under the service from `a ≤ t_{s'}` with its catch-up before `a + κ ≤ t_{s'} + 2Δ` and the counts
from `σ₀ ≤ s'`, charged at the update's cut `d = t_{s'} + 6Δ`: given that `P` is compatible with
`Σ.F`, that every honest slot-`s'` vote extends `P`, and that no result of the update is vetoed:
after the update, `Σ.F` extends `P`, or the record names a block of the update's frame extending
`P`. When `P ⪯ Σ.F`, the first disjunct holds; otherwise the slot-`s'` voters still honest at `d`
have votes extending `P`, held and resolved at the update, so `P` is in the frame with a strict
majority, the deepest majority block above `Σ.F` extends it, and the record moves to it or keeps a
deeper one. -/
theorem update_adopts_extended_from {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b) {σ₀ : Nat}
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K σ₀ b) {P : AC.Blk sp.n (List (FG.Att sp.n))}
    {y : Fin sp.n} {k₀ s' : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} (hy : y ∈ H (tr.time k₀))
    (hu : AC.UpdateAt tr.projAC y k₀ s' ℓ) (hb : tr.time k₀ ≤ b) (hσ₀ : σ₀ ≤ s')
    (ha : a ≤ sp.ts s') (hκ : a + κ ≤ sp.ts s' + 2 * sp.Δ)
    (hFc : Compatible (tr.HonestBlocksAt H) P (tr.state y k₀).fg.F)
    (hext : ∀ x j e, HVoteAt tr H x j e → e.msg.slot = s' →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg P)
    (hnv : ∀ C, AC.getConfirmation sp (tr.state y k₀).ac ℓ.frame s' = some C →
      ¬ AC.conflictsWithLock sp (tr.state y k₀).ac.locks ℓ.frame (tr.time k₀) C) :
    Anc (tr.HonestBlocksAt H) P (tr.state y (k₀ + 1)).fg.F ∨
      ∃ E ∈ ℓ.frame.tree, E.root = (tr.state y (k₀ + 1)).ac.latestConfirmed ∧
        Anc (tr.HonestBlocksAt H) P E := by
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have ht : tr.time k₀ = sp.ts s' + 6 * sp.Δ := hu.2.2.1
  set d := tr.time k₀
  have hcount : (K.committee s' ∩ (H d)ᶜ).ncard < (VotersAt tr H s' d).ncard :=
    faults_lt_voters hrun hnc hKB hBK hσ₀ (by rw [ht]; linarith) hb (by rw [ht])
  have hvot : AC.voters {v | v ∈ (tr.state y k₀).ac.pool s'} ⊆
      VotersAt tr H s' d ∪ (K.committee s' ∩ (H d)ᶜ) := by
    rw [← projAC_state_at hrun hy]
    rintro w ⟨v, hv, rfl⟩
    by_cases hw : v.val ∈ H d
    · obtain ⟨j, -, e, he, rfl⟩ := pool_vote_at hrun hnc hy hv hw
      exact Or.inl (votersAt_iff.2 ⟨hw, j, e, he, state_pool_slot_at hrun hnc hy s' _ hv⟩)
    · exact Or.inr ⟨hKB.hP.1 d y hy k₀ (fun k hk => hrun.time_mono hk.le) s' v hv, hw⟩
  have hone : ∀ x ∈ VotersAt tr H s' d,
      ∀ v ∈ (tr.state y k₀).ac.pool s', ∀ w ∈ (tr.state y k₀).ac.pool s',
        v.val = x → w.val = x → v = w := by
    rw [← projAC_state_at hrun hy]
    intro x hx v hv w hw hvx hwx
    have hxd := (votersAt_iff.1 hx).1
    obtain ⟨j, -, e, he, rfl⟩ := pool_vote_at hrun hnc hy hv (hvx ▸ hxd)
    obtain ⟨j', -, e', he', rfl⟩ := pool_vote_at hrun hnc hy hw (hwx ▸ hxd)
    have hs := state_pool_slot_at hrun hnc hy s' _ hv
    have hs' := state_pool_slot_at hrun hnc hy s' _ hw
    rw [hvx] at he
    rw [hwx] at he'
    exact congrArg (fun e : AC.Em sp (List (FG.Att sp.n)) => e.msg)
      (one_vote_per_slot_at hrun hnc he he' (hs.trans hs'.symm)).2
  rcases hFc with hPF | hFP
  · left
    exact hPF.trans ((SleepyKernel.stock_geometry hrun hnc b).F_mono y (k₀ + 1)
      (tr.time k₀) (hrun.time_nonneg k₀) hb
      (fun k hk => hrun.time_mono (by omega)) hy k₀ (Nat.le_succ k₀))
  · have hFeq : ℓ.frame.F = (tr.state y k₀).fg.F := by
      rw [frame_of_projAC_at hrun hy hu.1]; rfl
    have hbatch : ∀ x ∈ VotersAt tr H s' d,
        ∃ v ∈ (tr.state y k₀).ac.pool s', v.val = x ∧ v.slot = s' ∧
          AC.resolutionTime (tr.state y k₀).ac ℓ.frame v <
            AC.ETime.of (sp.ts s' + 2 * sp.Δ) ∧
          ∃ Hd ∈ ℓ.frame.tree, Hd.root = v.head ∧ Anc (tr.HonestBlocksAt H) P Hd := by
      rw [← projAC_state_at hrun hy]
      intro x hx
      obtain ⟨hxd, j, e, he, hs⟩ := votersAt_iff.1 hx
      obtain ⟨Hd, hHdU, hHdr, hPHd⟩ := hext x j e he hs
      obtain ⟨hHdt, hpool, hres⟩ := honest_vote_at_update_from hrun hnc hsync hy hu hb ha hκ hHdU
        (hFeq ▸ hFP.trans hPHd) he hxd hs hHdr.symm
      obtain ⟨hx', ℓx, hc, hex⟩ := hVoteAt_iff.1 he
      exact ⟨e.msg, hpool, (castAt_spec_at hrun hnc hx' ⟨hc, hex⟩).1, hs, hres,
        Hd, hHdt, hHdr, hPHd⟩
    exact SleepyKernel.update_adopts_extended_at hrun (honestBlocksAt_coherent hrun hnc)
      (SleepyKernel.stock_geometry hrun hnc b) hy hu hb (Or.inr hFP) hcount hvot hbatch hone hnv

/-- **A later update adopts an origin within `b`** (`s' > s`), charged at the update's cut
`d = t_{s'} + 6Δ`: `Σ.F` is compatible with `P` (S1); when `P ⪯ Σ.F`, the second disjunct holds;
otherwise the slot-`s'` voters still honest at `d` have votes extending `P` (S2), held and resolved
at the update, so `P` is in the frame with a strict majority, the deepest majority block above
`Σ.F` extends it, is not vetoed, and the record moves to it or keeps a deeper one. -/
private theorem update_adopts_origin_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {b : Time} (hb0 : 0 ≤ b) (hinv : SleepyInvariantUpTo tr H b)
    (hsync : SleepyServiceBefore tr H ΔF b)
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat} (hPo : OriginWithin tr H P s b)
    (hPU : P ∈ tr.HonestBlocksAt H) {y : Fin sp.n} {k₀ s' : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} (hy : y ∈ H (tr.time k₀)) (hss : s < s')
    (hu : AC.UpdateAt tr.projAC y k₀ s' ℓ) (hb : tr.time k₀ ≤ b)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K 0 b) :
    ∃ E ∈ tr.HonestBlocksAt H, E.root = (tr.state y (k₀ + 1)).ac.latestConfirmed ∧
      (Anc (tr.HonestBlocksAt H) P E ∨
        Anc (tr.HonestBlocksAt H) P (tr.state y (k₀ + 1)).fg.F) := by
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hd := hrun.time_nonneg k₀
  have hcut : ∀ k < k₀ + 1, tr.time k ≤ tr.time k₀ := fun k hk => hrun.time_mono (by omega)
  have hFU : (tr.state y k₀).fg.F ∈ tr.HonestBlocksAt H := by
    have hfr := frame_of_projAC_at hrun hy hu.1
    obtain ⟨hΦ, hHB⟩ := frameIn_at hrun hnc hy hu.1
    have := hHB hΦ.rooted.1
    rwa [hfr] at this
  have hvb : ∀ x j e, HVoteAt tr H x j e → e.msg.slot = s' → tr.time j ≤ b := by
    intro x j e hv hes
    obtain ⟨hx, ℓx, hc, he⟩ := hVoteAt_iff.1 hv
    have h := (cast_head_fcRoot_at hrun hnc hx ⟨hc, he⟩).2
    have ht : tr.time k₀ = sp.ts s' + 6 * sp.Δ := hu.2.2.1
    rw [hes] at h
    linarith
  rcases update_adopts_extended_from hrun hnc (hsync.toFrom hrun)
      hKB hBK
      hy hu hb (Nat.zero_le _)
      (ts_natCast_nonneg _)
      (by rw [zero_add]; exact add_nonneg (ts_natCast_nonneg _) (by linarith))
      (OnOriginChainWithin.compatible hrun hnc hinv.origins_compatible hPU hFU
        (onOriginChainWithin_iff.2 (Or.inr ⟨P, s, hPo, Relation.ReflTransGen.refl⟩))
        (hinv.caches_at_cut hrun hb0 hy fun k hk => (hcut k (by omega)).trans hb).1)
      (fun x j e hv hes => hinv.vote_extends P s hPo x j e hv (hvb x j e hv hes) (by omega))
      (fun C hC => result_not_vetoed_at hrun hnc hb0 hinv hy hu hb hC) with
    hPF | ⟨E, hE, hEr, hPE⟩
  · obtain ⟨E, hE, hEr, -⟩ := hinv.record y (k₀ + 1) (tr.time k₀) hd hcut hb hy
    exact ⟨E, ⟨y, k₀ + 1, tr.time k₀, hd, hcut, hy, hE⟩, hEr, Or.inr hPF⟩
  · exact ⟨E, (frameIn_at hrun hnc hy hu.1).2 hE, hEr, Or.inl hPE⟩

/-- **A strictly later update adopts the proposal** (`s < s'`): `P` is the result of the update
of slot `s` of a node honest, awake and joined at `t_s + 6Δ = t_{s+1} + 2Δ` (the `2Δ` slot-point
count `SleepyBoundsFrom.late`), hence an origin of label `s`. -/
theorem later_update_adopts_gt_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {b : Time} (hb0 : 0 ≤ b) (hsync : SleepyServiceBefore tr H ΔF b)
    (hB : SleepyBoundsFrom tr H 0 b) (hinv : SleepyInvariantUpTo tr H b) {p : Fin sp.n} {k : Nat}
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat} (hp : p ∈ H (sp.ts s + sp.Δ))
    (hP : tr.ProposesAt p k P) (hPs : P.slot = s) {y : Fin sp.n} {k₀ s' : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} (hy : y ∈ H (tr.time k₀)) (hss : s < s')
    (hu : AC.UpdateAt tr.projAC y k₀ s' ℓ) (hb : tr.time k₀ ≤ b)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K 0 b) :
    ∃ E ∈ tr.HonestBlocksAt H, E.root = (tr.state y (k₀ + 1)).ac.latestConfirmed ∧
      (Anc (tr.HonestBlocksAt H) P E ∨
        Anc (tr.HonestBlocksAt H) P (tr.state y (k₀ + 1)).fg.F) := by
  have hΔ := sp.toParams.hΔ
  have ht : tr.time k₀ = sp.ts s' + 6 * sp.Δ := hu.2.2.1
  have hsb : sp.ts s + 6 * sp.Δ ≤ b := by
    have := (AC.ts_le_iff sp).2 (show (s : Int) ≤ s' by exact_mod_cast hss.le)
    linarith
  have hT : sp.ts (s + 1 : Nat) + 2 * sp.Δ = sp.ts s + 6 * sp.Δ := by
    simp only [ACParams.ts]; push_cast; ring
  have hf := hB.late (s + 1) (sp.ts (s + 1 : Nat) + 2 * sp.Δ) (Nat.zero_le _) le_rfl
    (by rw [hT]; exact hsb) (by linarith)
  rw [hT] at hf
  obtain ⟨x, hx, hw, hj⟩ := Set.nonempty_of_ncard_ne_zero (Nat.zero_lt_of_lt hf).ne'
  obtain ⟨kx, ℓx, hux⟩ := update_of_awake_joined_at hrun hx hw hj
  have hkx : tr.time kx = sp.ts s + 6 * sp.Δ := hux.2.2.1
  have hxk : x ∈ H (tr.time kx) := hkx ▸ hx
  obtain ⟨hC, -⟩ := adopt_result_at hrun hnc hb0 hsync hB hinv hp hP hPs hxk hux (by linarith)
    hKB hBK
  have hPt : P ∈ ℓx.frame.tree := (AC.deepest_mem hC).1.1
  have hPU : P ∈ tr.HonestBlocksAt H := (frameIn_at hrun hnc hxk hux.1).2 hPt
  have hxb : tr.time kx ≤ b := by linarith
  have hPo : OriginWithin tr H P s b := originWithin_iff.2
    ⟨x, kx, _, hxk, hxb, Or.inl ⟨ℓx, hux, by rw [projAC_state_at hrun hxk]; exact hC, rfl⟩⟩
  exact update_adopts_origin_at hrun hnc hb0 hinv hsync hPo hPU hy hss hu hb hKB hBK

/-- **An update of any slot `s' ≥ s` adopts the proposal** of slot `s`, through `b`. -/
theorem later_update_adopts_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {b : Time} (hb0 : 0 ≤ b) (hsync : SleepyServiceBefore tr H ΔF b)
    (hB : SleepyBoundsFrom tr H 0 b) (hinv : SleepyInvariantUpTo tr H b) {p : Fin sp.n} {k : Nat}
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat} (hp : p ∈ H (sp.ts s + sp.Δ))
    (hP : tr.ProposesAt p k P) (hPs : P.slot = s) {y : Fin sp.n} {k₀ s' : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} (hy : y ∈ H (tr.time k₀)) (hss : s ≤ s')
    (hu : AC.UpdateAt tr.projAC y k₀ s' ℓ) (hb : tr.time k₀ ≤ b)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K 0 b) :
    ∃ E ∈ tr.HonestBlocksAt H, E.root = (tr.state y (k₀ + 1)).ac.latestConfirmed ∧
      (Anc (tr.HonestBlocksAt H) P E ∨
        Anc (tr.HonestBlocksAt H) P (tr.state y (k₀ + 1)).fg.F) := by
  rcases hss.lt_or_eq with hlt | rfl
  · exact later_update_adopts_gt_at hrun hnc hb0 hsync hB hinv hp hP hPs hy hlt hu hb hKB hBK
  · obtain ⟨E, hE, hEr, hPE⟩ := update_adopts_at hrun hnc hb0 hsync hB hinv hp hP hPs hy hu hb
      hKB hBK
    exact ⟨E, hE, hEr, Or.inl hPE⟩

end Consensus.Goldilocks.Compose.Growing

end
