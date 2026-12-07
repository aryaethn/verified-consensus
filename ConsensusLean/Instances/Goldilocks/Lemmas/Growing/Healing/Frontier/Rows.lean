module
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Cache
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Seed
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ProposalService
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HighRowMember
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedHighRow
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Accountable
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Frame
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.VoteFrame
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.RowService
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.LeftEntry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ResetSource
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.VoteRoots
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.SeedCall
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Attest
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Requirements
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.SlowLock
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.LocksWF
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Attest
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Frame
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Provenance
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Cuts
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Finality
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Quorum
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.High
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Foundation
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Reset
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.StoreCache
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Committee

public section

/-! # The honest rows of a reader after a hand-over

After a hand-over the trees of honest readers still hold FG rows signed before the reset, whose
sources sit on branches that the healed family does not compare. The rows that matter are the
**high** ones, naming an entry of height `≥ H_z + 1`. Each has an honest source below a member of
the healed family written by an honest writer before the signing: before `T` the reset cluster puts
the named entry on the chain of a high origin of the signer (`high_row_source_at`); after `T`,
past the drain, a live lock supplies its write of a label `≥ r`, or a finalized fallback supplies
an earlier quorum row and the induction supplies its writer. For a **low** reader (`h_j ≤ H_z`),
finalized ancestry puts `F` below the reset seed `S`, held from the seed-time call onward.
For a **high** reader, the row
for `J` puts `F` below a healed member. The full and frozen reads use the same viability proof:
above `F`, find a descendant at height `≥ h_max`, or one extending `J` when `h_max ≤ h_j + 1`.

* `sleepyServiceFrom_of_reset`: the reset service with the catch-up is the sleepy service from `ḡ`.
* `seeded_reader_called_at`: a reader honest at `t ≥ t_{r+k}`, read at or before cut `i` with
  `t ≤ time i`, has an AC call before `i` at or after `t_{r−k−3}`.
* `seeded_rows_above_at`: the high rows of a reader read after `c_z` are sourced below members
  (`RowsAbove` at `H_z + 1` on the prefix through the read).
* `seeded_caches_of`, `seeded_viable_of`: the cache facts and the full-read viability of the seeded
  invariant, for a reader with such a call.
* `seeded_vote_frame_of`: the frozen witness at a vote after the split slot. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}
variable {hold : Time}

variable {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
  {ini : Fin sp.n → (goldilocksNode sp).State} {g ΔF : Time}

/-! ### The service after GST -/

/-- **The catch-up at the node**: a block accepted before `ḡ` by a node honest then is accepted,
before `ḡ + κ`, by a node honest at a call from `ḡ + κ` on whose `Σ.F` it extends. -/
private theorem catch_old_at (hrun : Growing.GoldilocksRun proposer dg H tr ini) {κ : Time}
    (hc : Healing.Growing.CatchRun tr H g κ) {x : Fin sp.n} {i : Nat}
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hx : x ∈ H (tr.time i)) (hB : tr.AcceptAt x i B)
    (hi : tr.time i < AC.gbar g) {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j))
    (hj : AC.gbar g + κ ≤ tr.time j) (hF : Anc (tr.HonestBlocksAt H) (tr.state y j).fg.F B) :
    ∃ k < j, tr.AcceptAt y k B ∧ tr.time k < AC.gbar g + κ := by
  exact Consensus.Goldilocks.Growing.LocalRun.fgCatchAt hrun.toLocalRun hc hx hB hi hy hj hF

/-- **The reset service with the catch-up is the sleepy service from `ḡ`**: sends and acceptances
from `ḡ ≥ g` are served with the deadline from their own time (`ACResetService.ac_service_at`,
`ACResetService.relay`); a block accepted before `ḡ` is caught up before `ḡ + κ` (`CatchRun`), at
the node and, through the AC block call that follows each acceptance, at its AC projection. -/
theorem sleepyServiceFrom_of_reset (hrun : Growing.GoldilocksRun proposer dg H tr ini) {κ b : Time}
    (hsvc : Healing.Growing.ACResetService tr H g ΔF) (hc : Healing.Growing.CatchRun tr H g κ)
    (hκ : 0 ≤ κ) : SleepyServiceFrom tr H ΔF (AC.gbar g) κ b := by
  have hac := hsvc.ac_service_at hrun (lo := AC.gbar g) (hi := b) (AC.le_gbar g)
  refine ⟨hsvc.deltaF, hκ, hac.message, hac.relay, ?_, ?_, ?_⟩
  · intro x i B hx hB hai y j hy hj _ hdl hF
    have he : max (tr.time i) g = tr.time i := max_eq_left ((AC.le_gbar g).trans hai)
    have h := hsvc.relay x i B hx hB ((AC.le_gbar g).trans hai) y j hy hj (by rw [he]; exact hdl)
      hF
    rwa [he] at h
  · intro x i B hx hB hi y j hy _ hj hF
    exact catch_old_at hrun hc hx hB hi hy hj hF
  · intro x i B hx hB hi y j ℓ hy hcj hj hF
    obtain ⟨k, _, hk, hkt⟩ := Consensus.Goldilocks.Growing.LocalRun.acCatchAt
      hrun.toLocalRun hc hx hB hi hy hcj hj hF
    exact ⟨k, lt_of_not_ge (fun h => (not_le_of_gt hkt) (hj.trans (hrun.time_mono h))), hk, hkt⟩

/-! ### Timing -/

/-- `t_{s+j} = t_s + 4jΔ`. -/
private theorem ts_add (s j : Nat) : sp.ts (s + j : Nat) = sp.ts s + 4 * sp.Δ * j := by
  simp only [ACParams.ts]; push_cast; ring

/-- A fast lock of label `l` is written at a time in `[t_l, t_l + 6Δ]`. -/
private theorem fastLockAt_time (hrun : Growing.GoldilocksRun proposer dg H tr ini) {x : Fin sp.n}
    {i l : Nat} {C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (h : AC.FastLockAt tr.projAC x i l C CV) :
    sp.ts l ≤ tr.time i ∧ tr.time i ≤ sp.ts l + 6 * sp.Δ := by
  have hΔ := sp.toParams.hΔ
  rcases h with ⟨ℓ, C', hu, -⟩ | ⟨ℓ, A, -, hsl, -⟩
  · have ht : tr.time i = sp.ts l + 6 * sp.Δ := hu.2.2.1
    exact ⟨by linarith, ht.le⟩
  · change sp.slot (tr.time i) = l at hsl
    have h1 := (AC.ts_le_iff_le_slot sp (hrun.time_nonneg i) (l : Int)).2 (by omega)
    have h2 : tr.time i < sp.ts (l + 1 : Nat) := lt_of_not_ge fun hge => by
      have := (AC.ts_le_iff_le_slot sp (hrun.time_nonneg i) _).1 hge
      push_cast at this
      omega
    rw [ts_add] at h2
    push_cast at h2
    exact ⟨h1, by linarith⟩

/-- An honest vote of slot `m` is cast in `[t_m, t_{m+1})`. -/
private theorem vote_time (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {y : Fin sp.n} {i : Nat} {e : AC.Em sp (List (FG.Att sp.n))}
    (hv : HVoteAt tr H y i e) :
    sp.ts e.msg.slot ≤ tr.time i ∧ tr.time i < sp.ts (e.msg.slot + 1 : Nat) := by
  obtain ⟨hy, ℓ, hc⟩ := hVoteAt_iff.1 hv
  have h := (castAt_spec_at hrun hnc hy hc).2.1
  refine ⟨(AC.ts_le_iff_le_slot sp (hrun.time_nonneg i) _).2 (by rw [h]), lt_of_not_ge ?_⟩
  intro hge
  have := (AC.ts_le_iff_le_slot sp (hrun.time_nonneg i) _).1 hge
  push_cast at this
  omega

/-- The seed's reset, with its lock floor, the seed's call time `t_{r−k−3} = t_{slot a + 2}`
after GST and before `T`, and the drain `t_{r+k}` before `T`. -/
private theorem HandoverCore.reset_timing {T : Time} {r σ : Nat}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hseed : HandoverCore tr H proposer dg g ΔF T r σ (cm := cm) (βK := βK)) :
    ∃ a hold, Healing.Growing.ResetPremisesUpTo tr H proposer dg g ΔF a T cm βK hold ∧
      r = Healing.cleanLabel sp a + sp.k + 2 ∧ r - sp.k - 3 = sp.slot a + 2 ∧
      a + sp.Δ < sp.ts (r - sp.k - 3 : Nat) ∧ AC.gbar g < a ∧
      sp.ts (r - sp.k - 3 : Nat) < sp.ts (r + sp.k : Nat) ∧ sp.ts (r + sp.k : Nat) ≤ T ∧
      Healing.drainTime sp a = sp.ts (r + sp.k : Nat) := by
  obtain ⟨a, _, hp, hr⟩ := hseed.reset
  obtain ⟨hσT, hrσ, -⟩ := hseed.timing
  have hΔ := sp.toParams.hΔ
  have hca := hp.cutZ_lt_reset_at
  have hgz := Healing.lt_cutZ sp g
  have ha0 : 0 ≤ a := by linarith [AC.gbar_nonneg g]
  have hsa : a < sp.ts ((sp.slot a : Int) + 1) := not_le.1 fun h => by
    have := (AC.ts_le_iff_le_slot sp ha0 _).1 h
    omega
  have hq : r - sp.k - 3 = sp.slot a + 2 := by rw [hr, Healing.cleanLabel_eq]; omega
  have hk := sp.two_le_k
  refine ⟨a, _, hp, hr, hq, ?_, by linarith, ?_, ?_, ?_⟩
  · rw [hq]
    have : sp.ts ((sp.slot a + 2 : Nat) : Int) = sp.ts ((sp.slot a : Int) + 1) + 4 * sp.Δ := by
      simp only [ACParams.ts]; push_cast; ring
    rw [this]
    linarith
  · exact (AC.ts_lt_iff sp).mpr (by push_cast; omega)
  · have h1 := ts_le_ts (sp := sp) (show r + sp.k ≤ σ + 1 by omega)
    have h2 : sp.ts ((σ + 1 : Nat) : Int) = sp.ts σ + 4 * sp.Δ := by
      simp only [ACParams.ts]; push_cast; ring
    linarith
  · rw [Healing.drainTime_eq, hr, Healing.cleanLabel_eq]
    congr 2
    omega

/-! ### The reader's call from the seed's call time -/

/-- **A node honest at `t_{r−k−3}` has an AC call at exactly that time**: it is awake there
(the healthy prefix through `T`), so it ticks, and a tick's first cut is `ac_on_tick`. -/
private theorem seed_time_call (hrun : Growing.GoldilocksRun proposer dg H tr ini) {T : Time}
    {r σ : Nat} {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hseed : HandoverCore tr H proposer dg g ΔF T r σ (cm := cm) (βK := βK)) {y : Fin sp.n}
    (hy : y ∈ H (sp.ts (r - sp.k - 3 : Nat))) :
    ∃ c, ∃ ell : ACLabel (goldilocksNode sp), tr.projAC.CallAt y c ell ∧
      tr.time c = sp.ts (r - sp.k - 3 : Nat) := by
  obtain ⟨a, _, hp, -, -, hqa, hga, hqd, hdT, -⟩ := hseed.reset_timing
  have hΔ := sp.toParams.hΔ
  set q := sp.ts (r - sp.k - 3 : Nat) with hq
  have hq0 : 0 ≤ q := ts_natCast_nonneg _
  have hpub : sp.toParams.IsPublic q :=
    ⟨4 * ((r - sp.k - 3 : Nat) : Int), by rw [hq]; simp only [ACParams.ts]; ring⟩
  have hawake := hp.awake y q hy (by linarith) (by linarith)
  obtain ⟨j₀, xt, fgDue, hj₀⟩ := hrun.tick_of_awake y q hy hq0 hpub hawake
  obtain ⟨ℓt, pc, uc, hlt, hcs, -, -⟩ :=
    @tick_order sp.toParams (goldilocksNode sp) proposer dg y (tr.state y j₀) q xt fgDue
  have hlen : 0 < (Node.exec proposer dg y (tr.state y j₀) q (.tick xt fgDue)).2.length := by
    change 0 < (Node.onTick proposer dg y (tr.state y j₀) q xt fgDue).2.length
    rw [hcs]; simp
  obtain ⟨hn₀, ht₀, -, -, hl₀⟩ := hj₀.2.1 0 hlen
  have hct : tr.CallAt y j₀ (.ac ℓt) := by
    refine ⟨hn₀, ?_⟩
    simp only [Nat.add_zero] at hl₀
    rw [hl₀]
    change some (Node.onTick proposer dg y (tr.state y j₀) q xt fgDue).2[0] = _
    simp [hcs]
  simp only [Nat.add_zero] at ht₀
  exact ⟨j₀, ℓt, Compose.projAC_callAt.mpr hct, ht₀⟩

/-- **A reader honest at a time `t ≥ t_{r+k}`, read at or before cut `i` with `t ≤ time i`, has an
AC call before `i` from `t_{r−k−3}` on.** The healthy prefix keeps the reader, honest at `t` and
so at every earlier time, awake on `[ḡ, T]`; its tick at `t_{r−k−3} < t_{r+k} ≤ t` is a call, at a
cut before `i`. This covers a read point at `t ≥ t₁` and a vote cut of a slot after the split
slot. -/
theorem seeded_reader_called_at (hrun : Growing.GoldilocksRun proposer dg H tr ini) {T : Time}
    {r σ : Nat} {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hseed : HandoverCore tr H proposer dg g ΔF T r σ (cm := cm) (βK := βK)) {y : Fin sp.n}
      {i : Nat}
    {t : Time} (hy : y ∈ H t) (ht : sp.ts (r + sp.k : Nat) ≤ t) (hti : t ≤ tr.time i) :
    ∃ c < i, ∃ ell : ACLabel (goldilocksNode sp), tr.projAC.CallAt y c ell ∧
      sp.ts (r - sp.k - 3 : Nat) ≤ tr.time c := by
  obtain ⟨-, _, -, -, -, -, -, hqd, -, -⟩ := hseed.reset_timing
  obtain ⟨c, ell, hc, hct⟩ := seed_time_call hrun hseed (hrun.antitone (hqd.le.trans ht) hy)
  refine ⟨c, ?_, ell, hc, hct.ge⟩
  by_contra h
  have := hrun.time_mono (not_lt.mp h)
  linarith

/-! ### The low reader and the reset seed -/

/-- The block of a high origin is in its writer's tree at the write. -/
theorem HighOrigin.mem_tree (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {x : Fin sp.n} {q l : Nat} {S : AC.Blk sp.n (List (FG.Att sp.n))}
    (hS : Healing.Growing.HighOrigin tr H g x q l S) : S ∈ (tr.state x q).fg.tree := by
  have hx := hrun.antitone (le_max_right _ _) hS.1
  obtain ⟨CV, ell, D, hcall, hfl, rfl⟩ := hS.2.2.1
  obtain ⟨ell', hcall', hD⟩ := Healing.fastLock_mem hfl
  obtain rfl : ell = ell' := Option.some.inj (hcall.2.symm.trans hcall'.2)
  obtain ⟨hΦ, -⟩ := frameIn_at hrun hnc hx hcall
  have h := (AC.viableAncestor_anc hΦ hD).1
  have hfr := frame_of_projAC_at hrun hx hcall
  rw [hfr] at h ⊢
  exact h.1

/-- **A low `Σ.F` is below every high origin** (G1.2 at strict height under
`ChainConvictedBelow`): `Σ.F` is finalized at a height `≤ h_j ≤ H_z`, below the high origin's
height. -/
private theorem low_finalized_below (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {b : Time} (hcv : ChainConvictedBelowUpTo tr H b) {y : Fin sp.n}
    {i : Nat} {t : Time} (ht0 : 0 ≤ t) (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    (htb : t ≤ b)
    (hlow : (tr.state y i).fg.hj ≤ Healing.Growing.HZ tr H g) {x : Fin sp.n} {q l : Nat}
    {S : AC.Blk sp.n (List (FG.Att sp.n))} (hS : Healing.Growing.HighOrigin tr H g x q l S)
    (hqb : tr.time q ≤ b) :
    Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F S := by
  have hreach := Healing.Growing.fg_reachable_at hrun ht0 hi hy
  have hU := honestBlocksAt_coherent hrun hnc
  have hx := hrun.antitone (le_max_right _ _) hS.1
  have hsub : (tr.state y i).fg.tree ⊆ tr.HonestBlocksAt H := fun X hX => ⟨y, i, t, ht0, hi, hy, hX⟩
  have hcoh : Coherent (tr.state y i).fg.tree := hU.mono hsub
  have hg := Healing.Store.genesis_mem hreach
  have hSt := HighOrigin.mem_tree hrun hnc hS
  have hgS : Anc (tr.HonestBlocksAt H)
      (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload) S :=
    ((Goldilocks.Store.accepted_tree _ _ _ _
      (Healing.Growing.fg_reachable_at hrun (hrun.time_nonneg q) (fun _ h => hrun.time_mono h.le)
        hx)).2.2.2 S hSt).mono
        (fun X hX => ⟨x, q, tr.time q, hrun.time_nonneg q, fun _ h => hrun.time_mono h.le, hx,
          hX⟩)
  obtain ⟨hFm, -, hFJ, -, -, -, ⟨Bf, hBf, hBfF⟩⟩ :=
    Goldilocks.Store.cache_invariants _ _ _ _ hreach
  have hgF : (tr.state y i).fg.Anc (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload)
      (tr.state y i).fg.F := (Goldilocks.Store.accepted_tree _ _ _ _ hreach).2.2.2 _ hFm
  have hgen : (tr.state y i).fg.F.root = sp.toParams.genesisRoot →
      Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F S := fun he => by
    rw [hcoh.1 hFm hg he]
    exact hgS
  rcases Healing.Store.fin_pair_self_entry hreach hBf with ⟨he, -⟩ | ⟨W, hW, hWr, hWh, -⟩
  · exact hgen (hBfF.symm.trans he)
  obtain rfl : W = (tr.state y i).fg.F := hcoh.1 hW hFm (hWr.trans hBfF)
  rcases Goldilocks.Store.J_self_entry hreach with ⟨hEg, -⟩ | ⟨hEh, -⟩
  · rw [hEg] at hFJ
    exact hgen (congrArg Block.root (Anc.antisymm hcoh hFJ hgF))
  have h₁ := Healing.h_le_of_store_anc hreach hFJ
  have hSh := hS.2.2.2
  exact Growing.GoldilocksRun.finalized_anc_of_lt_conv_upTo hrun hnc hcv ht0 hi hy htb
    (hrun.time_nonneg q) (fun _ h => hrun.time_mono h.le) hx hqb hBf hFm hBfF.symm hSt (by omega)

/-- **A low reader with a call from `t_{r−k−3}` on holds the reset seed `S`**, a high origin of a
label `< r` written by `T`, with `Σ.F ⪯ S`: at the call at `t_{r−k−3}` before the read, `Σ.F` is
below `S` (finality only grows, and the current `Σ.F` is below `S`), so the seed's holding at
calls puts `S` in the frame there; the tree only grows. -/
theorem low_seed_held_upTo (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {T : Time} {r σ : Nat}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hseed : HandoverCore tr H proposer dg g ΔF T r σ (cm := cm) (βK := βK)) {b : Time}
    (hcv : ChainConvictedBelowUpTo tr H b) (hTb : T ≤ b) {y : Fin sp.n}
      {i : Nat} {t : Time}
    (ht0 : 0 ≤ t) (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t) (htb : t ≤ b)
    (hcall : ∃ c < i, ∃ ell : ACLabel (goldilocksNode sp), tr.projAC.CallAt y c ell ∧
      sp.ts (r - sp.k - 3 : Nat) ≤ tr.time c)
    (hlow : (tr.state y i).fg.hj ≤ Healing.Growing.HZ tr H g) :
    ∃ x q l S, Healing.Growing.HighOrigin tr H g x q l S ∧ tr.time q ≤ T ∧ l < r ∧
      Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F S ∧ S ∈ (tr.state y i).fg.tree ∧
      ∃ c < i, tr.time c = sp.ts (r - sp.k - 3 : Nat) ∧ S ∈ (tr.state y c).fg.tree := by
  obtain ⟨a, _, hp, hr, hq, hqa, hga, hqd, hdT, -⟩ := hseed.reset_timing
  have hΔ := sp.toParams.hΔ
  obtain ⟨x, q, l, S, hS, hqa', hqT, hheld⟩ := hp.reset_seed_held_at_call_at
  have hlr : l < r := by
    obtain ⟨CV, -, D, -, hfl, -⟩ := hS.2.2.1
    have h1 := (fastLockAt_time hrun hfl).1
    have h2 : a < sp.ts r := by
      have := ts_le_ts (sp := sp) (show r - sp.k - 3 ≤ r by omega)
      linarith
    by_contra hge
    have := ts_le_ts (sp := sp) (show r ≤ l by omega)
    linarith
  have hFS := low_finalized_below hrun hnc hcv ht0 hi hy htb hlow hS (hqT.trans hTb)
  -- the call at `t_{r−k−3}` before the read
  obtain ⟨c₀, hc₀i, ell₀, hc₀, hc₀t⟩ := hcall
  obtain ⟨c, hci, ell, hc, hct⟩ : ∃ c < i, ∃ ell : ACLabel (goldilocksNode sp),
      tr.projAC.CallAt y c ell ∧ tr.time c = sp.ts (r - sp.k - 3 : Nat) := by
    rcases hc₀t.eq_or_lt with h | h
    · exact ⟨c₀, hc₀i, ell₀, hc₀, h.symm⟩
    · obtain ⟨c, ell, hc, hct⟩ := seed_time_call hrun hseed
        (hrun.antitone (h.le.trans (hi c₀ hc₀i)) hy)
      refine ⟨c, ?_, ell, hc, hct⟩
      by_contra hge
      have := hrun.time_mono (show c₀ ≤ c by omega)
      linarith
  have hct' : tr.time c ≤ t := hi c hci
  have hyc : y ∈ H (tr.time c) := hrun.antitone hct' hy
  have hfr := frame_of_projAC_at hrun hyc hc
  have hFc : Anc (tr.HonestBlocksAt H) ell.frame.F S := by
    rw [hfr]
    exact (F_mono_at hrun ht0 hy hi hci.le).trans hFS
  have hSc := hheld y c ell hyc hc (by rw [hct]; linarith) (by rw [hct]; linarith) hFc
  rw [hfr] at hSc
  exact ⟨x, q, l, S, hS, hqT, hlr, hFS, tree_mono_at hrun ht0 hy hi hci.le hSc.1, c, hci, hct,
    hSc.1⟩

/-- `low_seed_held_upTo` under conviction below a third at every time. -/
theorem low_seed_held (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) (hcv : ChainConvictedBelow tr H) {T : Time} {r σ : Nat}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hseed : HandoverCore tr H proposer dg g ΔF T r σ (cm := cm) (βK := βK)) {y : Fin sp.n}
      {i : Nat} {t : Time}
    (ht0 : 0 ≤ t) (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    (hcall : ∃ c < i, ∃ ell : ACLabel (goldilocksNode sp), tr.projAC.CallAt y c ell ∧
      sp.ts (r - sp.k - 3 : Nat) ≤ tr.time c)
    (hlow : (tr.state y i).fg.hj ≤ Healing.Growing.HZ tr H g) :
    ∃ x q l S, Healing.Growing.HighOrigin tr H g x q l S ∧ tr.time q ≤ T ∧ l < r ∧
      Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F S ∧ S ∈ (tr.state y i).fg.tree ∧
      ∃ c < i, tr.time c = sp.ts (r - sp.k - 3 : Nat) ∧ S ∈ (tr.state y c).fg.tree :=
  low_seed_held_upTo hrun hnc hseed (hcv.upTo (max T t)) (le_max_left _ _) ht0 hi hy
    (le_max_right _ _) hcall hlow

/-! ### The high rows -/

/-- After the drain the source names the signed entry and lies below an earlier lock of label
at least `r`, or is the finalized cache at the preceding cut. -/
private theorem signed_source_lock (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {T : Time} {r σ : Nat}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hseed : HandoverCore tr H proposer dg g ΔF T r σ (cm := cm) (βK := βK)) {v : Fin sp.n}
      {k : Nat}
    {a : FG.Att sp.n} (hv : v ∈ H (tr.time k)) (hs : tr.SignAt v k a)
    (hk : sp.ts (r + sp.k : Nat) ≤ tr.time k) :
    ∃ D, D ∈ (tr.state v k).fg.tree ∧ ((tr.state v k).fg.σ D.root).Th = a.T ∧
      ((∃ c < k, ∃ l C, r ≤ l ∧
        ((∃ CV, AC.FastLockAt tr.projAC v c l C CV) ∨ AC.SlowLockAt tr.projAC v c l C) ∧
        Anc (tr.HonestBlocksAt H) D C) ∨
      ∃ j, k = j + 1 ∧ D = (tr.state v j).fg.F ∧ D.root ≠ sp.toParams.genesisRoot) := by
  obtain ⟨a₀, _, -, hr, -, -, -, -, -, hdrain⟩ := hseed.reset_timing
  obtain ⟨src, hcall⟩ := hs
  obtain ⟨hsrc, hlock | ⟨j, hkj, heq, _, hng⟩⟩ :=
    Healing.Growing.Outcome.signed_source_lock_after_drain_at hrun hnc hv hcall (hdrain ▸ hk)
  swap
  · obtain ⟨E, -, hEr, -, hTh, -⟩ := Healing.Store.entry_of_createAtt
      (Consensus.Goldilocks.Growing.LocalRun.reachable_at hrun.toLocalRun
        (hrun.time_nonneg k) (fun _ h => hrun.time_mono h.le) hv)
      hsrc (hrun.cutLaw v k _ hcall hv).1
    exact ⟨src, hsrc, hTh.trans hEr, Or.inr ⟨j, hkj, heq, hng⟩⟩
  obtain ⟨c, hck, l, C, hl, hlock, hsrcC⟩ := hlock
  obtain ⟨E, -, hEr, -, hTh, -⟩ := Healing.Store.entry_of_createAtt
    (Consensus.Goldilocks.Growing.LocalRun.reachable_at hrun.toLocalRun
      (hrun.time_nonneg k) (fun _ h => hrun.time_mono h.le) hv)
    hsrc (hrun.cutLaw v k _ hcall hv).1
  exact ⟨src, hsrc, hTh.trans hEr, Or.inl ⟨c, hck, l, C, hr ▸ hl, hlock, hsrcC⟩⟩

/-- **The source of a high honest row** of a reader `y` honest at `d ≥ c_z`, read before cut `i`:
the row names a held entry of height `≥ H_z + 1` and its signer is honest at `d`, hence at `c_z`.
It was signed at a cut `k` before `y` accepted its block at `m < i`, and its honest source `D`
(held by the signer at a cut `≤ k`) is below a member `C` of the healed family of label `l`,
written by an honest writer at a cut `c < k` and below that writer's origin `O` of label `l` at that
cut. Up to `T` this is the reset cluster's high row (`high_row_source_at`: the entry is on the
chain of the signer's high origin); after `T` a lock supplies its write, or the finalized cache's
quorum supplies an earlier row for the induction (`signed_source_lock`). -/
private theorem high_row_member (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {T : Time} {r σ : Nat}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hseed : HandoverCore tr H proposer dg g ΔF T r σ (cm := cm) (βK := βK)) {d : Time} (hd : 0 ≤ d)
    (hzd : Healing.cutZ sp.toParams g ≤ d) {y : Fin sp.n}
    {i : Nat} (hi : ∀ k < i, tr.time k ≤ d) (hy : y ∈ H d)
    (hf : 2 * (H d)ᶜ.ncard < sp.n)
    {X : AC.Blk sp.n (List (FG.Att sp.n))} (hX : X ∈ (tr.state y i).fg.tree) {a : FG.Att sp.n}
    (ha : a ∈ X.fgPayload) (hav : a.val ∈ H d) {E : AC.Blk sp.n (List (FG.Att sp.n))}
    (hE : E ∈ (tr.state y i).fg.tree) (hEr : E.root = a.T)
    (hEh : Healing.Growing.HZ tr H g + 1 ≤ ((tr.state y i).fg.σ a.T).h) :
    ∃ m < i, tr.AcceptAt y m X ∧ ∃ k < m, tr.SignAt a.val k a ∧
      ∃ D, (∃ k' ≤ k, D ∈ (tr.state a.val k').fg.tree ∧
        ((tr.state a.val k').fg.σ D.root).Th = a.T) ∧
      ∃ c < k, ∃ C l O OV, HealedOrigin tr H g r (r + sp.k - 1) C l (tr.time c) ∧
        (∃ z, z ∈ H d ∧ z ∈ H (tr.time c) ∧
          (AC.ResultAt tr.projAC z c l O OV ∨ AC.OptimisticLockAt tr.projAC z c l O OV)) ∧
        Anc (tr.HonestBlocksAt H) D C ∧ Anc (tr.HonestBlocksAt H) C O := by
  have hah : Healing.Growing.HZ tr H g + 1 ≤ a.h := by
    obtain ⟨m, hmi, _, k, hkm, hS⟩ :=
      Consensus.Goldilocks.Growing.LocalRun.held_att_signed hrun.toLocalRun hd hi hy hX ha hav
    have hv := hrun.antitone (hi k (hkm.trans hmi)) hav
    have hk0 := hrun.time_nonneg k
    have hkle : ∀ q < k, tr.time q ≤ tr.time k := fun _ h => hrun.time_mono h.le
    obtain ⟨E₀, hE₀, hE₀r, hE₀h⟩ := Consensus.Goldilocks.Growing.LocalRun.signAt_entry
      hrun.toLocalRun hv hS
    obtain rfl : E₀ = E := (honestBlocksAt_coherent hrun hnc).1
      ⟨a.val, k, tr.time k, hk0, hkle, hv, hE₀⟩ ⟨y, i, d, hd, hi, hy, hE⟩ (hE₀r.trans hEr.symm)
    rwa [← hEr, Healing.Growing.σ_eq_honest_at hrun hnc hd hi hy hk0 hkle hv hE hE₀, hE₀h] at hEh
  apply high_row_member_of_sources
    (g := g) (rL := r) (rO := r + sp.k - 1)
    (h₀ := Healing.Growing.HZ tr H g + 1)
    (fun _ _ hle hy _ hX _ ha hav =>
      Consensus.Goldilocks.Growing.LocalRun.held_att_signed hrun.toLocalRun hd hle hy hX ha hav)
    ?_ ?_ y i hi hy X hX a ha hav hah
  · intro v k a hva hav hkd hS hah
    subst v
    obtain ⟨a₀, _, hp, -, -, -, -, -, hdT, hdrain⟩ := hseed.reset_timing
    apply high_row_classify_of_sources hrun.antitone hrun.time_mono
      (fun q => tr.time q ≤ T ∧ ∀ D, sp.deepDepth = some D →
        tr.time q ≤ Healing.cutZ sp.toParams g + 4 * D * sp.Δ) ?_ ?_ ?_ ?_
      a.val k a hav hkd hS hah
    · intro v k a hav hkd hS hah hpre
      obtain ⟨q, hqk, l, O', ho, E', hE', hE'O', hE'r, -, hE'T⟩ :=
        hp.high_row_source_at (hrun.antitone (max_le hzd hkd) hav) hS hah hpre.2
      have hx := hrun.antitone (le_max_right _ _) ho.1
      obtain ⟨CV, ℓw, D', hcw, hfl, rfl⟩ := ho.2.2.1
      obtain ⟨O, OV, hO, hD'O⟩ := lock_below_origin_at hrun hnc hx (Or.inl ⟨CV, hfl⟩)
      refine ⟨q, hqk, l, _, .of_high le_rfl ho, E', hE', hE'T.trans hE'r,
        hE'O'.mono (fun _ h => ⟨v, q, tr.time q, hrun.time_nonneg q,
          fun _ h' => hrun.time_mono h'.le, hx, h⟩), O, OV, hO, ?_⟩
      exact (Anc.mono (frameIn_at hrun hnc hx hcw).2 (AC.anc_viableAncestor _ D')).trans hD'O
    · intro v k a hav hkd hS hpre
      have hv := hrun.antitone hkd hav
      have hkdr : sp.ts (r + sp.k : Nat) ≤ tr.time k := by
        by_cases hkT : tr.time k ≤ T
        · have hq : ¬ ∀ D, sp.deepDepth = some D →
              tr.time k ≤ Healing.cutZ sp.toParams g + 4 * D * sp.Δ := fun h => hpre ⟨hkT, h⟩
          push Not at hq
          obtain ⟨D, hD, hlt⟩ := hq
          rcases hp.deepCover D hD with hbq | hc
          · exact absurd (hkT.trans hbq) (not_le.2 hlt)
          · have := hc.drain_le D hD
            rw [← hdrain]
            linarith [sp.toParams.hΔ]
        · exact hdT.trans (not_le.1 hkT).le
      obtain ⟨D, hD, hDT, hlock | ⟨j, hkj, hDF, hng⟩⟩ :=
        signed_source_lock hrun hnc hseed hv hS hkdr
      · exact ⟨D, hD, hDT, Or.inl hlock⟩
      · exact ⟨D, hD, hDT, Or.inr ⟨j, by omega, hDF, hng⟩⟩
    · intro v c l C hv hcd hfl
      exact lock_below_origin_at hrun hnc (hrun.antitone hcd hv) hfl
    · intro v k a D j hav hkd hS hah hD hDT hjk hDF hng
      have hva : a.val = v := by
        obtain ⟨src, hc⟩ := hS
        exact (FG.Record.createAtt_some (hrun.cutLaw v k _ hc (hrun.antitone hkd hav)).1).1
      subst v
      have hv := hrun.antitone hkd hav
      have hk0 := hrun.time_nonneg k
      have hkle : ∀ q < k, tr.time q ≤ tr.time k := fun _ h => hrun.time_mono h.le
      have hijd : ∀ q < j, tr.time q ≤ d := fun q hq => (hrun.time_mono (by omega)).trans hkd
      have result : ∃ Z ∈ (tr.state a.val j).fg.tree, ∃ row ∈ Z.fgPayload,
          row.val ∈ H d ∧ row.T = D.root ∧ Healing.Growing.HZ tr H g + 1 ≤ row.h := by
        have hrj := Healing.Growing.fg_reachable_at hrun hd hijd hav
        rcases Compose.cache_quorum hrj (tr.state a.val j).fg.F (Or.inr rfl) with hg | ⟨Q, hQ, hQv⟩
        · exact (hng (hDF ▸ hg)).elim
        have hw : ∃ w ∈ Q, w ∈ H d := by
          by_contra hn
          simp only [not_exists, not_and] at hn
          have hcard : Q.card ≤ (H d)ᶜ.ncard := by
            simpa only [Set.ncard_coe_finset] using
              (Set.ncard_le_ncard (show (↑Q : Set (Fin sp.n)) ⊆ (H d)ᶜ from
                fun w hw => hn w hw) (Set.toFinite _))
          have hq : sp.toParams.fg.q = (2 * sp.n + 2) / 3 := rfl
          rw [hq] at hQ
          omega
        obtain ⟨w, hwQ, hwH⟩ := hw
        obtain ⟨Z, hZ, row, hrow, rfl, hrowF⟩ := hQv w hwQ
        have hFm := (Store.cache_invariants _ _ _ _ hrj).1
        obtain ⟨E₀, hE₀, hE₀r, hE₀h⟩ :=
          Consensus.Goldilocks.Growing.LocalRun.signAt_entry hrun.toLocalRun hv hS
        have hh : Healing.Growing.HZ tr H g + 1 ≤ ((tr.state a.val j).fg.σ row.T).h := by
          rw [hrowF, ← hDF, Healing.Growing.σ_eq_honest_at hrun hnc hd hijd hav hk0 hkle hv
            (hDF ▸ hFm) hD]
          obtain ⟨⟨E₁, hE₁, hE₁r, _, hE₁h, _⟩, _⟩ := Store.entry_state_of_source _ _ _ _
            (Consensus.Goldilocks.Growing.LocalRun.reachable_at hrun.toLocalRun hk0 hkle hv) D hD
          have he : E₁ = E₀ := (Store.accepted_tree _ _ _ _
            (Consensus.Goldilocks.Growing.LocalRun.reachable_at
              hrun.toLocalRun hk0 hkle hv)).2.1.1 hE₁ hE₀ (hE₁r.trans (hDT.trans hE₀r.symm))
          rw [← hE₁h, he, hE₀h]
          exact hah
        obtain ⟨m', hm'j, _, k', hk'm', hsign⟩ :=
          Consensus.Goldilocks.Growing.LocalRun.held_att_signed
            hrun.toLocalRun hd hijd hav hZ hrow hwH
        have hv' := hrun.antitone (hijd k' (hk'm'.trans hm'j)) hwH
        obtain ⟨E', hE', hE'r, hE'h⟩ :=
          Consensus.Goldilocks.Growing.LocalRun.signAt_entry hrun.toLocalRun hv' hsign
        have he : E' = (tr.state a.val j).fg.F := (honestBlocksAt_coherent hrun hnc).1
          ⟨row.val, k', tr.time k', hrun.time_nonneg k', fun _ h => hrun.time_mono h.le, hv', hE'⟩
          ⟨a.val, j, d, hd, hijd, hav, hFm⟩ (hE'r.trans hrowF)
        have hhrow : Healing.Growing.HZ tr H g + 1 ≤ row.h := by
          rw [hrowF, ← he, Healing.Growing.σ_eq_honest_at hrun hnc hd hijd hav
            (hrun.time_nonneg k') (fun _ h => hrun.time_mono h.le) hv'
            (he.symm ▸ hFm) hE', hE'h] at hh
          exact hh
        exact ⟨Z, hZ, row, hrow, hwH, hDF ▸ hrowF, hhrow⟩
      exact result
  · intro v k a D j Z row k' D' hv hkd _ hD hjk _ _ hwH hrowF hk'j hD'
    obtain ⟨p, hpk, hD, _⟩ := hD
    obtain ⟨q, hqk', hD', hD'T⟩ := hD'
    have hple : ∀ x < p, tr.time x ≤ d := fun x hx => (hrun.time_mono (by omega)).trans hkd
    have hqle : ∀ x < q, tr.time x ≤ d := fun x hx => (hrun.time_mono (by omega)).trans hkd
    have hFP : D ∈ (tr.upTo d).HonestBlocks (H d) :=
      ⟨v, hv, p, by rw [Trace.upTo_state tr v hple]; exact hD⟩
    obtain ⟨x, hx, q', _, _, hFD', _, _⟩ :=
      Compose.honest_source_entry (hrun.upTo hd) (hnc.upTo _) (D := D')
        (Compose.isHonestSource_iff.2 ⟨row.val, hwH, q,
          by rw [Trace.upTo_state tr row.val hqle]; exact hD',
          by rw [Trace.upTo_state tr row.val hqle]; exact hD'T⟩) hFP hrowF.symm
    exact (hFD'.mono (Compose.fg_tree_subset_honest hx q')).mono (upTo_subset hrun hd)

/-- **The high rows on the prefix through `d ≥ c_z`**, sourced below members satisfying `Q`: the
`RowsAbove` premise of the store geometry at height `H_z + 1`, for every property `Q` of the
members that the classification of each high row supplies. The signers, honest at `d`, are then
honest at `c_z`, which `H_z` bounds. -/
theorem rowsAbove_of (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {T : Time} {r σ : Nat}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hseed : HandoverCore tr H proposer dg g ΔF T r σ (cm := cm) (βK := βK)) {d : Time} (hd : 0 ≤ d)
    (hzd : Healing.cutZ sp.toParams g ≤ d) {y : Fin sp.n}
    {i : Nat} (hi : ∀ k < i, tr.time k ≤ d) (hy : y ∈ H d)
    (hf : 2 * (H d)ᶜ.ncard < sp.n)
    {Q : AC.Blk sp.n (List (FG.Att sp.n)) → Nat → Prop}
    (hQ : ∀ m < i, ∀ X, tr.AcceptAt y m X → ∀ a ∈ X.fgPayload, a.val ∈ H d →
      ∀ k < m, tr.SignAt a.val k a → ∀ c < k, ∀ C l O OV,
        HealedOrigin tr H g r (r + sp.k - 1) C l (tr.time c) →
        ∀ z, z ∈ H (tr.time c) →
        (AC.ResultAt tr.projAC z c l O OV ∨ AC.OptimisticLockAt tr.projAC z c l O OV) →
        Q C l) :
    Compose.RowsAbove (tr.upTo d) (H d)
      (fun D => ∃ C l, Q C l ∧ C ∈ (tr.upTo d).HonestBlocks (H d) ∧
        Anc ((tr.upTo d).HonestBlocks (H d)) D C) y i (Healing.Growing.HZ tr H g + 1) := by
  have hst := Trace.upTo_state tr y hi
  refine Compose.rowsAbove_iff.2 fun X hX a ha hav ⟨E, hE, hEr⟩ hh => ?_
  rw [hst] at hX hE hh
  obtain ⟨m, hmi, hA, k, hkm, hS, D, ⟨k', hk'k, hD, hDT⟩, c, hck, C, l, O, OV, hC,
      ⟨z, hzd', hz, hO⟩, hDC, hCO⟩ :=
    high_row_member hrun hnc hseed hd hzd hi hy hf hX ha hav hE hEr hh
  have hmd : tr.time m ≤ d := hi m hmi
  have hcd : tr.time c ≤ d := (hrun.time_mono (by omega : c ≤ m)).trans hmd
  have hk'le : ∀ q < k', tr.time q ≤ d := fun q hq => (hrun.time_mono (by omega)).trans hmd
  have hOP := origin_mem_upTo hrun hzd' hcd hO
  have hCOP := RunTrace.anc_upTo_of_right hrun.toLocalRun hnc hd hOP hCO
  have hCP := Compose.anc_mem hCOP hOP
  have hDP : D ∈ (tr.upTo d).HonestBlocks (H d) :=
    ⟨a.val, hav, k', by rw [Trace.upTo_state tr a.val hk'le]; exact hD⟩
  refine ⟨D, ⟨C, l, hQ m hmi X hA a ha hav k hkm hS c hck C l O OV hC z hz hO, hCP,
    RunTrace.anc_upTo_of_right hrun.toLocalRun hnc hd hCP hDC⟩, ?_⟩
  have hk'st := Trace.upTo_state tr a.val hk'le
  exact Compose.isHonestSource_iff.2 ⟨a.val, hav, k', by rw [hk'st]; exact hD,
    by rw [hk'st]; exact hDT⟩

/-- `RowsAbove` at a height passes to every greater height. -/
private theorem rowsAbove_mono {G : AC.Blk sp.n (List (FG.Att sp.n)) → Prop} {Hs : Set (Fin sp.n)}
    {y : Fin sp.n} {i h₀ h₁ : Nat} (h : Compose.RowsAbove tr Hs G y i h₀) (hle : h₀ ≤ h₁) :
    Compose.RowsAbove tr Hs G y i h₁ :=
  Compose.rowsAbove_iff.2 fun X hX a ha hav hE hh =>
    Compose.rowsAbove_iff.1 h X hX a ha hav hE (hle.trans hh)

/-! ### Reads: the caches and full-read viability -/

/-- A block held below a source's entry height is below the entry (on a static run): the entry is
below the source, which is compatible with the block. -/
theorem held_below_entry {Hs : Set (Fin sp.n)} {tr₀ : GoldilocksTrace sp}
    {ini : Fin sp.n → (goldilocksNode sp).State} (hrun : GoldilocksRun proposer dg Hs tr₀ ini)
    (hnc : NoCollRun dg tr₀) {y : Fin sp.n}
    (hy : y ∈ Hs) {i : Nat} {B D E : AC.Blk sp.n (List (FG.Att sp.n))}
    (hB : B ∈ (tr₀.state y i).fg.tree) (hE : E ∈ (tr₀.state y i).fg.tree)
    (hD : Compose.IsHonestSource tr₀ Hs D E.root) (hDB : Compatible (tr₀.HonestBlocks Hs) D B)
    (hlt : ((tr₀.state y i).fg.σ B.root).h < ((tr₀.state y i).fg.σ E.root).h) :
    (tr₀.state y i).fg.Anc B E := by
  have hU := (Compose.projFG_localRun hrun hnc).coherent
  obtain ⟨x, hx, k, -, -, hED, -, -⟩ := Compose.honest_source_entry hrun hnc hD ⟨y, hy, i, hE⟩ rfl
  have hEDU : Anc (tr₀.HonestBlocks Hs) E D := hED.mono (Compose.fg_tree_subset_honest hx k)
  have no : ¬ Anc (tr₀.HonestBlocks Hs) E B := fun h => by
    have := (Compose.honest_held_height hrun hnc hy (Compose.honest_held_anc hrun hnc hy h hB)).1
    omega
  rcases hDB with h | h
  · exact absurd (hEDU.trans h) no
  · rcases Anc.total hU h hEDU with h' | h'
    · exact Compose.honest_held_anc hrun hnc hy h' hE
    · exact absurd h' no

private theorem isViable_of_J_or_gap {P : Goldilocks.Params} {ACP : Type}
    {st : Goldilocks.Store P ACP} {C : Goldilocks.NodeBlock P ACP}
    (hh : st.hmax - 1 ≤ (st.σ C.root).h) (hJ : st.hj + 1 < st.hmax ∨ st.Anc st.J C) :
    st.IsViable C := by
  by_cases hm : st.hmax ≤ (st.σ C.root).h
  · exact Or.inl hm
  · exact Or.inr ⟨by omega, hJ⟩

/-- Two blocks on the healed chain are compatible once the members are. -/
private theorem onHealedChain_compatible (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {rL rO : Nat} {b : Time}
    (hP : ∀ C s C' s', HealedOrigin tr H g rL rO C s b → HealedOrigin tr H g rL rO C' s' b →
      Compatible (tr.HonestBlocksAt H) C C')
    {X Y : AC.Blk sp.n (List (FG.Att sp.n))} (hX : OnHealedChain tr H g rL rO X b)
    (hY : OnHealedChain tr H g rL rO Y b) : Compatible (tr.HonestBlocksAt H) X Y := by
  obtain ⟨C, s, hC, hXC⟩ := onHealedChain_iff.1 hX
  obtain ⟨C', s', hC', hYC'⟩ := onHealedChain_iff.1 hY
  exact compatible_of_anc_both (honestBlocksAt_coherent hrun hnc) hXC hYC' (hP C s C' s' hC hC')

/-- **The high rows of a seeded reader**, read at `t ≥ c_z` (earlier cuts at times `≤ t`, the
reader honest at `t`): on the prefix through `t`, every row of its tree naming a held entry of
height `≥ H_z + 1`, by a signer honest at `t`, has an honest source below a member of the healed
family within `t` held in the prefix (`RowsAbove` at height `H_z + 1`). -/
theorem seeded_rows_above_at (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {T : Time} {r σ : Nat}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hseed : HandoverCore tr H proposer dg g ΔF T r σ (cm := cm) (βK := βK)) {y : Fin sp.n}
      {i : Nat} {t : Time}
    (ht0 : 0 ≤ t) (hzt : Healing.cutZ sp.toParams g ≤ t) (hi : ∀ k < i, tr.time k ≤ t)
    (hy : y ∈ H t) (hf : 2 * (H t)ᶜ.ncard < sp.n) :
    Compose.RowsAbove (tr.upTo t) (H t)
      (fun D => ∃ C l, HealedOrigin tr H g r (r + sp.k - 1) C l t ∧
        C ∈ (tr.upTo t).HonestBlocks (H t) ∧ Anc ((tr.upTo t).HonestBlocks (H t)) D C) y i
      (Healing.Growing.HZ tr H g + 1) :=
  rowsAbove_of hrun hnc hseed ht0 hzt hi hy hf fun m hmi _ _ _ _ _ _ _ _ c _ _ _ _ _ hC _ _ _ =>
    hC.mono ((hrun.time_mono (by omega : c ≤ m)).trans (hi m hmi))

private theorem high_origin_height_at (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {y x : Fin sp.n} {i q l : Nat} {t : Time}
    (ht0 : 0 ≤ t) (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    {S : AC.Blk sp.n (List (FG.Att sp.n))} (hS : Healing.Growing.HighOrigin tr H g x q l S)
    (hSy : S ∈ (tr.state y i).fg.tree) :
    Healing.Growing.HZ tr H g + 1 ≤ ((tr.state y i).fg.σ S.root).h := by
  rw [Healing.Growing.σ_eq_honest_at hrun hnc ht0 hi hy (hrun.time_nonneg q)
    (fun _ h => hrun.time_mono h.le) (hrun.antitone (le_max_right _ _) hS.1) hSy
    (HighOrigin.mem_tree hrun hnc hS)]
  exact hS.2.2.2

/-- A source entry lies below the member that covers its source on the observation prefix. -/
private theorem entry_below_member (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {y : Fin sp.n} {i : Nat} {t : Time}
    (ht0 : 0 ≤ t) (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    {E D C : AC.Blk sp.n (List (FG.Att sp.n))} (hE : E ∈ (tr.state y i).fg.tree)
    (hDs : Compose.IsHonestSource (tr.upTo t) (H t) D E.root)
    (hDC : Anc ((tr.upTo t).HonestBlocks (H t)) D C) : Anc (tr.HonestBlocksAt H) E C := by
  have hEP : E ∈ (tr.upTo t).HonestBlocks (H t) := ⟨y, hy, i, by
    rw [Trace.upTo_state tr y hi]; exact hE⟩
  obtain ⟨x, hx, k, -, -, hED, -, -⟩ :=
    Compose.honest_source_entry (hrun.upTo ht0) (hnc.upTo _) hDs hEP rfl
  have hED' := Anc.mono (Compose.fg_tree_subset_honest hx k) hED
  exact Anc.mono (upTo_subset hrun ht0) (hED'.trans hDC)

/-- A high justification is an honest row entry below one of the covered members. -/
private theorem high_justification_member (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {y : Fin sp.n} {i : Nat} {t : Time}
    (ht0 : 0 ≤ t) (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t) (hf : 2 * (H t)ᶜ.ncard < sp.n)
    {Q : AC.Blk sp.n (List (FG.Att sp.n)) → Nat → Prop}
    (hsrc : Compose.RowsAbove (tr.upTo t) (H t)
      (fun D => ∃ C l, Q C l ∧ C ∈ (tr.upTo t).HonestBlocks (H t) ∧
        Anc ((tr.upTo t).HonestBlocks (H t)) D C) y i (Healing.Growing.HZ tr H g + 1))
    (hh : Healing.Growing.HZ tr H g + 1 ≤ (tr.state y i).fg.hj) :
    ((tr.state y i).fg.σ (tr.state y i).fg.J.root).h = (tr.state y i).fg.hj ∧
      ∃ C l, Q C l ∧ C ∈ (tr.upTo t).HonestBlocks (H t) ∧
        Anc (tr.HonestBlocksAt H) (tr.state y i).fg.J C := by
  have hst := Trace.upTo_state tr y hi
  obtain ⟨-, hJ, -⟩ := Goldilocks.Store.cache_invariants _ _ _ _
    (Healing.Growing.fg_reachable_at hrun ht0 hi hy)
  obtain ⟨hJh, -, D, ⟨C, l, hC, hCP, hDC⟩, hDs⟩ := Compose.justified_honest_source_of
    (hrun.upTo ht0) (hnc.upTo _) hf hy (rowsAbove_mono hsrc (by rwa [hst])) (by rw [hst]; omega)
  rw [hst] at hDs hJh
  exact ⟨hJh, C, l, hC, hCP, entry_below_member hrun hnc ht0 hi hy hJ hDs hDC⟩

/-- A full or frozen witness above the target. The caller supplies the witnesses in its domain
for the held seed, the target itself and each covered member above `F`. At a tight top a witness
one below `hmax` must extend `J`; all other witnesses only need the height bound. -/
private theorem seeded_witness (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {y : Fin sp.n} {i : Nat} {t : Time}
    (ht0 : 0 ≤ t) (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t) (hf : 2 * (H t)ᶜ.ncard < sp.n)
    {Q : AC.Blk sp.n (List (FG.Att sp.n)) → Nat → Prop}
    (hsrc : Compose.RowsAbove (tr.upTo t) (H t)
      (fun D => ∃ C l, Q C l ∧ C ∈ (tr.upTo t).HonestBlocks (H t) ∧
        Anc ((tr.upTo t).HonestBlocks (H t)) D C) y i (Healing.Growing.HZ tr H g + 1))
    {B : AC.Blk sp.n (List (FG.Att sp.n))} {domain : Set (AC.Blk sp.n (List (FG.Att sp.n)))}
    (hdom : domain ⊆ (tr.state y i).fg.tree)
    (hGB : ∀ C l, Q C l → Compatible (tr.HonestBlocksAt H) C B)
    (hseed : (tr.state y i).fg.hj ≤ Healing.Growing.HZ tr H g →
      ∃ S ∈ domain, Healing.Growing.HZ tr H g + 1 ≤ ((tr.state y i).fg.σ S.root).h ∧
        Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F S ∧ Compatible (tr.HonestBlocksAt H) S B)
    (hlift : ∀ E C l X, Q C l → Anc (tr.HonestBlocksAt H) E C →
      Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F E →
      X ∈ (tr.state y i).fg.tree → (tr.state y i).fg.Anc E X →
      ∃ W ∈ domain, Anc (tr.HonestBlocksAt H) E W)
    (htarget : Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F B →
      ∃ W ∈ domain, Anc (tr.HonestBlocksAt H) B W) :
    Anc (tr.HonestBlocksAt H) B (tr.state y i).fg.F ∨
      (Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F B ∧
        ∃ W ∈ domain, Anc (tr.HonestBlocksAt H) B W ∧ (tr.state y i).fg.IsViable W) := by
  have hU := honestBlocksAt_coherent hrun hnc
  have hst := Trace.upTo_state tr y hi
  have hsub := upTo_subset hrun ht0
  have hreach := Healing.Growing.fg_reachable_at hrun ht0 hi hy
  have hjm := Healing.Store.hj_lt_hmax_of_reachable hreach
  obtain ⟨-, hJ, hFJ, -, -, ⟨X, hX, hXh⟩, -⟩ := Goldilocks.Store.cache_invariants _ _ _ _ hreach
  have hFJ' := Healing.Growing.honest_anc_of_store_anc_at ht0 hi hy hFJ
  have height : ∀ {E W}, Anc (tr.HonestBlocksAt H) E W → W ∈ (tr.state y i).fg.tree →
      ((tr.state y i).fg.σ E.root).h ≤ ((tr.state y i).fg.σ W.root).h :=
    fun h hW => Healing.h_le_of_store_anc hreach (held_anc_at hrun hnc ht0 hy hi h hW)
  have above : ∀ {E},
      (tr.state y i).fg.hmax - 1 ≤ ((tr.state y i).fg.σ E.root).h →
      ((tr.state y i).fg.hj + 1 < (tr.state y i).fg.hmax ∨
        Anc (tr.HonestBlocksAt H) (tr.state y i).fg.J E) →
      ∀ {W}, W ∈ domain → Anc (tr.HonestBlocksAt H) E W → (tr.state y i).fg.IsViable W := by
    intro E hh hJor W hW hEW
    exact isViable_of_J_or_gap (hh.trans (height hEW (hdom hW)))
      (hJor.imp_right fun h => held_anc_at hrun hnc ht0 hy hi (h.trans hEW) (hdom hW))
  have cross : Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F B →
      Healing.Growing.HZ tr H g + 1 ≤ (tr.state y i).fg.hmax - 1 →
      ((tr.state y i).fg.hj + 1 < (tr.state y i).fg.hmax ∨
        Anc (tr.HonestBlocksAt H) (tr.state y i).fg.J B) →
      ∃ W ∈ domain, Anc (tr.HonestBlocksAt H) B W ∧ (tr.state y i).fg.IsViable W := by
    intro hFB hhigh hJor
    obtain ⟨W, hW, hBW⟩ := htarget hFB
    by_cases hh : (tr.state y i).fg.hmax - 1 ≤ ((tr.state y i).fg.σ B.root).h
    · exact ⟨W, hW, hBW, above hh hJor hW hBW⟩
    have hB := Healing.Growing.mem_of_honest_anc_at hrun hnc ht0 hi hy hBW (hdom hW)
    have hrun' := hrun.upTo ht0
    have hnc' := hnc.upTo t
    obtain ⟨E, hE, hEX, hEh, -, D, ⟨C, l, hC, hCP, hDC⟩, hDs⟩ :=
      Compose.frame_crossing_source_of hrun' hnc' hf hy hsrc (W := X)
        (by rwa [hst]) hhigh (by omega) (by rw [hst, hXh]; omega)
    rw [hst] at hE hEX hEh
    have hDB := compatible_of_anc_left hU (hDC.mono hsub) (hGB C l hC)
    have hBE := held_below_entry hrun' hnc' hy (by rwa [hst]) (by rwa [hst])
      hDs (compatible_upTo hrun hnc ht0 (Compose.anc_mem hDC hCP)
        ⟨y, hy, i, by rwa [hst]⟩ hDB) (by rw [hst, hEh]; omega)
    rw [hst] at hBE
    have hBE' := Healing.Growing.honest_anc_of_store_anc_at ht0 hi hy hBE
    have hEC := entry_below_member hrun hnc ht0 hi hy hE hDs hDC
    obtain ⟨V, hV, hEV⟩ := hlift E C l X hC hEC (hFB.trans hBE') hX hEX
    exact ⟨V, hV, hBE'.trans hEV, above hEh.ge (hJor.imp_right (·.trans hBE')) hV hEV⟩
  by_cases hlow : (tr.state y i).fg.hj ≤ Healing.Growing.HZ tr H g
  · obtain ⟨S, hS, hSh, hFS, hSB⟩ := hseed hlow
    rcases compatible_of_anc_left hU hFS hSB with hFB | hBF
    · right
      refine ⟨hFB, ?_⟩
      by_cases hh : (tr.state y i).fg.hmax - 1 ≤ Healing.Growing.HZ tr H g
      · have hSv : (tr.state y i).fg.IsViable S := Or.inl (by omega)
        rcases hSB with hSB | hBS
        · obtain ⟨W, hW, hBW⟩ := htarget hFB
          exact ⟨W, hW, hBW, Or.inl (by have := height (hSB.trans hBW) (hdom hW); omega)⟩
        · exact ⟨S, hS, hBS, hSv⟩
      · exact cross hFB (by omega) (Or.inl (by omega))
    · exact Or.inl hBF
  · obtain ⟨hJh, C, l, hC, -, hJC⟩ :=
      high_justification_member hrun hnc ht0 hi hy hf hsrc (by omega)
    have hJB := compatible_of_anc_left hU hJC (hGB C l hC)
    rcases compatible_of_anc_left hU hFJ' hJB with hFB | hBF
    · right
      refine ⟨hFB, ?_⟩
      by_cases hgap : (tr.state y i).fg.hj + 1 < (tr.state y i).fg.hmax
      · exact cross hFB (by omega) (Or.inl hgap)
      rcases hJB with hJB | hBJ
      · exact cross hFB (by omega) (Or.inr hJB)
      obtain ⟨W, hW, hJW⟩ := hlift _ C l _ hC hJC hFJ' hJ .refl
      exact ⟨W, hW, hBJ.trans hJW, above (by omega) (Or.inr .refl) hW hJW⟩
    · exact Or.inl hBF
private theorem seed_cutZ_le {T t : Time} {r σ i : Nat} {y : Fin sp.n}
    (hseed : HandoverCore tr H proposer dg g ΔF T r σ (cm := cm) (βK := βK))
    (hi : ∀ k < i, tr.time k ≤ t)
    (hcall : ∃ c < i, ∃ ell : ACLabel (goldilocksNode sp), tr.projAC.CallAt y c ell ∧
      sp.ts (r - sp.k - 3 : Nat) ≤ tr.time c) : Healing.cutZ sp.toParams g ≤ t := by
  obtain ⟨c, hci, -, -, hc⟩ := hcall
  obtain ⟨a₀, _, hp₀, -, -, hlo, -⟩ := hseed.reset_timing
  linarith [hp₀.cutZ_lt_reset_at, hi c hci, sp.toParams.hΔ]

/-- The finalized tip of a seeded reader is below either the reset seed or a member covering a
high justification row. -/
private theorem seeded_reader_F_on_chain_at (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {T : Time} {r σ : Nat}
    (hseed : HandoverCore tr H proposer dg g ΔF T r σ (cm := cm) (βK := βK)) {b : Time}
    (hcv : ChainConvictedBelowUpTo tr H b) (hTb : T ≤ b) {y : Fin sp.n}
    {i : Nat} {t : Time} (ht0 : 0 ≤ t) (hi : ∀ k < i, tr.time k ≤ t) (htb : t ≤ b)
    (hy : y ∈ H t) (hf : 2 * (H t)ᶜ.ncard < sp.n)
    (hcall : ∃ c < i, ∃ ell : ACLabel (goldilocksNode sp), tr.projAC.CallAt y c ell ∧
      sp.ts (r - sp.k - 3 : Nat) ≤ tr.time c) :
    OnHealedChain tr H g r (r + sp.k - 1) (tr.state y i).fg.F b := by
  by_cases hlow : (tr.state y i).fg.hj ≤ Healing.Growing.HZ tr H g
  · obtain ⟨x, q, l, S, hS, hqT, -, hFS, -⟩ :=
      low_seed_held_upTo hrun hnc hseed hcv hTb ht0 hi hy htb hcall hlow
    exact onHealedChain_iff.2 ⟨S, l, .of_high (hqT.trans hTb) hS, hFS⟩
  have hsrc := seeded_rows_above_at hrun hnc hseed ht0 (seed_cutZ_le hseed hi hcall) hi hy hf
  obtain ⟨-, C, l, hC, -, hJC⟩ := high_justification_member hrun hnc ht0 hi hy hf hsrc (by omega)
  obtain ⟨-, -, hFJ, -⟩ := Goldilocks.Store.cache_invariants _ _ _ _
    (Healing.Growing.fg_reachable_at hrun ht0 hi hy)
  exact onHealedChain_iff.2 ⟨C, l, hC.mono htb,
    (Healing.Growing.honest_anc_of_store_anc_at ht0 hi hy hFJ).trans hJC⟩

/-- At a seeded read, `F` is on the healed chain and compatible with every member in the frame. -/
theorem seeded_caches_of (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : NoCollRun dg tr)
    {T : Time} {r σ : Nat}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hseed : HandoverCore tr H proposer dg g ΔF T r σ (cm := cm) (βK := βK)) {b : Time}
    (hcv : ChainConvictedBelowUpTo tr H b)
      (hTb : T ≤ b)
    (hP : ∀ C s C' s', HealedOrigin tr H g r (r + sp.k - 1) C s b →
      HealedOrigin tr H g r (r + sp.k - 1) C' s' b → Compatible (tr.HonestBlocksAt H) C C')
    {y : Fin sp.n} {i : Nat} {t : Time} (ht0 : 0 ≤ t) (hi : ∀ k < i, tr.time k ≤ t)
    (htb : t ≤ b) (hy : y ∈ H t) (hf : 2 * (H t)ᶜ.ncard < sp.n)
    (hcall : ∃ c < i, ∃ ell : ACLabel (goldilocksNode sp), tr.projAC.CallAt y c ell ∧
      sp.ts (r - sp.k - 3 : Nat) ≤ tr.time c) :
    OnHealedChain tr H g r (r + sp.k - 1) (tr.state y i).fg.F b ∧
      ∀ C s, HealedOrigin tr H g r (r + sp.k - 1) C s b →
        C ∈ (Node.frame (tr.state y i)).tree →
        Compatible (tr.HonestBlocksAt H) (Node.frame (tr.state y i)).F C := by
  have hF := seeded_reader_F_on_chain_at hrun hnc hseed hcv hTb ht0 hi htb hy hf hcall
  exact ⟨hF, fun C s hC _ => onHealedChain_compatible hrun hnc hP hF
    (onHealedChain_iff.2 ⟨C, s, hC, .refl⟩)⟩

/-- A held block on the healed chain is below `F` or has a viable full-tree witness. -/
theorem seeded_viable_of (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : NoCollRun dg tr)
    {T : Time} {r σ : Nat}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hseed : HandoverCore tr H proposer dg g ΔF T r σ (cm := cm) (βK := βK)) {b : Time}
    (hcv : ChainConvictedBelowUpTo tr H b)
      (hTb : T ≤ b)
    (hP : ∀ C s C' s', HealedOrigin tr H g r (r + sp.k - 1) C s b →
      HealedOrigin tr H g r (r + sp.k - 1) C' s' b → Compatible (tr.HonestBlocksAt H) C C')
    {y : Fin sp.n} {i : Nat} {t : Time} (ht0 : 0 ≤ t) (hi : ∀ k < i, tr.time k ≤ t)
    (htb : t ≤ b) (hy : y ∈ H t) (hf : 2 * (H t)ᶜ.ncard < sp.n)
    (hcall : ∃ c < i, ∃ ell : ACLabel (goldilocksNode sp), tr.projAC.CallAt y c ell ∧
      sp.ts (r - sp.k - 3 : Nat) ≤ tr.time c)
    {C : AC.Blk sp.n (List (FG.Att sp.n))} (hC : OnHealedChain tr H g r (r + sp.k - 1) C b)
    (hCt : C ∈ (Node.frame (tr.state y i)).tree) :
    (Node.frame (tr.state y i)).Anc C (Node.frame (tr.state y i)).F ∨
      C ∈ (Node.frame (tr.state y i)).viableTree (Node.frame (tr.state y i)).tree := by
  have hU := honestBlocksAt_coherent hrun hnc
  have hΦ : FrameOK (Node.frame (tr.state y i)) := frameOK_at hrun ht0 hy hi
  have hΦU : (Node.frame (tr.state y i)).tree ⊆ tr.HonestBlocksAt H :=
    fun X hX => ⟨y, i, t, ht0, hi, hy, hX.1⟩
  have anc {X Y} := ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU (B := X) (C := Y)
  have hsrc := seeded_rows_above_at hrun hnc hseed ht0 (seed_cutZ_le hseed hi hcall) hi hy hf
  have hcomp : ∀ D l, HealedOrigin tr H g r (r + sp.k - 1) D l b →
      Compatible (tr.HonestBlocksAt H) D C := fun D l hD =>
    onHealedChain_compatible hrun hnc hP (onHealedChain_iff.2 ⟨D, l, hD, .refl⟩) hC
  have hw := seeded_witness (B := C) hrun hnc ht0 hi hy hf hsrc (fun _ h => h)
    (fun D l hD => hcomp D l (hD.mono htb))
    (fun hlow => by
      obtain ⟨x, q, l, S, hS, hqT, -, hFS, hSy, -⟩ :=
        low_seed_held_upTo hrun hnc hseed hcv hTb ht0 hi hy htb hcall hlow
      exact ⟨S, hSy, high_origin_height_at hrun hnc ht0 hi hy hS hSy, hFS,
        hcomp S l (.of_high (hqT.trans hTb) hS)⟩)
    (fun _ _ _ X _ _ _ hX hEX =>
      ⟨X, hX, Healing.Growing.honest_anc_of_store_anc_at ht0 hi hy hEX⟩)
    (fun _ => ⟨C, hCt.1, .refl⟩)
  rcases hw with hCF | ⟨hFC, X, hX, hCX, hXv⟩
  · exact Or.inl (anc hCt hCF hΦ.rooted.1)
  have hXΦ : X ∈ (Node.frame (tr.state y i)).tree :=
    ⟨hX, hCt.2.trans (held_anc_at hrun hnc ht0 hy hi hCX hX)⟩
  exact Or.inr ⟨hCt, anc hΦ.rooted.1 hFC hCt, X, hXΦ, ⟨hX, hXΦ.2, hXv⟩, anc hCt hCX hXΦ⟩

/-! ### Votes: the frozen witness after the split slot -/

/-- A block held by a node at a call `c`, honest then, was accepted by it (or is genesis) at an
AC block call no later than `time c`. -/
private theorem acceptedBefore_of_tree (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n} {c : Nat} (hyc : y ∈ H (tr.time c)) {Z : AC.Blk sp.n (List (FG.Att sp.n))}
    (hZ : Z ∈ (tr.state y c).fg.tree) {τ : Time} (hτ : tr.time c < τ) :
    AC.AcceptedBefore tr.projAC y Z τ := by
  rw [← RunTrace.upTo_state_of_le hrun.time_mono le_rfl] at hZ
  rcases Compose.tree_cases (hrun.upTo (hrun.time_nonneg c)).toLocalRun hyc hZ with
    rfl | ⟨m, -, hA⟩
  · exact Or.inl rfl
  obtain ⟨hmc, hA⟩ := (RunTrace.upTo_acceptAt tr).mp hA
  obtain ⟨ℓ, hc, hb, ht⟩ := Consensus.Goldilocks.Growing.LocalRun.accept_next
    hrun.toLocalRun (hrun.antitone hmc hyc) hA
  exact Or.inr ⟨m + 1, ⟨ℓ, Compose.projAC_callAt.2 hc, hb⟩, ht ▸ hmc.trans_lt hτ⟩

/-- **A block accepted before the freeze is in the voter block tree** of a slot-`(s+1)` vote of a
node honest at its cut, when it extends the voter's `Σ.F` (`accepted_voter_tree` on the prefix
through the vote). -/
private theorem frozen_of_accepted (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {s : Nat} {y : Fin sp.n} {i : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time i)) (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1)
    {Z : AC.Blk sp.n (List (FG.Att sp.n))} (hZ : Z ∈ tr.HonestBlocksAt H)
    (hacc : AC.AcceptedBefore tr.projAC y Z (sp.ts s + 3 * sp.Δ))
    (hFZ : Anc (tr.HonestBlocksAt H) ℓ.frame.F Z) :
    Z ∈ AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1) := by
  have hd := hrun.time_nonneg i
  have hU := honestBlocksAt_coherent hrun hnc
  have hT : sp.ts s + 3 * sp.Δ ≤ tr.time i := by
    linarith [(honest_vote_restarts_at hrun hnc hy hc hs).2, sp.toParams.hΔ]
  have hΦ := (frameIn_at hrun hnc hy hc.1).1
  have hZp : Z ∈ (tr.upTo (tr.time i)).HonestBlocks (H (tr.time i)) := by
    rcases hacc with hg | ⟨k', hk', hk't⟩
    · have hFp := frame_upTo_at hrun hnc hy hc.1 hΦ.rooted.1
      have hG := (Compose.honest_genesis_anc (hrun.upTo hd) hFp).1
      rwa [honestAt_eq_genesis hrun hU hZ hg]
    · have hk'd : tr.time k' ≤ tr.time i := hk't.le.trans hT
      have hk'' : ACTrace.AcceptAt (tr.projAC.upTo (tr.time i)) y k' Z :=
        (ACTrace.upTo_acceptAt (tr := _)).mpr ⟨hk'd, hk'⟩
      obtain ⟨ℓk, hck, -⟩ := hk'
      exact mem_upTo_of_frame hrun hy hk'd hck
        ((AC.accept_new sp (acRun_upTo hrun hnc hd).localRun hy hk'').1 ℓk
          ((Trace.upTo_callAt_of_le tr.projAC hk'd).mpr hck))
  exact Compose.accepted_voter_tree (hrun.upTo hd) (hnc.upTo _) hy
    (by rw [RunTrace.upTo_projAC]; exact AC.upTo_castAt.mpr ⟨le_rfl, hc⟩) hs hZp
    (by
      rw [RunTrace.upTo_projAC]
      exact hacc.imp_right fun ⟨k', hk', hk't⟩ =>
        ⟨k', (ACTrace.upTo_acceptAt (tr := _)).mpr ⟨hk't.le.trans hT, hk'⟩, hk't⟩)
    (RunTrace.anc_upTo_of_right hrun.toLocalRun hnc hd hZp hFZ)

/-- **A head of a slot `≤ s`, of a vote of a node honest at it, is accepted before the freeze** by a
slot-`(s+1)` voter honest at its cut whose `Σ.F` it extends, under the sleepy service from `ḡ`
(`ḡ + 2Δ ≤ t_s`): its voter accepted it (or it is genesis) while honest, by `t_s + Δ`; an acceptance
from `ḡ` on is relayed to the voter by `t_s + 2Δ`, an earlier one is caught up before `ḡ + 2Δ`. -/
private theorem head_accepted_from (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {b : Time}
    (hsync : SleepyServiceFrom tr H ΔF (AC.gbar g) (2 * sp.Δ) b) {s : Nat}
    (hgs : AC.gbar g + 2 * sp.Δ ≤ sp.ts s) {y : Fin sp.n} {i : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time i)) (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1)
    (hib : tr.time i ≤ b) {x : Fin sp.n} {k : Nat} {e' : AC.Em sp (List (FG.Att sp.n))}
    (hv : HVoteAt tr H x k e') (hs' : e'.msg.slot ≤ s) {Hd : AC.Blk sp.n (List (FG.Att sp.n))}
    (hHd : Hd ∈ tr.HonestBlocksAt H) (hHdr : Hd.root = e'.msg.head)
    (hFHd : Anc (tr.HonestBlocksAt H) ℓ.frame.F Hd) :
    AC.AcceptedBefore tr.projAC y Hd (sp.ts s + 3 * sp.Δ) := by
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  obtain ⟨hx, ℓ', hcx, hex⟩ := hVoteAt_iff.1 hv
  obtain ⟨⟨Hd', hHd't, hHd'r, -⟩, hkt⟩ := cast_head_fcRoot_at hrun hnc hx ⟨hcx, hex⟩
  obtain rfl : Hd' = Hd := (honestBlocksAt_coherent hrun hnc).1
    ((frameIn_at hrun hnc hx hcx).2 hHd't) hHd (hHd'r.trans hHdr.symm)
  rcases frame_anc_accepted_at hrun hnc hx hcx hHd't .refl with hgen | ⟨m, hmk, hA⟩
  · exact Or.inl hgen
  have hxm := hrun.antitone (hrun.time_mono hmk) hx
  have hmt : tr.time m ≤ sp.ts s + sp.Δ := (hrun.time_mono hmk).trans
    (hkt.trans (add_le_add (ts_le_ts (sp := sp) hs') le_rfl))
  obtain ⟨hrs, hti⟩ := honest_vote_restarts_at hrun hnc hy hc hs
  by_cases hgm : AC.gbar g ≤ tr.time m
  · have hdl : ∀ c ≤ i, tr.projAC.deadline y c (tr.time m) ≤ sp.ts s + 2 * sp.Δ := fun c hci => by
      have h := Compose.ac_deadline_le_of_restarts (T := tr.projAC)
        (fun k hk hr => hrs k (hk.trans hci) hr) (tr.time m)
      exact h.trans (by linarith [max_le hmt (le_add_of_nonneg_right (a := sp.ts s) hΔ.le)])
    have hdi : tr.projAC.deadline y i (tr.time m) ≤ tr.time i := (hdl i le_rfl).trans (by linarith)
    obtain ⟨j, hji, hAy, hj⟩ := hsync.acRelay x m Hd' hxm hA hgm y i ℓ hy hc.1
      (hdi.trans hib) hdi hFHd
    exact Or.inr ⟨j, hAy, show tr.time j < _ by linarith [hdl j hji]⟩
  · obtain ⟨j, -, hAy, hj⟩ := hsync.acOld x m Hd' hxm hA (lt_of_not_ge hgm) y i ℓ hy hc.1
      (by linarith) hFHd
    exact Or.inr ⟨j, hAy, show tr.time j < _ by linarith⟩

/-- **A head of a slot `≤ s`, of a vote of a node honest at it, is in the voter block tree** of a
slot-`(s+1)` vote of a node honest at its cut, under the sleepy service from `ḡ`, once it extends
the voter's `Σ.F`. -/
private theorem head_frozen_from (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {b : Time}
    (hsync : SleepyServiceFrom tr H ΔF (AC.gbar g) (2 * sp.Δ) b) {s : Nat}
    (hgs : AC.gbar g + 2 * sp.Δ ≤ sp.ts s) {y : Fin sp.n} {i : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time i)) (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1)
    (hib : tr.time i ≤ b) {x : Fin sp.n} {k : Nat} {e' : AC.Em sp (List (FG.Att sp.n))}
    (hv : HVoteAt tr H x k e') (hs' : e'.msg.slot ≤ s) {Z : AC.Blk sp.n (List (FG.Att sp.n))}
    (hZ : AC.VoteExtends (tr.HonestBlocksAt H) e'.msg Z)
    (hFZ : Anc (tr.HonestBlocksAt H) ℓ.frame.F Z) :
    ∃ W ∈ AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1), Anc (tr.HonestBlocksAt H) Z W := by
  obtain ⟨Hd, hHd, hHdr, hZHd⟩ := hZ
  have hFHd := hFZ.trans hZHd
  exact ⟨Hd, frozen_of_accepted hrun hnc hy hc hs hHd
    (head_accepted_from hrun hnc hsync hgs hy hc hs hib hv hs' hHd hHdr hFHd) hFHd, hZHd⟩

/-- **Every member of label `l` is extended by an honest vote of a slot `≤ max l (σ + 1)`**: from
the lock floor on, the honest supporter of the member's origin (`honest_supporter_at`, the slot
count of label `l ≥ r` and the service from `ḡ ≤ t_l`); below it the member is a high origin
written by `t_l + 6Δ ≤ T`, extended by every honest vote up to `T` of a slot in `(l, σ + 1]`
(the seed's `V` row), and there is such a vote of slot `σ + 1` (its slot count). -/
private theorem member_supported (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {T : Time} {r σ : Nat}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hseed : HandoverCore tr H proposer dg g ΔF T r σ (cm := cm) (βK := βK)) {b : Time}
      (hTb : T ≤ b)
    (hsync : SleepyServiceFrom tr H ΔF (AC.gbar g) (2 * sp.Δ) b)
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {l : Nat}
    (hC : HealedOrigin tr H g r (r + sp.k - 1) C l b)
    {K : AC.CommitteeDict sp.n} (hK : CommitteeFacts tr H K)
    (hKB : CommitteeBoundsFrom tr H K r b) :
    ∃ x k e', HVoteAt tr H x k e' ∧ e'.msg.slot ≤ max l (σ + 1) ∧
      AC.VoteExtends (tr.HonestBlocksAt H) e'.msg C := by
  have hΔ := sp.toParams.hΔ
  have hk := sp.two_le_k
  obtain ⟨hσT, hrσ, hgr⟩ := hseed.timing
  have hσ1 : sp.ts ((σ + 1 : Nat) : Int) = sp.ts σ + 4 * sp.Δ := by
    simp only [ACParams.ts]; push_cast; ring
  have hσ2 : sp.ts ((σ + 1 + 1 : Nat) : Int) = sp.ts σ + 8 * sp.Δ := by
    simp only [ACParams.ts]; push_cast; ring
  rcases Nat.lt_or_ge l r with hlr | hlr
  · obtain ⟨x, q, -, ho⟩ : ∃ x q, tr.time q ≤ b ∧ Healing.Growing.HighOrigin tr H g x q l C := by
      rcases healedOrigin_iff.1 hC with ⟨h, -⟩ | ⟨h, -⟩ | h
      · omega
      · omega
      · exact h
    obtain ⟨CV, -, D, -, hfl, -⟩ := ho.2.2.1
    have hqT : tr.time q ≤ T := by
      have := (fastLockAt_time hrun hfl).2
      have := ts_le_ts (sp := sp) (show l ≤ σ by omega)
      linarith
    have hcount := faults_lt_voters hrun hnc hK hKB (s := σ + 1) (d := sp.ts (σ + 1 : Nat) + sp.Δ)
      (by omega) le_rfl (by linarith) (by linarith)
    obtain ⟨x', hx'⟩ : (VotersAt tr H (σ + 1) (sp.ts (σ + 1 : Nat) + sp.Δ)).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      rintro h
      rw [h, Set.ncard_empty] at hcount
      omega
    obtain ⟨-, k, e', hv, hvs⟩ := votersAt_iff.1 hx'
    have hkT : tr.time k ≤ T := by
      have h1 := (vote_time hrun hnc hv).2
      rw [hvs] at h1
      linarith
    exact ⟨x', k, e', hv, by omega, healedVotesBelow_iff.1 hseed.frontier.2 C l
      (.of_high hqT ho) x' k e' hv hkT (by omega) (by omega)⟩
  · obtain ⟨O, hO, hCO⟩ := hC.below_origin hrun hnc
    obtain ⟨x, k, e', hv, -, hes, hext⟩ := honest_supporter_at hrun hnc
        hK hsync hKB hlr
      (by have := ts_le_ts (sp := sp) hlr; linarith) hO
    exact ⟨x, k, e', hv, by omega, voteExtends_of_anc hext hCO⟩

/-- **The label of a high row's member at a vote is at most `s`**: the member's origin, written by
the signer before the signing and so before the slot-`(s+1)` vote at `≤ t_{s+1} + Δ`, is a result
at `t_l + 6Δ` (so `l < s`), or an optimistic selection in slot `l` (so `l ≤ s + 1`, and label
`s + 1` is `no_optimistic_before_held_row_at`). -/
private theorem member_label_le (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    {y : Fin sp.n} {i s : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i)) (hc : AC.CastAt tr.projAC y i ℓ e)
    (hs : e.msg.slot = s + 1) {m : Nat} (hmi : m < i)
    {X : AC.Blk sp.n (List (FG.Att sp.n))} (hA : tr.AcceptAt y m X) {a : FG.Att sp.n}
    (hav : a.val ∈ H (tr.time m)) {k : Nat} (hkm : k < m) (hS : tr.SignAt a.val k a) {c : Nat}
    (hck : c < k) {l : Nat} {O : AC.Blk sp.n (List (FG.Att sp.n))} {OV : Set (Vote sp.n)}
    {z : Fin sp.n} (hz : z ∈ H (tr.time c))
    (hO : AC.ResultAt tr.projAC z c l O OV ∨ AC.OptimisticLockAt tr.projAC z c l O OV)
    {K : AC.CommitteeDict sp.n} (hK : CommitteeFacts tr H K)
    (hfK : sp.ts (s + 1 : Nat) ≤ tr.time c → tr.time c < sp.ts (s + 2 : Nat) →
      2 * (K.committee (s + 1) ∩ (H (tr.time c))ᶜ).ncard < sp.committeeSize) :
    l ≤ s := by
  have hΔ := sp.toParams.hΔ
  have hti : tr.time i ≤ sp.ts s + 5 * sp.Δ := by
    have h : tr.time i ≤ sp.ts (e.msg.slot : Int) + sp.Δ := (cast_head_fcRoot_at hrun hnc hy hc).2
    rw [hs] at h
    simp only [ACParams.ts] at h ⊢
    push_cast at h
    linarith only [h]
  have hci : tr.time c ≤ tr.time i := hrun.time_mono (by omega)
  rcases hO with ⟨ℓR, ⟨-, -, htR, -⟩, -⟩ | hO
  · have htR' : tr.time c = sp.ts (l : Int) + 6 * sp.Δ := htR
    have : sp.ts (l : Int) < sp.ts (s : Int) := by linarith
    have := (AC.ts_lt_iff sp).1 this
    omega
  · obtain ⟨-, -, -, hslot, -⟩ := id hO
    change sp.slot (tr.time c) = l at hslot
    have h1 := (AC.ts_le_iff_le_slot sp (hrun.time_nonneg c) (l : Int)).2 (by omega)
    by_contra hl
    rcases (show l = s + 1 ∨ s + 2 ≤ l by omega) with rfl | hl2
    · exact no_optimistic_before_held_row_at hrun hnc hK
        hy hc hs hA hmi hav hkm hS hz hck hO (hfK h1 (by
          have h2 := (AC.ts_le_iff_le_slot sp (hrun.time_nonneg c) ((s + 2 : Nat) : Int)).not.2
            (by omega)
          exact lt_of_not_ge h2))
    · have h2 := (AC.ts_le_iff sp).2 (show ((s + 2 : Nat) : Int) ≤ (l : Int) by exact_mod_cast hl2)
      have h3 := ts_add (sp := sp) s 2
      push_cast at h2 h3
      linarith

set_option linter.unusedVariables false in
/-- At a vote past the split, the healed target is below `F` or has a viable frozen witness. -/
theorem seeded_vote_frame_of (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {T : Time} {r σ : Nat}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hseed : HandoverCore tr H proposer dg g ΔF T r σ (cm := cm) (βK := βK)) {b : Time}
      (hTb : T ≤ b)
    (hsvc : Healing.Growing.ACResetService tr H g ΔF) (hB : SleepyBoundsFrom tr H r b)
    (hcv : ChainConvictedBelowUpTo tr H b) {s : Nat} (hs : σ + 1 ≤ s)
    (hP : HealedOriginsBelow tr H g r (r + sp.k - 1) (s + 1) b) {y : Fin sp.n} {i : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time i)) (hc : AC.CastAt tr.projAC y i ℓ e) (hes : e.msg.slot = s + 1)
    (hib : tr.time i ≤ b) {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hBc : ∀ C l, HealedOrigin tr H g r (r + sp.k - 1) C l b → l ≤ s →
      Compatible (tr.HonestBlocksAt H) B C)
    (hw : ∃ x k e', HVoteAt tr H x k e' ∧ e'.msg.slot = s ∧
      AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B)
    {K : AC.CommitteeDict sp.n} (hK : CommitteeFacts tr H K)
    (hKB : CommitteeBoundsFrom tr H K r b) :
    B ∈ ℓ.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1)) ∨
      Anc (tr.HonestBlocksAt H) B ℓ.frame.F := by
  -- The row's own signing time bounds its member label without the legacy premise `hP`.
  have hΔ := sp.toParams.hΔ
  obtain ⟨hσT, hrσ, hgr⟩ := hseed.timing
  have hd := hrun.time_nonneg i
  have hi : ∀ k < i, tr.time k ≤ tr.time i := fun _ h => hrun.time_mono h.le
  have hf := hB.two (tr.time i) hd hib
  have hsync := sleepyServiceFrom_of_reset hrun hsvc hseed.catchRun (κ := 2 * sp.Δ) (b := b)
    (by linarith)
  have hgs : AC.gbar g + 2 * sp.Δ ≤ sp.ts s := by
    have := ts_le_ts (sp := sp) (show r ≤ s by omega)
    linarith
  have hfr := frame_of_projAC_at hrun hy hc.1
  have hti : sp.ts (s + 1 : Nat) ≤ tr.time i := by
    have h := (castAt_spec_at hrun hnc hy hc).2.1
    rw [hes] at h
    exact (AC.ts_le_iff_le_slot sp hd _).2 (by rw [← h])
  have hrk : sp.ts (r + sp.k : Nat) ≤ tr.time i :=
    (ts_le_ts (sp := sp) (show r + sp.k ≤ s + 1 by omega)).trans hti
  -- frozen witnesses
  have frozen : ∀ {Z : AC.Blk sp.n (List (FG.Att sp.n))} {x k e'}, HVoteAt tr H x k e' →
      e'.msg.slot ≤ s → AC.VoteExtends (tr.HonestBlocksAt H) e'.msg Z →
      Anc (tr.HonestBlocksAt H) ℓ.frame.F Z →
      ∃ W ∈ AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1), Anc (tr.HonestBlocksAt H) Z W :=
    fun hv hs' hZ hFZ => head_frozen_from hrun hnc hsync hgs hy hc hes hib hv hs' hZ hFZ
  -- the high rows, sourced below supported members of labels `≤ s`
  let Q : AC.Blk sp.n (List (FG.Att sp.n)) → Nat → Prop := fun C l =>
    HealedOrigin tr H g r (r + sp.k - 1) C l b ∧ l ≤ s ∧ ∃ x k e', HVoteAt tr H x k e' ∧
      e'.msg.slot ≤ s ∧ AC.VoteExtends (tr.HonestBlocksAt H) e'.msg C
  have hcall := seeded_reader_called_at hrun hseed hy hrk le_rfl
  have hsrc := rowsAbove_of hrun hnc hseed hd (seed_cutZ_le hseed hi hcall) hi hy hf (Q := Q)
    fun m hmi X hA a ha hav k hkm hS c hck C l O OV hC z hz hO => by
      have hl := member_label_le hrun hnc hy hc hes hmi hA
        (hrun.antitone (hrun.time_mono hmi.le) hav) hkm hS hck hz hO hK (fun h1 h2 => by
          rw [← hK.hsize (s + 1)]
          exact hKB.two_in_slot (by omega) h1 h2
            ((hrun.time_mono (show c ≤ i by omega)).trans hib))
      have hCb : HealedOrigin tr H g r (r + sp.k - 1) C l b :=
        hC.mono ((hrun.time_mono (by omega : c ≤ i)).trans hib)
      obtain ⟨x, k', e', hv, hvs, hext⟩ := member_supported hrun hnc hseed hTb hsync hCb hK hKB
      exact ⟨hCb, hl, x, k', e', hv, by omega, hext⟩
  have hcomp (C l) (hC : Q C l) := (hBc C l hC.1 hC.2.1).symm
  have htree := (Healing.Growing.frame_tree_subset_at hrun hnc hy hc.1).2
  have hdom : AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1) ⊆ (tr.state y i).fg.tree :=
    fun _ hW => htree hW.1
  have hw' := seeded_witness (B := B) hrun hnc hd hi hy hf hsrc hdom hcomp
    (fun hlow => by
      obtain ⟨x, q, l, S, hS, hqT, hlr, hFS, hSy, c, hci, hct, hSc⟩ :=
        low_seed_held_upTo hrun hnc hseed hcv hTb hd hi hy hib hcall hlow
      have hct' : tr.time c < sp.ts s + 3 * sp.Δ := by
        have := ts_le_ts (sp := sp) (show r - sp.k - 3 ≤ s by omega)
        linarith
      have hSv := frozen_of_accepted hrun hnc hy hc hes (mem_honestBlocksAt hrun hy hSy)
        (acceptedBefore_of_tree hrun (hrun.antitone (hi c hci) hy) hSc hct')
        (by rw [hfr]; exact hFS)
      exact ⟨S, hSv, high_origin_height_at hrun hnc hd hi hy hS hSy, hFS,
        (hBc S l (.of_high (hqT.trans hTb) hS) (by omega)).symm⟩)
    (fun E C l _ hC hEC hFE _ _ => by
      obtain ⟨x, k, e', hv, hvs, hext⟩ := hC.2.2
      obtain ⟨W, hW, hCW⟩ := frozen hv hvs hext (by rw [hfr]; exact hFE.trans hEC)
      exact ⟨W, hW, hEC.trans hCW⟩)
    (fun hFB => by
      have hFB' : Anc (tr.HonestBlocksAt H) ℓ.frame.F B := by rw [hfr]; exact hFB
      obtain ⟨x, k, e', hv, hs', hext⟩ := hw
      exact frozen hv hs'.le hext hFB')
  rcases hw' with hBF | ⟨hFB, W, hW, hBW, hWv⟩
  · exact Or.inr (by rw [hfr]; exact hBF)
  rw [← hes] at hW ⊢
  exact Healing.Growing.KernelProof.vote_viable_of_root_at hrun hnc hy hc
    (Or.inl (by rw [hfr]; exact hFB)) (Or.inl ⟨W, hW, hBW, hWv⟩)

end Consensus.Goldilocks.Compose.Growing

end
