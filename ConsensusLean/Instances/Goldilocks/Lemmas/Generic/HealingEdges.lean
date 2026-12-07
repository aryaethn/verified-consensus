module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.Truncation
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingLeaves
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingRounds
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.StoreCache
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FrameWindowCore
import ConsensusLean.Instances.Goldilocks.Lemmas.Common.StatementsBundle
import ConsensusLean.Instances.Goldilocks.Lemmas.FGChain.QuorumMargin
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FrameLagCore
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Geo
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # Generic healing assembly edges

The assembly edges over any node AC, from the generic healing leaves (`HealingLeaves` and
`HealingRounds`). Every edge is a theorem.

`reset_or_noAdvance` is proved: a high signing before `T` by a signer honest at it and at `c_z`
gives a reset no later (leaf 1, `reset_of_height_advance_at_from`); without one, `NoAdvance` holds
at `T`.

`rise_reset_rounds_within_of` proves the rise under vote latency `D` over any `ACHealing`, by
induction on the remaining rounds: a warm high proposal gives the reset (leaf 10 under latency);
a lower one is crossed by the next honest proposal `δt` to `δt + G - 1` slots later (leaf 11),
which is one round closer. The real-time reset `exists_reset_within` uses this induction;
`rise_reset_rounds_at_of` supplies its latency-`0` case for the milestone contract.

`premises_truncH` assembles the bundled premises on the honest sets truncated after `b` from the
premises for `H` with restarts bounded only up to `b` (`NoRestartUpTo`). With
`ACRun.run_truncH`, `HZ_truncH` and `isReset_truncH_iff` (`HealingLeaves`) it lets a finite-horizon
consumer apply the bundled leaves on the truncation.

`exists_reset_within`: a premised run whose honest sets are truncated after the horizon `b`
resets by `r + (16 L + 24ρ + 52)Δ + 4(D + GΔ)`, from any real start `r` past `c_z`, under vote
latency `D`, report delay `G = O.reportDelay`, proposal gap `Gp`, drain length `L` with
`W + Gp ≤ L + 1` (`W = O.warmup`) and rise round `ρ = δt + Gp - 1`, on the four-delay slot grid.

Without an advance before the bound there is no high signing (`reset_or_noAdvance`), so honest
`h_max` is in `[HZ, HZ + 1]` from `r + 4Δ` (leaf 2) and the key `frameKey` takes at most four
values. The sequential pigeonhole (`Healing.exists_const_window_seq_of_mem`, lag `2Δ` by the relay
calls) gives a window at a constant key `v` of real length
`len v = 4Δ(L + 2) + r(v)·4Δρ + 2Δ - 1 + D + GΔ`. The first slot `s₀` in the window starts the
proposal gap: a warm proposal `u ≤ s₀ + L` is at most `r(v)` rounds below `HZ + 1` (leaf 8), and
the rise under latency (`rise_reset_rounds_within_of`) resets by
`t_{u + r(v)ρ + 1} + 2Δ + GΔ + D`, which is in the window. The four attempts sum to the bound.
-/

namespace Consensus.Goldilocks.Healing

/-! ## The rise window

The rise round count is the milestone `riseRounds`: from `h_max − 1` a warm proposal needs
`r(v) = 2 − ⌊(v − 2HZ)/2⌋` rounds (`2, 2, 1, 1` on `v = 2HZ + j`). The window length is
`len(v) = d + r(v)·ρ + s` (`riseLen`). The store-level key lag is `Healing.key_le_of_relay`. -/

open Consensus.Goldilocks.Generic (riseRounds)

/-- The window length of key value `v`: the drain `d`, `r(v)` rounds of length `ρ`, slack `s`. -/
def riseLen (d ρ s : Time) (HZ v : Nat) : Time := d + (riseRounds HZ v : Time) * ρ + s

/-- Unfolding equation of `riseLen`. -/
theorem riseLen_eq (d ρ s : Time) (HZ v : Nat) :
    riseLen d ρ s HZ v = d + (riseRounds HZ v : Time) * ρ + s := by
  unfold riseLen
  rfl

theorem riseLen_nonneg {d ρ s : Time} (hd : 0 ≤ d) (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (HZ v : Nat) :
    0 ≤ riseLen d ρ s HZ v := by
  unfold riseLen
  have : (0 : Time) ≤ (riseRounds HZ v : Time) := Nat.cast_nonneg _
  positivity

end Consensus.Goldilocks.Healing

namespace Consensus.Goldilocks.Generic

open AC (gbar)
open Healing (cutZ FirstCutAfter riseLen)
open Healing.Growing (HZ IsReset CatchRun)

/-! ## The milestone frame key

The arithmetic of `frameKey` (twice `h_max`, plus one in a top frame), restriction of a
`FrameWindow`, and a frame window from a constant key. -/

section FrameWindowKey

variable {P : Params} {A : NodeAC P}

section Key

variable {a b : Store P A.Payload}

/-- On two consecutive maximum heights, the key takes one of four consecutive values. -/
theorem frameKey_bounds {HZ : Nat} (hlo : HZ ≤ a.hmax) (hhi : a.hmax ≤ HZ + 1) :
    2 * HZ ≤ frameKey A a ∧ frameKey A a ≤ 2 * HZ + 3 := by
  classical
  rw [frameKey_eq]
  split_ifs <;> omega

/-- Equal keys are exactly equal maximum heights and equal top status. -/
theorem frameKey_eq_iff : frameKey A a = frameKey A b ↔
    a.hmax = b.hmax ∧ ((a.hmax = a.hj + 1) ↔ (b.hmax = b.hj + 1)) := by
  classical
  rw [frameKey_eq, frameKey_eq]
  split_ifs <;> simp_all <;> omega

end Key

/-- Restricting the interval keeps the pinned data. -/
theorem FrameWindow.mono {tr : RunTrace A} {H : Time → Set (Fin P.n)}
    {lo hi lo' hi' : Time} {M : Nat} {isTop : Prop} {J : A.Blk}
    (h : FrameWindow tr H lo hi M isTop J) (hl : lo ≤ lo') (hh : hi' ≤ hi) :
    FrameWindow tr H lo' hi' M isTop J :=
  ⟨fun y i hy hi₁ hi₂ => h.M_eq y i hy (hl.trans hi₁) (hi₂.trans hh),
    fun y i hy hi₁ hi₂ => h.top_iff y i hy (hl.trans hi₁) (hi₂.trans hh),
    fun y i hy hi₁ hi₂ => h.root_eq y i hy (hl.trans hi₁) (hi₂.trans hh)⟩

open Classical in
/-- The two numerical window fields determine the key. -/
theorem FrameWindow.key_eq {tr : RunTrace A} {H : Time → Set (Fin P.n)}
    {lo hi : Time} {M : Nat} {isTop : Prop} {J : A.Blk}
    (h : FrameWindow tr H lo hi M isTop J) {y : Fin P.n} {i : Nat}
    (hy : y ∈ H (tr.time i)) (hl : lo ≤ tr.time i) (hh : tr.time i ≤ hi) :
    frameKey A (tr.state y i).fg = 2 * M + if isTop then 1 else 0 := by
  classical
  rw [frameKey_eq, h.M_eq y i hy hl hh]
  have ht := h.top_iff y i hy hl hh
  rw [h.M_eq y i hy hl hh] at ht
  simp only [ht]

/-- A constant key gives constant `(M, isTop)`; agreement at equal `h_j` supplies `J`. -/
theorem frameData_of_frameKey_eq {α : Type*} (mem : α → Nat → Prop)
    (time : Nat → Time) (st : α → Nat → Store P A.Payload) (dflt : A.Blk)
    {lo hi : Time}
    (hK : ∀ y z i m, mem y i → mem z m → lo ≤ time i → time i ≤ hi → lo ≤ time m →
      time m ≤ hi → frameKey A (st y i) = frameKey A (st z m))
    (hJ : ∀ y z i m, mem y i → mem z m → lo ≤ time i → time i ≤ hi → lo ≤ time m →
      time m ≤ hi → (st y i).hj = (st z m).hj → (st y i).J = (st z m).J) :
    ∃ M isTop J,
      (∀ y i, mem y i → lo ≤ time i → time i ≤ hi → (st y i).hmax = M) ∧
      (∀ y i, mem y i → lo ≤ time i → time i ≤ hi →
        ((st y i).hmax = (st y i).hj + 1 ↔ isTop)) ∧
      (∀ y i, mem y i → lo ≤ time i → time i ≤ hi → isTop → (st y i).J = J) := by
  classical
  by_cases hex : ∃ y i, mem y i ∧ lo ≤ time i ∧ time i ≤ hi
  · obtain ⟨y₀, i₀, hy₀, h₁, h₂⟩ := hex
    have heq := fun y i hy hl hh =>
      frameKey_eq_iff.mp (hK y y₀ i i₀ hy hy₀ hl hh h₁ h₂)
    refine ⟨_, _, (st y₀ i₀).J, fun y i hy hl hh => (heq y i hy hl hh).1,
      fun y i hy hl hh => (heq y i hy hl hh).2, fun y i hy hl hh ht => ?_⟩
    have h := heq y i hy hl hh
    have ht' := h.2.mpr ht
    apply hJ y y₀ i i₀ hy hy₀ hl hh h₁ h₂
    omega
  · push Not at hex
    exact ⟨0, True, dflt, fun y i hy hl hh => absurd hh (not_le.mpr (hex y i hy hl)),
      fun y i hy hl hh => absurd hh (not_le.mpr (hex y i hy hl)),
      fun y i hy hl hh => absurd hh (not_le.mpr (hex y i hy hl))⟩

end FrameWindowKey

/-- A constant selected key gives a frame window. Native cache witnesses and
client safety feed the same-height crossing kernel; no stock run or fixed
quorum margin is required. -/
theorem frameWindow_of_frameKey_eq_obs_with {P : Params} {A : NodeAC P} {ι : Type}
    {K : QuorumFamily ι P.n} {tr : RunTrace A} {H : Time → Set (Fin P.n)}
    (facts : SelectedQuorumFacts K tr H) (crossing : SelectedCrossingFacts facts)
    {lo hi d : Time}
    (hhorizon : ∀ horizon ∈ tr.observationHorizon, hi ≤ horizon)
    (htime : Monotone tr.time) (hnonneg : ∀ i, 0 ≤ tr.time i)
    (hcoh : Coherent (tr.HonestBlocksAt H))
    (hcache : ∀ y i, y ∈ H (tr.time i) → lo ≤ tr.time i → tr.time i ≤ hi →
      (tr.state y i).fg.J ∈ (tr.state y i).fg.tree ∧
      ∃ B ∈ (tr.state y i).fg.tree,
        ((tr.state y i).fg.σ B.root).J = (tr.state y i).fg.J.root ∧
        ((tr.state y i).fg.σ B.root).hj = (tr.state y i).fg.hj)
    (hbudget : ∀ y i, y ∈ H (tr.time i) → lo ≤ tr.time i → tr.time i ≤ hi →
      ∀ cfg Q root j, facts.Counted y i cfg Q root j → facts.LiveBudget cfg d)
    (hsafe : ∀ y z i k, y ∈ H (tr.time i) → z ∈ H (tr.time k) →
      lo ≤ tr.time i → tr.time i ≤ hi → lo ≤ tr.time k → tr.time k ≤ hi →
      ∀ a b : FG.Att P.n,
        (∃ Y ∈ (tr.state y i).fg.tree, a ∈ Y.fgPayload) →
        (∃ Y ∈ (tr.state z k).fg.tree, b ∈ Y.fgPayload) →
        a.val ∈ H d → ¬ FG.slashable a b)
    (hK : ∀ y z i k, y ∈ H (tr.time i) → z ∈ H (tr.time k) →
      lo ≤ tr.time i → tr.time i ≤ hi → lo ≤ tr.time k → tr.time k ≤ hi →
      frameKey A (tr.state y i).fg = frameKey A (tr.state z k).fg) :
    ∃ M isTop J, FrameWindow tr H lo hi M isTop J := by
  obtain ⟨M, isTop, J, hM, htop, hJ⟩ := frameData_of_frameKey_eq
    (fun y i => y ∈ H (tr.time i)) tr.time (fun y i => (tr.state y i).fg)
    (P.genesisBlock A.genesisPayload) hK (fun y z i k hy hz hil hih hkl hkh he => by
      obtain ⟨hJy, hcy⟩ := hcache y i hy hil hih
      obtain ⟨hJz, hcz⟩ := hcache z k hz hkl hkh
      exact cache_J_eq_with facts crossing (hnonneg i) (fun q hq => htime hq.le) hy
        (hnonneg k) (fun q hq => htime hq.le) hz
        (fun horizon hh => hih.trans (hhorizon horizon hh))
        (fun horizon hh => hkh.trans (hhorizon horizon hh))
        (hbudget y i hy hil hih) (hbudget z k hz hkl hkh)
        (hsafe y z i k hy hz hil hih hkl hkh) hcoh hJy hJz hcy hcz he)
  exact ⟨M, isTop, J, ⟨hM, htop, hJ⟩⟩

/-- Selected-law relay geometry for the frame key. The only safety input is
final-cache ancestry, supplied by `cache_F_anc_with`; all remaining premises
are native cache, ancestry, replay-agreement and relay facts. -/
theorem frameKey_lag_with {P : Params} {A : NodeAC P}
    {sx sz : Store P A.Payload}
    (hmax : ∃ B ∈ sx.tree, (sx.σ B.root).h = sx.hmax)
    (hjust : sx.J ∈ sx.tree ∧ ∃ B ∈ sx.tree,
      (sx.σ B.root).J = sx.J.root ∧ (sx.σ B.root).hj = sx.hj ∧
      sx.hj < (sx.σ B.root).h ∧ sx.Anc sx.J B)
    (hentry : sx.J.root = P.genesisRoot ∧ sx.hj = 0 ∨ (sx.σ sx.J.root).h = sx.hj)
    (hgez : ∀ B ∈ sz.tree, (sz.σ B.root).h ≤ sz.hmax)
    (hjz : sz.hj < sz.hmax)
    (hσ : ∀ B, B ∈ sz.tree → B ∈ sx.tree → sz.σ B.root = sx.σ B.root)
    (hclosed : ∀ B C, sx.Anc B C → C ∈ sz.tree → sz.Anc B C)
    (hheld : ∀ B ∈ sx.tree, sz.hmax ≤ (sx.σ B.root).h → B ∈ sz.tree)
    (hF : sz.hj < (sx.σ sx.J.root).h → sx.Anc sz.F sx.J)
    (hJMax : ∀ B ∈ sz.tree, ∀ X ∈ sz.tree, X.root = (sz.σ B.root).J →
      sz.Anc sz.F X → (sz.σ B.root).hj ≤ sz.hj) :
    frameKey A sx ≤ frameKey A sz := by
  classical
  rw [frameKey_eq, frameKey_eq]
  by_cases hlt : sx.hmax < sz.hmax
  · split_ifs <;> omega
  obtain ⟨Bh, hBh, hBhh⟩ := hmax
  obtain ⟨hJx, Bj, hBj, hBjJ, hBjhj, hBjh, hJB⟩ := hjust
  have hBhz := hheld Bh hBh (by omega)
  have heq : sz.hmax = sx.hmax := by
    have hh := hgez Bh hBhz
    rw [hσ Bh hBhz hBh, hBhh] at hh
    omega
  have htop : sx.hmax = sx.hj + 1 → sz.hmax = sz.hj + 1 := by
    intro htx
    have hBjz := hheld Bj hBj (by omega)
    have hJz : sx.J ∈ sz.tree := by
      by_cases he : sx.J = Bj
      · exact he ▸ hBjz
      · exact (Anc.mem (hclosed _ _ hJB hBjz) he).1
    by_contra hn
    have hJh : sz.hj < (sx.σ sx.J.root).h := by
      rcases hentry with ⟨_, hh⟩ | hh <;> omega
    have hFJ := hclosed _ _ (hF hJh) hJz
    have hσj := hσ Bj hBjz hBj
    have hh := hJMax Bj hBjz sx.J hJz (by rw [hσj, hBjJ]) hFJ
    rw [hσj, hBjhj] at hh
    omega
  split_ifs <;> omega

/-! ## Four-delay grid timing -/

private theorem grid_span {P : Params} (hgrid : ∀ s : Nat, P.slotTime s = (s : Time) * (4 * P.Δ))
    (s d : Nat) : P.slotTime (s + d) = P.slotTime s + 4 * P.Δ * (d : Time) := by
  rw [hgrid, hgrid]
  push_cast
  ring

/-- On the four-delay grid `t_s = s · 4Δ`, the timeout inequality at every slot is the numerical
bound `6Δ + ΔF ≤ 4Δ · δt`. -/
theorem timeout_grid_equation {P : Params} (ΔF : Time)
    (hgrid : ∀ s : Nat, P.slotTime s = (s : Time) * (4 * P.Δ)) :
    (∀ s, P.slotTime s + 6 * P.Δ + ΔF ≤ P.slotTime (s + P.δt)) ↔
      6 * P.Δ + ΔF ≤ 4 * P.Δ * (P.δt : Time) := by
  constructor
  · intro h
    linarith [h 0, grid_span hgrid 0 P.δt]
  · intro h s
    linarith [grid_span hgrid s P.δt]

/-- On the four-delay grid every slot is `4Δ` long. -/
theorem slotLen_of_grid {P : Params} (hgrid : ∀ s : Nat, P.slotTime s = (s : Time) * (4 * P.Δ)) :
    ∀ s, P.slotTime s + 4 * P.Δ ≤ P.slotTime (s + 1) := fun s => by
  simp only [grid_span hgrid s 1, Nat.cast_one, mul_one, le_refl]

/-- Selected-law reset dichotomy from native frontier-row extraction. No
stock cardinality budget or stock run is introduced by this assembly edge. -/
theorem reset_or_noAdvance_with {P : Params} {A : NodeAC P}
    {law : OnBlockLaw P A.Payload} {labels : RunTrace.EventLabels A}
    {proposer : Nat → Fin P.n} {dg : Digest (List (FG.Att P.n)) A.Payload}
    {H : Time → Set (Fin P.n)} {sg : A.Msg → Fin P.n} {tr : RunTrace A}
    {ini : Fin P.n → A.State} {ownOrigin : Fin P.n → Nat → A.Blk → Prop}
    (hrun : Growing.LocalRunWith law labels proposer dg H sg tr ini ownOrigin)
    {g T : Time}
    (hrows : ∀ y k att, y ∈ H (max (cutZ P g) (tr.time k)) → tr.SignAt y k att →
      tr.time k < T → HZ tr H g + 1 < att.h →
      ∃ Y ∈ (tr.state y k).fg.tree, ∃ a ∈ Y.fgPayload,
        a.val ∈ H (max (cutZ P g) (tr.time k)) ∧ a.h = HZ tr H g + 1) :
    (∃ a, IsReset tr H g a ∧ a ≤ T) ∨ NoAdvance tr H g T := by
  by_cases hadv : ∃ v k att, v ∈ H (max (cutZ P g) (tr.time k)) ∧ tr.SignAt v k att ∧
      tr.time k < T ∧ HZ tr H g + 1 ≤ att.h
  · obtain ⟨v, k, att, hv, hs, hk, hh⟩ := hadv
    obtain ⟨a, ha, hak⟩ := reset_of_height_advance_at_with hrun hv hs hh
      (hrows v k att hv hs hk)
    exact Or.inl ⟨a, ha, hak.trans hk.le⟩
  · refine Or.inr fun v k att hv hs hk => ?_
    by_contra h
    exact hadv ⟨v, k, att, hv, hs, hk, by omega⟩

section Edges

variable {P : Params} {A : NodeAC P} {sg : A.Msg → Fin P.n} {runs : ACRun A sg}

/-- Reset or no advance: by a horizon of the bundled premises, either a reset happens by `T` or
no signer honest at its signing and at `c_z` signs above `HZ` before `T`. A high signing gives
the reset by leaf 1, with fewer than `q` faulty nodes at `max c_z t_k ≤ b` (`Premises.faults`,
`Premises.snapshot`). -/
theorem reset_or_noAdvance {hold : Time} :
    ∀ {cm βK tr H proposer dg g ΔF b T},
      runs.Run cm proposer dg H tr → Premises tr H cm βK proposer dg sg g ΔF b hold → T ≤ b →
      (∃ a, IsReset tr H g a ∧ a ≤ T) ∨ NoAdvance tr H g T := by
  intro cm βK tr H proposer dg g ΔF b T hrun hP hTb
  by_cases hadv : ∃ v k att, v ∈ H (max (cutZ P g) (tr.time k)) ∧ tr.SignAt v k att ∧
      tr.time k < T ∧ HZ tr H g + 1 ≤ att.h
  · obtain ⟨v, k, att, hv, hs, hk, hh⟩ := hadv
    have hrl := runs.run_local hrun
    obtain ⟨j, hj, hjb⟩ := hP.snapshot
    have hmax : max (cutZ P g) (tr.time k) ≤ b := max_le (hj.2.le.trans hjb) (hk.le.trans hTb)
    obtain ⟨a, ha, hak⟩ := reset_of_height_advance_at_from hrl
      (faults_lt_q hP.faults ((hrl.time_nonneg k).trans (le_max_right _ _)) hmax) hv hs hh
    exact Or.inl ⟨a, ha, hak.trans hk.le⟩
  · refine Or.inr fun v k att hv hs hk => ?_
    by_contra h
    exact hadv ⟨v, k, att, hv, hs, hk, by omega⟩

/-- **The rise under vote latency `D`** over the supplier `O`, by induction on the remaining
rounds `r`. A warm proposal at or above `HZ + 1` gives the reset by leaf 10 under latency
(`reset_of_high_proposal_within_of_healing`). Otherwise the proposal gap gives an honest proposal
`x` in `[u + δt, u + δt + G - 1]`; leaf 11 puts it one height above the warm proposal in its
proposer's store, which has the warm proposal's replay state (`proposal_mem_at_from`,
`σ_eq_honest_at_from`), and the induction hypothesis applies at `x`. The spacing gives `δt ≥ 2`
with `ΔF > 0`, and every slot time is read from `ProposesAt`. -/
theorem rise_reset_rounds_within_of {hold : Time} (O : ACHealing A sg runs hold)
    {cm proposer dg H} {tr : RunTrace A} {βK : ℚ} {g ΔF b T D : Time}
    {s₀ N Gp M : Nat} {isTop : Prop} {J : A.Blk}
    (hβ : βK ≤ 1 / 2) (hframe : SlotWindowWithin tr H O.reportDelay s₀ N M isTop J)
    (hrun : runs.Run cm proposer dg H tr) (hP : Premises tr H cm βK proposer dg sg g ΔF b hold)
    (hlat : VoteLatencyAt tr H D) (hD : 0 ≤ D)
    (hsp : ∀ s, shiftDelay P O.reportDelay (P.slotTime (s + 1) + 2 * P.Δ) + ΔF ≤
      P.slotTime (s + P.δt))
    (hm : gbar g + 4 * P.Δ ≤ P.slotTime s₀) (hfol : O.follow ≤ P.δt) (hG : 1 ≤ Gp)
    (hgp : ProposalGap tr H proposer Gp s₀ N)
    (hmb : shiftDelay P O.reportDelay (P.slotTime N + 2 * P.Δ) ≤ b)
    (hTb : T ≤ b) (hna : NoAdvance tr H g T) :
    ∀ (r : Nat) {u : Nat} {z : Fin P.n} {kB : Nat} {B : A.Blk},
      s₀ ≤ u → s₀ + O.warmup ≤ u → u + r * (P.δt + Gp - 1) + 1 ≤ N →
      shiftDelay P O.reportDelay (P.slotTime (u + r * (P.δt + Gp - 1) + 1) + 2 * P.Δ) ≤ T →
      shiftDelay P O.reportDelay (P.slotTime (u + r * (P.δt + Gp - 1) + 1) + 2 * P.Δ) + D ≤ b →
      z ∈ H (P.slotTime u + P.Δ) → z = proposer u → tr.ProposesAt z kB B → B.slot = u →
      HZ tr H g + 1 ≤ ((tr.state z (kB + 1)).fg.σ B.root).h + r →
      ∃ a, IsReset tr H g a ∧
        a ≤ shiftDelay P O.reportDelay (P.slotTime (u + r * (P.δt + Gp - 1) + 1) + 2 * P.Δ) +
          D := by
  intro r
  have hrl := runs.run_local hrun
  have hnc := hP.noColl
  have hΔ := P.hΔ
  have hdF := hP.sync.deltaF
  have hmono := P.slotTime_strictMono.monotone
  have hδ2 : 2 ≤ P.δt := by
    by_contra h1
    have h := hsp 0
    have := hmono (show 0 + P.δt ≤ 0 + 1 by omega)
    rw [shiftDelay_eq_add] at h
    have : 0 ≤ (O.reportDelay : Time) * P.Δ := by positivity
    linarith
  induction r with
  | zero =>
    intro u z kB B hs₀u hwarm hN hT hTD hz hdes hB hBs hrise
    simpa only [Nat.zero_mul, Nat.add_zero] using
      reset_of_high_proposal_within_of_healing O hβ hframe hrun hP hlat hD hm hwarm
        (by simpa using hN) hmb (by simpa using hTD) hz hdes hB hBs (by simpa using hrise)
  | succ r ih =>
    intro u z kB B hs₀u hwarm hN hT hTD hz hdes hB hBs hrise
    have hmul : (r + 1) * (P.δt + Gp - 1) = r * (P.δt + Gp - 1) + (P.δt + Gp - 1) :=
      Nat.succ_mul r _
    have htime := P.slotTime_strictMono (show u + 1 < u + (r + 1) * (P.δt + Gp - 1) + 1 by omega)
    have hstrict : shiftDelay P O.reportDelay (P.slotTime (u + 1) + 2 * P.Δ) < T := by
      rw [shiftDelay_eq_add] at hT ⊢
      linarith
    by_cases hh : HZ tr H g + 1 ≤ ((tr.state z (kB + 1)).fg.σ B.root).h
    · obtain ⟨a, ha, hat⟩ := reset_of_high_proposal_within_of_healing O hβ hframe hrun hP hlat
        hD hm hwarm (by omega) hmb (by rw [shiftDelay_eq_add] at hTD ⊢; linarith) hz hdes hB hBs hh
      exact ⟨a, ha, by rw [shiftDelay_eq_add] at hat ⊢; linarith⟩
    obtain ⟨x, hxl, hxr, hpx, kX, X, hX, hXs⟩ := hgp (u + P.δt) (by omega) (by omega)
    have htX : tr.time kX = P.slotTime x := by rw [hX.2.2, hXs]
    have hpx0 : proposer x ∈ H (tr.time kX) := hrl.antitone (by rw [htX]; linarith) hpx
    obtain ⟨hBp, -, hcross⟩ := round_of_warm_at_of_healing O hβ hP.committee hframe hrun hnc
      hP.sync hP.awake hP.faults hP.catchUp hP.noRestart hP.slotLen hsp hP.snapshot hm hs₀u
      hwarm hfol hP.timeoutDelay hxl (by omega) hmb hP.nonempty hTb hna
      hstrict hz hdes hB hBs hpx0 rfl hX hXs
    have htB : tr.time kB = P.slotTime u := by rw [hB.2.2, hBs]
    have hz0 : z ∈ H (tr.time kB) := hrl.antitone (by rw [htB]; linarith) hz
    have hBm := proposal_mem_at_from hrl (runs.run_requirements hrun) (runs.run_root hrun) hnc
      hz0 hB
    have hσ := σ_eq_honest_at_from hrl hnc (hrl.time_nonneg kB)
      (fun q hq => hrl.time_mono (by omega)) hz0 (hrl.time_nonneg kX)
      (fun q hq => hrl.time_mono (by omega)) hpx0 hBm hBp
    rw [← hσ] at hcross
    have hnext : x + r * (P.δt + Gp - 1) + 1 ≤ u + (r + 1) * (P.δt + Gp - 1) + 1 := by omega
    have hsx : shiftDelay P O.reportDelay
          (P.slotTime (x + r * (P.δt + Gp - 1) + 1) + 2 * P.Δ) ≤
        shiftDelay P O.reportDelay
          (P.slotTime (u + (r + 1) * (P.δt + Gp - 1) + 1) + 2 * P.Δ) :=
      shiftDelay_le _ (by linarith [hmono hnext])
    obtain ⟨a, ha, hat⟩ := ih (u := x) (by omega) (by omega) (hnext.trans hN)
      (hsx.trans hT) (by linarith) hpx rfl hX hXs (by omega)
    exact ⟨a, ha, by linarith⟩

/-- The rise contract over the supplier `O`: the latency-`0` case of
`rise_reset_rounds_within_of` (`voteLatency_zero_from`). -/
theorem rise_reset_rounds_at_of {hold : Time} (O : ACHealing A sg runs hold) :
    rise_reset_rounds_at A sg O := by
  intro cm proposer dg H tr βK g ΔF b T s₀ N G M isTop J hβ hcom hframe hrun hnc hsvc
    hawake hf hcatch hnr hsl hsp hsnap hm hfol hG htd hgp hmb hHb hTb hna r u z kB B hs₀u hwarm
    hN hT hz hdes hB hBs hrise
  simpa only [add_zero] using rise_reset_rounds_within_of O hβ hframe hrun
    ⟨hcom, hnc, hsvc, hawake, hf, hcatch, hnr, htd, hsl, hsnap, hHb⟩
    (voteLatency_zero_from (runs.run_local hrun)) le_rfl hsp hm hfol hG hgp hmb hTb hna r
    hs₀u hwarm hN hT (by rw [add_zero]; exact hT.trans hTb) hz hdes hB hBs hrise

/-- **The milestone key lag** between independently honest observations, after a call of `z` at or
after the relay deadline of `i` (`Healing.key_le_of_relay` at the two observations). -/
theorem frameKey_lag_obs_from {proposer : Nat → Fin P.n}
    {dg : Digest (List (FG.Att P.n)) A.Payload} {H : Time → Set (Fin P.n)}
    {tr : RunTrace A} {ini : Fin P.n → A.State} {hold : Time}
    (h : Consensus.Goldilocks.Growing.LocalRun proposer dg H sg tr ini)
    (hnc : Compose.NoCollRun dg tr) {g ΔF b κ : Time}
    (hf : ∀ t, 0 ≤ t → t ≤ b → (H t)ᶜ.ncard < 2 * P.fg.q - P.n)
    (hsvc : Service tr H g ΔF b hold) (hcatch : CatchRun tr H g κ)
    {x z : Fin P.n} {i m : Nat} (hx : x ∈ H (tr.time i)) (hz : z ∈ H (tr.time m))
    (him : tr.time i ≤ tr.time m) (hmb : tr.time m ≤ b)
    (hcall : ∃ j < m, tr.IsCall z j ∧ tr.deadline z j (max (tr.time i) g) P.Δ ≤ tr.time j)
    (hcm : gbar g + κ ≤ tr.time m) :
    frameKey A (tr.state x i).fg ≤ frameKey A (tr.state z m).fg := by
  have hi0 := h.time_nonneg i
  have hm0 := h.time_nonneg m
  have hxle : ∀ k < i, tr.time k ≤ tr.time i := fun k hk => h.time_mono hk.le
  have hzle : ∀ k < m, tr.time k ≤ tr.time m := fun k hk => h.time_mono hk.le
  have hfmi : (H (max (tr.time i) (tr.time m)))ᶜ.ncard < 2 * P.fg.q - P.n := by
    rw [max_eq_right him]; exact hf _ hm0 hmb
  have hRx := h.reachable_at hi0 hxle hx
  have hRz := h.reachable_at hm0 hzle hz
  have hcoh := Compose.Growing.honest_blocks_coherent_local h hnc
  have subx : (tr.state x i).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ hX => ⟨x, i, tr.time i, hi0, hxle, hx, hX⟩
  have subz : (tr.state z m).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ hX => ⟨z, m, tr.time m, hm0, hzle, hz, hX⟩
  obtain ⟨_, hJx, _, ⟨Bj, hBj, hBjJ, hBjhj⟩, _, hmax, _⟩ :=
    Store.cache_invariants _ _ _ _ hRx
  have hjust : (tr.state x i).fg.J ∈ (tr.state x i).fg.tree ∧
      ∃ B ∈ (tr.state x i).fg.tree,
        ((tr.state x i).fg.σ B.root).J = (tr.state x i).fg.J.root ∧
        ((tr.state x i).fg.σ B.root).hj = (tr.state x i).fg.hj ∧
        (tr.state x i).fg.hj < ((tr.state x i).fg.σ B.root).h ∧
        (tr.state x i).fg.Anc (tr.state x i).fg.J B := by
    obtain ⟨E, hE, hEr, hEB, _⟩ := Store.J_entry_hj P A.Payload hRx hBj
    have he : E = (tr.state x i).fg.J := hcoh.1 (subx hE) (subx hJx) (hEr.trans hBjJ)
    exact ⟨hJx, Bj, hBj, hBjJ, hBjhj,
      hBjhj ▸ Healing.Store.hj_lt_h hRx hBj, he ▸ hEB⟩
  apply frameKey_lag_with hmax hjust ?_
    (Store.cache_invariants _ _ _ _ hRz).2.2.2.2.1
    (Healing.Store.hj_lt_hmax_of_reachable hRz)
    (fun _ hBz hBx => σ_eq_honest_at_from h hnc hm0 hzle hz hi0 hxle hx hBz hBx)
    (fun _ _ hBC hC => h.held_anc_at hnc hm0 hzle hz (hBC.mono subx) hC)
    (fun _ hB hh => held_of_relay_le_at_from h hnc hsvc hcatch hi0 hx hz hfmi hB hh hxle hcall
      hcm) ?_ ((Healing.jMax_iff _).mp (Healing.jMax_of_reachable hRz))
  · rcases Store.J_self_entry hRx with ⟨he, hh⟩ | he
    · exact Or.inl ⟨congrArg (·.root) he, hh⟩
    · exact Or.inr he.1
  · intro hlt
    exact Healing.Store.F_anc_of_hj_lt_of_safe hRz hRx hcoh subz subx (hf _ hm0 hmb)
      (held_atts_safe_at_from h hm0 hzle hz hi0 hxle hx le_rfl him) hJx hlt

/-- A milestone key that is constant over the cuts of `[lo, hi]` of nodes honest at them gives a
`FrameWindow`, when `hi ≤ b`: `J` from agreement at equal `h_j`. -/
theorem frameWindow_of_frameKey_eq_obs_from {proposer : Nat → Fin P.n}
    {dg : Digest (List (FG.Att P.n)) A.Payload} {H : Time → Set (Fin P.n)}
    {tr : RunTrace A} {ini : Fin P.n → A.State}
    (h : Consensus.Goldilocks.Growing.LocalRun proposer dg H sg tr ini)
    (hnc : Compose.NoCollRun dg tr) {b : Time}
    (hf : ∀ t, 0 ≤ t → t ≤ b → (H t)ᶜ.ncard < 2 * P.fg.q - P.n)
    {lo hi : Time} (hhi : hi ≤ b)
    (hK : ∀ y z i m, y ∈ H (tr.time i) → z ∈ H (tr.time m) → lo ≤ tr.time i →
      tr.time i ≤ hi → lo ≤ tr.time m → tr.time m ≤ hi →
      frameKey A (tr.state y i).fg = frameKey A (tr.state z m).fg) :
    ∃ M isTop J, FrameWindow tr H lo hi M isTop J := by
  have hle : ∀ i k, k < i → tr.time k ≤ tr.time i := fun _ _ hk => h.time_mono hk.le
  obtain ⟨M, isTop, J, h1, h2, h3⟩ := frameData_of_frameKey_eq
    (fun y i => y ∈ H (tr.time i)) tr.time (fun y i => (tr.state y i).fg)
    (P.genesisBlock A.genesisPayload) hK
    (fun y z i m hy hz _ hi _ hm he =>
      Healing.Store.J_eq_of_cache_hj_eq_of_safe
        (h.reachable_at (h.time_nonneg i) (hle i) hy)
        (h.reachable_at (h.time_nonneg m) (hle m) hz)
        (Compose.Growing.honest_blocks_coherent_local h hnc)
        (fun _ hX => ⟨y, i, tr.time i, h.time_nonneg i, hle i, hy, hX⟩)
        (fun _ hX => ⟨z, m, tr.time m, h.time_nonneg m, hle m, hz, hX⟩)
        (hf _ ((h.time_nonneg i).trans (le_max_left _ _)) (max_le (hi.trans hhi) (hm.trans hhi)))
        (held_atts_safe_at_from h (h.time_nonneg i) (hle i) hy (h.time_nonneg m) (hle m) hz
          (le_max_left _ _) (le_max_right _ _))
        he)
  exact ⟨M, isTop, J, ⟨h1, h2, h3⟩⟩

/-! ## Truncation after the horizon -/

/-- Service is read only at honest cuts, which the truncation projects; relay ancestry over the
truncated honest blocks is ancestry over `H`'s. -/
private theorem service_truncH {tr : RunTrace A} {H : Time → Set (Fin P.n)} {g ΔF b' hold : Time}
    (hs : Service tr H g ΔF b' hold) (b : Time) : Service tr (truncH H b) g ΔF b' hold where
  deltaF := hs.deltaF
  message x i m hx hm y j hy := hs.message x i m hx.1 hm y j hy.1
  block x i B hx hB y j hy := hs.block x i B hx.1 hB y j hy.1
  relay x i B hx hB hg y j hy hj hd hF :=
    hs.relay x i B hx.1 hB hg y j hy.1 hj hd (Anc.mono (honestBlocksAt_truncH_subset b) hF)
  signedRow x i att hx hsg hxh y j hy :=
    hs.signedRow x i att hx.1 hsg (fun k hk hs' ht h0 => (hxh k hk hs' ht h0).1) y j hy.1
  hold_le := hs.hold_le

/-- **The premises on the honest sets truncated after `b`**, with restarts bounded only up to
`b`. Committee faults, faults, service, wakefulness and catch-up read honesty up to `b`, or only
in hypotheses, where the truncation is `H` or a subset of it; a restart honest on the truncation
is at a time `≤ b`, so `NoRestartUpTo` bounds it. The run on the truncation is
`ACRun.run_truncH`. -/
theorem premises_truncH {cm : Time → Finset (Fin P.n)} {βK : ℚ} {proposer : Nat → Fin P.n}
    {dg : Digest (List (FG.Att P.n)) A.Payload} {tr : RunTrace A} {H : Time → Set (Fin P.n)}
    {g ΔF b hold : Time} (hcom : CommitteeFaultsUpTo βK cm H g b) (hnc : Compose.NoCollRun dg tr)
    (hsvc : Service tr H g ΔF b hold) (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hf : ∀ t, 0 ≤ t → t ≤ b → 3 * (H t)ᶜ.ncard ≤ P.n - 1) (hcatch : CatchRun tr H g (2 * P.Δ))
    (hnr : NoRestartUpTo A tr H (gbar g) b)
    (htd : ∀ s, P.slotTime s + 6 * P.Δ + ΔF ≤ P.slotTime (s + P.δt))
    (hsl : ∀ s, P.slotTime s + 4 * P.Δ ≤ P.slotTime (s + 1))
    (hsnap : ∃ k, FirstCutAfter tr k (cutZ P g) ∧ tr.time k ≤ b) (hH : (H b).Nonempty) :
    Premises tr (truncH H b) cm βK proposer dg sg g ΔF b hold where
  committee t d ht htb hd hdb hne := by
    simpa only [truncH_eq_of_le hdb] using hcom t d ht htb hd hdb hne
  noColl := hnc
  sync := service_truncH hsvc b
  awake y t hy := hawake y t hy.1
  faults t ht htb := by simpa only [truncH_eq_of_le htb] using hf t ht htb
  catchUp := catchRun_truncH hcatch b
  noRestart y k hy hk := hnr y k hy.1 hk hy.2
  timeoutDelay := htd
  slotLen := hsl
  snapshot := hsnap
  nonempty := hH.mono fun _ hy => ⟨hy, le_rfl⟩

/-- The premises at `b` restrict to the honest sets truncated after `b` (`premises_truncH`): every
field reads the truncation where it reads `H` up to `b`, and its restarts are bounded by the
whole-run bound. -/
theorem premises_restrict_truncH {cm : Time → Finset (Fin P.n)} {βK : ℚ}
    {proposer : Nat → Fin P.n} {dg : Digest (List (FG.Att P.n)) A.Payload} {tr : RunTrace A}
    {H : Time → Set (Fin P.n)} {g ΔF b hold : Time}
    (h : Premises tr H cm βK proposer dg sg g ΔF b hold) :
    Premises tr (truncH H b) cm βK proposer dg sg g ΔF b hold :=
  premises_truncH h.committee h.noColl h.sync h.awake h.faults h.catchUp
    (fun y k hy hk _ => h.noRestart y k hy hk) h.timeoutDelay h.slotLen h.snapshot h.nonempty

/-- Vote latency on the honest sets truncated after `b`: the signing source extends the report
in the reporter's store, hence over the truncated honest blocks. -/
private theorem voteLatency_truncH {hold : Time} (O : ACHealing A sg runs hold)
    {cm proposer dg H tr} (hrun : runs.Run cm proposer dg H tr) (hnc : Compose.NoCollRun dg tr)
    {D : Time} (hlat : VoteLatencyAt tr H D) (b : Time) : VoteLatencyAt tr (truncH H b) D := by
  have hrl := runs.run_local hrun
  refine ⟨fun y i R hR hy => ?_⟩
  obtain ⟨k, hik, hk, C, s, hc, hh, hRC, j, hij, hjk, hC⟩ := hlat.attests y i R hR hy.1
  have htj := (hrl.time_mono hjk).trans hk
  have hyj := hrl.antitone htj hy.1
  have hle : ∀ q < j, tr.time q ≤ tr.time j := fun q hq => hrl.time_mono hq.le
  have hj0 := hrl.time_nonneg j
  have hanc := hrl.held_anc_at hnc hj0 hle hyj hRC
    (O.report_in_frame hrun hyj hC).1
  exact ⟨k, hik, hk, C, s, hc, hh,
    honest_anc_of_store_anc_at_from (H := truncH H b) hj0 hle ⟨hyj, htj.trans hy.2⟩ hanc,
    j, hij, hjk, hC⟩

/-- **The real-time reset** over the supplier `O`, on the honest sets truncated after the horizon
`b` (`premises_truncH` supplies the premises from restarts bounded up to `b`). -/
theorem exists_reset_within {hold : Time} (O : ACHealing A sg runs hold)
    {cm proposer dg H tr} {βK : ℚ} {g ΔF b r D : Time} {Gp L : Nat}
    (hβ : βK ≤ 1 / 2) (hgrid : ∀ s : Nat, P.slotTime s = (s : Time) * (4 * P.Δ))
    (hrun : runs.Run cm proposer dg H tr)
    (hP : Premises tr (truncH H b) cm βK proposer dg sg g ΔF b hold)
    (hlat : VoteLatencyAt tr H D) (hD : 0 ≤ D)
    (hΔF : 6 * P.Δ + (D + (O.reportDelay : Time) * P.Δ) + ΔF ≤ 4 * P.Δ * (P.δt : Time))
    (hG : 1 ≤ Gp) (hL : O.warmup + Gp ≤ L + 1)
    (hgr : gbar g ≤ r) (hcz : cutZ P g + P.Δ + 1 ≤ r + 4 * P.Δ)
    (hgp : ∀ s₀ N : Nat, r + 4 * P.Δ ≤ P.slotTime s₀ →
      P.slotTime N + 2 * P.Δ < r + (16 * (L : Time) + 24 * ((P.δt + Gp - 1 : Nat) : Time) + 52) *
        P.Δ + 4 * (D + (O.reportDelay : Time) * P.Δ) →
      ProposalGap tr H proposer Gp s₀ N)
    (hb : r + (16 * (L : Time) + 24 * ((P.δt + Gp - 1 : Nat) : Time) + 52) * P.Δ +
      4 * (D + (O.reportDelay : Time) * P.Δ) ≤ b) :
    ∃ a, IsReset tr H g a ∧
      a ≤ r + (16 * (L : Time) + 24 * ((P.δt + Gp - 1 : Nat) : Time) + 52) * P.Δ +
        4 * (D + (O.reportDelay : Time) * P.Δ) := by
  classical
  set B := r + (16 * (L : Time) + 24 * ((P.δt + Gp - 1 : Nat) : Time) + 52) * P.Δ +
    4 * (D + (O.reportDelay : Time) * P.Δ) with hBdef
  set H' := truncH H b
  have hrun' := runs.run_truncH hrun b
  have hrl := runs.run_local hrun'
  have hnc := hP.noColl
  have hlat' := voteLatency_truncH O hrun hnc hlat b
  have hΔ : (1 : Time) ≤ P.Δ := P.hΔ
  have hGΔ : (0 : Time) ≤ (O.reportDelay : Time) * P.Δ := by positivity
  set ρ : Nat := P.δt + Gp - 1 with hρ
  let lo := r + 4 * P.Δ
  have hczlo : cutZ P g ≤ lo := by linarith
  have hczb : cutZ P g ≤ b := by
    have h1 : (0 : Time) ≤ (L : Time) * P.Δ := by positivity
    have h2 : (0 : Time) ≤ (ρ : Time) * P.Δ := by positivity
    rw [hBdef] at hb
    nlinarith
  have hf2 : ∀ t, 0 ≤ t → t ≤ b → (H' t)ᶜ.ncard < 2 * P.fg.q - P.n := fun t h0 htb =>
    P.fg.faults_lt_quorum_margin (hP.faults t h0 htb)
  -- without an advance before `B` there is no high signing
  rcases reset_or_noAdvance hrun' hP hb with ⟨a, ha, hab⟩ | hna
  · exact ⟨a, (isReset_truncH_iff hczb (hab.trans hb)).mp ha, hab⟩
  -- the pigeonhole over the key, four attempts of length `len`
  let slack := 2 * P.Δ - 1 + (D + (O.reportDelay : Time) * P.Δ)
  let len : Nat → Time := fun v =>
    riseLen (4 * P.Δ * ((L : Time) + 2)) (4 * P.Δ * (ρ : Time)) slack (HZ tr H' g) v
  have hlen : ∀ v, 0 ≤ len v := fun v =>
    Healing.riseLen_nonneg (by positivity) (by positivity) (by dsimp [slack]; linarith) _ v
  have hsum : lo + ∑ j ∈ Finset.range 4, (len (2 * HZ tr H' g + j) + 2 * P.Δ) = B - 4 := by
    simp only [len, Finset.sum_range_succ, Finset.sum_range_zero, Healing.riseLen_eq, riseRounds,
      Nat.add_sub_cancel_left]
    norm_num
    dsimp [lo, slack]
    rw [hBdef]
    ring
  obtain ⟨v, hv, hv3, a, ha, hav, hK⟩ := Healing.exists_const_window_seq_of_mem
    (fun y i => y ∈ H' (tr.time i)) tr.time (fun y i => frameKey A (tr.state y i).fg)
    (2 * HZ tr H' g) 3 len hlen (show (0 : Time) ≤ 2 * P.Δ by linarith) (lo := lo) (T := B)
    (fun y i hy hi hiB => by
      have hib : tr.time i ≤ b := hiB.le.trans hb
      have hczi : cutZ P g ≤ tr.time i := hczlo.trans hi
      have hmx : max (cutZ P g) (tr.time i) = tr.time i := max_eq_right hczi
      obtain ⟨hsnap, hcall⟩ := snapshotCall_of_awake_at_from hrl hP.awake hy (by linarith) hib
      exact frameKey_bounds
        (HZ_le_hmax_at_from hrl hnc hP.sync hP.catchUp
          (hP.nonempty.mono (hrl.antitone hczb)) hsnap hy
          (by rw [hmx]; exact hf2 _ (hrl.time_nonneg i) hib) hcall (by linarith))
        (hmax_le_of_noAdvance_at_from hrl hna hy
          (by rw [hmx]; exact faults_lt_q hP.faults (hrl.time_nonneg i) hib) hiB))
    (fun x z i k hx hz hi _ hik hk => by
      have hkb : tr.time k ≤ b := hk.le.trans hb
      exact frameKey_lag_obs_from hrl hnc hf2 hP.sync hP.catchUp hx hz (by linarith) hkb
        (callLag_of_awake_at_from hrl hP.awake hczlo hz hi hik hkb) (by linarith))
    (by rw [hsum]; linarith)
  have hpart : ∑ j ∈ Finset.range (v - 2 * HZ tr H' g + 1), (len (2 * HZ tr H' g + j) + 2 * P.Δ)
      ≤ ∑ j ∈ Finset.range 4, (len (2 * HZ tr H' g + j) + 2 * P.Δ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun j _ _ => add_nonneg (hlen _) (by linarith))
  have hend : a + len v ≤ B - 4 := by linarith
  obtain ⟨M, isTop, J, hwin⟩ := frameWindow_of_frameKey_eq_obs_from hrl hnc hf2
    (show a + len v ≤ b by linarith) (fun y z i m hy hz hi₁ hi₂ hm₁ hm₂ => by
      rw [hK y i hy hi₁ hi₂, hK z m hz hm₁ hm₂])
  -- the first slot in the window starts the proposal gap
  obtain ⟨s₀, hslo, hshi⟩ := exists_slot_align_of_grid (P := P) hgrid a (by
    have : (0 : Time) ≤ lo := by
      have : (0 : Time) ≤ gbar g := le_max_right _ _
      linarith
    linarith)
  have halign := Int.le_sub_one_of_lt hshi
  set rr := riseRounds (HZ tr H' g) v
  set N := s₀ + L + rr * ρ + 1 with hNdef
  have hNt : P.slotTime N + 2 * P.Δ + (D + (O.reportDelay : Time) * P.Δ) ≤ a + len v := by
    have hlv : len v = 4 * P.Δ * ((L : Time) + 2) + (rr : Time) * (4 * P.Δ * (ρ : Time)) +
        slack := Healing.riseLen_eq _ _ _ _ _
    rw [hlv, hgrid N, hNdef]
    dsimp [slack]
    nlinarith only [halign]
  have hmono := P.slotTime_strictMono.monotone
  have hmb : shiftDelay P O.reportDelay (P.slotTime N + 2 * P.Δ) ≤ b := by
    rw [shiftDelay_eq_add]; linarith
  have hgpN : ProposalGap tr H' proposer Gp s₀ N := by
    intro c hc hcN
    obtain ⟨x, hxl, hxr, hx, hQ⟩ := hgp s₀ N (by linarith) (by linarith) c hc hcN
    have hxN : P.slotTime x + P.Δ ≤ P.slotTime N + 2 * P.Δ := by
      linarith [hmono (show x ≤ N by omega)]
    exact ⟨x, hxl, hxr, ⟨hx, by linarith⟩, hQ⟩
  obtain ⟨u, hul, hur, hpu, kB, Bk, hB, hBs⟩ := hgpN (s₀ + O.warmup) (by omega) (by omega)
  have huN : u + rr * ρ + 1 ≤ N := by omega
  have hts₀ : P.slotTime s₀ ≤ P.slotTime u := hmono (by omega)
  have htuN : P.slotTime u ≤ P.slotTime N := hmono (by omega)
  have hu0 : (0 : Time) ≤ P.slotTime u := by rw [hgrid]; positivity
  have hrise := rounds_le_warm_proposal_at_of_healing O hrun' hnc hwin
    (fun y i hy h1 h2 => hK y i hy h1 h2) hv (hslo.trans hts₀) (by linarith)
    (hrl.antitone (by linarith) hpu) rfl hB hBs
    (hf2 _ hu0 (by linarith))
  -- the rise under latency
  have hsp : ∀ s, shiftDelay P O.reportDelay (P.slotTime (s + 1) + 2 * P.Δ) + ΔF ≤
      P.slotTime (s + P.δt) := by
    intro s
    simp only [shiftDelay_eq_add, grid_span hgrid s, Nat.cast_one, mul_one]
    linarith
  have hend' : shiftDelay P O.reportDelay
      (P.slotTime (u + rr * (P.δt + Gp - 1) + 1) + 2 * P.Δ) ≤
      P.slotTime N + 2 * P.Δ + (O.reportDelay : Time) * P.Δ := by
    rw [shiftDelay_eq_add]
    linarith [hmono huN]
  obtain ⟨a', ha', hat⟩ := rise_reset_rounds_within_of O hβ
    (hwin.mono hslo (by rw [shiftDelay_eq_add]; linarith)) hrun' hP hlat' hD hsp
    (by linarith) (O.follow_le hrun' hP) hG hgpN hmb hb hna rr (by omega) hul huN
    (by linarith) (by linarith) hpu rfl hB hBs hrise
  have hab : a' ≤ B := by linarith
  exact ⟨a', (isReset_truncH_iff hczb (hab.trans hb)).mp ha', hab⟩

end Edges

section SelectedReset

variable {P : Params} {A : NodeAC P} {ι : Type} {K : QuorumFamily ι P.n}
  {tr : RunTrace A} {H : Time → Set (Fin P.n)}
  {law : OnBlockLaw P A.Payload} {labels : RunTrace.EventLabels A}
  {proposer : Nat → Fin P.n} {dg : Digest (List (FG.Att P.n)) A.Payload}
  {sg : A.Msg → Fin P.n} {ini : Fin P.n → A.State}
  {ownOrigin : Fin P.n → Nat → A.Blk → Prop}

/-- A selected-law run reaches a reset within the sequential four-frame budget.
The native protocol supplies replay geometry, delivery, safety and accepted-step
placement. A constant frame window is derived, not assumed. The start is nonnegative
so that its derived frame admits a natural-number slot alignment. -/
theorem selectedTimedReset :
  Growing.LocalRunWith law labels proposer dg H sg tr ini ownOrigin →
  ∀ (facts : SelectedQuorumFacts K tr H) (_crossing : SelectedCrossingFacts facts)
    (E : FGExecution P.fg K) (g r b D reportDelay : Time) (Gp L W : Nat),
  let ρ := P.δt + Gp - 1
  let T := r + (16 * (L : Time) + 24 * (ρ : Time) + 52) * P.Δ +
    4 * (D + reportDelay)
  let lo := r + 4 * P.Δ
  0 ≤ r → 0 ≤ D → 0 ≤ reportDelay → 1 ≤ Gp → 1 ≤ P.δt → W + Gp ≤ L + 1 →
  T ≤ b →
  (∀ horizon ∈ tr.observationHorizon, b ≤ horizon) →
  (∀ s : Nat, P.slotTime s = (s : Time) * (4 * P.Δ)) →
  6 * P.Δ + D + reportDelay ≤ 4 * P.Δ * (P.δt : Time) →
  (∀ y k att, y ∈ H (tr.time k) → tr.SignAt y k att → att.WellFormed) →
  (∀ y k att, y ∈ H (max (Healing.cutZ P g) (tr.time k)) →
    tr.SignAt y k att → HZ tr H g + 1 < att.h →
    ∃ Y ∈ (tr.state y k).fg.tree, ∃ a ∈ Y.fgPayload,
      a.val ∈ H (max (Healing.cutZ P g) (tr.time k)) ∧ a.h = HZ tr H g + 1) →
  (∀ y k C s, y ∈ H (tr.time k) → tr.CallAt y k (.fg (.attest C s)) →
    ((tr.state y k).fg.σ ((tr.state y k).fg.σ C.root).Th).h =
      ((tr.state y k).fg.σ C.root).h) →
  VoteLatencyAt tr H D →
  Coherent (tr.HonestBlocksAt H) →
  (∀ y i, y ∈ H (tr.time i) → lo ≤ tr.time i → tr.time i < T →
    HZ tr H g ≤ (tr.state y i).fg.hmax ∧
    (tr.state y i).fg.hj < (tr.state y i).fg.hmax) →
  (∀ y i, y ∈ H (tr.time i) → lo ≤ tr.time i → tr.time i < T →
    HZ tr H g + 1 < (tr.state y i).fg.hmax →
    ∃ Y ∈ (tr.state y i).fg.tree, ∃ a ∈ Y.fgPayload,
      a.val ∈ H (max (Healing.cutZ P g) (tr.time i)) ∧ a.h = HZ tr H g + 1) →
  (∀ x z i k, x ∈ H (tr.time i) → z ∈ H (tr.time k) →
    lo ≤ tr.time i → tr.time i < T → tr.time i + 2 * P.Δ ≤ tr.time k →
    tr.time k < T → frameKey A (tr.state x i).fg ≤ frameKey A (tr.state z k).fg) →
  (∀ y i, y ∈ H (tr.time i) → lo ≤ tr.time i → tr.time i < T →
    (tr.state y i).fg.J ∈ (tr.state y i).fg.tree ∧
    ∃ B ∈ (tr.state y i).fg.tree,
      ((tr.state y i).fg.σ B.root).J = (tr.state y i).fg.J.root ∧
      ((tr.state y i).fg.σ B.root).hj = (tr.state y i).fg.hj) →
  (∀ y i, y ∈ H (tr.time i) → lo ≤ tr.time i → tr.time i < T →
    ∀ cfg Q root j, facts.Counted y i cfg Q root j → facts.LiveBudget cfg b) →
  (∀ y z i k, y ∈ H (tr.time i) → z ∈ H (tr.time k) →
    lo ≤ tr.time i → tr.time i < T → lo ≤ tr.time k → tr.time k < T →
    ∀ a c : FG.Att P.n, (∃ Y ∈ (tr.state y i).fg.tree, a ∈ Y.fgPayload) →
      (∃ Y ∈ (tr.state z k).fg.tree, c ∈ Y.fgPayload) → a.val ∈ H b → ¬ FG.slashable a c) →
  (∀ s₀ N, lo ≤ P.slotTime s₀ → P.slotTime N + 2 * P.Δ + reportDelay + D < T →
    ProposalGap tr H proposer Gp s₀ N) →
  (∀ af bf M top J u z k B, lo ≤ af → bf < T →
    FrameWindow tr H af bf M top J → af ≤ P.slotTime u →
    P.slotTime (u + 1) + 2 * P.Δ + reportDelay + D ≤ bf →
    HonestProposal tr H proposer u z k B →
    M - 1 ≤ ((tr.state z (k + 1)).fg.σ B.root).h) →
  (∀ af bf M top J u z k B, lo ≤ af → bf < T →
    FrameWindow tr H af bf M top J → af ≤ P.slotTime u →
    P.slotTime (u + 1) + 2 * P.Δ + reportDelay + D ≤ bf →
    HonestProposal tr H proposer u z k B →
    ∃ y i R, y ∈ H (max (Healing.cutZ P g) (tr.time i + D)) ∧ ReportAt tr y i R ∧
      tr.time i ≤ P.slotTime (u + 1) + 2 * P.Δ + reportDelay ∧
      ((tr.state z (k + 1)).fg.σ B.root).h ≤ ((tr.state y i).fg.σ R.root).h) →
  (∀ af bf M top J s₀ u x z p kB kX B X,
    lo ≤ af → bf < T → FrameWindow tr H af bf M top J →
    af ≤ P.slotTime s₀ → s₀ + W ≤ u → u + P.δt ≤ x →
    P.slotTime (x + 1) + 2 * P.Δ + reportDelay + D ≤ bf →
    HonestProposal tr H proposer u z kB B → HonestProposal tr H proposer x p kX X →
    ∃ s s' Y, E.step s Y = some s' ∧
      (E.view s').h = ((tr.state p (kX + 1)).fg.σ X.root).h ∧
      facts.LiveBudget (E.index s) (tr.time kX) ∧
      ((tr.state z (kB + 1)).fg.σ B.root).h ≤ (E.view s).h ∧
      (((tr.state z (kB + 1)).fg.σ B.root).h = (E.view s).h →
        (∀ v ∈ H (tr.time kX), v ∈ (E.view s).prog ∨
          ∃ a ∈ (E.block Y).atts, a.val = v ∧ a.h = (E.view s).h ∧ a.T = (E.view s).Th) ∧
        (E.view s).ThSlot ≤ u ∧ (E.block Y).slot = x)) →
  ∃ a, IsReset tr H g a ∧ a ≤ T := by
  intro hrun facts crossing E g r b D reportDelay Gp L W ρ T lo
    hr hD hd hG hδ hL hTb hbh hgrid htimeout hwf hrows hentry hlat hcoh
    hbounds hfront hlag hcache hbudget hsafe hgap hheight hreport hstep
  classical
  have hmono := P.slotTime_strictMono.monotone
  have hΔ := P.hΔ
  have hΔone : (1 : Time) ≤ P.Δ := Int.add_one_le_iff.mpr hΔ
  have hρpos : 1 ≤ ρ := by dsimp [ρ]; omega
  rcases reset_or_noAdvance_with hrun (g := g) (T := T)
    (fun y k att hy hs _ => hrows y k att hy hs) with ⟨a, ha, hat⟩ | hna
  · exact ⟨a, ha, hat⟩
  have hmax : ∀ y i, y ∈ H (tr.time i) → lo ≤ tr.time i → tr.time i < T →
      (tr.state y i).fg.hmax ≤ HZ tr H g + 1 := by
    intro y i hy hil hit
    by_contra hn
    obtain ⟨Y, hY, att, hatt, hav, hah⟩ := hfront y i hy hil hit (by omega)
    obtain ⟨k, hk, hs⟩ := held_att_signed_at_with hrun (hrun.time_nonneg i)
      (fun q hq => hrun.time_mono hq.le) hy ⟨Y, hY, hatt⟩
      (hrun.antitone (le_max_right _ _) hav)
    have hki := hrun.time_mono hk.le
    have hh := hna att.val k att (hrun.antitone (max_le_max le_rfl hki) hav) hs
      (hki.trans_lt hit)
    omega
  let slack := 2 * P.Δ - 1 + D + reportDelay
  let len : Nat → Time := fun v => Healing.riseLen (4 * P.Δ * ((L : Time) + 2))
    (4 * P.Δ * (ρ : Time)) slack (HZ tr H g) v
  have hlen : ∀ v, 0 ≤ len v := fun v =>
    Healing.riseLen_nonneg (by positivity) (by positivity) (by dsimp [slack]; linarith) _ v
  have hsum : lo + ∑ j ∈ Finset.range 4, (len (2 * HZ tr H g + j) + 2 * P.Δ) = T - 4 := by
    simp only [len, Finset.sum_range_succ, Finset.sum_range_zero, Healing.riseLen_eq,
      riseRounds, Nat.add_sub_cancel_left]
    norm_num
    dsimp [lo, slack, T]
    ring
  obtain ⟨v, hvl, hvh, af, haf, hend, hkey⟩ := Healing.exists_const_window_seq_of_mem
    (fun y i => y ∈ H (tr.time i)) tr.time (fun y i => frameKey A (tr.state y i).fg)
    (2 * HZ tr H g) 3 len hlen (show (0 : Time) ≤ 2 * P.Δ by linarith)
    (lo := lo) (T := T)
    (fun y i hy hil hit => frameKey_bounds (hbounds y i hy hil hit).1
      (hmax y i hy hil hit))
    hlag (by rw [hsum]; linarith)
  have hpart : ∑ j ∈ Finset.range (v - 2 * HZ tr H g + 1),
      (len (2 * HZ tr H g + j) + 2 * P.Δ) ≤
      ∑ j ∈ Finset.range 4, (len (2 * HZ tr H g + j) + 2 * P.Δ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun j _ _ => add_nonneg (hlen _) (by linarith))
  have haflo : lo ≤ af := by linarith
  have hendT : af + len v < T := by linarith
  obtain ⟨M, top, J, hwin⟩ := frameWindow_of_frameKey_eq_obs_with facts crossing
    (fun horizon hh => hendT.le.trans (hTb.trans (hbh horizon hh)))
    hrun.time_mono hrun.time_nonneg hcoh
    (fun y i hy hi hj => hcache y i hy (haflo.trans hi) (hj.trans_lt hendT))
    (fun y i hy hi hj => hbudget y i hy (haflo.trans hi) (hj.trans_lt hendT))
    (fun y z i k hy hz hi hj hk hl =>
      hsafe y z i k hy hz (haflo.trans hi) (hj.trans_lt hendT)
        (haflo.trans hk) (hl.trans_lt hendT))
    (fun y z i k hy hz hi hj hk hl =>
      (hkey y i hy hi hj).trans (hkey z k hz hk hl).symm)
  obtain ⟨s₀, hslo, hshi⟩ := exists_slot_align_of_grid (P := P) hgrid af (by
    have : 0 ≤ lo := by dsimp [lo]; linarith
    linarith)
  let rr := riseRounds (HZ tr H g) v
  let N := s₀ + L + rr * ρ + 1
  have hdeadline : P.slotTime N + 2 * P.Δ + reportDelay + D ≤ af + len v := by
    have halign := Int.le_sub_one_of_lt hshi
    have hlv : len v = 4 * P.Δ * ((L : Time) + 2) +
        (rr : Time) * (4 * P.Δ * (ρ : Time)) + slack := Healing.riseLen_eq _ _ _ _ _
    rw [hlv, hgrid N]
    dsimp [N, slack]
    nlinarith only [halign]
  have hgp := hgap s₀ N (haflo.trans hslo) (hdeadline.trans_lt hendT)
  obtain ⟨u, hul, hur, hu, kB, B, hB, hBs⟩ :=
    hgp (s₀ + W) (by omega) (by dsimp [N]; omega)
  have hBP : HonestProposal tr H proposer u (proposer u) kB B := ⟨hu, rfl, hB, hBs⟩
  have huN : u + rr * ρ + 1 ≤ N := by dsimp [N]; omega
  have huTime : af ≤ P.slotTime u := hslo.trans (hmono (by omega))
  have hboundu : P.slotTime (u + 1) + 2 * P.Δ + reportDelay + D ≤ af + len v := by
    have := hmono (show u + 1 ≤ N by omega)
    linarith
  have hfloor := hheight af (af + len v) M top J u (proposer u) kB B
    haflo hendT hwin huTime hboundu hBP
  have hzk : proposer u ∈ H (tr.time kB) := by
    rw [hB.2.2, hBs]
    exact hrun.antitone (by linarith) hu
  have hkt : tr.time kB = P.slotTime u := by rw [hB.2.2, hBs]
  have huEnd : P.slotTime u ≤ af + len v := by
    have := hmono (Nat.le_succ u)
    linarith
  have hM := hwin.M_eq (proposer u) kB hzk (hkt ▸ huTime) (by rw [hkt]; exact huEnd)
  have hK := hkey (proposer u) kB hzk (hkt ▸ huTime) (by rw [hkt]; exact huEnd)
  have hrise : HZ tr H g + 1 ≤ ((tr.state (proposer u) (kB + 1)).fg.σ B.root).h + rr := by
    have hh := pred_add_riseRounds_of_key
      (HZ := HZ tr H g) (M := (tr.state (proposer u) kB).fg.hmax)
      (j := (tr.state (proposer u) kB).fg.hj) (by rw [← hK, frameKey_eq]) hvl
    rw [hM] at hh
    exact hh.trans (Nat.add_le_add_right hfloor _)
  have rise : ∀ q u z kB B, s₀ + W ≤ u → u + q * ρ + 1 ≤ N →
      HonestProposal tr H proposer u z kB B →
      HZ tr H g + 1 ≤ ((tr.state z (kB + 1)).fg.σ B.root).h + q →
      ∃ a, IsReset tr H g a ∧
        a ≤ P.slotTime (u + q * ρ + 1) + 2 * P.Δ + reportDelay + D := by
    intro q
    induction q with
    | zero =>
      intro u z kB B hlu hu hB hh
      obtain ⟨y, i, R, hy, hR, ht, hheight⟩ := hreport af (af + len v) M top J u z kB B
        haflo hendT hwin (hslo.trans (hmono (by omega)))
        (by have := hmono (show u + 1 ≤ N by simpa using hu); linarith) hB
      obtain ⟨a, ha, hab⟩ := reset_of_high_report_within_with hrun hwf hrows hentry hlat
        hy hR (by simpa using hh.trans hheight)
      refine ⟨a, ha, ?_⟩
      simpa only [Nat.zero_mul, Nat.add_zero] using
        (show a ≤ P.slotTime (u + 1) + 2 * P.Δ + reportDelay + D by linarith)
    | succ q ih =>
      intro u z kB B hlu hu hB hh
      have hmul := Nat.succ_mul q ρ
      obtain ⟨x, hxl, hxr, hx, kX, X, hX, hXs⟩ := hgp (u + P.δt) (by omega)
        (by dsimp [ρ] at *; omega)
      have hXP : HonestProposal tr H proposer x (proposer x) kX X := ⟨hx, rfl, hX, hXs⟩
      have hnext : x + q * ρ + 1 ≤ u + (q + 1) * ρ + 1 := by dsimp [ρ] at *; omega
      obtain ⟨s, s', Y, hs, hpost, hb, hp, hbits⟩ :=
        hstep af (af + len v) M top J s₀ u x z (proposer x) kB kX B X
          haflo hendT hwin hslo hlu hxl
          (by have := hmono (show x + 1 ≤ N by omega); linarith) hB hXP
      have hc : ((tr.state z (kB + 1)).fg.σ B.root).h + 1 ≤
          ((tr.state (proposer x) (kX + 1)).fg.σ X.root).h := by
        rw [← hpost]
        apply round_cross_at_with facts E hs hb hp
        · exact fun he => (hbits he).1
        · intro he
          obtain ⟨_, hage, hslot⟩ := hbits he
          rw [hslot]
          change (E.view s).ThSlot + P.δt ≤ x
          omega
      obtain ⟨a, ha, hat⟩ := ih x (proposer x) kX X (by omega) (hnext.trans hu) hXP (by omega)
      exact ⟨a, ha, hat.trans (by linarith [hmono hnext])⟩
  obtain ⟨a, ha, hat⟩ := rise rr u (proposer u) kB B hul huN hBP hrise
  exact ⟨a, ha, hat.trans (by linarith [hmono huN])⟩

end SelectedReset

end Consensus.Goldilocks.Generic

end
