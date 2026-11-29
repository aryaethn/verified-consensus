module
public import ConsensusLeanTest.Goldilocks.Runs.OneValidator.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Arith
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Reset
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Quorum
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Finality
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Boot
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AgreeSetting
@[expose] public section

/-! # The one-validator tick run through the run-level healing statements

On the one-validator tick run of `Goldilocks/Runs/OneValidator/Premises` (`n = 1`, `f = 0`, `Δ = 1`,
`k = δ_t = 2`, `t_s = 4s`, a tick at every time `t ≥ 0`, cut `i` at time `⌊i/8⌋`, no restart), with
`g = 0`, `Δ_F = 1`, `κ = 2Δ` and `G_p = 4`, the proved run-level healing statement HR.1
(`CutAndReset`) is applied to the run, its premises met outright (HR.3 is retired).

* **The parameters** (computed from the definitions): `ḡ = 0` (`gbar_zero`), `c_z = 12`
  (`cutZ_zero`), `H_z = 3` (`hz_zero`), `a_z = 16` (`aZ_zero`), `Θ = 12` (`theta_sp1`),
  `C_HS = 86` (`C_HS_sp1`), `A_HS = 173` (`A_HS_sp1`).
* (a) `healing_premises`: `GoldilocksRun`, `HSShared` (with `Healthy(0)` and `NoColl`),
  `Catch(2Δ)` and `Prop⁺(4)`.
* (b) `tickRun_cutAndReset` (HR.1): the conclusion read at these parameters.

With `n = 1` and `f = 0` this shows the premises consistent, not met with faults. -/

namespace Consensus.Goldilocks.Witness.One

open AC Node ChainFrame

/-- Every tick in the constructed run has its signing tag set. -/
theorem tickRun_allTicksSign :
    (tickRun N1 dg1).AllTicksSign (fun _ => v0) dg1 Set.univ := by
  intro y _ j t htick
  obtain ⟨x, fgDue, hg⟩ := htick
  obtain ⟨hj, ht⟩ := tickRun_groupAt_inv hg
  rw [eq_v0 rfl y, ht]
  have hj' : j = 8 * (j / 8) := by omega
  refine ⟨0, ?_⟩
  convert tickRun_groupAt (A := N1) (dg := dg1) rfl (j / 8) using 1

/-! ## The parameters -/

/-- `ḡ = 0` at `g = 0`. -/
theorem gbar_zero : gbar 0 = 0 := max_self 0

/-- `slot(ḡ) + 3 = 3` at `g = 0`. -/
theorem zN_zero : zN 0 = 3 := by
  have h := slotOf_nat 0
  rw [Nat.cast_zero] at h
  unfold zN
  rw [gbar_zero, h]

/-- `c_z = t_{slot(ḡ)+3} = 12` at `g = 0`. -/
theorem cutZ_zero : Healing.cutZ sp1.toParams 0 = 12 := by
  rw [cutZ_eq, zN_zero]; rfl

/-- `H_z = 3` at `g = 0`. -/
theorem hz_zero : Healing.HZ (tickRun N1 dg1) Set.univ 0 = 3 := by
  rw [hz_eq, zN_zero]

/-- The reset `a_z = 16` at `g = 0`. -/
theorem aZ_zero : aZ 0 = 16 := by
  unfold aZ; rw [zN_zero]; rfl

/-- `Θ = 4(k + 1)Δ = 12` (the optimistic confirmation is on by default). -/
theorem theta_sp1 : AC.Θ sp1 = 12 := by decide

/-- `C_HS = (8k + 49 + 4δ_t)Δ + Δ_F + 3G_p = 86` at `Δ_F = 1`, `G_p = 4`. -/
theorem C_HS_sp1 : Healing.C_HS sp1 1 4 = 86 := by decide

/-- `A_HS = 2C_HS + Δ = 173` at `Δ_F = 1`, `G_p = 4`. -/
theorem A_HS_sp1 : Healing.A_HS sp1 1 4 = 173 := by decide

/-! ## The premise bundles -/

/-- (a) **The premises of HR.3** at `g = 0`, `Δ_F = 1`, `κ = 2Δ`, `G_p = 4`: a Goldilocks
run with the HS shared premises (`Healthy(0)`, `NoColl`, genesis root, no restart, the timeout
bound), `Catch(2Δ)` and `Prop⁺(4)`. -/
theorem healing_premises :
    GoldilocksRun (sp := sp1) (fun _ => v0) dg1 Set.univ (tickRun N1 dg1) ∧
      Healing.HSShared (tickRun N1 dg1) Set.univ (AC.CommitteeDict.full sp1.n) dg1 0 1 ∧
      Healing.CatchRun (tickRun N1 dg1) Set.univ 0 (2 * sp1.Δ) ∧
      Healing.PropPlus (tickRun N1 dg1) Set.univ (fun _ => v0) 0 4 :=
  ⟨tickRun_goldilocksRun, tickRun_hsShared 0, tickRun_catch 0 _ (by decide),
    tickRun_propPlus 0 4 le_rfl⟩

/-! ## The statements on the run -/

/-- (b) **HR.1 on the tick run** at `g = 0`, `Δ_F = 1`, with `c_z = 12` and `H_z = 3`. Part (a):
every honest attestation signed at or before `12` has height `≤ 3`, and from `12` on `ac_to_fg`
returns live fast locks (deep sources are off at `sp1`, so HR.1 (a)'s deep arm is empty); part
(b): a chain of state height `≥ 5` carries an honest attestation of height `4`; part (c), at the
reset `a_z = 16`: `12 < 16`, the honest pairs of height `≥ 4` are signed from `16` on, the rows
signed at `16` have height `≤ 4`, and the first clause of (K1) holds with `T₀ = 16 − Δ = 15`. -/
theorem tickRun_cutAndReset :
    (12 : Time) ≤ 0 + 12 * sp1.Δ ∧
    (∀ y ∈ (Set.univ : Set (Fin sp1.n)), ∀ k att, (tickRun N1 dg1).SignAt y k att →
      (tickRun N1 dg1).time k ≤ 12 → att.h ≤ 3) ∧
    (∀ x ∈ (Set.univ : Set (Fin sp1.n)), ∀ i ℓ C, AC.ToFGAt (tickRun N1 dg1).projAC x i ℓ C →
      12 ≤ (tickRun N1 dg1).time i →
      ∃ l ∈ AC.liveLocks sp1 ((tickRun N1 dg1).state x i).ac.locks ℓ.frame
          ((tickRun N1 dg1).time i),
        l.fast = true ∧ l.block = C.root ∧
        ∃ i' < i, ∃ B CV, AC.FastLockAt (tickRun N1 dg1).projAC x i' l.slot B CV ∧
          0 < (tickRun N1 dg1).time i' ∧ Anc ((tickRun N1 dg1).HonestBlocks Set.univ) C B) ∧
    (∀ y ∈ (Set.univ : Set (Fin sp1.n)), ∀ i, ∀ X ∈ ((tickRun N1 dg1).state y i).fg.tree,
      3 + 2 ≤ (((tickRun N1 dg1).state y i).fg.σ X.root).h →
      ∃ Y, ((tickRun N1 dg1).state y i).fg.Anc Y X ∧
        ∃ att ∈ Y.fgPayload, att.val ∈ (Set.univ : Set (Fin sp1.n)) ∧ att.h = 3 + 1) ∧
    ((12 : Time) < 16 ∧
      (∀ y ∈ (Set.univ : Set (Fin sp1.n)), ∀ k att, (tickRun N1 dg1).SignAt y k att →
        3 + 1 ≤ att.h → 16 ≤ (tickRun N1 dg1).time k) ∧
      (∀ y ∈ (Set.univ : Set (Fin sp1.n)), ∀ k src signed,
        (tickRun N1 dg1).CallAt y k (.fg (.attest src signed)) → (tickRun N1 dg1).time k = 16 →
        ((tickRun N1 dg1).state y k).fg.hmax ≤ 3 + 1) ∧
      (∀ y ∈ (Set.univ : Set (Fin sp1.n)), ∀ k att, (tickRun N1 dg1).SignAt y k att →
        (tickRun N1 dg1).time k = 16 → att.h ≤ 3 + 1) ∧
      ∀ E ∈ Healing.HighEntries (tickRun N1 dg1) Set.univ 3,
        (Store.namers sp1.toParams (Payload sp1.n) Set.univ (tickRun N1 dg1).projFG (16 - sp1.Δ)
          E).ncard < sp1.toParams.fg.q) := by
  have h := Healing.cut_and_reset sp1 (fun _ => v0) dg1 Set.univ (tickRun N1 dg1) 0 1
    tickRun_goldilocksRun (tickRun_healthy 0) (dg1_noColl _)
  rw [cutZ_zero, hz_zero, gbar_zero] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, fun x hx i ℓ C hto hi =>
    (h3 x hx i ℓ C hto hi).resolve_right fun ⟨⟨_, _, hD, _⟩, _⟩ => (nomatch hD), h4,
    h5 16 (by rw [← aZ_zero]; exact tickRun_isReset 0)⟩

end Consensus.Goldilocks.Witness.One

namespace Consensus.Goldilocks.Healing.Test

open AC (ACParams Payload gbar)

/-- The cut/reset contract with explicit deep witnesses and the age guard in their scope. -/
def cutAndReset_explicitDeepSources : Prop :=
  ∀ (sp : ACParams)
    (proposer : Nat → Fin sp.n)
    (dg : Digest (List (FG.Att sp.n)) (Payload sp.n)) (H : Set (Fin sp.n))
    (tr : GoldilocksTrace sp) (g ΔF : Time),
    GoldilocksRun proposer dg H tr → tr.HealthyRun H ΔF g → Compose.NoCollRun dg tr →
    cutZ sp.toParams g ≤ gbar g + 12 * sp.Δ ∧
    (∀ y ∈ H, ∀ k att, tr.SignAt y k att → tr.time k ≤ cutZ sp.toParams g →
      att.h ≤ HZ tr H g) ∧
    (∀ x ∈ H, ∀ i ℓ C, AC.ToFGAt tr.projAC x i ℓ C → cutZ sp.toParams g ≤ tr.time i →
      (∃ l ∈ AC.liveLocks sp (tr.state x i).ac.locks ℓ.frame (tr.time i),
        l.fast = true ∧ l.block = C.root ∧
        ∃ i' < i, ∃ B CV, AC.FastLockAt tr.projAC x i' l.slot B CV ∧ gbar g < tr.time i' ∧
          Anc (tr.HonestBlocks H) C B) ∨
      (∃ D a, sp.deepDepth = some D ∧
        AC.deepest ℓ.frame (AC.toFGCandidates sp (tr.state x i).ac ℓ.frame (tr.time i)) = none ∧
        AC.deepAnchor sp (tr.state x i).ac ℓ.frame (tr.time i) = some a ∧
        C ∈ AC.toFGDeepCandidates sp D a (tr.state x i).ac ℓ.frame (tr.time i) ∧
        (HZ tr H g + 1 ≤ ((tr.state x i).fg.σ C.root).h →
          AC.ETime.of (cutZ sp.toParams g) < (tr.state x i).ac.blockStamp C.root))) ∧
    (∀ y ∈ H, ∀ i, ∀ X ∈ (tr.state y i).fg.tree, HZ tr H g + 2 ≤ ((tr.state y i).fg.σ X.root).h →
      ∃ Y, (tr.state y i).fg.Anc Y X ∧ ∃ att ∈ Y.fgPayload, att.val ∈ H ∧ att.h = HZ tr H g + 1) ∧
    ∀ a, IsReset tr H g a →
      cutZ sp.toParams g < a ∧
      (∀ y ∈ H, ∀ k att, tr.SignAt y k att → HZ tr H g + 1 ≤ att.h → a ≤ tr.time k) ∧
      (∀ y ∈ H, ∀ k src signed, tr.CallAt y k (.fg (.attest src signed)) → tr.time k = a →
        (tr.state y k).fg.hmax ≤ HZ tr H g + 1) ∧
      (∀ y ∈ H, ∀ k att, tr.SignAt y k att → tr.time k = a → att.h ≤ HZ tr H g + 1) ∧
      ∀ E ∈ HighEntries tr H (HZ tr H g),
        (Store.namers sp.toParams (Payload sp.n) H tr.projFG (a - sp.Δ) E).ncard <
          sp.toParams.fg.q

/-- Naming fallback sources preserves cut/reset, including the independent source-age guard. -/
theorem cutAndReset_iff_fallbackSourceAt_form :
    cutAndReset_explicitDeepSources ↔ CutAndReset := by
  unfold cutAndReset_explicitDeepSources CutAndReset AC.FallbackSourceAt
  simp only [← and_assoc, exists_and_right]

/-- The unguarded source branch used by source age and live-lock reports is unchanged. -/
theorem sourceBranch_eq_fallbackSourceAt
    {sp : AC.ACParams} {FGP : Type} (A : AC.ACState sp.n)
    (Φ : AC.Frm sp.n FGP) (t : Time) (C : AC.Blk sp.n FGP) :
    (∃ D a, sp.deepDepth = some D ∧
      AC.deepest Φ (AC.toFGCandidates sp A Φ t) = none ∧
      AC.deepAnchor sp A Φ t = some a ∧ C ∈ AC.toFGDeepCandidates sp D a A Φ t) =
      AC.FallbackSourceAt sp A Φ t C := by
  rfl

/-- Moving the independent age guard outside the source witnesses preserves the conclusion
of `toFG_fastLock`, for either truth value of its fast-lock branch and age guard. -/
theorem toFG_fastLock_iff_fallbackSourceAt_form
    {sp : AC.ACParams} (tr : GoldilocksTrace sp) (H : Set (Fin sp.n)) (g : Time)
    (x : Fin sp.n) (i : Nat) (ℓ : ACLabel (goldilocksNode sp))
    (C : AC.Blk sp.n (List (FG.Att sp.n))) (fast : Prop) :
    (fast ∨ ∃ D a, sp.deepDepth = some D ∧
      AC.deepest ℓ.frame (AC.toFGCandidates sp (tr.state x i).ac ℓ.frame (tr.time i)) = none ∧
      AC.deepAnchor sp (tr.state x i).ac ℓ.frame (tr.time i) = some a ∧
      C ∈ AC.toFGDeepCandidates sp D a (tr.state x i).ac ℓ.frame (tr.time i) ∧
      (HZ tr H g + 1 ≤ ((tr.state x i).fg.σ C.root).h →
        AC.ETime.of (cutZ sp.toParams g) < (tr.state x i).ac.blockStamp C.root)) ↔
    (fast ∨ AC.FallbackSourceAt sp (tr.state x i).ac ℓ.frame (tr.time i) C ∧
      (HZ tr H g + 1 ≤ ((tr.state x i).fg.σ C.root).h →
        AC.ETime.of (cutZ sp.toParams g) < (tr.state x i).ac.blockStamp C.root)) := by
  unfold AC.FallbackSourceAt
  simp only [← and_assoc, exists_and_right]

/-- The report-origin conclusion with explicit deep witnesses and their anchor's slow locks. -/
def toFG_fast_candidate_origin_at_explicitDeepSources
    {sp : ACParams} (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n))
    (y : Fin sp.n) (i : Nat) (ell : ACLabel (goldilocksNode sp))
    (R : AC.Blk sp.n (List (FG.Att sp.n))) : Prop :=
  (∃ a < i, ∃ j ellw D CV, y ∈ H (tr.time a) ∧
    tr.projAC.CallAt y a ellw ∧ D ∈ ellw.frame.tree ∧
    AC.FastLockAt tr.projAC y a j D CV ∧
    Anc (tr.HonestBlocksAt H) R (ellw.frame.viableAncestor D)) ∨
  ∃ D a, sp.deepDepth = some D ∧
    AC.deepest ell.frame (AC.toFGCandidates sp (tr.projAC.state y i) ell.frame (tr.time i)) =
      none ∧
    AC.deepAnchor sp (tr.projAC.state y i) ell.frame (tr.time i) = some a ∧
    R ∈ AC.toFGDeepCandidates sp D a (tr.projAC.state y i) ell.frame (tr.time i) ∧
    ∀ l ∈ AC.liveLocks sp (tr.projAC.state y i).locks ell.frame (tr.time i),
      l.block = a.root → l.fast = false

/-- The unique deep anchor makes the existential slow-lock guard equivalent to guarding every
anchor returned by `deepAnchor`; the fallback witness prevents vacuity. -/
theorem toFG_fast_candidate_origin_at_iff_fallbackSourceAt_form
    {sp : ACParams} (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n))
    (y : Fin sp.n) (i : Nat) (ell : ACLabel (goldilocksNode sp))
    (R : AC.Blk sp.n (List (FG.Att sp.n))) :
    toFG_fast_candidate_origin_at_explicitDeepSources tr H y i ell R ↔
    ((∃ a < i, ∃ j ellw D CV, y ∈ H (tr.time a) ∧
      tr.projAC.CallAt y a ellw ∧ D ∈ ellw.frame.tree ∧
      AC.FastLockAt tr.projAC y a j D CV ∧
      Anc (tr.HonestBlocksAt H) R (ellw.frame.viableAncestor D)) ∨
    (AC.FallbackSourceAt sp (tr.projAC.state y i) ell.frame (tr.time i) R ∧
      ∀ a, AC.deepAnchor sp (tr.projAC.state y i) ell.frame (tr.time i) = some a →
        ∀ l ∈ AC.liveLocks sp (tr.projAC.state y i).locks ell.frame (tr.time i),
          l.block = a.root → l.fast = false)) := by
  unfold toFG_fast_candidate_origin_at_explicitDeepSources
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨D, a, hD, hn, ha, hR, hslow⟩
    refine ⟨⟨D, a, hD, hn, ha, hR⟩, fun a' ha' => ?_⟩
    obtain rfl := Option.some.inj (ha'.symm.trans ha)
    exact hslow
  · rintro ⟨⟨D, a, hD, hn, ha, hR⟩, hslow⟩
    exact ⟨D, a, hD, hn, ha, hR, hslow a ha⟩

end Consensus.Goldilocks.Healing.Test

end
