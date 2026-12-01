module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.LockFloorGlobal

public section

/-! # Goldilocks: the lock floor keeps the fast bit

The lock floor of `AC.exists_step_locks_floor` and `Compose.floor_run_view` with the fast bit
of the floor lock kept. Every lock function moves a lock to a block (its viable ancestor or its
unlock target) and keeps its slot, fast bit and expiry, so a fast floor lock stays fast. This is
what makes the moved lock a candidate of `ac_to_fg`, which reads fast locks only. -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams} {Φ : Frm sp.n FGP} {t : Time} {j m : Nat}
  {B₀ : Blk sp.n FGP}

/-- **The fast floor lemma of an AC call**: `exists_step_locks_floor` with the fast bit kept. -/
theorem exists_step_locks_fastFloor (self : Fin sp.n)
    {A : ACState sp.n} (c : (goldilocksAC sp FGP).Call) (hΦ : FrameOK Φ) (ht : 0 ≤ t)
    (hB0 : B₀ ∈ Φ.tree) (hva0 : Φ.viableAncestor B₀ = B₀) (hk : sp.slot t ≤ m)
    (hu : (sp.slot t : Int) - 1 ≤ j ∨
      unlockTarget sp Φ (unlockView A Φ t c) ((sp.slot t : Int) - 1) B₀ = B₀)
    (h : ∃ l ∈ A.locks, l.slot = j ∧ l.fast = true ∧ m ≤ l.expiry ∧
      ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B) :
    ∃ l ∈ ((goldilocksAC sp FGP).step self A Φ t c).1.locks, l.slot = j ∧ l.fast = true ∧
      m ≤ l.expiry ∧ ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B :=
  exists_step_locks_floorWith (· = true) self c hΦ ht hB0 hva0 hk hu h

end Consensus.Goldilocks.AC

namespace Consensus.Goldilocks.Compose

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}

/-- The fast floor at node `y`, cut `i`: a fast lock of slot `j` and expiry at least `m` on a
block `⪰ B₀` of the frame's tree. -/
abbrev FastFloorAt (tr : GoldilocksTrace sp) (y : Fin sp.n) (i : Nat)
    (B₀ : AC.Blk sp.n (List (FG.Att sp.n))) (j m : Nat) : Prop :=
  ∃ l ∈ (tr.state y i).ac.locks, l.slot = j ∧ l.fast = true ∧ m ≤ l.expiry ∧
    ∃ B ∈ (tr.state y i).fg.toFrame.tree, B.root = l.block ∧ (tr.state y i).fg.toFrame.Anc B₀ B

/-- **The fast floor over one cut**: `floor_run_view` with the fast bit kept. -/
theorem fastFloor_run_view {ini} (hrun : GoldilocksRun proposer dg H tr ini) {y : Fin sp.n}
    (hy : y ∈ H) (i : Nat) {B₀ : AC.Blk sp.n (List (FG.Att sp.n))} {j m : Nat}
    (hfl : FastFloorAt tr y i B₀ j m)
    (hk : sp.slot (tr.time i) ≤ m) (hB0 : B₀ ∈ (tr.state y i).fg.toFrame.tree)
    (hB0' : B₀ ∈ (tr.state y (i + 1)).fg.toFrame.tree)
    (hva0 : (tr.state y i).fg.toFrame.viableAncestor B₀ = B₀)
    (hu : ∀ ℓ, tr.CallAt y i (.ac ℓ) → (sp.slot (tr.time i) : Int) - 1 ≤ j ∨
      AC.unlockTarget sp (Node.frame (tr.state y i))
        (AC.unlockView (tr.state y i).ac (Node.frame (tr.state y i)) (tr.time i)
          ℓ.call) ((sp.slot (tr.time i) : Int) - 1) B₀ = B₀) :
    FastFloorAt tr y (i + 1) B₀ j m := by
  have hold : ∃ l ∈ (tr.state y (i + 1)).ac.locks, l.slot = j ∧ l.fast = true ∧
      m ≤ l.expiry ∧ ∃ B ∈ (tr.state y i).fg.toFrame.tree, B.root = l.block ∧
        (tr.state y i).fg.toFrame.Anc B₀ B := by
    by_cases hc : ∃ c, tr.CallAt y i c
    · obtain ⟨c, hc⟩ := hc
      have hlaw := hrun.cutLaw y hy i c hc
      rw [tr.state_succ_of_call hc]
      cases c with
      | ac ℓ =>
        obtain ⟨hfr, hstep, -, -⟩ := hlaw
        rw [hfr] at hstep
        have := AC.exists_step_locks_fastFloor y ℓ.call
          (frameOK_state hrun.toLocalRun hy i) (hrun.time_nonneg i) hB0 hva0 hk (hu ℓ hc) hfl
        rw [hstep] at this
        exact this
      | fg ℓ =>
        cases ℓ with
        | block C acc =>
          cases acc with
          | true => rw [hlaw.2.2.1]; exact hfl
          | false => rw [hlaw.2]; exact hfl
        | attestation a => rw [hlaw.2.1]; exact hfl
        | attest C s =>
          cases s with
          | none => rw [hlaw.2]; exact hfl
          | some a => rw [hlaw.2.2]; exact hfl
    · rw [tr.state_succ_of_not fun c hc' => hc ⟨c, hc'⟩]
      exact hfl
  obtain ⟨l, hl, hj, hf, he, B, hB, hBr, hB0B⟩ := hold
  obtain ⟨hB', hB0B'⟩ := floor_frame_transport hrun hy (Nat.le_succ i) hB0' hB hB0B
  exact ⟨l, hl, hj, hf, he, B, hB', hBr, hB0B'⟩

end Consensus.Goldilocks.Compose

end
