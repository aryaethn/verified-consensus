module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedCandidate
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Inv
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Chain
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.RecordWrites

public section

/-! # Bounded selected outage reader frames

Record writes name held blocks. The retained AC run supplies the lock order;
bounded store geometry supplies persistence and the reader's actual frame.
-/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload)

variable {sp : ACParams} {ι : Type} {Kfg : QuorumFamily ι sp.n}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {horizon : Time}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  (D : OutageLockPremisesWith Kfg law labels horizon tr H proposer dg ini)

include D

private theorem ac_state_by {y : Fin sp.n} {m : Nat} {t : Time}
    (ht0 : 0 ≤ t) (hm : ∀ k < m, tr.time k ≤ t) (hy : y ∈ H t) :
    (tr.projAC.upTo t).state y m = (tr.state y m).ac := by
  have h := projAC_stateWith (D.hrun.upTo ht0).toLocalRun hy m
  rwa [RunTrace.upTo_projAC, Trace.upTo_state tr y hm] at h

private theorem record_held_by {y : Fin sp.n} {m : Nat} {t : Time}
    (ht0 : 0 ≤ t) (hth : t ≤ horizon) (hm : ∀ k < m, tr.time k ≤ t) (hy : y ∈ H t) :
    ∃ E ∈ (tr.state y m).fg.tree, E.root = (tr.state y m).ac.latestConfirmed := by
  have hr := D.acRun.upTo ht0
  have state : ∀ {m}, (∀ k < m, tr.time k ≤ t) → y ∈ H t →
      (tr.projAC.upTo t).state y m = (tr.state y m).ac :=
    fun hm hy => ac_state_by D ht0 hm hy
  induction m with
  | zero =>
    obtain ⟨v, hv⟩ := AC.voteStart_iff.mp (hr.vstart y)
    have hs : (tr.state y 0).ac = ini y := by
      rw [← state hm hy]
      exact hr.localRun.init y hy
    refine ⟨sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload,
      (D.geometry.genesis y 0 t ht0 hth hm hy).1, ?_⟩
    rw [hs, hv]
    rfl
  | succ m ih =>
    have before : ∀ k < m, tr.time k ≤ t := fun k hk => hm k (by omega)
    obtain ⟨E, hE, hEr⟩ := ih before
    have persist := D.geometry.tree_mono y (m + 1) t ht0 hth hm hy m (by omega)
    by_cases hc : ∃ ℓ, (tr.projAC.upTo t).CallAt y m ℓ
    · obtain ⟨ℓ, hc⟩ := hc
      have hw := call_writes hr.localRun hy hc
      rw [← (tr.projAC.upTo t).state_succ_of_call hc,
        state before hy, state hm hy] at hw
      obtain ⟨hmt, hc₀⟩ := (Trace.upTo_callAt tr.projAC).mp hc
      have hfr := (D.hrun.cutLaw y m _ (projAC_callAt.mp hc₀)
        (D.hrun.antitone hmt hy)).1
      rw [hfr] at hw
      have lift : ∀ {r}, Writes (Node.frame (tr.state y m))
          (fun C => ∃ s CV, AC.ResultAt (tr.projAC.upTo t) y m s C CV ∨
            AC.OptimisticLockAt (tr.projAC.upTo t) y m s C CV) E.root r →
          ∃ X ∈ (tr.state y m).fg.tree, X.root = r := by
        intro r hw
        rw [writes_iff] at hw
        induction hw with
        | refl => exact ⟨E, hE, rfl⟩
        | tail _ step ih =>
          obtain ⟨C, hC, _, h | h⟩ := step
          · exact h.2 ▸ ih
          · exact ⟨C, hC.1, h.2.symm⟩
      rw [← hEr] at hw
      obtain ⟨X, hX, hXr⟩ := lift hw
      exact ⟨X, persist hX, hXr⟩
    · refine ⟨E, persist hE, ?_⟩
      have he := (tr.projAC.upTo t).state_succ_of_not (fun ℓ h => hc ⟨ℓ, h⟩)
      rw [state hm hy, state before hy] at he
      exact hEr.trans (congrArg AC.ACState.latestConfirmed he).symm

/-- The retained AC lock order holds in the actual bounded reader frame. -/
theorem lockInv_state_by_with {y : Fin sp.n} {m : Nat} {t : Time}
    (ht0 : 0 ≤ t) (hth : t ≤ horizon) (hm : ∀ k < m, tr.time k ≤ t) (hy : y ∈ H t) :
    AC.LockInv (tr.HonestBlocksAt H) (tr.state y m).ac (Node.frame (tr.state y m)) := by
  have hr := (D.acRun.upTo ht0).localRun
  have hs := ac_state_by D ht0 hm hy
  obtain ⟨E, hE, hEr⟩ := record_held_by D ht0 hth hm hy
  have hEU : E ∈ tr.HonestBlocksAt H := ⟨y, m, t, ht0, hm, hy, hE⟩
  refine AC.lockInv_iff.mpr ⟨E, hEU, hEr, fun hFE => ?_, fun l hl X hX hXr => ?_⟩
  · exact ⟨hE, D.geometry.lift_anc y m t ht0 hth hm hy _ _ hFE hE⟩
  · rw [← hs] at hl
    rcases AC.state_reachable sp hr hy m with h0 | ⟨Φ, τ, hreach, _⟩
    · obtain ⟨v, hv⟩ := AC.voteStart_iff.mp ((D.acRun.upTo ht0).vstart y)
      rw [h0, hv] at hl
      exact absurd hl (Set.notMem_empty l)
    · obtain ⟨_, _, hi⟩ := AC.lockInv_of_reachable D.coherent
        ((D.acRun.upTo ht0).vstart y) hreach
      obtain ⟨E', hE', hEr', _, hlocks⟩ := AC.lockInv_iff.mp hi
      obtain rfl : E' = E := D.coherent.1 hE' hEU (hEr'.trans (hs ▸ hEr.symm))
      exact hlocks l hl X hX hXr

/-- Live lock blocks of a bounded reader lie on one chain. -/
theorem liveBlocks_chain_by_with {y : Fin sp.n} {m : Nat} {t : Time}
    (ht0 : 0 ≤ t) (hth : t ≤ horizon) (hm : ∀ k < m, tr.time k ≤ t) (hy : y ∈ H t)
    (τ : Time) :
    ∀ X ∈ AC.liveLockBlocks sp (tr.state y m).ac.locks (Node.frame (tr.state y m)) τ,
      ∀ Y ∈ AC.liveLockBlocks sp (tr.state y m).ac.locks (Node.frame (tr.state y m)) τ,
        Compatible (Node.frame (tr.state y m)).tree X Y :=
  (lockInv_state_by_with D ht0 hth hm hy).liveBlocks_chain D.coherent
    (D.geometry.frameOK y m t ht0 hth hm hy)
    (fun _ hX => ⟨y, m, t, ht0, hm, hy, hX.1⟩)

/-- Source-compatible candidates and the anchor at the bounded selected reader. -/
theorem reader_frame_by_with (hinv : ∀ i, OutageLockInvWith D i)
    {y : Fin sp.n} {m : Nat} {t : Time}
    (ht0 : 0 ≤ t) (hth : t ≤ horizon) (hm : ∀ k < m, tr.time k ≤ t) (hy : y ∈ H t)
    (τ : Time) {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hBP : Anc (tr.HonestBlocksAt H) B D.P) :
    Compatible (tr.HonestBlocksAt H) (Node.frame (tr.state y m)).F B ∧
      (B ∈ (Node.frame (tr.state y m)).tree →
        (Node.frame (tr.state y m)).Anc B
            (AC.getAnchor sp (tr.state y m).ac (Node.frame (tr.state y m)) τ) ∨
          B ∈ (Node.frame (tr.state y m)).viableTree (Node.frame (tr.state y m)).tree) := by
  have hΦ := D.geometry.frameOK y m t ht0 hth hm hy
  refine ⟨compatible_of_anc_right D.coherent hBP
    ((hinv m).caches y m t le_rfl ht0 hth hm hy).1, fun hBt => ?_⟩
  have hsrc := rows_sourced_signed_with D y hth hm
    (fun x k hk hx => (hinv m).sources x k hk hx)
  rcases held_candidate_of_rows_with D ht0 hth hm hy hsrc
    (fun _ h => compatible_of_anc_right D.coherent hBP h) hBt with h | h
  · exact Or.inl (h.trans ((AC.anc_getAnchor hΦ
      (liveBlocks_chain_by_with D ht0 hth hm hy τ)).2 _ (Or.inr rfl)))
  · exact Or.inr h

end Consensus.Goldilocks.Compose.Growing

end
