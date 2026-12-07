module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Inv

public section

/-! # Reports from live candidates without a stock FG run -/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload)

/-- A joined reader reports an extension of every live candidate at the same cut.
The AC lock invariant orders candidates, so no FG execution or separate compatibility
assumption is needed. -/
theorem native_candidate_report {sp : ACParams} {proposer : Nat → Fin sp.n}
    {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
    {ini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y j ell)
    (hcall : ell.call = .toFG) (hjoin : AC.joined sp (tr.projAC.state y j) (tr.time j))
    {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hPc : P ∈ AC.toFGCandidates sp (tr.projAC.state y j) ell.frame (tr.time j)) :
    ∃ R, AC.ToFGAt tr.projAC y j ell R ∧ Anc (tr.HonestBlocksAt H) P R := by
  have hr := hac.upTo (hac.localRun.time_nonneg j)
  have hc' := (Trace.upTo_callAt tr.projAC).mpr ⟨le_rfl, hc⟩
  have hs := Trace.upTo_state tr.projAC y (d := tr.time j) (i := j)
    (fun k hk => hac.localRun.time_mono hk.le)
  obtain ⟨hPhi, hPhiU⟩ := AC.frameIn_of_callAt hr.localRun hy hc'
  have hsub : AC.toFGCandidates sp (tr.projAC.state y j) ell.frame (tr.time j) ⊆
      ell.frame.tree := fun _ h => h.1.1
  obtain ⟨R, hR⟩ := AC.exists_deepest hPhi hsub ⟨P, hPc⟩
  obtain ⟨hRc, hmax⟩ := AC.deepest_mem hR
  have compatible : Compatible (tr.HonestBlocksAt H) R P := by
    obtain ⟨Phi, t, hreach, _, hok⟩ := Compose.pre_reachable hr.localRun hy hc'
    obtain ⟨hin, _, hinv⟩ := AC.lockInv_of_reachable hr.localRun.coherent
      (hac.vstart y) hreach
    have inv := hinv.callOK hr.localRun.coherent hin hok
    have lock {B : AC.Blk sp.n (List (FG.Att sp.n))}
        (hb : B ∈ AC.toFGCandidates sp (tr.projAC.state y j) ell.frame (tr.time j)) :
        B ∈ AC.liveLockBlocks sp ((tr.projAC.upTo (tr.time j)).state y j).locks
          ell.frame (tr.time j) := by
      rw [hs]
      obtain ⟨hv, l, hl, hr, _⟩ := hb
      exact ⟨hv.1, l, hl, hr⟩
    exact (inv.liveBlocks_chain hr.localRun.coherent hPhi hPhiU
      R (lock hRc) P (lock hPc)).elim
        (fun h => Or.inl (h.mono hPhiU)) (fun h => Or.inr (h.mono hPhiU))
  have anc : Anc (tr.HonestBlocksAt H) P R := by
    rcases compatible with hRP | hPR
    · by_cases he : P = R
      · exact he ▸ .refl
      have hRPf := ProtocolBlocks.Frame.anc_tree_of_anc_U hr.localRun.coherent
        hPhi hPhiU (hsub hRc) hRP (hsub hPc)
      have hlt := AC.depth_lt_of_anc hPhi hRPf (Ne.symm he) (hsub hPc)
      rcases hmax P hPc he with h | ⟨h, _⟩ <;> omega
    · exact hPR
  refine ⟨R, ⟨hc, hcall, ?_⟩, anc⟩
  change (AC.acToFG sp (tr.projAC.state y j) ell.frame (tr.time j)).2 = some R
  simp only [AC.acToFG, hjoin, not_true_eq_false, ↓reduceIte,
    AC.fgSource_of_fast hPhi hR]

end Consensus.Goldilocks.Healing.Growing
