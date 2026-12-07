module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.SelectedReadTiming
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Timing
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.ServedSteps
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Emission
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Selected read head relay

The AC-only relay step uses the actual service frame. The selected node proof
must supply its finalized-ancestor comparison from held-store geometry.
-/

namespace Consensus.Goldilocks.Generic

open AC (ACParams Payload)

variable {sp : ACParams} {FGP : Type} {T : AC.GTrace sp FGP}
  {H : Set (Fin sp.n)} {U : Set (AC.Blk sp.n FGP)} {proposer : Nat → Fin sp.n}

/-- Restricting the relay universe changes only the finalized-ancestor test.
The run contract and its coherent universe remain unchanged. -/
theorem selected_head_accepted_before_service_in
    {ini} (hrun : AC.ACRun proposer T H U ini)
    {W : Set (AC.Blk sp.n FGP)} (hWU : W ⊆ U)
    {g : AC.Blk sp.n FGP} (hg : g.parent = none) (hW : ∀ B ∈ W, Anc W g B)
    {y x : Fin sp.n} (hy : y ∈ H) (hx : x ∈ H)
    {jc L k : Nat} {t a : Time} {ell : ACLabel (AC.goldilocksAC sp FGP)}
    (hTt : sp.ts L + 2 * sp.Δ ≤ t)
    (hc : T.CallAt y jc ell) (htc : T.time jc = sp.ts L + 2 * sp.Δ)
    (hres : ∀ r, T.RestartAt y r → T.time r ≤ t → T.time r ≤ sp.ts L)
    (hsync : SyncACWindowBefore H W a t T)
    (hcatch : CatchACWindowBefore T H W a (2 * sp.Δ) t) (ha : a ≤ sp.ts L)
    {e : AC.Em sp FGP} (hv : AC.VoteAt T x k e) (hes : e.msg.slot = L)
    {B : AC.Blk sp.n FGP} (hB : B ∈ W) (hBr : B.root = e.msg.head)
    (hF : Anc U ell.frame.F B) :
    AC.AcceptedBefore T y B (sp.ts L + 2 * sp.Δ) := by
  have hr := hrun.localRun
  have hΔ := sp.toParams.hΔ
  obtain ⟨ellk, hck, hem⟩ := hv
  obtain ⟨⟨B', hB', hB'r, _⟩, hkt⟩ :=
    Compose.cast_head_fcRoot hr hrun.vstart hx ⟨hck, hem⟩
  have heq : B' = B := hr.coherent.1 ((AC.frameIn_of_callAt hr hx hck).2 hB')
    (hWU hB) (hB'r.trans hBr.symm)
  subst B'
  rw [hes] at hkt
  have hFW := Compose.anc_of_anc_superset hr.coherent hWU hg hW hF hB
  rcases Compose.frame_anc_acceptedU hr.toU hx k ellk hck B hB' B .refl with hg | ⟨p, hpk, hp⟩
  · exact Or.inl hg
  have hpt : T.time p ≤ sp.ts L + sp.Δ := (hr.time_mono hpk).trans hkt
  have hdl : ∀ c ≤ jc, T.deadline y c (T.time p) ≤ sp.ts L + 2 * sp.Δ := by
    intro c hcc
    have hb := Compose.ac_deadline_le_of_restarts (fun r hrc hrr =>
      hres r hrr ((hr.time_mono (hrc.trans hcc)).trans (htc.trans_le hTt))) (T.time p)
    have hm : max (T.time p) (sp.ts L) ≤ sp.ts L + sp.Δ :=
      max_le hpt (by linarith)
    linarith
  by_cases hpa : a ≤ T.time p
  · obtain ⟨q, hqj, hq, hqt⟩ := hsync.relay x hx p B hp hpa y hy jc ell hc
      ((hdl jc le_rfl).trans hTt) (by rw [htc]; exact hdl jc le_rfl) hFW
    exact Or.inr ⟨q, hq, hqt.trans_le (hdl q hqj)⟩
  · obtain ⟨q, _, hq, hqt⟩ := hcatch.relay x hx p B hp (lt_of_not_ge hpa) y hy jc ell hc
      (by rw [htc]; linarith) (htc.trans_le hTt) hFW
    exact Or.inr ⟨q, hq, hqt.trans_le (by linarith)⟩

end Consensus.Goldilocks.Generic

end
