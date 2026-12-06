module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeReportCandidate
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Views
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Update
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

/-- Resolved native votes supply confirmation and raw fast selection through
the shared AC theorem. Majority, fault and vote-extension histories are
internal suppliers; no stock FG execution is assumed. -/
theorem projectedTrace_update_extends_of_resolved_votes (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {y : Fin (Fintype.card V)} {k s : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time k))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hu : AC.UpdateAt (projectedTrace S P rho hn).projAC y k (s + 1) ell)
    {A : Blk (S.params (pubOf E) hn)} (K : AC.CommitteeDict (Fintype.card V))
    (hP : ∀ v ∈ ((projectedTrace S P rho hn).projAC.state y k).pool (s + 1),
      v.val ∈ K.committee (s + 1))
    (hf : 2 * (K.committee (s + 1) ∩
      {z | rho.key z ∉ rho.faultyAt ((projectedTrace S P rho hn).time k)}ᶜ).ncard <
      (S.params (pubOf E) hn).committeeSize)
    (hext : ∀ x, rho.key x ∉ rho.faultyAt ((projectedTrace S P rho hn).time k) →
      ∀ j e, AC.VoteAt (projectedTrace S P rho hn).projAC x j e →
      (projectedTrace S P rho hn).time j ≤ (projectedTrace S P rho hn).time k →
      e.msg.slot = s + 1 →
      AC.VoteExtends ((projectedTrace S P rho hn).HonestBlocksAt
        (fun t => {z | rho.key z ∉ rho.faultyAt t})) e.msg A)
    (hh : (S.params (pubOf E) hn).committeeSize ≤
      2 * {z | rho.key z ∉ rho.faultyAt ((projectedTrace S P rho hn).time k) ∧
        ∃ v ∈ ((projectedTrace S P rho hn).projAC.state y k).pool (s + 1),
          v.val = z}.ncard)
    (hres : ∀ v ∈ ((projectedTrace S P rho hn).projAC.state y k).pool (s + 1),
      rho.key v.val ∉ rho.faultyAt ((projectedTrace S P rho hn).time k) →
      AC.resolutionTime ((projectedTrace S P rho hn).projAC.state y k) ell.frame v <
        AC.ETime.of ((S.params (pubOf E) hn).ts (s + 1 : Nat) +
          2 * (S.params (pubOf E) hn).Δ)) :
    ∃ C, AC.getConfirmation (S.params (pubOf E) hn)
        ((projectedTrace S P rho hn).projAC.state y k) ell.frame (s + 1) = some C ∧
      Anc ((projectedTrace S P rho hn).HonestBlocksAt
        (fun t => {z | rho.key z ∉ rho.faultyAt t})) A C ∧
      (A.root ≠ (S.params (pubOf E) hn).genesisRoot →
        ∃ D, AC.fastSelect (S.params (pubOf E) hn)
            ((projectedTrace S P rho hn).projAC.state y k) ell.frame (s + 1) C = some D ∧
          Anc ((projectedTrace S P rho hn).HonestBlocksAt
            (fun t => {z | rho.key z ∉ rho.faultyAt t})) A D) := by
  let tr := (projectedTrace S P rho hn).projAC
  have hac := projectedTrace_acRun S P rho hn hv rfl hcol
  have hr := hac.upTo (hac.localRun.time_nonneg k)
  have hst : (tr.upTo (tr.time k)).state y k = tr.state y k :=
    Trace.upTo_state tr y (fun j hj => hac.localRun.time_mono hj.le)
  change (((projectedTrace S P rho hn).projAC).upTo
    ((projectedTrace S P rho hn).projAC.time k)).state y k =
      (projectedTrace S P rho hn).projAC.state y k at hst
  have hu' := (AC.upTo_updateAt hac.localRun.time_mono).mpr ⟨le_rfl, hu⟩
  have hP' : ∀ v ∈ ((tr.upTo (tr.time k)).state y k).pool (s + 1),
      v.val ∈ K.committee (s + 1) := by rwa [hst]
  have hh' : (S.params (pubOf E) hn).committeeSize ≤
      2 * {z | rho.key z ∉ rho.faultyAt (tr.time k) ∧
        ∃ v ∈ ((tr.upTo (tr.time k)).state y k).pool (s + 1), v.val = z}.ncard := by
    rwa [hst]
  have hres' : ∀ v ∈ ((tr.upTo (tr.time k)).state y k).pool (s + 1),
      rho.key v.val ∉ rho.faultyAt (tr.time k) →
      AC.resolutionTime ((tr.upTo (tr.time k)).state y k) ell.frame v <
        AC.ETime.of ((S.params (pubOf E) hn).ts (s + 1 : Nat) +
          2 * (S.params (pubOf E) hn).Δ) := by rwa [hst]
  have hext' : ∀ x ∈ {z | rho.key z ∉ rho.faultyAt (tr.time k)}, ∀ j e,
      AC.VoteAt (tr.upTo (tr.time k)) x j e → e.msg.slot = s + 1 →
      AC.VoteExtends ((projectedTrace S P rho hn).HonestBlocksAt
        (fun t => {z | rho.key z ∉ rho.faultyAt t})) e.msg A := by
    intro x hx j e hj hs
    obtain ⟨hjk, hj⟩ := AC.upTo_voteAt.mp hj
    exact hext x hx j e hj hjk hs
  have h := AC.update_extends_of_resolved_votes hr K hP' hf hext' hy hu' hh' hres'
  simpa only [hst] using h

end Consensus.Goldilocks.Dynasty.Simulation

end
