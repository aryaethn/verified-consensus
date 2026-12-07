module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ConsumedCache
import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Signers
import ConsensusLean.Lemmas.Problem.Valset.Basic

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Model (pubOf)

set_option backward.isDefEq.respectTransparency false in
/-- An actual replay crossing retains its exact consumed candidate and a row
naming the pre-step height and root, honest at that receipt's look-ahead. -/
theorem crossing_naming_at_consumption {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (v : V) (i : Nat) (ahead : Time)
    (hi : i ≤ run.2.events.length) (hv : run.2.ExecutionValid)
    (hh : run.2.point.HonestAt v (run.2.cutTime i))
    (hb : Valset.PairBudget _ (AsChainShape.interface S P) ahead run)
    {pre : List (FGBlock (Fintype.card V))} {B : FGBlock (Fintype.card V)}
    {s post : ChainState (Fintype.card V) (policyRegistry (P _).toFGPolicy).App}
    (hr : replay { (S.params (pubOf run.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } pre = some s)
    (hs : stateTransition { (S.params (pubOf run.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } s B = some post)
    (hcross : s.h < post.h)
    (hl : ParentLinked S.genesisRoot (pre ++ [B]))
    (held : ∀ b ∈ pre ++ [B], ∃ W ∈
      (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg.tree,
      Store.blockView AsChainShape.encodeAC W = b) :
    ∃ k, k < i ∧ ∃ r ∈ (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v
        (k + 1)).consumed.drop
      (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v k).consumed.length,
      r.candidate = pre ++ [B] ∧ r.test.height = s.h ∧
      r.test.previous = s.cfg.previous ∧ r.test.current = s.cfg.current ∧
      ∃ b ∈ pre ++ [B], ∃ a ∈ b.atts,
        a.h = s.h ∧ a.T = s.Th ∧
        run.2.key a.val ∉ run.2.faultyAt
          (run.2.point.lookAhead ahead (run.2.cutTime (k + 1))) ∧
        ∃ Z ∈ (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v (k + 1)).fg.tree,
          Store.blockView AsChainShape.encodeAC Z = b := by
  classical
  let policy := fun n => (P n).toFGPolicy
  let gp : FGParams := { (S.params (pubOf run.1) hn).toParams.fg with
    registry := policyRegistry (policy (Fintype.card V)) }
  obtain ⟨votes, hc, hrows⟩ := stateTransition_crossing_certificate gp hr hs hcross
  obtain ⟨k, hk, r, hreceipt, hcandidate, hheight, hprev, hcur, _, _⟩ :=
    countedAt_consumed S policy run.2 hn v i hc hl held
  have he := receipt_engine_event S policy run hn v k r hreceipt
  have hpair :
      ((AsChainShape.reindexEvent run.2.key (AsChainShape.testEvent _ (P _).toFGPolicy r)).previous,
        (AsChainShape.reindexEvent run.2.key
          (AsChainShape.testEvent _ (P _).toFGPolicy r)).current) ∈
      (AsChainShape.interface S P).tests run v (k + 1) := ⟨_, he, rfl⟩
  have hbound := hb v (k + 1) (by change k + 1 ≤ run.2.events.length; omega)
    (honest_before S policy run hv v i hi hh (k + 1) (by omega)) _ _ hpair
  change Valset.Below _
    (run.2.faultyAt (run.2.point.lookAhead ahead (run.2.cutTime (k + 1)))) (2 / 3) ∨
    Valset.Below _
    (run.2.faultyAt (run.2.point.lookAhead ahead (run.2.cutTime (k + 1)))) (2 / 3) at hbound
  have transport (p : Snapshot (Fin (Fintype.card V)))
      (h : Valset.Below (p.reindex run.2.key.symm).weights
        (run.2.faultyAt (run.2.point.lookAhead ahead (run.2.cutTime (k + 1)))) (2 / 3)) :
      Valset.Below p.weights
        ((run.2.faultyAt (run.2.point.lookAhead ahead (run.2.cutTime (k + 1)))).map
          run.2.key.symm.toEmbedding) (2 / 3) := by
    change Valset.Below (Valset.pull run.2.key p.weights) _ (2 / 3) at h
    simpa only [Valset.Below, Valset.mass_pull, Valset.total_pull] using h
  have bounds :
      Valset.Below (s.cfg.previous.reindex run.2.key.symm).weights
        (run.2.faultyAt (run.2.point.lookAhead ahead (run.2.cutTime (k + 1)))) (2 / 3) ∨
      Valset.Below (s.cfg.current.reindex run.2.key.symm).weights
        (run.2.faultyAt (run.2.point.lookAhead ahead (run.2.cutTime (k + 1)))) (2 / 3) := by
    simpa only [AsChainShape.reindexEvent, AsChainShape.testEvent,
      AsChainShape.reindexSource, AsChainShape.source, hprev, hcur] using hbound
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hQ, _⟩ := hc
  obtain ⟨u, hu, huf⟩ := dualQuorum_has_nonfaulty hQ
    (bounds.imp (transport s.cfg.previous) (transport s.cfg.current))
  obtain ⟨a, ha, hau, hah, haT⟩ := hrows u hu
  obtain ⟨b, hbmem, hab⟩ := List.mem_flatMap.mp ha
  have hbc : b ∈ r.candidate := hcandidate.symm ▸ hbmem
  obtain ⟨Z, hZ, hview⟩ := new_consumed_candidate_held S policy run.2 hn v k r
    hreceipt b hbc
  refine ⟨k, hk, r, hreceipt, hcandidate, hheight, hprev, hcur,
    b, hbmem, a, hab, hah, haT, ?_, Z, hZ, hview⟩
  intro hf
  apply huf
  rw [hau] at hf
  exact Finset.mem_map.mpr ⟨run.2.key u, hf, run.2.key.symm_apply_apply u⟩

end Consensus.Goldilocks.Dynasty.Simulation
end
