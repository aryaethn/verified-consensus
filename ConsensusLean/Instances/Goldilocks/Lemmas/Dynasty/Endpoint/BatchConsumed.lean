module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Endpoint.BatchInvariant

public section
namespace Consensus.Goldilocks.Dynasty.Simulation
open Shape Goldilocks.AsChainShape
open Model (pubOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

private theorem consumed_tips (v : V) (i : Nat) :
    ∀ r ∈ (stateAt S epochOf rho hn v i).consumed,
      ∃ B ∈ (stateAt S epochOf rho hn v i).fg.toStore.tree,
        r.candidate.getLast? = some (Store.blockView AsChainShape.encodeAC B) := by
  induction i with
  | zero => intro r hr; cases hr
  | succ i ih =>
    exact (AsChainShape.batch_history_invariant
      ((AsChainShape.batchHistory_iff _ _).mp (cut_batchHistory S epochOf rho hn v i))
      (engine_reachable S epochOf rho hn v i) ih).2.2

/-- A non-genesis archived block has its full ordered receipt batch in one
earlier consumed segment. Timeliness and admission belong to the actual handler;
no earlier receipt in that segment has the block's tip root. -/
theorem receipts_batch_consumed (v : V) (i : Nat)
    (B : Blk (S.params (pubOf E) hn))
    (hb : B ∈ (stateAt S epochOf rho hn v i).fg.toStore.tree)
    (hg : B ≠ (S.params (pubOf E) hn).toParams.genesisBlock
      (goldilocksNode (S.params (pubOf E) hn)).genesisPayload) :
    ∃ k, k < i ∧ ∃ (st : AsChainShape.State (S.params (pubOf E) hn)
        (canonicalRegistry _ epochOf) S.vote)
      (next : Store (S.params (pubOf E) hn).toParams (AC.Payload (Fintype.card V))
        (canonicalRegistry _ epochOf))
      (pre post : List
          (AsChainShape.Receipt (S.params (pubOf E) hn) (canonicalRegistry _ epochOf))),
      Store.Reachable AsChainShape.encodeAC
        (goldilocksNode (S.params (pubOf E) hn)).genesisPayload st.fg ∧
      ¬ (S.params (pubOf E) hn).toParams.slotOf st.envelope.now < B.slot ∧
      Store.onBlock AsChainShape.encodeAC st.fg B = some next ∧
      (stateAt S epochOf rho hn v (k + 1)).consumed.drop
        (stateAt S epochOf rho hn v k).consumed.length = pre ++ AsChainShape.receipts st B ++ post ∧
      (∀ r ∈ pre, (r.candidate.getLast?.map (·.root)) ≠ some B.root) ∧
      (stateAt S epochOf rho hn v i).fg.chains B.root =
        st.fg.chains (B.parent.getD (S.params (pubOf E) hn).genesisRoot) ++ [B] := by
  classical
  induction i with
  | zero =>
    change (if B.root = (S.params (pubOf E) hn).genesisRoot then some _ else none) = some B at hb
    split_ifs at hb with he
    · exact (hg (Option.some.inj hb).symm).elim
  | succ i ih =>
    have hist := (AsChainShape.batchHistory_iff _ _).mp (cut_batchHistory S epochOf rho hn v i)
    by_cases old : B ∈ (stateAt S epochOf rho hn v i).fg.toStore.tree
    · obtain ⟨k, hk, st, next, pre, post, hr, ht, had, eq, missing, chain⟩ := ih old
      refine ⟨k, by omega, st, next, pre, post, hr, ht, had, eq, missing, ?_⟩
      exact (AsChainShape.batch_history_old_chain hist old).2.trans chain
    · obtain ⟨st, next, pre, post, hr, ht, had, eq, missing, chain⟩ :=
        AsChainShape.batch_history_new_block hist (engine_reachable S epochOf rho hn v i)
          (consumed_tips S epochOf rho hn v i) B hb old
      refine ⟨i, Nat.lt_succ_self _, st, next, pre, post, hr, ht, had, ?_, missing, chain⟩
      dsimp only [Prod.fst, Prod.snd] at eq
      rw [eq, List.append_assoc, List.append_assoc, List.drop_left]
      exact (List.append_assoc _ _ _).symm

end Consensus.Goldilocks.Dynasty.Simulation
end
