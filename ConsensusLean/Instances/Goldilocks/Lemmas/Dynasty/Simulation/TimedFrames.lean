module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedEngine
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Engine
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Frame

public section
namespace Consensus.Goldilocks.Dynasty.Simulation

variable {P : Params} {A : NodeAC P} {R : Registry P.n}

theorem cutPost_reachable (encode : A.Payload → Nat) (acp₀ : A.Payload)
    (self : Fin P.n) (t : Time) (st : NodeState A R) (c : Cut A)
    (h : Store.Reachable encode acp₀ st.fg) :
    Store.Reachable encode acp₀ (Node.cutPost encode self t st c).fg := by
  cases c with
  | ac l => rwa [Node.cutPost_ac]
  | fg l =>
    rw [Node.cutPost_fg_store]
    cases l with
    | block b accepted =>
      cases accepted with
      | false => exact h
      | true =>
        change Store.Reachable encode acp₀ ((st.fg.onBlock encode b).getD st.fg)
        cases he : st.fg.onBlock encode b with
        | none => exact h
        | some next => exact h.tail (Or.inl ⟨b, he⟩)
    | attestation a => exact h.tail (Or.inr ⟨a, rfl⟩)
    | attest b signed => exact h

theorem foldl_cutPost_reachable (encode : A.Payload → Nat) (acp₀ : A.Payload)
    (self : Fin P.n) (st : NodeState A R) (cs : List (Time × Cut A))
    (h : Store.Reachable encode acp₀ st.fg) :
    Store.Reachable encode acp₀
      (cs.foldl (fun s tc => Node.cutPost encode self tc.1 s tc.2) st).fg := by
  induction cs generalizing st with
  | nil => exact h
  | cons tc cs ih => exact ih _ (cutPost_reachable encode acp₀ self tc.1 st tc.2 h)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Goldilocks.AsChainShape.Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (Shape.compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

theorem timedMicroState_reachable (v : V) (i k : Nat) :
    Store.Reachable AsChainShape.encodeAC
      (goldilocksNode (S.params (Model.pubOf E) hn)).genesisPayload
      (timedMicroState S P rho hn v i k).fg := by
  rw [timedMicroState_eq, timedNativeState_eq]
  exact foldl_cutPost_reachable AsChainShape.encodeAC _ (rho.ownKey v)
    (stateAt S P rho hn v i).node _ (engine_reachable S P rho hn v i)

theorem timedMicroState_frame_ok (v : V) (i k : Nat) :
    FrameOK (timedMicroState S P rho hn v i k).fg.toStore.toFrame :=
  Store.frame_ok (timedMicroState_reachable S P rho hn v i k)

/-- A successful native FG acceptance changes the AC frame by the dynasty
store's frame step, independently of any stock execution simulation. -/
theorem timedMicroState_accept_frame_step (v : V) (i k : Nat)
    (t : Time) (b : (goldilocksNode (S.params (Model.pubOf E) hn)).Blk)
    (hc : (timedCutsAt S P rho hn v i)[k]? = some (t, .fg (.block b true)))
    {fg : Store (S.params (Model.pubOf E) hn).toParams
      (AC.Payload (Fintype.card V)) (policyRegistry (P (Fintype.card V)))}
    (ha : (timedMicroState S P rho hn v i k).fg.onBlock AsChainShape.encodeAC b = some fg) :
    FrameStep (timedMicroState S P rho hn v i k).fg.toStore.toFrame b
      (timedMicroState S P rho hn v i (k + 1)).fg.toStore.toFrame := by
  rw [timedMicroState_succ S P rho hn v i k hc, Node.cutPost_fg_store]
  simp only [ha, Option.getD_some]
  exact Store.accept_frame_step (timedMicroState_reachable S P rho hn v i k) ha

end Consensus.Goldilocks.Dynasty.Simulation
end
