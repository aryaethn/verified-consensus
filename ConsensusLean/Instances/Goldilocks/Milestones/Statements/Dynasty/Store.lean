module
public import ConsensusLean.Instances.Goldilocks.Dynasty.Statements
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Frame

@[expose] public section

namespace Consensus.Goldilocks.Dynasty
noncomputable section
open Shape
open Goldilocks.AsChainShape (Setup)

namespace Store
variable {P : Params} {ACP : Type} {R : Registry P.n}

/-- The actual two handler steps; an attestation changes only the stock pool. -/
def Step (encode : ACP → Nat) (st st' : Store P ACP R) : Prop :=
  (∃ B, onBlock encode st B = some st') ∨
    ∃ a, st' = { st with toStore := st.toStore.onAttestation a }

def Reachable (encode : ACP → Nat) (acp₀ : ACP) : Store P ACP R → Prop :=
  Relation.ReflTransGen (Step encode) (init acp₀)

end Store

/-- Single-store invariants include the entire replay state, exact receipts,
stock cache/frame invariants and weighted provenance for both non-genesis caches. -/
def StoreLocal : Prop :=
  ∀ (P : Params) (ACP : Type) (R : Registry P.n) (encode : ACP → Nat)
    (acp₀ : ACP) (st : Store P ACP R), Store.Reachable encode acp₀ st →
    let gp : FGParams := { P.fg with registry := R }
    let tree := st.toStore.tree
    tree.Finite ∧ Coherent tree ∧ P.genesisBlock acp₀ ∈ tree ∧
    (∀ B ∈ tree, st.toStore.Anc (P.genesisBlock acp₀) B) ∧
    (∀ B ∈ tree,
      (∀ X ∈ st.chains B.root, X ∈ tree) ∧
      ParentLinked P.genesisRoot ((st.chains B.root).map (Store.blockView encode)) ∧
      ((st.chains B.root = [] ∧ B = P.genesisBlock acp₀) ∨
        (st.chains B.root).getLast? = some B) ∧
      replay gp ((st.chains B.root).map (Store.blockView encode)) =
        some (st.chainState B.root) ∧
      (B = P.genesisBlock acp₀ → st.tests B.root = []) ∧
      (B ≠ P.genesisBlock acp₀ → ∃ pr, B.parent = some pr ∧
        st.chains B.root = st.chains pr ++ [B] ∧
        st.tests B.root = transitionTests gp (st.chainState pr) (Store.blockView encode B))) ∧
    st.F ∈ tree ∧ st.J ∈ tree ∧ st.toStore.Anc st.F st.J ∧
    (∃ B ∈ tree, (st.σ B.root).J = st.J.root ∧ (st.σ B.root).hj = st.hj) ∧
    (∀ B ∈ tree, (st.σ B.root).h ≤ st.hmax) ∧
    (∃ B ∈ tree, (st.σ B.root).h = st.hmax) ∧
    (∃ B ∈ tree, (st.σ B.root).F = st.F.root) ∧
    FrameOK st.toStore.toFrame ∧
    (∀ B st', Store.onBlock encode st B = some st' →
      st'.toStore.tree = insert B tree ∧
      FrameStep st.toStore.toFrame B st'.toStore.toFrame) ∧
    (∀ B ∈ tree,
      (∃ E ∈ tree, E.root = (st.σ B.root).Th ∧ st.toStore.Anc E B ∧
        (st.σ E.root).h = (st.σ B.root).h ∧ (st.σ E.root).Th = (st.σ B.root).Th) ∧
      (∃ X ∈ tree, X.root = (st.σ B.root).F ∧ st.toStore.Anc X B) ∧
      (∃ X ∈ tree, X.root = (st.σ B.root).J ∧ st.toStore.Anc X B)) ∧
    (∀ X, (X = st.F ∨ X = st.J) → X ≠ P.genesisBlock acp₀ →
      ∃ c Q, dualQuorum c Q ∧ CountedOnStoreChain R encode st.toStore c Q X ∧
        ∀ v ∈ Q, ∃ Z ∈ tree, ∃ a ∈ Z.fgPayload, a.val = v ∧ a.T = X.root)

/-- Governing, tested and read sources are authentic on actual valid runs
without a hash collision or substitution by a same-root block.
Only advertised policies are covered; the contract supplies their service binding. -/
def RunCoverage : Prop :=
  ∀ (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]
    (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V)
    (K : DynamicContract S A), K.advertisement V = some C → ∀ M ∈ C.supports,
    let sys := WSys (AsChainShape.goldilocks S (fun n => (cfg.policies M n).toFGPolicy)) V
    let I := AsChainShape.interface S (cfg.policies M)
    ∀ r : sys.Run, sys.Valid r → ¬ sys.Excuse r → ∀ v i, i ≤ (sys.trace r).cuts →
      (sys.pt r).HonestAt v ((sys.trace r).cutTime i) →
      (∀ s ∈ I.governing r v i, Valset.Bound M I r s ∧ Valset.Installed M I r s) ∧
      (∀ a b, (a, b) ∈ I.tests r v i →
        Valset.Bound M I r a ∧ Valset.Bound M I r b ∧ a.chain = b.chain ∧
        a.log = (M.installedPair (I.commitLog r a.chain.dropLast)).previous ∧
        b.log = (M.installedPair (I.commitLog r a.chain.dropLast)).current) ∧
      (∀ g s, I.onReadPath r g v i s → Valset.Bound M I r s)

/-- The fixed adapter has exact execution extraction, all bindings and same-prefix adequacy. -/
def ValsetBindings : Prop :=
  ∀ (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]
    (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V)
    (K : DynamicContract S A), DynamicPremises S A V cfg C K →
    let F := AsChainShape.dynamicAdapter S cfg C
    Valset.DynamicExtractionFaithful C F ∧ ∀ M ∈ C.supports,
      let sys := WSys (F.shape M) V
      (∃ B : Valset.ExecutionBinding sys M (F.interface M),
        B.toExecutionData = F.execution M) ∧
      sys.Holds (fun _ => True) (Valset.Bind sys M (F.interface M)) ∧
      sys.Holds (fun _ => True) (Valset.ReadBinding sys (F.interface M)) ∧
      sys.Holds (fun _ => True) (Valset.PathBinding sys (F.interface M)) ∧
      Valset.Adequate sys (shapeProgress (Shape.unweighted (F.shape M)) V) (F.interface M)

/-- Idle guards are a concrete engine obligation, independent of service timing. -/
def GuardIdle : Prop :=
  ∀ (S : Setup) (V : Type) [Fintype V] [DecidableEq V]
    (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V),
    let F := AsChainShape.dynamicAdapter S cfg C
    ∀ M ∈ C.supports, Shape.GuardIdleAlways (Shape.unweighted (F.shape M))

end
end Consensus.Goldilocks.Dynasty
end
