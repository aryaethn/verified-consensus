module
public import ConsensusLean.Instances.Goldilocks.Spec.FG.State
public import ConsensusLean.Instances.Goldilocks.Spec.Common.Block
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Block
public import ConsensusLean.Instances.Goldilocks.Dynasty.AsChainShape
public import ConsensusLean.Instances.Goldilocks.Lemmas.FGChain.DynastyUnit
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.Execution

@[expose] public section

namespace Consensus.Goldilocks.Test.Dynasty

open Goldilocks.Dynasty

theorem stock_heightEvents_pin (p : FG.FGParams) :
    p.heightEvents = @FG.QuorumStep.heightEvents p.n (QuorumModel.stock p).Q
      (Classical.decPred _) p.δt := stock_heightEvents p

theorem dynasty_heightEvents_pin {n : Nat} {App : Type} (p : FG.FGParams)
    (c : Cfg n App) :
    heightEvents p c = @FG.QuorumStep.heightEvents n (dualQuorum c)
      (Classical.decPred _) p.δt := dynasty_heightEvents p c

def gp : Goldilocks.Dynasty.FGParams :=
  ⟨⟨1, by decide, 2, 0⟩, Registry.unit 1⟩

def block : Goldilocks.Dynasty.FGBlock 1 :=
  ⟨⟨1, 1, ⟨0, by decide⟩, []⟩, 0, 0, 0⟩

theorem failed_tests_retained :
    (transitionTests gp (initial gp) block).map (·.passed) = [false, false] := by decide

theorem rejected_block_no_tests :
    transitionTests gp (initial gp) { block with slot := 0 } = [] := by decide

def vote : FG.Att 1 := ⟨⟨0, by decide⟩, 1, 0, false, none⟩

theorem target_success_skips_progress :
    (transitionTests gp (initial gp) { block with atts := [vote] }).map (·.passed) =
      [true] := by decide

def pending : Goldilocks.Dynasty.ChainState 1 Unit :=
  { initial gp with pending := [(0, 0)], fin := fun _ => ∅ }

theorem failed_finality_retained :
    (transitionTests gp pending block).map (·.passed) = [false, false, false] := by decide

theorem digest_type_eq (FGP ACP : Type) :
    Goldilocks.Dynasty.Digest FGP ACP = Goldilocks.Digest FGP ACP := by rfl

/-- Unequal weights make an inverted or ignored PKI mapping observable. -/
def keyedSource : Valset.Source (Fin 3) :=
  ⟨⟨4, 17, fun k => k.val + 2⟩, [11, 17, 23], [11, 17], [], ∅⟩

def keyedEvent : Valset.TestEvent (Fin 3) :=
  ⟨[11, 17, 23], [], keyedSource, keyedSource, {0}, false⟩

theorem event_uses_actual_pki :
    let e := Dynasty.AsChainShape.reindexEvent (Equiv.swap (0 : Fin 3) 2) keyedEvent
    e.signers = {2} ∧ e.previous.snapshot.weights 2 = 2 ∧
      e.previous.snapshot.weights 0 = 4 ∧ e.previous.snapshot.captureRoot = 17 ∧
      e.previous.chain = [11, 17, 23] ∧ e.passed = false := by decide

end Consensus.Goldilocks.Test.Dynasty

namespace Consensus.Goldilocks.Dynasty.Store

/-- Unit installed snapshots make actual store admission and every stock cache write
identical, including refusal. Registry-only archives disappear under projection. -/
theorem onBlock_unit {P : Params} {ACP : Type} {R : Registry P.n}
    (encode : ACP → Nat) (st : Store P ACP R) (B : NodeBlock P ACP)
    (hc : ∀ root, UnitCfg (st.cfg root)) :
    (onBlock encode st B).map (·.toStore) = st.toStore.onBlock B := by
  classical
  unfold onBlock Goldilocks.Store.onBlock
  cases hp : B.parent with
  | none => rfl
  | some pr =>
    simp only
    split
    · rfl
    · have h := stateTransition_unit ({ P.fg with registry := R } : FGParams)
        (st.chainState pr) (hc pr) (blockView encode B)
      cases ht : stateTransition ({ P.fg with registry := R } : FGParams)
          (st.chainState pr) (blockView encode B) with
      | none =>
        simp only [ht, Option.map_none] at h
        change none = P.fg.stateTransition (st.σ pr) B.fgView at h
        rw [← h]
        rfl
      | some next =>
        simp only [ht, Option.map_some] at h
        change some next.toChainState = P.fg.stateTransition (st.σ pr) B.fgView at h
        rw [← h]
        rfl

end Consensus.Goldilocks.Dynasty.Store

end
