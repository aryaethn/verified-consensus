module
public import ConsensusLean.Instances.Goldilocks.Spec.FG.State
public import ConsensusLean.Instances.Goldilocks.Spec.Common.Block
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Block

@[expose] public section

namespace Consensus.Goldilocks.Test.Dynasty

open Goldilocks.Dynasty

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

end Consensus.Goldilocks.Test.Dynasty

end
