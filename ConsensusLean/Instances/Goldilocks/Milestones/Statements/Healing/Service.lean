module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.Run
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.FGStore.Service

@[expose] public section

/-! # Goldilocks Healing: entries of sources

A **source** is a block `C` that `ac_to_fg` returns at an honest node (`AC.ToFGAt`); its **entry
at `h`** is the entry block `E ⪯ C` of state height `h` (`EntryOf`). -/

namespace Consensus.Goldilocks.Healing

variable {P : Params} {ACP : Type}

/-- `E` is the entry at height `h` of the chain of `C` in the store `st`: an entry block (its own
state names it as the entry of its height) of state height `h` that `C` extends. -/
def EntryOf (st : Store P ACP) (C E : NodeBlock P ACP) (h : Nat) : Prop :=
  Store.IsEntry P ACP st E ∧ (st.σ E.root).h = h ∧ st.Anc E C

end Consensus.Goldilocks.Healing

end
