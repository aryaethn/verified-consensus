module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Provenance
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.ClientSteps

public section

/-! # Goldilocks Healing: the honest client's attestations and the frame of a fast-lock write

Facts that the report service (`Outcome/Service`), its growing-fault sibling
(`Growing/Healing/RowService`) and the retention rows (`Retention/Rows`) share: the entry named by
a source's `T_h` (`source_entry`), what `create_attestation` signs (`createAtt_fields`) and when
it refuses (`FG.Record.createAtt_eq_none`), and the frame of a fast-lock write
(`fastLockAt_frame_mem`). -/

namespace Consensus.Goldilocks.Healing

open AC (ACParams Payload)

section Store

variable {P : Params} {ACP : Type} {acp₀ : ACP}

/-- The block named by a source's `T_h` is held and is the entry of its own state. -/
theorem source_entry {st : Store P ACP} (hr : st.Reachable acp₀) (src : NodeBlock P ACP) :
    ∃ E ∈ st.tree, E.root = (st.σ src.root).Th ∧ (st.σ E.root).Th = E.root := by
  exact Consensus.ProtocolBlocks.source_entry hr src

end Store

/-- `create_attestation` signs `(h, T_h)` of its input with the record's finality pair and
records it; a timeout only on a recorded timeout or another target at that height. -/
theorem createAtt_fields {n : Nat} {Λ Λ' : FG.Record} {v : Fin n} {σe : FG.ChainState n}
    {a : FG.Att n} (h : Λ.createAtt v σe = some (a, Λ')) :
    a.val = v ∧ a.h = σe.h ∧ a.T = σe.Th ∧ a.fin = Λ.finalityPair σe ∧ Λ' = Λ.recordAtt a ∧
      (a.timeout = true → Λ.timeout σe.h ≠ ∅ ∨ ∃ T', Λ.target σe.h = some T' ∧ T' ≠ σe.Th) := by
  exact Consensus.ProtocolBlocks.createAtt_fields h

variable {sp : ACParams} {tr : GoldilocksTrace sp}

/-- The selection of a fast-lock write is in the frame of its call. -/
theorem fastLockAt_frame_mem {x : Fin sp.n} {i s : Nat}
    {D : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (AC.Vote sp.n)}
    (h : AC.FastLockAt tr.projAC x i s D CV) {ℓ : ACLabel (goldilocksNode sp)}
    (hc : tr.projAC.CallAt x i ℓ) : D ∈ ℓ.frame.tree := by
  rcases h with ⟨ℓ', C, ⟨hc', -⟩, -, hD, -⟩ | ⟨ℓ', A, ⟨hc', -⟩, -, hsel, -⟩
  · obtain rfl : ℓ' = ℓ := Option.some.inj (hc'.2.symm.trans hc.2)
    exact (AC.deepest_mem hD).1.1.1
  · obtain rfl : ℓ' = ℓ := Option.some.inj (hc'.2.symm.trans hc.2)
    exact AC.optimisticSelect_mem_tree hsel

end Consensus.Goldilocks.Healing

end
