module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
public import ConsensusLean.ProtocolBlocks.Lemmas.Growing.FG.ProposalViability
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable

/-! # The next-slot vote step with FG viability discharged

`AC.tryHead_target_extends` with its walk-domain premise replaced by the FG reset obligations
(H1) `LineAboveReset` and (H2) `HighEntriesBelow` through `AC.walkDomain_of_reset`, in the
voter's erased store frame. The anchor conjunct, the line in the frozen domain, the FULL status
checks and the sample timeliness of the line stay explicit. -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams ETime)

variable {sp : ACParams} {A : State sp.n} {t : Time}

/-- **An honest later-slot HEAD vote is at or above the candidate, from the FG reset
obligations.** -/
theorem tryHead_target_extends_of_reset {st : Goldilocks.Store sp.toParams (Header sp.n)}
    {acp₀ : Header sp.n} (hr : st.Reachable acp₀)
    (hTree : (eraseFrame st.toFrame).tree.Finite)
    (hRoot₀ : Set.InjOn (fun B : Beacon sp.n => B.root) st.toFrame.tree)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) (eraseFrame st.toFrame).tree)
    (hF : (eraseFrame st.toFrame).F ∈ (eraseFrame st.toFrame).tree)
    (hAnch : ∀ y : Node, (∃ B ∈ (eraseFrame st.toFrame).tree, B.root = y.root) →
      Extends (eraseFrame st.toFrame) ⟨(eraseFrame st.toFrame).F.root, .pending⟩ y)
    {b W : Beacon sp.n} (hb : b ∈ st.tree) (hFbs : st.Anc st.F b)
    (hbΦ : eraseBlock b ∈ (eraseFrame st.toFrame).tree) (hbs : b.slot < sp.slot t)
    (hW : W ∈ st.tree) (hbW : st.Anc b W) {hz : Nat}
    (hHigh : Goldilocks.Store.Growing.LineAboveReset st hz W)
    (hCross : Goldilocks.Store.Growing.HighEntriesBelow st hz W)
    (hS : let Φ := eraseFrame st.toFrame
      let S := {B ∈ Φ.tree | A.targetStamp ⟨B.root, .pending⟩ <
        ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
          ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Φ.Anc B C}
      eraseBlock W ∈ S ∧ ∀ B ∈ st.tree, st.Anc st.F B → st.Anc B b → eraseBlock B ∈ S)
    (hFull : let Φ := eraseFrame st.toFrame
      ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ ⟨b.root, .pending⟩ →
      ReadyPayload B A.holds A.sampled id ∧
      (A.targetStamp ⟨B.root, .full⟩ < ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
        ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Extends Φ ⟨B.root, .full⟩ ⟨C.root, .pending⟩) ∧
      freshFullReady sp A Φ (sp.slot t) ⟨B.root, .full⟩)
    (seats Hn : Finset (Fin sp.n)) (hHs : Hn ⊆ seats)
    (hFault : 3 * (seats \ Hn).card < seats.card)
    (hPart : (views sp A (eraseFrame st.toFrame) t false).participants ⊆ seats)
    (hVotes : ∀ k ∈ Hn, ∃ a ∈ (views sp A (eraseFrame st.toFrame) t false).held,
      a.signer = k ∧ a ∈ (views sp A (eraseFrame st.toFrame) t false).support ∧
      a.target = ⟨b.root, .pending⟩ ∧
      ∀ a' ∈ (views sp A (eraseFrame st.toFrame) t false).held, a'.signer = k → a' = a)
    (hAnchor : ∀ a d, (walk sp A (eraseFrame st.toFrame) t false).1.tallies.head?.bind
      Tally.walkDomain = some (a, d) →
      Extends (eraseFrame st.toFrame) ⟨b.root, .pending⟩ a ∨
        Extends (eraseFrame st.toFrame) a ⟨b.root, .pending⟩)
    (hReady : ∀ C ∈ (eraseFrame st.toFrame).tree,
      Extends (eraseFrame st.toFrame) ⟨C.root, .full⟩ ⟨b.root, .pending⟩ →
      ReadyPayload C A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
        (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id)
    (self : Fin sp.n) :
    ∀ e ∈ (tryHead sp A (eraseFrame st.toFrame) t self).2, ∀ a, e.msg = .head a →
      Extends (eraseFrame st.toFrame) ⟨b.root, .pending⟩ a.target := by
  have hDom := walkDomain_of_reset (A := A) (t := t) hr hTree hRoot₀ hb hFbs hW hbW hHigh hCross
    hS hFull
  have hbr : (eraseBlock b).root = b.root := rfl
  exact tryHead_target_extends hTree hRoot hF hbΦ hbs (hAnch _ ⟨_, hbΦ, hbr⟩) seats Hn hHs
    hFault hPart hVotes (fun a d h => ⟨hAnchor a d h, hDom a d h⟩) hAnch hReady self

end Consensus.EpbsGoldilocks.AC

end
