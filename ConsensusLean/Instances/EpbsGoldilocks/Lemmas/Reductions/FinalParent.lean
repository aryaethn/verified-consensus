module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.AfterReset
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  (r : (epbsSystem ep V).Run)

open Goldilocks in
/-- At gaps of at least three, finality already covers the source, or the exact
proposal walk extends a carrier above it. -/
structure FinalParentLine (g a z : Time) : Prop where
  supply : ∀ u i j (C D : Beacon (Fintype.card V)), HealthyRun r g → DrainedAt ep r g a u z →
    HonestProposal r i C → HonestProposal r j D → u ≤ C.slot → C.slot + 3 ≤ D.slot →
    slotStart r C.slot + 6 * r.1.ΔAC ≤ z → slotStart r D.slot ≤ z →
    ∀ p e, (eventLog r (r.2.key D.proposer) j)[p]? = some e → e.cut = .fg (.block D true) →
    Anc (HonestBlocks r) C (fgBeforeCall r (r.2.key D.proposer) j p).F ∨
    (let L := proposalRead ep r j (r.2.key D.proposer) (slotStart r D.slot)
     let Φ := Node.frame L.node
     let w := AC.walk (Family.params L) (eraseState L.node.ac) (eraseFrame Φ)
       (slotStart r D.slot) true
     ∃ B ∈ Φ.tree, Φ.tree ⊆ HonestBlocks r ∧ Anc (HonestBlocks r) C B ∧
       w.2.2.head ∈ (eraseFrame Φ).tree ∧ Extends (eraseFrame Φ) ⟨B.root, .pending⟩
         ⟨w.2.2.head.root, w.2.1.status⟩)

open Goldilocks in
/-- At gap two, the carrier and its predecessor-seat casts must already be
usable at the proposal read; the later close is outside the required window. -/
structure FinalGapTwoInputs (g a z : Time) : Prop where
  supply : ∀ u i j (C D : Beacon (Fintype.card V)), HealthyRun r g → DrainedAt ep r g a u z →
    HonestProposal r i C → HonestProposal r j D → u ≤ C.slot → D.slot = C.slot + 2 →
    slotStart r C.slot + 6 * r.1.ΔAC ≤ z → slotStart r D.slot ≤ z →
    ∀ p e, (eventLog r (r.2.key D.proposer) j)[p]? = some e → e.cut = .fg (.block D true) →
    let s := C.slot + 1
    let y := r.2.key D.proposer
    let U := Reads.atCut r y j
    let L := proposalRead ep r j y (slotStart r D.slot)
    let raw := Node.frame L.node
    let Φ := eraseFrame raw
    let A := eraseState L.node.ac
    Anc (HonestBlocks r) C (fgBeforeCall r y j p).F ∨
      (L.node.fg = U.node.fg ∧
        (∀ N M : Beacon (Fintype.card V), U.node.fg.blocks N.root = some N →
          U.node.fg.blocks M.root = some M → ChildBinds N M .full →
          ∃ E, U.node.ac.holds E ∧ E.Binds N id) ∧
        ∃ B ∈ raw.viableTree raw.tree, Anc (HonestBlocks r) C B ∧ B.slot < D.slot ∧
          (∀ x d, (AC.walk (Family.params L) A Φ (slotStart r D.slot) true).1.tallies.head?.bind
            Tally.walkDomain = some (x, d) →
            Extends Φ ⟨B.root, .pending⟩ x ∨ Extends Φ x ⟨B.root, .pending⟩) ∧
          CommitteeHonestHalf r s ∧ B.slot ≤ s ∧ s ≤ B.slot + 1 ∧
          (∀ k ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key k) r.2.horizon →
            ∃ b i, EmittedAt r b i ∧ b.signer = k ∧ b.slot = s) ∧
          (∀ b i, EmittedAt r b i → r.2.point.HonestAt (r.2.key b.signer) r.2.horizon →
            b.signer ∈ r.2.sel (.c1 b.slot) → B.slot ≤ b.slot → b.slot ≤ B.slot + 1 →
            RunExtends r ⟨B.root, .pending⟩ b.target) ∧
          (∀ b i, EmittedAt r b i → b.slot = s → b.signer ∈ r.2.sel (.c1 s) →
            r.2.point.HonestAt (r.2.key b.signer) r.2.horizon →
            RunExtends r ⟨B.root, .pending⟩ b.target →
            (∀ X ∈ U.node.fg.tree, X.root = b.target.root →
              X.slot ≤ b.slot ∧ (X.slot = b.slot → b.target.status = .pending)) ∧
            (let S := (Reads.atCut r (r.2.key b.signer) (i + 1)).node.fg.tree
             NetService r g z → g ≤ slotStart r s → r.2.point.HonestAt y (evtTime r j) →
             IsCall r y j → evtTime r j ≤ z →
             slotStart r s + 2 * r.1.ΔAC ≤ evtTime r j →
             (∀ k ≤ j, RestartAt r y k → evtTime r k ≤ slotStart r s) →
             (∀ X ∈ S, X.root = b.target.root → Anc (HonestBlocks r) U.node.fg.F X) →
             ∃ X ∈ S, X.root = b.target.root ∧ X ∈ U.node.fg.tree ∧
               (b.target.status = .full →
                 ∃ E, U.node.ac.holds E ∧ E.Binds (eraseBlock X) id))))

/-- Use the predecessor-seat transfer at gap two and the proposal line at longer gaps. -/
theorem finalParentTransfer_of_line {g a z : Time} (two : FinalGapTwoInputs r g a z)
    (line : FinalParentLine r g a z) : ShortHorizonParentTransfer r g a z := by
  rw [shortHorizonParentTransfer_iff]
  intro u i j C D run dr hC hD hu hgap hclose hz p e he hcut
  let x := r.2.key D.proposer
  have hr := reachable_fgBeforeCall (r := r) x j p
  have step := fgBeforeCall_of_accepted_block he hcut
  have sub (q : Nat) := (fgBeforeCall_tree_bounds (r := r) x j q).2
  by_cases htwo : D.slot = C.slot + 2
  · refine held_parent_of_drained_accept run.1 dr hD (s := C.slot + 1) htwo (by omega) hz he hcut
      (fun he' hc' => fgBeforeCall_of_accepted_block he' hc') hr sub ?_
    rcases two.supply u i j C D run dr hC hD hu htwo hclose hz p e he hcut with hF | hcarrier
    · exact Or.inl hF
    obtain ⟨hfg, henv, B, hB, hCB, hBD, hcmp, hhalf, hlo, hhi, hemit, habove, hrelay⟩ := hcarrier
    have hs : slotStart r (C.slot + 1) ≤ r.2.horizon := by
      have hle : slotStart r (C.slot + 1) ≤ slotStart r D.slot :=
        mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (by omega))
          (Int.mul_nonneg (by decide) r.1.ΔAC_pos.le)
      exact hle.trans (hz.trans dr.2.2.2.2.2)
    obtain ⟨H, hH, hsize, hcasts⟩ :=
      directional_cast_majority run.1.1 hhalf le_rfl hs hemit habove hlo hhi
    refine Or.inr ⟨hfg, henv, B, hB, hCB, hBD, hcmp, H, hH, hsize, ?_⟩
    intro k hk
    obtain ⟨hhon, b, m, hkey, hb, hem, hdir⟩ := hcasts k hk
    exact ⟨hhon, b, m, hkey, hb, hem, hdir,
      hrelay b m hem hb (hkey ▸ hH hk) (hkey ▸ hhon) hdir⟩
  rcases line.supply u i j C D run dr hC hD hu (by omega) hclose hz p e he hcut with hF | hw
  · exact held_parent_of_finalized_at_accept run.1 hD step hr (sub p) (sub (p+1)) hF
  · exact held_parent_of_proposer_line run.1 hD step hr (sub p) hw

end Consensus.EpbsGoldilocks

end
