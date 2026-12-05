module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.WalkFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomainFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
public import ConsensusLean.ProtocolBlocks.Lemmas.Growing.FG.ProposalViability
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextReset
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput

/-! # The next-slot cast step for a FULL candidate

`castBallot_above_full`: the conjunct-4 form of `castBallot_above`. An honest HEAD cast of a slot
after `b.slot + 1` names a node at or above `⟨b, FULL⟩` in the honest refined tree, given the FG
reset obligations of `b`'s line and its state inputs (as for `castBallot_above`), `⟨b, FULL⟩` in
the frozen walk domain with its status checks and `b`'s sample before the deadline (`hTopReady`),
a seat quorum of held, resolved, unique votes above `⟨b, FULL⟩`, and the recorded anchor on its
line. It instantiates `AC.tryHead_target_extends_full` with the walk domain of
`AC.walkDomain_full_of_pending`. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Goldilocks.AC

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **An honest cast of a slot after `b.slot + 1` is at or above `⟨b, FULL⟩`.** -/
theorem castBallot_above_full (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    (hjl : j < r.2.events.length) (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    {b : Beacon (Fintype.card V)} (hb : b ∈ (Reads.atCut r v j).node.fg.tree)
    (hbF : (Reads.atCut r v (j + 1)).node.fg.Anc (Reads.atCut r v (j + 1)).node.fg.F b)
    (hbs : b.slot + 1 < (Family.params (Reads.atCut r v j)).slot q.time)
    (hLine : ∀ st : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams
        (Header (Fintype.card V)),
      st.Reachable (epbsAC (Family.params (Reads.atCut r v j))).genesisPayload →
      BoundTree st.tree → q.frame = eraseFrame st.toFrame →
      st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree →
      (∀ X ∈ st.tree, ∀ Y ∈ st.tree, (Reads.atCut r v (j + 1)).node.fg.Anc X Y → st.Anc X Y) →
      (∀ B ∈ st.tree, st.σ B.root = (Reads.atCut r v (j + 1)).node.fg.σ B.root) →
      b ∈ st.tree → ∃ hz, Goldilocks.Store.Growing.LineAboveReset st hz b ∧
        Goldilocks.Store.Growing.HighEntriesBelow st hz b)
    (hReady : ∀ st : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams
        (Header (Fintype.card V)),
      q.frame = eraseFrame st.toFrame → (Reads.atCut r v j).node.fg.tree ⊆ st.tree →
      st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree → ∀ A : State (Fintype.card V),
      (Reads.atCut r v j).node.ac.heads ⊆ A.heads →
      (∀ e ∈ (Reads.atCut r v j).node.ac.blocks, e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) →
      (∀ x ∈ (Reads.atCut r v j).node.ac.envelopes, x ∈ A.envelopes) →
      (∀ x ∈ (Reads.atCut r v j).node.ac.observations, x ∈ A.observations) →
      WalkInput (Family.params (Reads.atCut r v j)) q false A →
      CastReady (Family.params (Reads.atCut r v j)) st A q.time b)
    (hTopReady : ∀ st : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams
        (Header (Fintype.card V)),
      q.frame = eraseFrame st.toFrame → (Reads.atCut r v j).node.fg.tree ⊆ st.tree →
      st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree → ∀ A : State (Fintype.card V),
      (Reads.atCut r v j).node.ac.heads ⊆ A.heads →
      (∀ e ∈ (Reads.atCut r v j).node.ac.blocks, e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) →
      (∀ x ∈ (Reads.atCut r v j).node.ac.envelopes, x ∈ A.envelopes) →
      (∀ x ∈ (Reads.atCut r v j).node.ac.observations, x ∈ A.observations) →
      WalkInput (Family.params (Reads.atCut r v j)) q false A →
      let sp := Family.params (Reads.atCut r v j)
      let Φ := eraseFrame st.toFrame
      let t := q.time
      AC.domain sp A Φ {B ∈ Φ.tree | A.targetStamp ⟨B.root, .pending⟩ <
          ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
            ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Φ.Anc B C} ⟨b.root, .full⟩ ∧
        (A.targetStamp ⟨b.root, .full⟩ < ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
          ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Extends Φ ⟨b.root, .full⟩ ⟨C.root, .pending⟩) ∧
        AC.freshFullReady sp A Φ (sp.slot t) ⟨b.root, .full⟩ ∧
        ReadyPayload b A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
          (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id)
    (seats Hn : Finset (Fin (Fintype.card V))) (hHs : Hn ⊆ seats)
    (hFault : 2 * (seats \ Hn).card < seats.card)
    (hPart : q.heads.participants ⊆ seats)
    (hVotes : ∀ k ∈ Hn, ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧
      Extends q.frame ⟨b.root, .full⟩ c.target ∧ ∀ c' ∈ q.heads.held, c'.signer = k → c' = c)
    (hAnchor : ∀ x d, q.walkDomain = some (x, d) →
      Extends q.frame ⟨b.root, .full⟩ x ∨ Extends q.frame x ⟨b.root, .full⟩) :
    RunExtends r ⟨b.root, .full⟩ a.target := by
  obtain ⟨st, hr, hbt, hf, hlo, hhi, hFF, hanc, hσ⟩ := Family.castStore_in_cut hq ha
  obtain ⟨A, ⟨l1, l2, l3, l4⟩, -, -, -, -, -, hWI, -, -, -, -, ⟨self, e, he, hem⟩, -⟩ :=
    walkInput_of_head_cast_lower r hv hq ha
  have hbst : b ∈ st.tree := hlo hb
  have hFb : st.Anc st.F b := hanc _ (Goldilocks.Store.cache_invariants _ _ _ st hr).1 _ hbst
    (hFF.trans hbF)
  obtain ⟨hz, hHigh, hCross⟩ := hLine st hr hbt hf hhi hanc hσ hbst
  obtain ⟨hS, hFull, hRd⟩ := castReady_iff.mp (hReady st hf hlo hhi A l1 l2 l3 l4 hWI)
  obtain ⟨hTop, hTopStamp, hTopFresh, hTopRd⟩ := hTopReady st hf hlo hhi A l1 l2 l3 l4 hWI
  have hV : AC.views (Family.params (Reads.atCut r v j)) A q.frame q.time false = q.heads := by
    have := congrArg (fun l : List (Tally _) => l.head?.map Tally.heads) hWI
    simpa [AC.walk] using this
  have hwd : (AC.walk (Family.params (Reads.atCut r v j)) A q.frame q.time
      false).1.tallies.head?.bind Tally.walkDomain = q.walkDomain := by rw [hWI]; rfl
  rw [hf] at hV hwd hAnchor hVotes
  have hcoh := (Goldilocks.Store.accepted_tree _ _ _ st hr).2.1
  have hR₀ : Set.InjOn (fun B : Beacon _ => B.root) st.toFrame.tree := fun X hX Y hY h =>
    hcoh.1 hX.1 hY.1 h
  have hRoot := AC.erase_injOn hr
  have hbΦ : eraseBlock b ∈ (eraseFrame st.toFrame).tree := ⟨b, ⟨hbst, hFb⟩, rfl⟩
  have hPend := AC.walkDomain_of_reset (A := A) (t := q.time) hr (AC.erase_finite hr) hR₀ hbst
    hFb hbst .refl hHigh hCross hS hFull
  have hDomF := AC.walkDomain_full_of_pending (sp := Family.params (Reads.atCut r v j)) (A := A)
    (Φ := eraseFrame st.toFrame) (t := q.time) (b := eraseBlock b) hPend hTop hTopStamp hTopFresh
  have hReadyF : ∀ C ∈ (eraseFrame st.toFrame).tree,
      Extends (eraseFrame st.toFrame) ⟨C.root, .full⟩ ⟨b.root, .full⟩ →
      ReadyPayload C A.holds (fun p => ∃ u < (Family.params (Reads.atCut r v j)).ts
        ((Family.params (Reads.atCut r v j)).slot q.time) + (Family.params (Reads.atCut r v j)).Δ,
        (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id := by
    intro C hC h
    rcases extends_full_cases (B := eraseBlock b) h with h | h
    · have hCr : C.root = b.root := congrArg Node.root h
      obtain rfl : C = eraseBlock b := hRoot hC hbΦ hCr
      exact hTopRd
    · exact hRd C hC h
  have hext := AC.tryHead_target_extends_full (A := A) (t := q.time) (AC.erase_finite hr) hRoot
    (AC.erase_F_mem hr) hbΦ hbs (AC.erase_anchored hbt _ ⟨_, hbΦ, rfl⟩) seats Hn hHs hFault
    (hV ▸ hPart) (hV ▸ hVotes)
    (fun x d hd => ⟨hAnchor x d (hwd.symm.trans hd), hDomF x d hd⟩) (AC.erase_anchored hbt)
    hReadyF self e (hf ▸ he) a hem
  have hsub := store_subset_honestBlocks hv (by omega : j + 1 ≤ r.2.events.length) hvh
  have hloc : LocalExtends (Reads.atCut r v (j + 1)) ⟨b.root, .full⟩ a.target :=
    localExtends_iff.mpr (extends_of_erase (Ψ := st.toFrame)
      (Φ := ⟨(Reads.atCut r v (j + 1)).node.fg.tree, (Reads.atCut r v (j + 1)).node.fg.F, ∅⟩)
      (fun X hX => hhi hX.1) hext)
  exact runExtends_of_local hsub (hsub (hhi hbst)) hloc

/-- **`castBallot_above_full` with the walk domain from `⟨b, FULL⟩`'s own domain membership.** No
FG line-reset input: `b`'s line is in the walk domain because `⟨b, FULL⟩` is (`hTopReady`) and the
line is in the frozen set (`hReady`, `AC.walkDomain_of_top_full`). The finalized block of every
store the cast can have read is below `b` (`hFst`). -/
theorem castBallot_above_full_of_top (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    (hjl : j < r.2.events.length) (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    {b : Beacon (Fintype.card V)} (hb : b ∈ (Reads.atCut r v j).node.fg.tree)
    (hFst : ∀ st : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams
        (Header (Fintype.card V)),
      q.frame = eraseFrame st.toFrame → (Reads.atCut r v j).node.fg.tree ⊆ st.tree →
      st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree → st.Anc st.F b)
    (hbs : b.slot + 1 < (Family.params (Reads.atCut r v j)).slot q.time)
    (hReady : ∀ st : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams
        (Header (Fintype.card V)),
      q.frame = eraseFrame st.toFrame → (Reads.atCut r v j).node.fg.tree ⊆ st.tree →
      st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree → ∀ A : State (Fintype.card V),
      (Reads.atCut r v j).node.ac.heads ⊆ A.heads →
      (∀ e ∈ (Reads.atCut r v j).node.ac.blocks, e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) →
      (∀ x ∈ (Reads.atCut r v j).node.ac.envelopes, x ∈ A.envelopes) →
      (∀ x ∈ (Reads.atCut r v j).node.ac.observations, x ∈ A.observations) →
      WalkInput (Family.params (Reads.atCut r v j)) q false A →
      CastReady (Family.params (Reads.atCut r v j)) st A q.time b)
    (hTopReady : ∀ st : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams
        (Header (Fintype.card V)),
      q.frame = eraseFrame st.toFrame → (Reads.atCut r v j).node.fg.tree ⊆ st.tree →
      st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree → ∀ A : State (Fintype.card V),
      (Reads.atCut r v j).node.ac.heads ⊆ A.heads →
      (∀ e ∈ (Reads.atCut r v j).node.ac.blocks, e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) →
      (∀ x ∈ (Reads.atCut r v j).node.ac.envelopes, x ∈ A.envelopes) →
      (∀ x ∈ (Reads.atCut r v j).node.ac.observations, x ∈ A.observations) →
      WalkInput (Family.params (Reads.atCut r v j)) q false A →
      let sp := Family.params (Reads.atCut r v j)
      let Φ := eraseFrame st.toFrame
      let t := q.time
      AC.domain sp A Φ {B ∈ Φ.tree | A.targetStamp ⟨B.root, .pending⟩ <
          ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
            ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Φ.Anc B C} ⟨b.root, .full⟩ ∧
        (A.targetStamp ⟨b.root, .full⟩ < ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
          ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Extends Φ ⟨b.root, .full⟩ ⟨C.root, .pending⟩) ∧
        AC.freshFullReady sp A Φ (sp.slot t) ⟨b.root, .full⟩ ∧
        ReadyPayload b A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
          (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id)
    (seats Hn : Finset (Fin (Fintype.card V))) (hHs : Hn ⊆ seats)
    (hFault : 2 * (seats \ Hn).card < seats.card)
    (hPart : q.heads.participants ⊆ seats)
    (hVotes : ∀ k ∈ Hn, ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧
      Extends q.frame ⟨b.root, .full⟩ c.target ∧ ∀ c' ∈ q.heads.held, c'.signer = k → c' = c)
    (hAnchor : ∀ x d, q.walkDomain = some (x, d) →
      Extends q.frame ⟨b.root, .full⟩ x ∨ Extends q.frame x ⟨b.root, .full⟩) :
    RunExtends r ⟨b.root, .full⟩ a.target := by
  obtain ⟨st, hr, hbt, hf, hlo, hhi, -, -, -⟩ := Family.castStore_in_cut hq ha
  obtain ⟨A, ⟨l1, l2, l3, l4⟩, -, -, -, -, -, hWI, -, -, -, -, ⟨self, e, he, hem⟩, -⟩ :=
    walkInput_of_head_cast_lower r hv hq ha
  have hbst : b ∈ st.tree := hlo hb
  have hFb : st.Anc st.F b := hFst st hf hlo hhi
  obtain ⟨⟨-, hS⟩, hFull, hRd⟩ := castReady_iff.mp (hReady st hf hlo hhi A l1 l2 l3 l4 hWI)
  obtain ⟨hTop, hTopStamp, hTopFresh, hTopRd⟩ := hTopReady st hf hlo hhi A l1 l2 l3 l4 hWI
  have hV : AC.views (Family.params (Reads.atCut r v j)) A q.frame q.time false = q.heads := by
    have := congrArg (fun l : List (Tally _) => l.head?.map Tally.heads) hWI
    simpa [AC.walk] using this
  have hwd : (AC.walk (Family.params (Reads.atCut r v j)) A q.frame q.time
      false).1.tallies.head?.bind Tally.walkDomain = q.walkDomain := by rw [hWI]; rfl
  rw [hf] at hV hwd hAnchor hVotes
  have hcoh := (Goldilocks.Store.accepted_tree _ _ _ st hr).2.1
  have hR₀ : Set.InjOn (fun B : Beacon _ => B.root) st.toFrame.tree := fun X hX Y hY h =>
    hcoh.1 hX.1 hY.1 h
  have hRoot := AC.erase_injOn hr
  have hFt : st.F ∈ st.toFrame.tree := by
    obtain ⟨hFm, -⟩ := Goldilocks.Store.cache_invariants _ _ _ _ hr
    exact ⟨hFm, .refl⟩
  have hbt' : b ∈ st.toFrame.tree := ⟨hbst, hFb⟩
  have hbΦ : eraseBlock b ∈ (eraseFrame st.toFrame).tree := ⟨b, hbt', rfl⟩
  -- the line of `b` is in the frozen set, read in the erased frame
  have hLineS : ∀ B ∈ (eraseFrame st.toFrame).tree, (eraseFrame st.toFrame).Anc
      (eraseFrame st.toFrame).F B → (eraseFrame st.toFrame).Anc B (eraseBlock b) →
      B ∈ {B ∈ (eraseFrame st.toFrame).tree | A.targetStamp ⟨B.root, .pending⟩ <
        ETime.of (Goldilocks.AC.freeze (Family.params (Reads.atCut r v j))
          ((Family.params (Reads.atCut r v j)).slot q.time)) ∨
        ∃ C ∈ (eraseFrame st.toFrame).tree,
          C.slot = (Family.params (Reads.atCut r v j)).slot q.time ∧
          (eraseFrame st.toFrame).Anc B C} := by
    intro B hB hFB hBb
    obtain ⟨B₀, hB₀, rfl⟩ := hB
    obtain ⟨B₁, hB₁, hB₁e, hFB₁⟩ := anc_of_anc_erase hR₀ hFt hFB
    obtain ⟨b₁, hb₁, hb₁e, hBb₁⟩ := anc_of_anc_erase hR₀ hB₁ (hB₁e ▸ hBb)
    obtain rfl : b₁ = b := hR₀ hb₁ hbt' (root_of_erase hb₁e)
    have h := hS B₁ hB₁.1 hB₁.2 (Goldilocks.Anc.mono (fun _ h => h.1) hBb₁)
    rw [hB₁e] at h
    exact h
  have hDomF := AC.walkDomain_of_top_full (sp := Family.params (Reads.atCut r v j)) (A := A)
    (t := q.time) (AC.erase_finite hr) hRoot (AC.erase_F_mem hr) (b := eraseBlock b) hbΦ hLineS
    hFull hTop hTopStamp hTopFresh
  have hReadyF : ∀ C ∈ (eraseFrame st.toFrame).tree,
      Extends (eraseFrame st.toFrame) ⟨C.root, .full⟩ ⟨b.root, .full⟩ →
      ReadyPayload C A.holds (fun p => ∃ u < (Family.params (Reads.atCut r v j)).ts
        ((Family.params (Reads.atCut r v j)).slot q.time) + (Family.params (Reads.atCut r v j)).Δ,
        (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id := by
    intro C hC h
    rcases extends_full_cases (B := eraseBlock b) h with h | h
    · have hCr : C.root = b.root := congrArg Node.root h
      obtain rfl : C = eraseBlock b := hRoot hC hbΦ hCr
      exact hTopRd
    · exact hRd C hC h
  have hext := AC.tryHead_target_extends_full (A := A) (t := q.time) (AC.erase_finite hr) hRoot
    (AC.erase_F_mem hr) hbΦ hbs (AC.erase_anchored hbt _ ⟨_, hbΦ, rfl⟩) seats Hn hHs hFault
    (hV ▸ hPart) (hV ▸ hVotes)
    (fun x d hd => ⟨hAnchor x d (hwd.symm.trans hd), hDomF x d hd⟩) (AC.erase_anchored hbt)
    hReadyF self e (hf ▸ he) a hem
  have hsub := store_subset_honestBlocks hv (by omega : j + 1 ≤ r.2.events.length) hvh
  have hloc : LocalExtends (Reads.atCut r v (j + 1)) ⟨b.root, .full⟩ a.target :=
    localExtends_iff.mpr (extends_of_erase (Ψ := st.toFrame)
      (Φ := ⟨(Reads.atCut r v (j + 1)).node.fg.tree, (Reads.atCut r v (j + 1)).node.fg.F, ∅⟩)
      (fun X hX => hhi hX.1) hext)
  exact runExtends_of_local hsub (hsub (hhi hbst)) hloc

end Consensus.EpbsGoldilocks

end
