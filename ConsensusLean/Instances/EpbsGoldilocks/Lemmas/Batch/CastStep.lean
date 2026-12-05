module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
public import ConsensusLean.ProtocolBlocks.Lemmas.Growing.FG.ProposalViability
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextReset
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput

/-! # The next-slot cast step

An honest HEAD cast of a slot after the candidate's names a node at or above the candidate
(`castBallot_above`), in the honest refined tree. It instantiates
`AC.tryHead_target_extends_of_reset` at the cast: the voter's store at the call
(`Family.castStore_in_cut`) and the state the emitting `tryHead` reads
(`walkInput_of_head_cast_lower`). The per-cast inputs are stated directly, on the tally and on
every store and pre-cast state that the cast can have read, so that any regime can supply them:
the FG reset obligations at the store, the frozen domain, FULL checks and readiness at the state,
the seat votes in the recorded views, and the anchor of the recorded walk domain. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Goldilocks.AC

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- The state-level inputs of the next-slot vote step at the store `st` and the pre-cast state
`A` of a cast at time `t` above `b`: the line in the frozen domain, the FULL checks, and the
sample timeliness of `b`'s FULL ancestors (the premises `hS`, `hFull`, `hReady` of
`AC.tryHead_target_extends_of_reset`). -/
def CastReady (sp : ACParams) (st : Goldilocks.Store sp.toParams (Header sp.n)) (A : State sp.n)
    (t : Time) (b : Beacon sp.n) : Prop :=
  (let Φ := eraseFrame st.toFrame
    let S := {B ∈ Φ.tree | A.targetStamp ⟨B.root, .pending⟩ <
      ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
        ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Φ.Anc B C}
    eraseBlock b ∈ S ∧ ∀ B ∈ st.tree, st.Anc st.F B → st.Anc B b → eraseBlock B ∈ S) ∧
  (let Φ := eraseFrame st.toFrame
    ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ ⟨b.root, .pending⟩ →
    ReadyPayload B A.holds A.sampled id ∧
    (A.targetStamp ⟨B.root, .full⟩ < ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
      ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Extends Φ ⟨B.root, .full⟩ ⟨C.root, .pending⟩) ∧
    AC.freshFullReady sp A Φ (sp.slot t) ⟨B.root, .full⟩) ∧
  ∀ C ∈ (eraseFrame st.toFrame).tree,
    Extends (eraseFrame st.toFrame) ⟨C.root, .full⟩ ⟨b.root, .pending⟩ →
    ReadyPayload C A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
      (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id

theorem castReady_iff {sp : ACParams} {st : Goldilocks.Store sp.toParams (Header sp.n)}
    {A : State sp.n} {t : Time} {b : Beacon sp.n} : CastReady sp st A t b ↔
  (let Φ := eraseFrame st.toFrame
    let S := {B ∈ Φ.tree | A.targetStamp ⟨B.root, .pending⟩ <
      ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
        ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Φ.Anc B C}
    eraseBlock b ∈ S ∧ ∀ B ∈ st.tree, st.Anc st.F B → st.Anc B b → eraseBlock B ∈ S) ∧
  (let Φ := eraseFrame st.toFrame
    ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ ⟨b.root, .pending⟩ →
    ReadyPayload B A.holds A.sampled id ∧
    (A.targetStamp ⟨B.root, .full⟩ < ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
      ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Extends Φ ⟨B.root, .full⟩ ⟨C.root, .pending⟩) ∧
    AC.freshFullReady sp A Φ (sp.slot t) ⟨B.root, .full⟩) ∧
  ∀ C ∈ (eraseFrame st.toFrame).tree,
    Extends (eraseFrame st.toFrame) ⟨C.root, .full⟩ ⟨b.root, .pending⟩ →
    ReadyPayload C A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
      (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id := Iff.rfl

/-- **An honest next-slot cast is at or above the candidate.** Let `v`, honest after event `j`,
emit the HEAD `a` with the tally `q` at `j`, with `b` held before the event, below the cast
store's finalized block, and of an earlier slot. Given the FG reset obligations at every store
the cast can have read, the state inputs at every pre-cast state, a seat quorum of held, resolved,
unique votes for `⟨b, PENDING⟩` in the recorded views, and the recorded walk anchor on `b`'s line,
`a`'s target is at or above `b`. -/
theorem castBallot_above (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    (hjl : j < r.2.events.length) (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    {b : Beacon (Fintype.card V)} (hb : b ∈ (Reads.atCut r v j).node.fg.tree)
    (hbF : ∀ st : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams
        (Header (Fintype.card V)),
      q.frame = eraseFrame st.toFrame → (Reads.atCut r v j).node.fg.tree ⊆ st.tree →
      st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree → st.Anc st.F b)
    (hbs : b.slot < (Family.params (Reads.atCut r v j)).slot q.time)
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
    (seats Hn : Finset (Fin (Fintype.card V))) (hHs : Hn ⊆ seats)
    (hFault : 3 * (seats \ Hn).card < seats.card)
    (hPart : q.heads.participants ⊆ seats)
    (hVotes : ∀ k ∈ Hn, ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧
      c.target = ⟨b.root, .pending⟩ ∧ ∀ c' ∈ q.heads.held, c'.signer = k → c' = c)
    (hAnchor : ∀ x d, q.walkDomain = some (x, d) →
      Extends q.frame ⟨b.root, .pending⟩ x ∨ Extends q.frame x ⟨b.root, .pending⟩) :
    RunExtends r ⟨b.root, .pending⟩ a.target := by
  obtain ⟨st, hr, hbt, hf, hlo, hhi, hanc, hσ⟩ := Family.castStore_in_cut hq ha
  obtain ⟨A, ⟨l1, l2, l3, l4⟩, -, -, -, -, -, hWI, -, -, -, -, ⟨self, e, he, hem⟩, -⟩ :=
    walkInput_of_head_cast_lower r hv hq ha
  have hbst : b ∈ st.tree := hlo hb
  have hFb := hbF st hf hlo hhi
  obtain ⟨hz, hHigh, hCross⟩ := hLine st hr hbt hf hhi hanc hσ hbst
  obtain ⟨hS, hFull, hRd⟩ := hReady st hf hlo hhi A l1 l2 l3 l4 hWI
  -- the recorded views and walk domain are the walk's
  have hV : AC.views (Family.params (Reads.atCut r v j)) A q.frame q.time false = q.heads := by
    have := congrArg (fun l : List (Tally _) => l.head?.map Tally.heads) hWI
    simpa [AC.walk] using this
  have hwd : (AC.walk (Family.params (Reads.atCut r v j)) A q.frame q.time
      false).1.tallies.head?.bind Tally.walkDomain = q.walkDomain := by rw [hWI]; rfl
  rw [hf] at hV hwd
  rw [hf] at hAnchor
  have hcoh := (Goldilocks.Store.accepted_tree _ _ _ st hr).2.1
  have hR₀ : Set.InjOn (fun B : Beacon _ => B.root) st.toFrame.tree := fun X hX Y hY h =>
    hcoh.1 hX.1 hY.1 h
  have hext := AC.tryHead_target_extends_of_reset (A := A) (t := q.time) hr
    (AC.erase_finite hr) hR₀ (AC.erase_injOn hr) (AC.erase_F_mem hr) (AC.erase_anchored hbt)
    hbst hFb ⟨b, ⟨hbst, hFb⟩, rfl⟩ hbs hbst .refl hHigh hCross hS hFull seats Hn hHs hFault
    (hV ▸ hPart) (hV ▸ hVotes) ?_ hRd self e (hf ▸ he) a hem
  · have hsub := store_subset_honestBlocks hv (by omega : j + 1 ≤ r.2.events.length) hvh
    have hloc : LocalExtends (Reads.atCut r v (j + 1)) ⟨b.root, .pending⟩ a.target :=
      localExtends_iff.mpr (extends_of_erase (Ψ := st.toFrame)
        (Φ := ⟨(Reads.atCut r v (j + 1)).node.fg.tree, (Reads.atCut r v (j + 1)).node.fg.F, ∅⟩)
        (fun X hX => hhi hX.1) hext)
    exact runExtends_of_local hsub (hsub (hhi hbst)) hloc
  · intro x d hd
    exact hAnchor x d (hwd.symm.trans hd)

end Consensus.EpbsGoldilocks

end
