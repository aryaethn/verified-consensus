module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

/-! # The six-delay beacon read from the regular confirmation

Conjunct 1 of G4(b) in the Healthy case, assembled from the state-level lock steps. The
reader's regular tick of slot `s+1` confirms the slot-`s` batch; the read at the end of that
tick's time sees the recorded candidate, the fast lock on it, and only locks on its line.
The run-level inputs are explicit: the early view of the batch (group B1), the lock
comparability before the tick (group B2), the frame facts at the read (FG), and that no
later call at the read time changes the locks or the record. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **Regular tick to the confirmed read.** -/
theorem onChain_of_regular {r : (epbsSystem ep V).Run} {v : V} {T : Time}
    {B : Beacon (Fintype.card V)} {s : Nat}
    (A : State (Fintype.card V)) (Φ : Frame (Fintype.card V))
    (seats H : Finset (Fin (Fintype.card V)))
    (h : let L := localAt ep r v T
      let Ψ := Goldilocks.Node.frame L.node
      let sp := Family.params L
      let b : Node := ⟨B.root, .pending⟩
      -- the tick's frame
      Φ.tree.Finite ∧ Set.InjOn (fun C : Beacon (Fintype.card V) => C.root) Φ.tree ∧
      Confirmation.Candidate Φ s b ∧ Extends Φ ⟨Φ.F.root, .pending⟩ b ∧
      b.root ≠ sp.genesisRoot ∧
      -- B1: the early view of the batch
      H ⊆ seats ∧ seats.card = sp.committeeSize ∧ 3 * (seats \ H).card < seats.card ∧
      (A.headView Φ s ⊤).participants ⊆ seats ∧
      (∀ k ∈ H, ∃ a ∈ (A.headView Φ s ⊤).held, a.signer = k ∧
        a ∈ (A.headView Φ s (AC.ETime.of (sp.ts s + 2 * sp.Δ))).support ∧ a.target = b ∧
        ∀ a' ∈ (A.headView Φ s ⊤).held, a'.signer = k → a' = a) ∧
      -- B2: every live lock before the tick is on the candidate's line
      (∀ l ∈ AC.live sp A Φ T, Extends Φ b l.target ∨ Extends Φ l.target b) ∧
      -- the read frame
      Ψ.F ∈ Ψ.tree ∧ B ∈ Ψ.tree ∧ Extends Ψ ⟨Ψ.F.root, .pending⟩ b ∧
      AC.domain sp L.node.ac Ψ Ψ.tree b ∧
      (∀ C ∈ Φ.tree, ∀ D ∈ Ψ.tree, C.root = D.root → C = D) ∧
      (∀ C ∈ Ψ.tree, ∀ D ∈ Φ.tree, D.parent = some C.root → D ∈ Ψ.tree) ∧
      -- the read state is the tick's result, one slot later
      L.time = T ∧ sp.slot T = s + 1 ∧
      L.node.ac.locks = (AC.regular sp A Φ T s).locks ∧
      L.node.ac.latestConfirmed = (AC.regular sp A Φ T s).latestConfirmed) :
    ∃ status, OnChain ep r .confirmed v T B status := by
  classical
  obtain ⟨hTree, hRoot, hCand, hFb, hgen, hHs, hseats, hFault, hPart, hVotes, hLive,
    hF, hB, hFbΨ, hDom, hSame, hClosed, hTime, hSlot, hLocks, hRec⟩ := h
  let b : Node := ⟨B.root, .pending⟩
  have hbΨ : ∃ X ∈ (Goldilocks.Node.frame (localAt ep r v T).node).tree, X.root = b.root :=
    ⟨B, hB, rfl⟩
  have move {x y : Node} (hx : ∃ X ∈ (Goldilocks.Node.frame (localAt ep r v T).node).tree,
      X.root = x.root) (hxy : Extends Φ x y) :=
    extends_transport hSame hClosed hx hxy
  obtain ⟨hRecΦ, hLock, hAll⟩ := AC.regular_confirms hTree hRoot hCand hgen seats H hHs hseats
    hFault hPart hVotes (AC.anchor_comparable hFb hLive)
  refine Exists.imp (fun _ h => h.2) (onChain_of_locks (status := .pending)
    ⟨hF, hB, hFbΨ, ?_, hDom, ?_, ?_⟩)
  · rw [hRec]
    exact (move hbΨ hRecΦ).1
  · refine ⟨_, hLocks ▸ hLock, ?_, .refl, hbΨ⟩
    rw [hTime]
    exact AC.slot_le_fastExpiry (sp := Family.params (localAt ep r v T)) (A := A) (Φ := Φ)
      (t := T) (s := s) (by omega)
  · intro l hl _ hr
    rw [hLocks] at hl
    rcases hAll l hl with hl | ⟨-, hlb⟩
    · rcases hLive l hl with h | h
      · exact Or.inl (move hbΨ h).1
      · exact Or.inr (move hr h).1
    · exact Or.inr (move hr hlb).1

/-- **Regular tick to the confirmed read of a status node.** The conjunct-4 form: the batch's
honest votes are at or above `x = ⟨B, status⟩` (for FULL, the votes of the next slot), and the
anchor before the tick is on every honest target's line. A non-PENDING status is read exactly. -/
theorem onChain_of_regular_above {r : (epbsSystem ep V).Run} {v : V} {T : Time}
    {B : Beacon (Fintype.card V)} {status : Status} {s : Nat}
    (A : State (Fintype.card V)) (Φ : Frame (Fintype.card V))
    (seats H : Finset (Fin (Fintype.card V)))
    (h : let L := localAt ep r v T
      let Ψ := Goldilocks.Node.frame L.node
      let sp := Family.params L
      let x : Node := ⟨B.root, status⟩
      -- the tick's frame
      Φ.tree.Finite ∧ Set.InjOn (fun C : Beacon (Fintype.card V) => C.root) Φ.tree ∧
      Confirmation.Candidate Φ s x ∧ x.root ≠ sp.genesisRoot ∧
      -- B1: the early view of the batch
      H ⊆ seats ∧ seats.card = sp.committeeSize ∧ 3 * (seats \ H).card < seats.card ∧
      (A.headView Φ s ⊤).participants ⊆ seats ∧
      (∀ k ∈ H, ∃ a ∈ (A.headView Φ s ⊤).held, a.signer = k ∧
        a ∈ (A.headView Φ s (AC.ETime.of (sp.ts s + 2 * sp.Δ))).support ∧ Extends Φ x a.target ∧
        ∀ a' ∈ (A.headView Φ s ⊤).held, a'.signer = k → a' = a) ∧
      -- B2: the anchor is on every honest target's line; live locks are on `x`'s line
      (∀ k ∈ H, ∀ a ∈ (A.headView Φ s ⊤).held, a.signer = k →
        Extends Φ a.target (AC.anchor sp A Φ T) ∨ Extends Φ (AC.anchor sp A Φ T) a.target) ∧
      (∀ l ∈ AC.live sp A Φ T, Extends Φ x l.target ∨ Extends Φ l.target x) ∧
      -- the read frame
      Ψ.F ∈ Ψ.tree ∧ B ∈ Ψ.tree ∧ Extends Ψ ⟨Ψ.F.root, .pending⟩ x ∧
      AC.domain sp L.node.ac Ψ Ψ.tree x ∧
      (∀ C ∈ Φ.tree, ∀ D ∈ Ψ.tree, C.root = D.root → C = D) ∧
      (∀ C ∈ Ψ.tree, ∀ D ∈ Φ.tree, D.parent = some C.root → D ∈ Ψ.tree) ∧
      -- the read state is the tick's result, one slot later
      L.time = T ∧ sp.slot T = s + 1 ∧
      L.node.ac.locks = (AC.regular sp A Φ T s).locks ∧
      L.node.ac.latestConfirmed = (AC.regular sp A Φ T s).latestConfirmed) :
    ∃ observed, (status = .pending ∨ status = observed) ∧
      OnChain ep r .confirmed v T B observed := by
  classical
  obtain ⟨hTree, hRoot, hCand, hgen, hHs, hseats, hFault, hPart, hVotes, hAnch, hLive,
    hF, hB, hFxΨ, hDom, hSame, hClosed, hTime, hSlot, hLocks, hRec⟩ := h
  let x : Node := ⟨B.root, status⟩
  have hxΨ : ∃ X ∈ (Goldilocks.Node.frame (localAt ep r v T).node).tree, X.root = x.root :=
    ⟨B, hB, rfl⟩
  have move {x y : Node} (hx : ∃ X ∈ (Goldilocks.Node.frame (localAt ep r v T).node).tree,
      X.root = x.root) (hxy : Extends Φ x y) :=
    extends_transport hSame hClosed hx hxy
  obtain ⟨hRecΦ, ⟨y, hxy, hLock⟩, hAll⟩ := AC.regular_confirms_above hTree hRoot hCand hgen
    seats H hHs hseats hFault hPart hVotes hAnch
  refine onChain_of_locks ⟨hF, hB, hFxΨ, ?_, hDom, ?_, ?_⟩
  · rw [hRec]
    exact (move hxΨ hRecΦ).1
  · obtain ⟨hy, hyr⟩ := move hxΨ hxy
    refine ⟨⟨y, s, true, _⟩, hLocks ▸ hLock, ?_, hy, hyr⟩
    rw [hTime]
    exact AC.slot_le_fastExpiry (sp := Family.params (localAt ep r v T)) (A := A) (Φ := Φ)
      (t := T) (s := s) (by omega)
  · intro l hl _ hr
    rw [hLocks] at hl
    rcases hAll l hl with hl | ⟨-, h | h⟩
    · rcases hLive l hl with h | h
      · exact Or.inl (move hxΨ h).1
      · exact Or.inr (move hr h).1
    · exact Or.inl (move hxΨ h).1
    · exact Or.inr (move hr h).1

end Consensus.EpbsGoldilocks

end
