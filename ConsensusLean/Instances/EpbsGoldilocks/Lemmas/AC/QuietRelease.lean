module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family

/-! # A quiet release stays quiet on equal inputs

The release step reads only the clock, the key, the admitted blocks, the slot's resolved HEAD
view, the released, offered and reserved bids. A release call that queues nothing queues nothing
again on any state that agrees on these inputs. Used for the final own-record suffix of an event
(`final_recordOwn_outbox_stable`). -/

public section

namespace Consensus.EpbsGoldilocks

/-- **A HEAD view depends on the pool and on the stamps of the slot's pooled votes only.** -/
theorem State.headView_congr {n : Nat} {A B : State n} {Φ Ψ : Frame n} {s : Nat}
    {cut : Goldilocks.AC.ETime} (hh : B.heads = A.heads)
    (hst : ∀ e ∈ A.heads, e.1.slot = s → B.headStamp Ψ e.1 = A.headStamp Φ e.1) :
    B.headView Ψ s cut = A.headView Φ s cut := by
  classical
  unfold State.headView Pool.read
  rw [hh]
  dsimp only
  congr 1
  apply Finset.filter_congr
  intro v hv
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hv
  obtain ⟨⟨w, u⟩, ⟨he, hs, -⟩, rfl⟩ := hv
  rw [hst _ he hs]

namespace AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams}

private theorem optimistic_voted_joined (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (optimistic sp A Φ t).voted = A.voted ∧
      (optimistic sp A Φ t).restartTime = A.restartTime := by
  classical
  unfold optimistic record
  dsimp only
  constructor <;> (split <;> split_ifs <;> rfl)

private theorem receive_voted_restart (A : State sp.n) (t : Time) (m : Message sp.n) :
    (receive sp A t m).voted = A.voted ∧ (receive sp A t m).restartTime = A.restartTime := by
  cases m <;> dsimp only [receive] <;> (try split_ifs) <;> exact ⟨rfl, rfl⟩

/-- A HEAD attempt returns its input unchanged, or moves the guard to the slot. -/
theorem tryHead_cases (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    tryHead sp A Φ t self = (A, []) ∨
      ((tryHead sp A Φ t self).1.voted = (sp.slot t : Int) ∧
        (tryHead sp A Φ t self).1.restartTime = A.restartTime) := by
  classical
  unfold tryHead
  dsimp only
  generalize hw : walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.restartTime = A.restartTime := by
    rw [← show (walk sp A Φ t false).1.restartTime = A.restartTime from rfl, hw]
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  split
  · exact Or.inr ⟨rfl, hU⟩
  · refine Or.inr ⟨?_, ?_⟩
    · rw [(optimistic_voted_joined _ _ _).1, (receive_voted_restart _ _ _).1]
    · rw [(optimistic_voted_joined _ _ _).2, (receive_voted_restart _ _ _).2]
      exact hU

end AC

namespace Family

variable {ep : EpbsParams} {p : Model.Public}

/-- A release call is quiet when it queues nothing. -/
def QuietRelease (L : Local ep p) : Prop := (Family.release L).outbox = L.outbox

theorem quietRelease_iff (L : Local ep p) : QuietRelease L ↔ (Family.release L).outbox = L.outbox :=
  Iff.rfl

/-- **Equal release inputs keep a release quiet.** -/
theorem QuietRelease.of_inputs {L U : Local ep p} (h : QuietRelease L) (hk : U.key = L.key)
    (ht : U.time = L.time) (hrel : U.released = L.released) (hoff : U.offered = L.offered)
    (hres : U.reservations = L.reservations) (hblk : U.node.ac.blocks = L.node.ac.blocks)
    (hview : U.node.ac.headView (Goldilocks.Node.frame U.node) ((params U).slot U.time) ⊤ =
      L.node.ac.headView (Goldilocks.Node.frame L.node) ((params L).slot L.time) ⊤) :
    QuietRelease U := by
  unfold QuietRelease Family.release at h ⊢
  dsimp only at h ⊢
  rw [hview, hblk, hk, ht, hrel, hoff, hres]
  split at h
  · rename_i hc
    rw [hc]
  · rename_i B hc
    exfalso
    have := congrArg List.length h
    simp at this

end Family

end Consensus.EpbsGoldilocks

end
