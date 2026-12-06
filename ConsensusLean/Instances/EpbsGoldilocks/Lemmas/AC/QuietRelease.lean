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

/-- An entry the stamp predicate rejects does not move the stamp. -/
theorem State.stamp_cons_of_not {α : Type} {es : List (α × Time)} {p : α → Prop} {a : α}
    (t : Time) (ha : ¬ p a) : State.stamp ((a, t) :: es) p = State.stamp es p := by
  classical
  unfold State.stamp
  simp only [List.foldl_cons, ha, ↓reduceIte]

/-- **A newly held envelope leaves the stamp of a vote unchanged** when every frame beacon named
by the envelope's root is at or after the vote's slot: the vote's FULL target on such a beacon is
never stamped, and no other target is bound by the envelope. -/
theorem State.headStamp_add_envelope {n : Nat} (A : State n) (Φ : Frame n) (E : Envelope n)
    (τ : Time) (v : HeadVote n) (hslot : ∀ B ∈ Φ.tree, B.root = E.root → v.slot ≤ B.slot) :
    ({A with envelopes := (E, τ) :: A.envelopes} : State n).headStamp Φ v = A.headStamp Φ v := by
  classical
  unfold State.headStamp
  split
  · rename_i hg
    obtain ⟨B, hB, hr, hle, hpend⟩ := hg
    unfold State.targetStamp
    dsimp only
    split
    · rename_i hfull
      rw [State.stamp_cons_of_not τ]
      rintro ⟨B', t, hB't, hr', hbind⟩
      have hlt : B.slot < v.slot := lt_of_le_of_ne hle fun he => by
        have := hpend he
        rw [hfull] at this
        cases this
      have := hslot B hB (hr.trans (hr'.symm.trans hbind.2.2.1.symm))
      omega
    · rfl
  · rfl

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
  dsimp -zeta only
  generalize hw : walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.restartTime = A.restartTime := by
    rw [← show (walk sp A Φ t false).1.restartTime = A.restartTime from rfl, hw]
  extract_lets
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

/-- A HEAD attempt by a node that already voted in the slot is idle. -/
theorem tryHead_of_voted (U : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (h : U.voted = (sp.slot t : Int)) : tryHead sp U Φ t self = (U, []) := by
  unfold tryHead
  exact ite_eq_left_of_eq_true _ _ (eq_true (Or.inr (Or.inl h)))

/-- **A HEAD attempt settles its own result.** Running the attempt again on its output, at the
same time and frame, returns that output and emits nothing. -/
theorem tryHead_settled (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    tryHead sp (tryHead sp A Φ t self).1 Φ t self = ((tryHead sp A Φ t self).1, []) := by
  rcases tryHead_cases A Φ t self with h | ⟨h, -⟩
  · rw [h]; exact h
  · exact tryHead_of_voted _ Φ t self h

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
