module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockMove
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput

/-! # Cast frames are erased store frames (`CastFrameStore`, discharged)

Every AC call names its frame `eraseFrame (Node.frame nd)` of the calling node (Goldilocks
Spec/Node/State.lean:69-73), and a tally with an emitted HEAD is recorded by `AC.tryHead` with
that frame (`tryHead_cast`, RunInvariants.lean); the other new tallies carry no emission. The
calling node has the node chain (reachable, status-bound store; `NodeStepOn` supplies it), and its
store's tree only grows to the end of the event. At the cut after the event the voter, honest,
holds only honest blocks. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks.AC (ACParams)

namespace Compat

variable {sp : ACParams}

/-- `B` extends `A`'s tallies by new ones, each with an emission recording frame `Φ`. -/
def FramedAppend (Φ : Frame sp.n) (A B : State sp.n) : Prop :=
  ∃ qs, B.tallies = qs ++ A.tallies ∧ ∀ q ∈ qs, q.emittedHead ≠ none → q.frame = Φ

theorem framedAppend_iff {Φ : Frame sp.n} {A B : State sp.n} : FramedAppend Φ A B ↔
    ∃ qs, B.tallies = qs ++ A.tallies ∧ ∀ q ∈ qs, q.emittedHead ≠ none → q.frame = Φ := Iff.rfl

theorem FramedAppend.quiet {Φ : Frame sp.n} {A B : State sp.n}
    (h : ∃ qs, B.tallies = qs ++ A.tallies ∧ ∀ q ∈ qs, q.emittedHead = none) :
    FramedAppend Φ A B := by
  obtain ⟨qs, hqs, hn⟩ := h
  exact ⟨qs, hqs, fun q hq he => (he (hn q hq)).elim⟩

theorem FramedAppend.trans {Φ : Frame sp.n} {A B C : State sp.n} (h₁ : FramedAppend Φ A B)
    (h₂ : FramedAppend Φ B C) : FramedAppend Φ A C := by
  obtain ⟨xs, hx, hxs⟩ := h₁
  obtain ⟨ys, hy, hys⟩ := h₂
  refine ⟨ys ++ xs, by rw [hy, hx, List.append_assoc], fun q hq he => ?_⟩
  rcases List.mem_append.mp hq with hq | hq
  · exact hys q hq he
  · exact hxs q hq he

private theorem fa_receive (Φ : Frame sp.n) (A : State sp.n) (t : Time) (m : Message sp.n) :
    FramedAppend Φ A (AC.receive sp A t m) := by
  refine FramedAppend.quiet ⟨[], ?_, by simp⟩
  cases m <;> dsimp only [AC.receive] <;> (try split_ifs) <;> rfl

private theorem fa_optimistic (A : State sp.n) (Φ Ψ : Frame sp.n) (t : Time) :
    FramedAppend Ψ A (AC.optimistic sp A Φ t) := by
  classical
  refine FramedAppend.quiet ?_
  unfold AC.optimistic AC.record
  dsimp only
  split <;> split_ifs <;> first
    | exact ⟨[], rfl, by simp⟩
    | exact ⟨[_], rfl, by simp⟩

private theorem fa_regular (A : State sp.n) (Φ Ψ : Frame sp.n) (t : Time) (s : Nat) :
    FramedAppend Ψ A (AC.regular sp A Φ t s) := by
  refine FramedAppend.quiet ?_
  unfold AC.regular
  dsimp only
  split
  · exact ⟨[_], rfl, by simp⟩
  · simp only [AC.record]
    split_ifs <;> exact ⟨[_], rfl, by simp⟩

private theorem fa_tryHead (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    FramedAppend Φ A (AC.tryHead sp A Φ t self).1 := by
  obtain ⟨qs, hqs, h⟩ := tryHead_cast sp A Φ t self
  refine ⟨qs, hqs, fun q hq he => ?_⟩
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp he
  exact (h q hq a ha).2.1

private theorem fa_tick (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    FramedAppend Φ A (AC.tick sp A Φ t self).1 := by
  classical
  unfold AC.tick
  dsimp only
  split
  · exact FramedAppend.quiet ⟨[], rfl, by simp⟩
  split
  · exact fa_tryHead A Φ t self
  split
  · have hU : FramedAppend Φ A
        (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) := by
      split
      · exact FramedAppend.quiet ⟨[], rfl, by simp⟩
      · exact fa_regular A Φ Φ t _
    generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hU ⊢
    split
    · obtain ⟨q, hq, hn⟩ : ∃ q, (AC.walk sp U Φ t false true).1.tallies = q :: U.tallies ∧
          q.emittedHead = none := ⟨_, rfl, rfl⟩
      refine hU.trans (FramedAppend.quiet ⟨[q], ?_, by simpa using hn⟩)
      change (AC.receive sp _ t _).tallies = _
      have hr : ∀ (W : State sp.n) (m : Message sp.n), (AC.receive sp W t m).tallies =
          W.tallies := by
        intro W m; cases m <;> dsimp only [AC.receive] <;> (try split_ifs) <;> rfl
      rw [hr]
      exact hq
    · exact hU
  · exact FramedAppend.quiet ⟨[], rfl, by simp⟩

/-- **The new emitted tallies of an AC call record the call's erased frame.** -/
theorem step_framedAppend (A : State sp.n) (Ψ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (c : (epbsAC sp).Call) :
    FramedAppend (eraseFrame Ψ) A ((epbsAC sp).step self A Ψ t c).1 := by
  classical
  have hE : FramedAppend (eraseFrame Ψ) A (eraseState A) := FramedAppend.quiet ⟨[], rfl, by simp⟩
  have msg : ∀ U : State sp.n, FramedAppend (eraseFrame Ψ) A U → FramedAppend (eraseFrame Ψ) A
      (AC.tryHead sp (AC.optimistic sp U (eraseFrame Ψ) t) (eraseFrame Ψ) t self).1 :=
    fun U hU => (hU.trans (fa_optimistic U _ _ t)).trans (fa_tryHead _ _ t self)
  cases c with
  | tick => exact hE.trans (fa_tick _ _ t self)
  | proposal =>
    change FramedAppend _ A (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1
    unfold AC.proposal
    dsimp only
    split
    · exact hE
    · obtain ⟨q, hq, hn⟩ : ∃ q, (AC.walk sp (eraseState A) (eraseFrame Ψ) t true).1.tallies =
          q :: (eraseState A).tallies ∧ q.emittedHead = none := ⟨_, rfl, rfl⟩
      exact hE.trans (FramedAppend.quiet ⟨[q], hq, by simpa using hn⟩)
  | toFG => exact hE
  | message m => exact msg _ (hE.trans (fa_receive _ _ t m))
  | block B =>
    refine msg _ ?_
    split
    · exact hE
    · exact hE.trans (FramedAppend.quiet ⟨[], rfl, by simp⟩)
  | restart => exact FramedAppend.quiet ⟨[], rfl, by simp⟩

/-! ### Through node events and cuts -/

open Family in
/-- The tallies of `L` extend those of `P0`; each new one with an emission records the erased frame
of a reachable, status-bound store whose tree is held by `L`. -/
def CastStoreRel {ep : EpbsParams} {p : Model.Public} (P0 L : Local ep p) : Prop :=
  ∃ qs, L.node.ac.tallies = qs ++ P0.node.ac.tallies ∧ ∀ q ∈ qs, q.emittedHead ≠ none →
    ∃ st : Goldilocks.Store (params L).toParams (epbsAC (params L)).Payload,
      st.Reachable (epbsAC (params L)).genesisPayload ∧ BoundTree st.tree ∧
      st.tree ⊆ L.node.fg.tree ∧ q.frame = eraseFrame st.toFrame

open Family in
private theorem castStoreRel_step {ep : EpbsParams} {p : Model.Public} {P0 L U : Local ep p}
    (h : CastStoreRel P0 L) (nd : Goldilocks.NodeState (epbsAC (params L)))
    (hn : AC.NodeChain nd) (hsub : L.node.fg.tree ⊆ U.node.fg.tree)
    (hnd : nd.fg.tree ⊆ U.node.fg.tree)
    (hA : FramedAppend (eraseFrame (Goldilocks.Node.frame nd)) L.node.ac U.node.ac) :
    CastStoreRel P0 U := by
  obtain ⟨qs, hqs, hq⟩ := h
  obtain ⟨xs, hxs, hx⟩ := hA
  obtain ⟨hr, hb, -, -⟩ := AC.nodeChain_iff.mp hn
  refine ⟨xs ++ qs, by rw [hxs, hqs, List.append_assoc], fun q hm he => ?_⟩
  rcases List.mem_append.mp hm with hm | hm
  · exact ⟨nd.fg, hr, hb, hnd, hx q hm he⟩
  · obtain ⟨st, h1, h2, h3, h4⟩ := hq q hm he
    exact ⟨st, h1, h2, h3.trans hsub, h4⟩

open Family in
/-- **`CastStoreRel` to a fixed earlier state lifts through node events.** -/
theorem castStore_step {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    (r : (epbsSystem ep V).Run) (P0 : Local ep (Model.pubOf r.1))
    (ok : Wire.Object (Model.pubOf r.1).n → Prop) :
    NodeStepOn ok (fun _ => True) (CastStoreRel P0) := by
  refine ⟨fun L U _ _ hq hk hn => ?_, fun L U hc _ hq hk hf hac => ?_,
    fun L m hc _ hq _ _ => ?_, fun L B hc _ hq _ hbind => ?_, fun L a hc _ hq _ => ?_,
    fun L t hc _ hq _ => ?_⟩
  · obtain ⟨qs, hqs, h⟩ := hq
    exact ⟨qs, by rw [hn]; exact hqs, by rw [hn]; exact h⟩
  · obtain ⟨tal, dec, rcp, inp, blk, ha⟩ := hac
    obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp hc
    refine castStoreRel_step hq L.node hc (by rw [hf]) (by rw [hf])
      (FramedAppend.quiet ⟨_, by rw [ha], fun q hq' => ?_⟩)
    obtain ⟨q', -, rfl⟩ := List.mem_map.mp hq'
    rfl
  · exact castStoreRel_step hq L.node hc (fun _ h => h) (fun _ h => h)
      (step_framedAppend _ _ _ _ _)
  · unfold Goldilocks.Node.onBlock
    split
    · exact hq
    split
    · exact hq
    · rename_i fg' hfg
      obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp hc
      have hT : fg'.tree = insert B L.node.fg.tree :=
        (Goldilocks.Store.tree_grows _ _ _ L.node.fg hr).1 B fg' hfg
      have hsub : L.node.fg.tree ⊆ fg'.tree := hT ▸ Set.subset_insert _ _
      exact castStoreRel_step (U := {L with node := (Goldilocks.Node.acCall L.key
          {L.node with fg := fg'} L.time (.block B)).1}) hq {L.node with fg := fg'}
        (AC.nodeChain_fgBlock hc hfg hbind) hsub (fun _ h => h) (step_framedAppend _ _ _ _ _)
  · obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp hc
    have hT : (L.node.fg.onAttestation a).tree = L.node.fg.tree :=
      (Goldilocks.Store.tree_grows _ _ _ L.node.fg hr).2 a
    obtain ⟨qs, hqs, h⟩ := hq
    refine ⟨qs, hqs, fun q hm he => ?_⟩
    obtain ⟨st, h1, h2, h3, h4⟩ := h q hm he
    exact ⟨st, h1, h2, fun x hx => by
      change x ∈ (L.node.fg.onAttestation a).tree; rw [hT]; exact h3 hx, h4⟩
  · exact castStoreRel_step hq L.node hc (fun _ h => h) (fun _ h => h)
      (step_framedAppend _ _ _ _ _)

end Compat

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Named input `CastFrameStore`, discharged**: the new tallies of the event relate to the cut
before it by `CastStoreRel`, and the honest voter's store at the next cut holds honest blocks. -/
theorem castFrameStore_of_run (hv : (epbsSystem ep V).Valid r) : CastFrameStore r := by
  rw [castFrameStore_iff]
  intro v j q c hq hqe hvj
  obtain ⟨ev, hev, -⟩ := cast_event r hv hq hqe
  have hj : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  by_cases hres : ∃ t, r.2.events[j]? = some (.restart v t)
  · obtain ⟨t, he⟩ := hres
    obtain ⟨-, hn⟩ := Compat.atCut_succ_restart he
    have hnil : Reads.talliesAt r v j = [] := by
      unfold Reads.talliesAt
      dsimp only
      rw [hn]
      change ((Reads.atCut r v j).node.ac.tallies.take
        ((Reads.atCut r v j).node.ac.tallies.length -
          (Reads.atCut r v j).node.ac.tallies.length)).reverse = []
      simp
    rw [hnil] at hq
    exact (List.not_mem_nil hq).elim
  have h := Family.nodeStepOn_succ r (Compat.castStore_step r (Reads.atCut r v j) _) v j
    (fun _ _ _ _ => ⟨trivial, trivial⟩) (fun t h => hres ⟨t, h⟩) ⟨[], rfl, by simp⟩
  obtain ⟨qs, hqs, hnew⟩ := h
  simp only [Reads.talliesAt, hqs, List.length_append, Nat.add_sub_cancel, List.take_append,
    List.take_length, Nat.sub_self, List.take_zero, List.append_nil] at hq
  obtain ⟨st, hr, hb, hsub, hfr⟩ := hnew q (List.mem_reverse.mp hq)
    (by rw [hqe]; exact Option.some_ne_none c)
  exact ⟨st, hr, hb, hsub.trans (store_subset_honestBlocks hv hj hvj), hfr⟩

/-- **`StatusCarried` from `StatusCast` alone.** -/
theorem statusCarried_of_statusCast (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {Q : Lock → Nat → Prop} {z : Time}
    (hC : RefinedCountedBefore r Q) (hFin : StatusFinalCase r Q z) (hSC : StatusCast r Q z) :
    StatusCarried r Q z :=
  statusCarried_of_cast hv hnc (castFrameStore_of_run hv) hC (honestTargetSlot_of_run hv hnc) hFin
    hSC

end Consensus.EpbsGoldilocks

end
