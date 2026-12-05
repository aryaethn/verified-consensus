module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticBase
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

/-! # The optimistic window along a run

The window invariant (`baseWin_step`) holds at the last cut before the slot starts: the locks are
comparable with `x` there (O1, a premise), and no vote of the slot is pooled yet, so the batch is
not full. It is carried to a read at a time `u` of the slot's first two delays, where a full batch
gives the confirmation and a fast lock of the slot at or above `x` (`window_read`). -/

public section

namespace Consensus.EpbsGoldilocks

section Run

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

private theorem cutTime_endCut_le {u : Time}
    (h : ((epbsSystem ep V).trace r).endCut u ≠ 0) :
    r.2.cutTime (((epbsSystem ep V).trace r).endCut u) ≤ u :=
  Nat.findGreatest_of_ne_zero rfl h

/-- Events from the cut that ends time `τ` on are later than `τ`. -/
private theorem evtTime_gt_of_endCut_le {τ : Time} {j : Nat}
    (hj : j < r.2.events.length) (h : ((epbsSystem ep V).trace r).endCut τ ≤ j) :
    τ < evtTime r j := by
  by_contra hn
  exact absurd (event_lt_endCut hj (not_lt.mp hn)) (not_lt.mpr h)

/-- Events before the cut that ends time `u` are at most `u`. -/
private theorem evtTime_le_of_lt_endCut (hv : (epbsSystem ep V).Valid r) {u : Time} {j : Nat}
    (h : j < ((epbsSystem ep V).trace r).endCut u) : evtTime r j ≤ u := by
  have hk : ((epbsSystem ep V).trace r).endCut u ≤ r.2.events.length := Nat.findGreatest_le _
  have hle := cutTime_endCut_le (r := r) (u := u) (by omega)
  obtain ⟨k, hk'⟩ : ∃ k, ((epbsSystem ep V).trace r).endCut u = k + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  rw [hk'] at h hk hle
  exact (Family.evtTime_le_evtTime hv (Nat.le_of_lt_succ h) (by omega)).trans hle

/-- **No vote of slot `s` is pooled before the slot starts.** -/
theorem no_slot_vote_before (hv : (epbsSystem ep V).Valid r) (v : V) {s i : Nat}
    (hi : ∀ e < i, evtTime r e < (Family.params (Reads.atCut r v i)).ts s)
    {a : HeadVote (Fintype.card V)} {w : Time} (ha : (a, w) ∈ (Reads.atCut r v i).node.ac.heads) :
    a.slot < s := by
  obtain ⟨-, hslot, hstamp⟩ := Family.poolInv_iff.mp (Family.poolInv hv v i)
  obtain ⟨hw0, hle⟩ := Family.slotOk_iff.mp hslot _ ha
  obtain ⟨e, he, -, hwe⟩ := hstamp _ ha
  have hw : w < (Family.params (Reads.atCut r v i)).ts s := lt_of_le_of_lt hwe (hi e he)
  have hsl : (Family.params (Reads.atCut r v i)).slot w < s := by
    have hd := Consensus.ProtocolBlocks.four_delta_pos (Family.params (Reads.atCut r v i))
    have he := Consensus.ProtocolBlocks.slot_eq (Family.params (Reads.atCut r v i)) hw0
    simp only [Goldilocks.AC.ACParams.ts] at hw
    have : (((Family.params (Reads.atCut r v i)).slot w : Nat) : Int) < s := by
      rw [he]
      exact Int.ediv_lt_of_lt_mul hd (by linarith)
    exact_mod_cast this
  exact lt_of_le_of_lt hle hsl

/-- **The optimistic window at a read.** At a read `u` in the first two delays of slot `s`, with
the reader's locks comparable with `x` at the last cut before the slot (O1), no restart in
between, and at the read a store in the honest tree holding `x`'s beacon above its finalized tip,
the join, the run-level pool facts, a full batch of the seats `Hn` and `R`: the confirmation and
a fast lock of slot `s` are store paths above `x`, and every lock is on `x`'s line. -/
theorem window_read (hv : (epbsSystem ep V).Valid r)
    (hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r))
    (v : V) (x : Node) {s : Nat} (seats Hn F : Finset (Fin (Fintype.card V)))
    (R : State (Fintype.card V) → Prop)
    (hR : ∀ (L : Family.Local ep (Model.pubOf r.1)) (A B : State (Fintype.card V)),
      AC.GrowsPayload (sp := Family.params L) A B → R A → R B)
    (hHs : Hn ⊆ seats) (hFault : 4 * (seats \ Hn).card < seats.card)
    (hFault' : 4 * (seats ∩ F).card < 3 * seats.card)
    (hseats : ∀ L : Family.Local ep (Model.pubOf r.1), seats.card = (Family.params L).committeeSize)
    (h0 : 0 < s) (hHn : Hn.Nonempty) {u : Time}
    (hu₀ : (Family.params (localAt ep r v u)).ts s ≤ u)
    (hu₁ : u < (Family.params (localAt ep r v u)).ts s + 2 * (Family.params (localAt ep r v u)).Δ)
    (hno : ∀ j,
      ((epbsSystem ep V).trace r).endCut ((Family.params (localAt ep r v u)).ts s - 1) ≤ j →
      j < ((epbsSystem ep V).trace r).endCut u → ∀ w, r.2.events[j]? ≠ some (.restart v w))
    (hHon : (localAt ep r v u).node.fg.tree ⊆ HonestBlocks r)
    (hxs : x.status = .pending ∨
      ∀ X ∈ (localAt ep r v u).node.fg.tree, X.root = x.root → X.slot < s)
    (hO1 : LockComparable r x s seats F (Reads.atCut r v
      (((epbsSystem ep V).trace r).endCut ((Family.params (localAt ep r v u)).ts s - 1))))
    (hDom : ∀ (L : Family.Local ep (Model.pubOf r.1))
      (st : Goldilocks.Store (Family.params L).toParams (Header (Fintype.card V))),
      st.Reachable (epbsAC (Family.params L)).genesisPayload →
      st.tree ⊆ (localAt ep r v u).node.fg.tree →
      (∃ X ∈ st.tree, X.root = x.root ∧ st.Anc st.F X) → ∀ A' : State (Fintype.card V), R A' →
        AC.domain (Family.params L) A' (eraseFrame st.toFrame) (eraseFrame st.toFrame).tree x)
    (hX : ∃ X ∈ (localAt ep r v u).node.fg.tree, X.root = x.root ∧
      (localAt ep r v u).node.fg.Anc (localAt ep r v u).node.fg.F X)
    (hJ : (localAt ep r v u).node.ac.restartTime ≤
      (((Family.params (localAt ep r v u)).ts ((s : Int) - 1) : Time) : WithBot Time))
    (hP : PoolAboveRun r x s seats Hn F (localAt ep r v u).node.ac.heads)
    (hB : AC.FullBatch (eraseFrame (Goldilocks.Node.frame (localAt ep r v u).node)) s Hn
      (localAt ep r v u).node.ac)
    (hRu : R (localAt ep r v u).node.ac) :
    AC.LocksOnLine (eraseFrame (Goldilocks.Node.frame (localAt ep r v u).node)) x 0
        (localAt ep r v u).node.ac ∧
      LocalExtends (localAt ep r v u) x (localAt ep r v u).node.ac.latestConfirmed ∧
      ∃ l ∈ (localAt ep r v u).node.ac.locks, l.fast = true ∧ l.slot = s ∧ s ≤ l.expiry ∧
        LocalExtends (localAt ep r v u) x l.target := by
  set P := Family.params (localAt ep r v u) with hPdef
  set i₀ := ((epbsSystem ep V).trace r).endCut (P.ts s - 1) with hi₀
  set k := ((epbsSystem ep V).trace r).endCut u with hk
  have hik : i₀ ≤ k := endCut_mono (by linarith)
  have hQ0 : LockComparable r x s seats F (Reads.atCut r v i₀) ∧
      BaseWin r x s seats Hn F (localAt ep r v u).node.fg.tree R (Reads.atCut r v i₀) := by
    refine ⟨hO1, baseWin_iff.mpr fun hT hX0 _ hP0 => ⟨?_, fun hB0 => ?_⟩⟩
    · obtain ⟨X, hX', hXr, hFX⟩ := hX0
      have hn := Family.nodeChain_atCut r v i₀
      have hHon0 : (Reads.atCut r v i₀).node.fg.tree ⊆ HonestBlocks r := fun _ h => hHon (hT h)
      exact locksOnLine_of_comparable (AC.nodeChain_iff.mp hn).1 hHon0 hinj hX' hXr hFX
        (lockComparable_iff.mp hO1 hHon0 (finalized_comparable_of_anchored hn hHon0
          ⟨X, hX', hXr, hFX⟩) (poolAboveRun_iff.mp hP0).1)
    · obtain ⟨k₁, hk₁⟩ := hHn
      obtain ⟨a, ha, -⟩ := AC.fullBatch_iff.mp hB0.1 k₁ hk₁
      obtain ⟨⟨w, hw, has⟩, -⟩ := mem_headView_top_support.mp ha
      have := no_slot_vote_before hv v (i := i₀) (s := s)
        (fun e he => by
          have := evtTime_le_of_lt_endCut hv he
          change evtTime r e < P.ts s
          linarith) hw
      omega
  have H := baseWin_step hinj x s seats Hn F (localAt ep r v u).node.fg.tree hHon hxs h0 R hR hHs
    hFault hFault' hseats hDom
    (fun o => ∃ w τ c, (r.2.releases w c τ ∨ r.2.receives w c τ) ∧ o ∈ c.parts)
  have hQ := Family.nodeStepOn_between r hv H v hik hQ0 (fun j h₁ h₂ e he _ L => by
      have hj : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
      have hlo := evtTime_gt_of_endCut_le hj h₁
      have hhi := evtTime_le_of_lt_endCut hv h₂
      rw [Family.evtTime_of he] at hlo hhi
      have hΔ : (0 : Int) < P.Δ := P.toParams.hΔ
      change P.slot e.time = s ∧ e.time < P.ts s + 2 * P.Δ
      have hlo' := Int.add_one_le_iff.mpr hlo
      refine ⟨Consensus.ProtocolBlocks.slot_of_mem P s (by linarith) ?_, by linarith⟩
      simp only [Goldilocks.AC.ACParams.ts] at hu₁ ⊢
      push_cast
      linarith) hno
  obtain ⟨hl, hw⟩ := baseWin_iff.mp hQ.2 subset_rfl hX hJ hP
  exact ⟨hl, hw ⟨hB, hRu⟩⟩

end Run

end Consensus.EpbsGoldilocks

end
