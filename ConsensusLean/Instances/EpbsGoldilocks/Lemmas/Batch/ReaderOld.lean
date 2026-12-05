module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.OldLift
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReaderLocks

/-! # Older locks over a node's cuts in a slot's window

`Family.OldLift` (Batch/OldLift) carried over a range of a node's cuts whose events are all in
the window `[ts(lo+1), ts(lo+1) + 2Δ)` of slot `lo + 1` and none a restart of the node
(`oldLift_cuts`); with the guard passing `lo + 1` in the range, every lock of a slot below `lo` at
the end is below an admissible unlock destination against the views of a voter tally appended at
an event of the range (`old_lock_unlocked`). -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **`OldLift` over a window of a node's cuts.** -/
theorem oldLift_cuts (hv : (epbsSystem ep V).Valid r) (v : V) (lo i0 : Nat) :
    ∀ n, (∀ k, i0 ≤ k → k < i0 + n →
      (∀ e, r.2.events[k]? = some e → e.node = v →
        4 * r.1.ΔAC * (lo + 1 : Nat) ≤ e.time ∧
          e.time < 4 * r.1.ΔAC * (lo + 1 : Nat) + 2 * r.1.ΔAC) ∧
      ∀ t, r.2.events[k]? ≠ some (.restart v t)) →
    Family.OldLift lo (Reads.atCut r v i0) (Reads.atCut r v (i0 + n)) := by
  intro n
  induction n with
  | zero => intro _; exact Family.oldLift_refl lo _
  | succ n ih =>
    intro h
    have hk := h (i0 + n) (by omega) (by omega)
    exact Family.nodeStepOn_succ_exact r hv (Family.oldLift_step lo _ _) v (i0 + n) hk.1 hk.2
      (ih fun k h₁ h₂ => h k h₁ (by omega))

/-- **An older lock after the guard passes is below an unlock destination of the window.** Over
a window range from cut `i0` to cut `i0 + n` of `v`, when the guard is below `lo + 1` at `i0` and
at least `lo + 1` at the end, every lock of a slot below `lo` at the end is below (in the end
store) an admissible unlock destination against the views of a voter tally of slot at least `lo`
appended at an event before the end, whose frame is the erased frame of a reachable store
inside the end store. -/
theorem old_lock_unlocked (hv : (epbsSystem ep V).Valid r) (v : V) (lo i0 n : Nat)
    (hwin : ∀ k, i0 ≤ k → k < i0 + n →
      (∀ e, r.2.events[k]? = some e → e.node = v →
        4 * r.1.ΔAC * (lo + 1 : Nat) ≤ e.time ∧
          e.time < 4 * r.1.ΔAC * (lo + 1 : Nat) + 2 * r.1.ΔAC) ∧
      ∀ t, r.2.events[k]? ≠ some (.restart v t))
    (hlo : (Reads.atCut r v i0).node.ac.voted < ((lo + 1 : Nat) : Int))
    (hhi : ((lo + 1 : Nat) : Int) ≤ (Reads.atCut r v (i0 + n)).node.ac.voted) :
    ∃ q : Tally (Fintype.card V), (∃ j < i0 + n, q ∈ Reads.talliesAt r v j) ∧
      q.kind = .voter ∧ lo ≤ q.slot ∧
      (∀ l ∈ (Reads.atCut r v (i0 + n)).node.ac.locks, l.slot < lo →
        ∃ x, LocalExtends (Reads.atCut r v (i0 + n)) l.target x ∧
          AC.UnlockOk (sp := Family.params (Reads.atCut r v (i0 + n))) q.frame q.heads x) ∧
      ∃ st : Goldilocks.Store (Family.params (Reads.atCut r v (i0 + n))).toParams
          (Header (Fintype.card V)),
        st.Reachable (epbsAC (Family.params (Reads.atCut r v (i0 + n)))).genesisPayload ∧
        BoundTree st.tree ∧ q.frame = eraseFrame st.toFrame ∧
        st.tree ⊆ (Reads.atCut r v (i0 + n)).node.fg.tree := by
  obtain ⟨qs, hqs, -, hun⟩ := Family.oldLift_iff.mp (oldLift_cuts hv v lo i0 n hwin)
  obtain ⟨q, hq, hk, hlq, hall, hst⟩ := hun hlo hhi
  have hmem : q ∈ (Reads.atCut r v (i0 + n)).node.ac.tallies := by
    rw [hqs]; exact List.mem_append_left _ hq
  exact ⟨q, exists_talliesAt_of_mem v _ q hmem, hk, hlq, hall, hst⟩

/-- **An older lock below an unlock destination against a batch for the candidate is on its
line.** At an honest cut `j` of `v`, let the voter tally `q` read the erased frame of a reachable
store inside `v`'s store, holding `b` above its finalized block, with views holding a
half-committee of supported votes for `⟨b, PENDING⟩`. A lock whose target is below (in `v`'s
store) an admissible unlock destination against those views is comparable with `⟨b, PENDING⟩` in
the honest tree. -/
theorem oldLock_comparable (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {v : V} {j : Nat} (hj : j ≤ r.2.events.length) (hvj : r.2.point.HonestAt v (r.2.cutTime j))
    {b : Beacon (Fintype.card V)} {q : Tally (Fintype.card V)}
    {st : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams (Header (Fintype.card V))}
    (hr : st.Reachable (epbsAC (Family.params (Reads.atCut r v j))).genesisPayload)
    (hB : BoundTree st.tree) (hf : q.frame = eraseFrame st.toFrame)
    (hsub : st.tree ⊆ (Reads.atCut r v j).node.fg.tree) (hbst : b ∈ st.tree)
    (hFb : st.Anc st.F b) (H : Finset (Fin (Fintype.card V)))
    (hH : (Family.params (Reads.atCut r v j)).committeeSize ≤ 2 * H.card)
    (hVotes : ∀ k ∈ H, ∃ c ∈ q.heads.support, c ∈ q.heads.held ∧ c.signer = k ∧
      c.target = ⟨b.root, .pending⟩)
    {l : Lock} {x : Node} (hlx : LocalExtends (Reads.atCut r v j) l.target x)
    (hok : AC.UnlockOk (sp := Family.params (Reads.atCut r v j)) q.frame q.heads x) :
    NodesComparable r ⟨b.root, .pending⟩ l.target := by
  have hsubH := store_subset_honestBlocks hv hj hvj
  have hbH : b ∈ HonestBlocks r := hsubH (hsub hbst)
  have hbΦ : ∃ B ∈ (eraseFrame st.toFrame).tree, B.root = (⟨b.root, .pending⟩ : Node).root :=
    ⟨eraseBlock b, ⟨b, ⟨hbst, hFb⟩, rfl⟩, rfl⟩
  rw [hf] at hok
  have hc := AC.unlockOk_comparable (AC.erase_injOn hr) (AC.erase_anchored hB _ hbΦ) H hH
    (fun k hk => by
      obtain ⟨c, hcs, hch, hck, hct⟩ := hVotes k hk
      exact ⟨c, hcs, hch, hck, by rw [hct]⟩) hok
  have toRun : ∀ {y z : Node}, Extends (eraseFrame st.toFrame) y z → RunExtends r y z :=
    fun h => runExtends_of_local hsubH hbH (localExtends_iff.mpr (extends_of_erase
      (Ψ := st.toFrame) (Φ := ⟨(Reads.atCut r v j).node.fg.tree, (Reads.atCut r v j).node.fg.F, ∅⟩)
      (fun X hX => hsub hX.1) h))
  have hlx' := runExtends_of_local hsubH hbH hlx
  rcases hc with h | h
  · exact nodesComparable_of_common hv hnc (toRun h) hlx'
  · exact nodesComparable_iff.mpr (Or.inr (runExtends_trans hlx' (toRun h)))

/-- **Every lock of the reader before its regular tick is on the candidate's line.** Let `v` be
honest at its cut `i0 + n`, its events before that cut all before `ts(s+1) + 2Δ`, and those from
cut `i0` on in the window of slot `s + 1` with no restart, its guard passing `s + 1` in that range.
Locks of slot `s` or later are on `b`'s line from the honest ballots (`recentLock_comparable`,
given `hLine`); older ones from the voter tally that unlocked them (`hUnlock`: its store holds `b`
above its finalized block, and its views a half-committee of votes for `⟨b, PENDING⟩`). -/
theorem readerLocks_comparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {s : Nat} (hF : CommitteeHonestHalf r s)
    {b : Beacon (Fintype.card V)} {v : V} {i0 n : Nat}
    (hn : i0 + n ≤ r.2.events.length) (hvn : r.2.point.HonestAt v (r.2.cutTime (i0 + n)))
    (hT : ∀ j < i0 + n, ∀ e, r.2.events[j]? = some e → e.node = v → e.phase ≠ 0 →
      e.time < 4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC)
    (hwin : ∀ k, i0 ≤ k → k < i0 + n →
      (∀ e, r.2.events[k]? = some e → e.node = v →
        4 * r.1.ΔAC * (s + 1 : Nat) ≤ e.time ∧
          e.time < 4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC) ∧
      ∀ t, r.2.events[k]? ≠ some (.restart v t))
    (hlo : (Reads.atCut r v i0).node.ac.voted < ((s + 1 : Nat) : Int))
    (hhi : ((s + 1 : Nat) : Int) ≤ (Reads.atCut r v (i0 + n)).node.ac.voted)
    (hLine : ∀ a j, j < i0 + n → EmittedAt r a j →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → a.signer ∈ r.2.sel (.c1 a.slot) →
      s ≤ a.slot → NodesComparable r ⟨b.root, .pending⟩ a.target)
    (hUnlock : ∀ (q : Tally (Fintype.card V)) j', j' < i0 + n → q ∈ Reads.talliesAt r v j' →
      q.kind = .voter → s ≤ q.slot →
      ∀ st : Goldilocks.Store (Family.params (Reads.atCut r v (i0 + n))).toParams
          (Header (Fintype.card V)),
        st.Reachable (epbsAC (Family.params (Reads.atCut r v (i0 + n)))).genesisPayload →
        BoundTree st.tree → q.frame = eraseFrame st.toFrame →
        st.tree ⊆ (Reads.atCut r v (i0 + n)).node.fg.tree →
        b ∈ st.tree ∧ st.Anc st.F b ∧ ∃ H : Finset (Fin (Fintype.card V)),
          (Family.params (Reads.atCut r v (i0 + n))).committeeSize ≤ 2 * H.card ∧
          ∀ k ∈ H, ∃ c ∈ q.heads.support, c ∈ q.heads.held ∧ c.signer = k ∧
            c.target = ⟨b.root, .pending⟩) :
    ∀ l ∈ (Reads.atCut r v (i0 + n)).node.ac.locks,
      NodesComparable r ⟨b.root, .pending⟩ l.target := by
  intro l hl
  by_cases hs : s ≤ l.slot
  · exact recentLock_comparable hv hnc hF hLine hn hvn hT hl hs
  obtain ⟨q, ⟨j', hj', hq⟩, hk, hqs, hall, st, hr, hB, hf, hsub⟩ :=
    old_lock_unlocked hv v s i0 n hwin hlo hhi
  obtain ⟨x, hlx, hok⟩ := hall l hl (by omega)
  obtain ⟨hbst, hFb, H, hH, hVotes⟩ := hUnlock q j' hj' hq hk hqs st hr hB hf hsub
  exact oldLock_comparable hv hnc hn hvn hr hB hf hsub hbst hFb H hH hVotes hlx hok

end Consensus.EpbsGoldilocks

end
