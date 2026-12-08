module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReaderOld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReaderLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ReadMajority

/-! # Older locks over a window, for any candidate node of a held block

`oldLock_comparable`, `readerLocks_comparable` and `readerLocks_comparable_mid` (Batch/ReaderOld)
for a candidate `P` rooted at the held block `b`, of any status, with the unlocking views'
half-committee of votes above `P` in the tally's frame rather than naming `⟨b, PENDING⟩`. Conjunct
4 uses `P = ⟨b, FULL⟩`, whose honest batch targets may split between FULL-binding children. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **An older lock below an unlock destination against a batch for the candidate is on its
line.** At an honest cut `j` of `v`, let the voter tally `q` read the erased frame of a reachable
store inside `v`'s store, holding `b` above its finalized block, with views holding a
half-committee of supported votes for `⟨b, PENDING⟩`. A lock whose target is below (in `v`'s
store) an admissible unlock destination against those views is comparable with `⟨b, PENDING⟩` in
the honest tree. -/
theorem oldLock_comparable_node (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {v : V} {j : Nat} (hj : j ≤ r.2.events.length) (hvj : r.2.point.HonestAt v (r.2.cutTime j))
    {b : Beacon (Fintype.card V)} {P : Node} (hPb : P.root = b.root) {q : Tally (Fintype.card V)}
    {st : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams (Header (Fintype.card V))}
    (hr : st.Reachable (epbsAC (Family.params (Reads.atCut r v j))).genesisPayload)
    (hB : BoundTree st.tree) (hf : q.frame = eraseFrame st.toFrame)
    (hsub : st.tree ⊆ (Reads.atCut r v j).node.fg.tree) (hbst : b ∈ st.tree)
    (hFb : st.Anc st.F b) (H : Finset (Fin (Fintype.card V)))
    (hH : (Family.params (Reads.atCut r v j)).committeeSize ≤ 2 * H.card)
    (hVotes : ∀ k ∈ H, ∃ c ∈ q.heads.support, c ∈ q.heads.held ∧ c.signer = k ∧
      Extends q.frame P c.target)
    {l : Lock} {x : Node} (hlx : LocalExtends (Reads.atCut r v j) l.target x)
    (hok : AC.UnlockOk (sp := Family.params (Reads.atCut r v j)) q.frame q.heads x) :
    NodesComparable r P l.target := by
  have hsubH := store_subset_honestBlocks hv hj hvj
  have hbH : b ∈ HonestBlocks r := hsubH (hsub hbst)
  have hbΦ : ∃ B ∈ (eraseFrame st.toFrame).tree, B.root = P.root :=
    ⟨eraseBlock b, ⟨b, ⟨hbst, hFb⟩, rfl⟩, hPb.symm⟩
  rw [hf] at hok
  have hc := AC.unlockOk_comparable (AC.erase_injOn hr) (AC.erase_anchored hB _ hbΦ) H hH
    (fun k hk => by
      obtain ⟨c, hcs, hch, hck, hct⟩ := hVotes k hk
      exact ⟨c, hcs, hch, hck, hf ▸ hct⟩) hok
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
theorem readerLocks_comparable_node (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {s : Nat} (hF : CommitteeHonestHalf r s)
    {b : Beacon (Fintype.card V)} {P : Node} (hPb : P.root = b.root) {v : V} {i0 n : Nat}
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
      s ≤ a.slot → NodesComparable r P a.target)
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
            Extends q.frame P c.target) :
    ∀ l ∈ (Reads.atCut r v (i0 + n)).node.ac.locks,
      NodesComparable r P l.target := by
  intro l hl
  by_cases hs : s ≤ l.slot
  · exact recentLock_comparable hv hnc hF hLine hn hvn hT hl hs
  obtain ⟨q, ⟨j', hj', hq⟩, hk, hqs, hall, st, hr, hB, hf, hsub⟩ :=
    old_lock_unlocked hv v s i0 n hwin hlo hhi
  obtain ⟨x, hlx, hok⟩ := hall l hl (by omega)
  obtain ⟨hbst, hFb, H, hH, hVotes⟩ := hUnlock q j' hj' hq hk hqs st hr hB hf hsub
  exact oldLock_comparable_node hv hnc (hPb := hPb) hn hvn hr hB hf hsub hbst hFb H hH hVotes
    hlx hok

/-- **`readerLocks_comparable` with the guard passing at an intermediate cut.** The window runs
from cut `i0` to `i0 + n₁ + n₂`; the guard is below `s + 1` at `i0` and at least `s + 1` at
`m = i0 + n₁` (the reader's deadline tick). Locks of slot below `s` at the end are moved locks of
cut `m` (`oldLift_cuts` from `m`), which are on `b`'s line (`readerLocks_comparable` at `m`). -/
theorem readerLocks_comparable_mid_node (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {s : Nat} (hF : CommitteeHonestHalf r s)
    {b : Beacon (Fintype.card V)}
    {P : Node} (hPb : P.root = b.root) (hbH : b ∈ HonestBlocks r) {v : V} {i0 n₁ n₂ : Nat}
    (hn : i0 + n₁ + n₂ ≤ r.2.events.length)
    (hvm : r.2.point.HonestAt v (r.2.cutTime (i0 + n₁)))
    (hvn : r.2.point.HonestAt v (r.2.cutTime (i0 + n₁ + n₂)))
    (hT : ∀ j < i0 + n₁ + n₂, ∀ e, r.2.events[j]? = some e → e.node = v → e.phase ≠ 0 →
      e.time < 4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC)
    (hwin : ∀ k, i0 ≤ k → k < i0 + n₁ + n₂ →
      (∀ e, r.2.events[k]? = some e → e.node = v →
        4 * r.1.ΔAC * (s + 1 : Nat) ≤ e.time ∧
          e.time < 4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC) ∧
      ∀ t, r.2.events[k]? ≠ some (.restart v t))
    (hlo : (Reads.atCut r v i0).node.ac.voted < ((s + 1 : Nat) : Int))
    (hhi : ((s + 1 : Nat) : Int) ≤ (Reads.atCut r v (i0 + n₁)).node.ac.voted)
    (hLine : ∀ a j, j < i0 + n₁ + n₂ → EmittedAt r a j →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → a.signer ∈ r.2.sel (.c1 a.slot) →
      s ≤ a.slot → NodesComparable r P a.target)
    (hUnlock : ∀ (q : Tally (Fintype.card V)) j', j' < i0 + n₁ → q ∈ Reads.talliesAt r v j' →
      q.kind = .voter → s ≤ q.slot →
      ∀ st : Goldilocks.Store (Family.params (Reads.atCut r v (i0 + n₁))).toParams
          (Header (Fintype.card V)),
        st.Reachable (epbsAC (Family.params (Reads.atCut r v (i0 + n₁)))).genesisPayload →
        BoundTree st.tree → q.frame = eraseFrame st.toFrame →
        st.tree ⊆ (Reads.atCut r v (i0 + n₁)).node.fg.tree →
        b ∈ st.tree ∧ st.Anc st.F b ∧ ∃ H : Finset (Fin (Fintype.card V)),
          (Family.params (Reads.atCut r v (i0 + n₁))).committeeSize ≤ 2 * H.card ∧
          ∀ k ∈ H, ∃ c ∈ q.heads.support, c ∈ q.heads.held ∧ c.signer = k ∧
            Extends q.frame P c.target) :
    ∀ l ∈ (Reads.atCut r v (i0 + n₁ + n₂)).node.ac.locks,
      NodesComparable r P l.target := by
  intro l hl
  by_cases hs : s ≤ l.slot
  · exact recentLock_comparable hv hnc hF hLine hn hvn hT hl hs
  obtain ⟨-, -, hmv, -⟩ := Family.oldLift_iff.mp (oldLift_cuts hv v s (i0 + n₁) n₂
    fun k h₁ h₂ => hwin k (by omega) h₂)
  obtain ⟨l₀, hl₀, -, hx₀⟩ := hmv l hl (by omega)
  have hc₀ := readerLocks_comparable_node hv hnc hF hPb (by omega) hvm
    (fun j hj => hT j (by omega)) (fun k h₁ h₂ => hwin k h₁ (by omega)) hlo hhi
    (fun a j hj => hLine a j (by omega)) hUnlock l₀ hl₀
  have hx := runExtends_of_local (store_subset_honestBlocks hv hn hvn) hbH hx₀
  rcases nodesComparable_iff.mp hc₀ with h | h
  · exact nodesComparable_of_common hv hnc h hx
  · exact nodesComparable_iff.mpr (Or.inr (runExtends_trans hx h))

end Consensus.EpbsGoldilocks

end
