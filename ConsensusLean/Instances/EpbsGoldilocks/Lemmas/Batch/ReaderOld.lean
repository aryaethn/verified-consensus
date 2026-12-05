module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.OldLift
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReaderLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ReadMajority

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

/-- **`readerLocks_comparable` with the guard passing at an intermediate cut.** The window runs
from cut `i0` to `i0 + n₁ + n₂`; the guard is below `s + 1` at `i0` and at least `s + 1` at
`m = i0 + n₁` (the reader's deadline tick). Locks of slot below `s` at the end are moved locks of
cut `m` (`oldLift_cuts` from `m`), which are on `b`'s line (`readerLocks_comparable` at `m`). -/
theorem readerLocks_comparable_mid (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {s : Nat} (hF : CommitteeHonestHalf r s)
    {b : Beacon (Fintype.card V)} (hbH : b ∈ HonestBlocks r) {v : V} {i0 n₁ n₂ : Nat}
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
      s ≤ a.slot → NodesComparable r ⟨b.root, .pending⟩ a.target)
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
            c.target = ⟨b.root, .pending⟩) :
    ∀ l ∈ (Reads.atCut r v (i0 + n₁ + n₂)).node.ac.locks,
      NodesComparable r ⟨b.root, .pending⟩ l.target := by
  intro l hl
  by_cases hs : s ≤ l.slot
  · exact recentLock_comparable hv hnc hF hLine hn hvn hT hl hs
  obtain ⟨-, -, hmv, -⟩ := Family.oldLift_iff.mp (oldLift_cuts hv v s (i0 + n₁) n₂
    fun k h₁ h₂ => hwin k (by omega) h₂)
  obtain ⟨l₀, hl₀, -, hx₀⟩ := hmv l hl (by omega)
  have hc₀ := readerLocks_comparable hv hnc hF (by omega) hvm
    (fun j hj => hT j (by omega)) (fun k h₁ h₂ => hwin k h₁ (by omega)) hlo hhi
    (fun a j hj => hLine a j (by omega)) hUnlock l₀ hl₀
  have hx := runExtends_of_local (store_subset_honestBlocks hv hn hvn) hbH hx₀
  rcases nodesComparable_iff.mp hc₀ with h | h
  · exact nodesComparable_of_common hv hnc h hx
  · exact nodesComparable_iff.mpr (Or.inr (runExtends_trans hx h))

/-- **The unlock input of a reader's voter tally of the candidate's slot** (`hUnlock` of
`readerLocks_comparable`). An honest voter tally `q` of slot `b.slot` appended at event `j'`, whose
frame is the erased frame of a store `st` inside the reader's store at a later honest cut `k`,
holds in its views a half-committee of supported votes for `⟨b, PENDING⟩`
(`honestViewMajorityH_of_drained`, the honest ballots naming `⟨b, PENDING⟩` by `hRoot`, `hPend`),
and `st` holds `b` above its finalized block (a vote's frame block of `b`'s root). -/
theorem unlock_of_view (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g aR : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g aR u z)
    {b : Beacon (Fintype.card V)} (hbH : b ∈ HonestBlocks r) (hs1 : 1 ≤ b.slot)
    (hg : g ≤ 4 * r.1.ΔAC * (b.slot - 1 : Nat))
    (hbz : 4 * r.1.ΔAC * b.slot + 3 * r.1.ΔAC ≤ z)
    (hRoot : ∀ c jc, EmittedAt r c jc → r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
      c.signer ∈ r.2.sel (.c1 b.slot) → c.slot = b.slot → c.target.root = b.root)
    (hPend : ∀ c jc, EmittedAt r c jc → c.slot = b.slot →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → c.target.status = .pending)
    {v : V} {j' : Nat} (hj' : j' < r.2.events.length)
    (hvh : r.2.point.HonestAt v (r.2.cutTime (j' + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j') (hk : q.kind = .voter)
    (hqs : q.slot = b.slot)
    (hFb : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (j' + 1)).node.fg.F b)
    {k : Nat} (hkl : k ≤ r.2.events.length) (hvk : r.2.point.HonestAt v (r.2.cutTime k))
    {st : Goldilocks.Store (Family.params (Reads.atCut r v k)).toParams (Header (Fintype.card V))}
    (hf : q.frame = eraseFrame st.toFrame) (hsub : st.tree ⊆ (Reads.atCut r v k).node.fg.tree) :
    b ∈ st.tree ∧ st.Anc st.F b ∧ ∃ H : Finset (Fin (Fintype.card V)),
      (Family.params (Reads.atCut r v k)).committeeSize ≤ 2 * H.card ∧
      ∀ k ∈ H, ∃ c ∈ q.heads.support, c ∈ q.heads.held ∧ c.signer = k ∧
        c.target = ⟨b.root, .pending⟩ := by
  have hcoh := heldBlocks_coherent hv hnc
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  have hBb : ∀ c jc, EmittedAt r c jc → c.slot = b.slot →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → ∀ B ∈ HonestBlocks r,
      B.root = c.target.root → B = b := fun c jc hc hcs hch B hB hBr =>
    hinj hB hbH (hBr.trans (hRoot c jc hc hch (hcs ▸ emittedAt_seated hv hc) hcs))
  obtain ⟨H, -, -, hcC, hH⟩ := honestViewMajorityH_iff.mp
    (honestViewMajorityH_of_drained hv hnc hD) v j' q b.slot hj' hvh hq hk hqs hs1 hg hbz
    (fun c jc hc hcs hch B hB hBr => by rw [hBb c jc hc hcs hch B hB hBr]; exact hFb)
    (fun c jc hc hcs hch B hB hBr => by
      rw [hBb c jc hc hcs hch B hB hBr]; exact ⟨hcs.ge, fun _ => hPend c jc hc hcs hch⟩)
  have hvote : ∀ kk ∈ H, ∃ c ∈ q.heads.support, c ∈ q.heads.held ∧ c.signer = kk ∧
      c.target = ⟨b.root, .pending⟩ ∧ ∃ X ∈ q.frame.tree, X.root = c.target.root := by
    intro kk hkk
    obtain ⟨hks, hkh, c, hc, hck, hcs, hcsup, -, hX, jc, -, hcE⟩ := hH kk hkk
    have hr := hRoot c jc hcE (hck ▸ hkh) (hck ▸ hks) hcs
    have hst := hPend c jc hcE hcs (hck ▸ hkh)
    refine ⟨c, hcsup, hc, hck, ?_, hX⟩
    cases hct : c.target with
    | mk tr ts =>
      rw [hct] at hr hst
      change tr = b.root at hr
      change ts = .pending at hst
      rw [hr, hst]
  have hcs : (Family.params (Reads.atCut r v k)).committeeSize ≤ 2 * H.card := by
    have h := (show r.2.ExecutionValid from hv).selValid (.c1 b.slot)
    change (r.2.sel (.c1 b.slot)).card = min ep.headSeats (Fintype.card V) at h
    change min (Fintype.card V) ep.headSeats ≤ 2 * H.card
    rw [min_comm, ← h]
    exact hcC.le
  obtain ⟨kk, hkk⟩ : H.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨c, -, -, -, hct, X, hX, hXr⟩ := hvote kk hkk
  rw [hf] at hX
  obtain ⟨B, ⟨hB, hFB⟩, hBe⟩ := hX
  have hBr : B.root = b.root := by
    have := congrArg Goldilocks.Block.root hBe
    rw [hXr, hct] at this
    exact this
  obtain rfl : B = b := hinj (store_subset_honestBlocks hv hkl hvk (hsub hB)) hbH hBr
  exact ⟨hB, hFB, H, hcs, fun kk hkk => by
    obtain ⟨c, h1, h2, h3, h4, -⟩ := hvote kk hkk
    exact ⟨c, h1, h2, h3, h4⟩⟩

end Consensus.EpbsGoldilocks

end
