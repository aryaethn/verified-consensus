module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticBase
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ViableLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticPremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticReads
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant

/-! # The optimistic window along a run

The window invariant (`baseWin_step`) holds at the last cut before the slot starts: the locks are
comparable with `x` there (O1, a premise), and no vote of the slot is pooled yet, so the batch is
not full. It is carried to a read at a time `u` of the slot's first two delays, where a full batch
gives the confirmation and a fast lock of the slot at or above `x` (`window_read`). -/

public section

namespace Consensus.EpbsGoldilocks

/-- Full views ignore the erasure of the frame's payment evidence. -/
theorem headView_eraseFrame {n : Nat} (A : State n) (Φ : Frame n) (s : Nat)
    (cut : Goldilocks.AC.ETime) : A.headView (eraseFrame Φ) s cut = A.headView Φ s cut := by
  classical
  have h : A.headStamp (eraseFrame Φ) = A.headStamp Φ := by
    funext v
    unfold State.headStamp
    have hc : (∃ B ∈ (eraseFrame Φ).tree, B.root = v.target.root ∧ B.slot ≤ v.slot ∧
        (B.slot = v.slot → v.target.status = .pending)) ↔
        ∃ B ∈ Φ.tree, B.root = v.target.root ∧ B.slot ≤ v.slot ∧
          (B.slot = v.slot → v.target.status = .pending) := by
      constructor
      · rintro ⟨_, ⟨B, hB, rfl⟩, h⟩
        exact ⟨B, hB, h⟩
      · rintro ⟨B, hB, h⟩
        exact ⟨eraseBlock B, ⟨B, hB, rfl⟩, h⟩
    simp only [hc]
  unfold State.headView
  rw [h]

/-- **A full batch from the votes in the reader's view.** -/
theorem fullBatch_of_votes {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {s : Nat} {Hn : Finset (Fin sp.n)}
    (h : ∀ k ∈ Hn, ∃ a : HeadVote sp.n, a.signer = k ∧ a ∈ (A.headView Φ s ⊤).support) :
    AC.FullBatch (eraseFrame Φ) s Hn A :=
  AC.fullBatch_iff.mpr fun k hk => by
    obtain ⟨a, hs, ha⟩ := h k hk
    exact ⟨a, by rw [headView_eraseFrame]; exact ha, hs⟩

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
    AC.LocksLine (eraseFrame (Goldilocks.Node.frame (localAt ep r v u).node)) x s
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
    refine ⟨hO1, baseWin_iff.mpr fun _ _ _ _ hB0 _ => ?_⟩
    · obtain ⟨k₁, hk₁⟩ := hHn
      obtain ⟨a, ha, -⟩ := AC.fullBatch_iff.mp hB0 k₁ hk₁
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
  obtain ⟨X, hX', hXr, hFX⟩ := hX
  have hn := Family.nodeChain_atCut r v k
  exact ⟨locksLine_of_comparable (AC.nodeChain_iff.mp hn).1 hHon hinj hX' hXr hFX
      (lockComparable_iff.mp hQ.1 hHon (finalized_comparable_of_anchored hn hHon
        ⟨X, hX', hXr, hFX⟩) (poolAboveRun_iff.mp hP).1),
    baseWin_iff.mp hQ.2 subset_rfl ⟨X, hX', hXr, hFX⟩ hJ hP hB hRu⟩

/-- **The window's read is on the confirmed chain.** At a read whose store holds `B` above its
finalized tip, with every lock on `⟨B, st⟩`'s line, the confirmation and a fast lock of a slot at
least the read's slot store paths above it, and `⟨B, st⟩` in the read frame's domain, `B` is on the
reader's confirmed chain with a status refining `st`. -/
theorem onChain_of_window {v : V} {u : Time} {B : Beacon (Fintype.card V)} {st : Status} {s : Nat}
    (hB : B ∈ (localAt ep r v u).node.fg.tree)
    (hFB : (localAt ep r v u).node.fg.Anc (localAt ep r v u).node.fg.F B)
    (hl : AC.LocksLine (eraseFrame (Goldilocks.Node.frame (localAt ep r v u).node)) ⟨B.root, st⟩
      s (localAt ep r v u).node.ac)
    (hlat : LocalExtends (localAt ep r v u) ⟨B.root, st⟩
      (localAt ep r v u).node.ac.latestConfirmed)
    (hlock : ∃ l ∈ (localAt ep r v u).node.ac.locks, l.fast = true ∧ l.slot = s ∧ s ≤ l.expiry ∧
      LocalExtends (localAt ep r v u) ⟨B.root, st⟩ l.target)
    (hslot : (Family.params (localAt ep r v u)).slot (localAt ep r v u).time = s)
    (hDomU : AC.domain (Family.params (localAt ep r v u)) (localAt ep r v u).node.ac
      (Goldilocks.Node.frame (localAt ep r v u).node)
      (Goldilocks.Node.frame (localAt ep r v u).node).tree ⟨B.root, st⟩) :
    ∃ observed, (st = .pending ∨ st = observed) ∧ OnChain ep r .confirmed v u B observed := by
  set L := localAt ep r v u with hL
  have hn := Family.nodeChain_atCut r v (((epbsSystem ep V).trace r).endCut u)
  obtain ⟨hr, hb, -, -⟩ := AC.nodeChain_iff.mp hn
  have hacc := Goldilocks.Store.accepted_tree _ _ _ L.node.fg hr
  have hTree : (Goldilocks.Node.frame L.node).tree.Finite :=
    hacc.1.subset fun _ h => h.1
  have hRoot : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root)
      (Goldilocks.Node.frame L.node).tree := fun _ h₁ _ h₂ he => hacc.2.1.1 h₁.1 h₂.1 he
  have hBΦ : B ∈ (Goldilocks.Node.frame L.node).tree := ⟨hB, hFB⟩
  have hFΦ : (Goldilocks.Node.frame L.node).F ∈ (Goldilocks.Node.frame L.node).tree :=
    ⟨(Goldilocks.Store.cache_invariants _ _ _ L.node.fg hr).1, .refl⟩
  have hxT : ∃ C ∈ (Goldilocks.Node.frame L.node).tree, C.root = (⟨B.root, st⟩ : Node).root :=
    ⟨B, hBΦ, rfl⟩
  have toΦ : ∀ {y : Node}, LocalExtends L ⟨B.root, st⟩ y →
      Extends (Goldilocks.Node.frame L.node) ⟨B.root, st⟩ y := fun h =>
    extends_of_erase subset_rfl (extends_erase_of_local hr h hB rfl hFB)
  have hcomp : ∀ l ∈ AC.live (Family.params L) L.node.ac (Goldilocks.Node.frame L.node) L.time,
      Extends (Goldilocks.Node.frame L.node) ⟨B.root, st⟩ l.target ∨
        Extends (Goldilocks.Node.frame L.node) l.target ⟨B.root, st⟩ := by
    intro l hlv
    obtain ⟨l₀, h₀, he, ⟨C, hC, hCr⟩, -, -, -, -, hx⟩ := AC.mem_live hlv
    have h₀c := AC.locksIn_iff.mp hl l₀ h₀ (hslot ▸ he) ⟨eraseBlock C, ⟨C, hC, rfl⟩, hCr⟩
    have h₀c' : Extends (Goldilocks.Node.frame L.node) ⟨B.root, st⟩ l₀.target ∨
        Extends (Goldilocks.Node.frame L.node) l₀.target ⟨B.root, st⟩ :=
      h₀c.imp (extends_of_erase subset_rfl) (extends_of_erase subset_rfl)
    exact comparable_of_extends hRoot h₀c' hx
  obtain ⟨l₀, h₀, -, -, he₀, hx₀⟩ := hlock
  obtain ⟨l, hlv, -, -, -, hxl⟩ := AC.exists_live (t := L.time) hTree hRoot h₀ (hslot.trans_le he₀)
    (root_of_extends hxT (toΦ hx₀)) hDomU (toΦ hx₀)
  refine onChain_of_record_and_anchor ⟨hFΦ, hBΦ, ?_, toΦ hlat,
    AC.extends_anchor hTree hRoot hcomp hlv hxl⟩
  exact anchored_of_bound (Φ := Goldilocks.Node.frame L.node)
    (fun C (hC : C ∈ L.node.fg.tree ∧ L.node.fg.Anc L.node.fg.F C) =>
      Goldilocks.Anc.restrict .refl hC.2)
    (boundTree_iff.mpr fun C (hC : C ∈ L.node.fg.tree ∧ L.node.fg.Anc L.node.fg.F C) Q
      (hQ : Q ∈ L.node.fg.tree ∧ L.node.fg.Anc L.node.fg.F Q) hp =>
        boundTree_iff.mp hb C hC.1 Q hQ.1 hp) hxT

/-- **`b`'s PENDING node is in the domain** of every reachable store inside an honest read store
holding `b` above its finalized tip, after a line reset (`viableHead_of_line`), in the store's
frame and in its erased frame. -/
theorem pending_domain_of_line (hv : (epbsSystem ep V).Valid r) {g a : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g a u z) {b : Beacon (Fintype.card V)} {v : V} {k : Nat}
    (hk : k ≤ r.2.events.length) (hTL : HonestTargetsOnLineBefore r (resetHeight r g) b k)
    (hbk : b ∈ (Reads.atCut r v k).node.fg.tree)
    (hh : resetHeight r g + 1 ≤ ((Reads.atCut r v k).node.fg.σ b.root).h)
    (hslot : ∀ Y ∈ (Reads.atCut r v k).node.fg.tree, Y.slot ≤ b.slot + 1)
    (L : Family.Local ep (Model.pubOf r.1))
    (st : Goldilocks.Store (Family.params L).toParams (Header (Fintype.card V)))
    (hst : st.Reachable (epbsAC (Family.params L)).genesisPayload)
    (hT : st.tree ⊆ (Reads.atCut r v k).node.fg.tree)
    (hx : ∃ X ∈ st.tree, X.root = b.root ∧ st.Anc st.F X) (A' : State (Fintype.card V)) :
    AC.domain (Family.params L) A' st.toFrame st.toFrame.tree ⟨b.root, .pending⟩ ∧
      AC.domain (Family.params L) A' (eraseFrame st.toFrame) (eraseFrame st.toFrame).tree
        ⟨b.root, .pending⟩ := by
  obtain ⟨hX, hFX, hXh, hXv⟩ := viableHead_of_line hv hD hk hTL hbk hh hslot L st hst hT hx
  have frame_anc : ∀ {Y : Beacon (Fintype.card V)}, st.Anc st.F Y →
      st.toFrame.Anc st.toFrame.F Y := by
    intro Y h
    induction h with
    | refl => exact .refl
    | @tail Y C hFY hYC ih =>
      exact ih.tail ⟨⟨hYC.1, hFY⟩, ⟨hYC.2.1, hFY.tail hYC⟩, hYC.2.2⟩
  have hbt : b ∈ st.toFrame.tree := ⟨hX, hFX⟩
  have hXt : eraseBlock b ∈ (eraseFrame st.toFrame).tree := ⟨b, hbt, rfl⟩
  exact ⟨⟨b, ⟨hbt, frame_anc hFX, b, hbt, hXh, .refl⟩, rfl, Or.inl rfl⟩,
    ⟨eraseBlock b, ⟨hXt, anc_erase (frame_anc hFX), eraseBlock b, hXt, hXv, .refl⟩, rfl,
      Or.inl rfl⟩⟩

/-- **O1 from its fast and slow parts.** A lock unexpired at slot `s` is of slot at least
`s - k` (`lockExpiry_atCut`), so the reader's locks at a cut are comparable with `x` when its fast
locks of slot at least `s - k` are, and its slow locks unexpired at `s` are. -/
theorem lockComparable_of_parts (v : V) (x : Node) (s : Nat)
    (seats F : Finset (Fin (Fintype.card V))) (i : Nat)
    (hfast : ∀ l ∈ (Reads.atCut r v i).node.ac.locks, l.fast = true →
      s - (Family.params (Reads.atCut r v i)).k ≤ l.slot → NodesComparable r x l.target)
    (hslow : ∀ l ∈ (Reads.atCut r v i).node.ac.locks, l.fast = false → s ≤ l.expiry →
      NodesComparable r x l.target) :
    LockComparable r x s seats F (Reads.atCut r v i) := by
  refine lockComparable_iff.mpr fun _ _ _ => AC.locksIn_iff.mpr fun l hl he _ => ?_
  cases hf : l.fast with
  | true =>
    have := Family.lockExpiry_atCut r v i l hl
    exact hfast l hl hf (by omega)
  | false => exact hslow l hl hf he

/-- **The optimistic window from a batch** (generic in `x` and `R`). With the seats of slot `s`
assigned by the committee, fewer than a quarter of them outside `Hn` (honest at `ts s + 2Δ`), the
prompt HEADs of slot `s` for `x`, the reader awake and joined over `[ts s, ts s + 2Δ)`, and every
seat of `Hn` having a vote with `P` in the reader's view during `[t₀, t₁) ⊆ [ts s, ts s + 2Δ)`:
there is a read `u` there at which the reader's locks are on `x`'s line and its confirmation and
a fast lock of slot `s` are store paths above `x`. O1 enters as its fast part (`hfast`, the fast
locks of slot at least `s - k` at the last cut before the slot) and its slow part (`hslow`); the
read's facts that depend on `u` (honest store, `x` anchored, domains, `R`, the votes' targets above
the finalized tip) are premises at every time of the window. -/
theorem window_read_of_batch (hv : (epbsSystem ep V).Valid r)
    (hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r))
    (v : V) (x : Node) {s : Nat} (h0 : 0 < s) (Hn : Finset (Fin (Fintype.card V)))
    (R : State (Fintype.card V) → Prop)
    (hR : ∀ (L : Family.Local ep (Model.pubOf r.1)) (A B : State (Fintype.card V)),
      AC.GrowsPayload (sp := Family.params L) A B → R A → R B)
    (hHs : Hn ⊆ r.2.sel (.c1 s))
    (hFault : 4 * (r.2.sel (.c1 s) \ Hn).card < (r.2.sel (.c1 s)).card)
    (hseats : ∀ L : Family.Local ep (Model.pubOf r.1),
      (r.2.sel (.c1 s)).card = (Family.params L).committeeSize)
    (hHn : ∀ k ∈ Hn, r.2.point.HonestAt (r.2.key k) (4 * r.1.ΔAC * s + 2 * r.1.ΔAC))
    (hHne : Hn.Nonempty) {full : Option (Beacon (Fintype.card V))}
    (hPH : PromptHeads ep r s x full)
    (hAJ : Batch.AwakeJoined ep r v (4 * r.1.ΔAC * s) (4 * r.1.ΔAC * s + 2 * r.1.ΔAC))
    {P : HeadVote (Fintype.card V) → Prop} {t₀ t₁ : Time} (ht₀ : 4 * r.1.ΔAC * s ≤ t₀)
    (ht₁ : t₀ < t₁)
    (ht₁' : t₁ ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC)
    (harr : ∀ k ∈ Hn, ∃ a : HeadVote (Fintype.card V), a.signer = k ∧ P a ∧ ∃ z,
      t₀ ≤ z ∧ z < t₁ ∧ a ∈ ((localAt ep r v z).node.ac.headView
        (Goldilocks.Node.frame (localAt ep r v z).node) s ⊤).support)
    (hfast : ∀ l ∈ (Reads.atCut r v (((epbsSystem ep V).trace r).endCut
        (4 * r.1.ΔAC * s - 1))).node.ac.locks, l.fast = true →
      s - (Family.params (Reads.atCut r v (((epbsSystem ep V).trace r).endCut
        (4 * r.1.ΔAC * s - 1)))).k ≤ l.slot → NodesComparable r x l.target)
    (hslow : ∀ l ∈ (Reads.atCut r v (((epbsSystem ep V).trace r).endCut
        (4 * r.1.ΔAC * s - 1))).node.ac.locks, l.fast = false → s ≤ l.expiry →
      NodesComparable r x l.target)
    (hFBv : ∀ u, t₀ ≤ u → u < t₁ → ∀ a, P a → ∀ B ∈ (localAt ep r v u).node.fg.tree,
      B.root = a.target.root →
        (localAt ep r v u).node.fg.Anc (localAt ep r v u).node.fg.F B)
    (hread : ∀ u, t₀ ≤ u → u < t₁ →
      (∀ k ∈ Hn, ∃ a : HeadVote (Fintype.card V), a.signer = k ∧ P a ∧
        a ∈ ((localAt ep r v u).node.ac.headView
          (Goldilocks.Node.frame (localAt ep r v u).node) s ⊤).support) →
      (localAt ep r v u).node.fg.tree ⊆ HonestBlocks r ∧
      (x.status = .pending ∨
        ∀ X ∈ (localAt ep r v u).node.fg.tree, X.root = x.root → X.slot < s) ∧
      (∃ X ∈ (localAt ep r v u).node.fg.tree, X.root = x.root ∧
        (localAt ep r v u).node.fg.Anc (localAt ep r v u).node.fg.F X) ∧
      R (localAt ep r v u).node.ac ∧
      ∀ (L : Family.Local ep (Model.pubOf r.1))
        (st : Goldilocks.Store (Family.params L).toParams (Header (Fintype.card V))),
        st.Reachable (epbsAC (Family.params L)).genesisPayload →
        st.tree ⊆ (localAt ep r v u).node.fg.tree →
        (∃ X ∈ st.tree, X.root = x.root ∧ st.Anc st.F X) → ∀ A' : State (Fintype.card V),
          R A' → AC.domain (Family.params L) A' (eraseFrame st.toFrame)
            (eraseFrame st.toFrame).tree x) :
    ∃ u, t₀ ≤ u ∧ u < t₁ ∧
      (∀ k ∈ Hn, ∃ a : HeadVote (Fintype.card V), a.signer = k ∧ P a ∧
        a ∈ ((localAt ep r v u).node.ac.headView
          (Goldilocks.Node.frame (localAt ep r v u).node) s ⊤).support) ∧
      AC.LocksLine (eraseFrame (Goldilocks.Node.frame (localAt ep r v u).node)) x s
        (localAt ep r v u).node.ac ∧
      LocalExtends (localAt ep r v u) x (localAt ep r v u).node.ac.latestConfirmed ∧
      ∃ l ∈ (localAt ep r v u).node.ac.locks, l.fast = true ∧ l.slot = s ∧ s ≤ l.expiry ∧
        LocalExtends (localAt ep r v u) x l.target := by
  classical
  have hΔ := r.1.ΔAC_pos
  -- no restart of the reader in the window
  have hnoAll : ∀ u, t₀ ≤ u → u < t₁ →
      ∀ j, ((epbsSystem ep V).trace r).endCut t₀ ≤ j →
      j < ((epbsSystem ep V).trace r).endCut u → ∀ w, r.2.events[j]? ≠ some (.restart v w) :=
    fun u h₀ h₁ j hj₁ hj₂ => (window_join hv hAJ (u := u) (ht₀.trans h₀)
      (lt_of_lt_of_le h₁ ht₁')).2 j
      ((endCut_mono (by change 4 * r.1.ΔAC * s - 1 ≤ _; linarith)).trans hj₁) hj₂
  obtain ⟨u, hu₀, hu₁, hvotes⟩ := collect_votes hv v (s := s) (Hn := Hn) (P := P) ht₁ harr hnoAll
    hFBv
  obtain ⟨hHon, hxs, hX, hRu, hDom⟩ := hread u hu₀ hu₁ hvotes
  have hu₀' : (Family.params (localAt ep r v u)).ts s ≤ u := ht₀.trans hu₀
  have hu₁' : u < (Family.params (localAt ep r v u)).ts s +
      2 * (Family.params (localAt ep r v u)).Δ :=
    lt_of_lt_of_le hu₁ ht₁'
  obtain ⟨hJ, hno⟩ := window_join hv hAJ hu₀' hu₁'
  have hF : ∀ k ∈ r.2.sel (.c1 s), k ∉ r.2.sel (.c1 s) \ Hn → k ∈ Hn := fun k hk hn => by
    by_contra h
    exact hn (Finset.mem_sdiff.mpr ⟨hk, h⟩)
  have hP := window_poolAbove hv hPH Hn (r.2.sel (.c1 s) \ Hn) hHn hF v hu₀' hu₁'
  have hFault' : 4 * (r.2.sel (.c1 s) ∩ (r.2.sel (.c1 s) \ Hn)).card <
      3 * (r.2.sel (.c1 s)).card := by
    rw [Finset.inter_eq_right.mpr Finset.sdiff_subset]
    omega
  exact ⟨u, hu₀, hu₁, hvotes, window_read hv hinj v x (r.2.sel (.c1 s)) Hn (r.2.sel (.c1 s) \ Hn)
    R hR
    hHs hFault hFault' hseats h0 hHne hu₀' hu₁' hno hHon hxs
    (lockComparable_of_parts v x s _ _ _ hfast hslow) hDom hX hJ hP
    (fullBatch_of_votes fun k hk => (hvotes k hk).elim fun a ha => ⟨a, ha.1, ha.2.2⟩) hRu⟩

/-- **The slot's HEAD committee has `committeeSize` seats** on a valid run (the selection is
admitted, `selection`'s `.sized headSeats`). -/
theorem sel_c1_card (hv : (epbsSystem ep V).Valid r) (s : Nat)
    (L : Family.Local ep (Model.pubOf r.1)) :
    (r.2.sel (.c1 s)).card = (Family.params L).committeeSize := by
  have h : (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) :=
    (hv : r.2.ExecutionValid).selValid (.c1 s)
  rw [h, min_comm]
  rfl

open Classical in
/-- **Fewer than a quarter of the slot's seats are faulty at `τ`** under the Healthy batch's
fault bound at the horizon, for `τ` up to the horizon. -/
theorem honestSeats_fault {s : Nat} (hfb : HeadFaultBound ep r s 4 r.2.horizon) {τ : Time}
    (hτ : τ ≤ r.2.horizon) :
    4 * (r.2.sel (.c1 s) \ (r.2.sel (.c1 s)).filter
      (fun k => r.2.point.HonestAt (r.2.key k) τ)).card < (r.2.sel (.c1 s)).card := by
  classical
  have hsub : (r.2.sel (.c1 s) \ (r.2.sel (.c1 s)).filter
      (fun k => r.2.point.HonestAt (r.2.key k) τ)).map r.2.key.toEmbedding ⊆
      (r.2.sel (.c1 s)).map r.2.key.toEmbedding ∩ r.2.point.faultyAt r.2.horizon := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨hks, hkh⟩ := Finset.mem_sdiff.mp hk
    refine Finset.mem_inter.mpr ⟨Finset.mem_map_of_mem _ hks, ?_⟩
    have hf : r.2.key k ∈ r.2.point.faultyAt τ := by
      by_contra h
      exact hkh (Finset.mem_filter.mpr ⟨hks, h⟩)
    exact r.2.point.faultyAt_mono hτ hf
  have hle := Finset.card_le_card hsub
  rw [Finset.card_map] at hle
  have hfb' : 4 * ((r.2.sel (.c1 s)).map r.2.key.toEmbedding ∩
      r.2.point.faultyAt r.2.horizon).card < ((r.2.sel (.c1 s)).map r.2.key.toEmbedding).card :=
    hfb
  rw [Finset.card_map] at hfb'
  omega

/-- A vote in the full view names a target rooted in the frame. -/
theorem root_of_support {n : Nat} {A : State n} {Φ : Frame n} {s : Nat} {a : HeadVote n}
    (ha : a ∈ (A.headView Φ s ⊤).support) : ∃ B ∈ Φ.tree, B.root = a.target.root := by
  classical
  have h := (mem_headView_top_support.mp ha).2
  unfold State.headStamp at h
  split at h
  · obtain ⟨B, hB, hr, -⟩ := ‹∃ B ∈ Φ.tree, _›
    exact ⟨B, hB, hr⟩
  · exact absurd h (lt_irrefl _)

/-- **G4(b) conjunct 2 at a reader, with the remaining read facts named.** For an honest proposal
`b` of slot `s = b.slot > 0` with a prompt batch (`PromptHeads`, the honest seats `Hn` of the
slot's committee, fewer than a quarter outside `Hn`), a reader awake and joined over `[t, t +
2Δ)` receiving each honest seat's vote for `b` in that window, O1 (`FastLocksComparable`, D1's,
and `hslow`, SC's), a drained recovery `hD`, and at every read of the window the reader honest,
the read honest, its clock in slot `s`, `b`'s line facts after the reset
(`HonestTargetsOnLineBefore`, height, no held block beyond slot `s + 1`) and `b` above the
finalized tip: `b` is on the reader's confirmed chain at some honest read of the window. -/
theorem optimisticBeacon_read (hv : (epbsSystem ep V).Valid r)
    (hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r))
    {b : Beacon (Fintype.card V)} (hb : b ∈ HonestBlocks r) (v : V)
    (Hn : Finset (Fin (Fintype.card V))) (hs0 : 0 < b.slot) (hHs : Hn ⊆ r.2.sel (.c1 b.slot))
    (hFault : 4 * (r.2.sel (.c1 b.slot) \ Hn).card < (r.2.sel (.c1 b.slot)).card)
    (hseats : ∀ L : Family.Local ep (Model.pubOf r.1),
      (r.2.sel (.c1 b.slot)).card = (Family.params L).committeeSize)
    (hHn : ∀ k ∈ Hn, r.2.point.HonestAt (r.2.key k) (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC))
    (hHne : Hn.Nonempty) {full : Option (Beacon (Fintype.card V))}
    (hPH : PromptHeads ep r b.slot ⟨b.root, .pending⟩ full)
    (hAJ : Batch.AwakeJoined ep r v (4 * r.1.ΔAC * b.slot) (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC))
    (harr : ∀ k ∈ Hn, ∃ a : HeadVote (Fintype.card V), a.signer = k ∧ a.target.root = b.root ∧
      ∃ z, 4 * r.1.ΔAC * b.slot ≤ z ∧ z < 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC ∧
        a ∈ ((localAt ep r v z).node.ac.headView
          (Goldilocks.Node.frame (localAt ep r v z).node) b.slot ⊤).support)
    (hFLC : FastLocksComparable r b)
    (hv₀ : r.2.point.HonestAt v
      (r.2.cutTime (((epbsSystem ep V).trace r).endCut (4 * r.1.ΔAC * b.slot - 1))))
    (hslow : ∀ l ∈ (Reads.atCut r v (((epbsSystem ep V).trace r).endCut
        (4 * r.1.ΔAC * b.slot - 1))).node.ac.locks, l.fast = false → b.slot ≤ l.expiry →
      NodesComparable r ⟨b.root, .pending⟩ l.target)
    {g aR : Time} {u₀ : Nat} {z₀ : Time} (hD : DrainedAt ep r g aR u₀ z₀)
    (hFB : ∀ u, 4 * r.1.ΔAC * b.slot ≤ u → u < 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC →
      b ∈ (localAt ep r v u).node.fg.tree →
        (localAt ep r v u).node.fg.Anc (localAt ep r v u).node.fg.F b)
    (hreadAt : ∀ u, 4 * r.1.ΔAC * b.slot ≤ u → u < 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC →
      r.2.point.HonestAt v (r.2.cutTime (((epbsSystem ep V).trace r).endCut u)) ∧
      HonestRead r v u ∧
      (Family.params (localAt ep r v u)).slot (localAt ep r v u).time = b.slot ∧
      HonestTargetsOnLineBefore r (resetHeight r g) b (((epbsSystem ep V).trace r).endCut u) ∧
      (b ∈ (localAt ep r v u).node.fg.tree →
        resetHeight r g + 1 ≤ ((localAt ep r v u).node.fg.σ b.root).h) ∧
      ∀ Y ∈ (localAt ep r v u).node.fg.tree, Y.slot ≤ b.slot + 1) :
    ∃ u, 4 * r.1.ΔAC * b.slot ≤ u ∧ u < 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC ∧
      HonestRead r v u ∧ ∃ status, OnChain ep r .confirmed v u b status := by
  have hΔ := r.1.ΔAC_pos
  have hfast : ∀ l ∈ (Reads.atCut r v (((epbsSystem ep V).trace r).endCut
      (4 * r.1.ΔAC * b.slot - 1))).node.ac.locks, l.fast = true →
      b.slot - (Family.params (Reads.atCut r v (((epbsSystem ep V).trace r).endCut
        (4 * r.1.ΔAC * b.slot - 1)))).k ≤ l.slot →
      NodesComparable r ⟨b.root, .pending⟩ l.target := by
    refine fastLocksComparable_iff.mp hFLC v _ (Nat.findGreatest_le _) hv₀ ?_
    change _ < 4 * r.1.ΔAC * b.slot
    have hpos : (0 : Time) < 4 * r.1.ΔAC * b.slot := by
      have : (0 : Time) < b.slot := by exact_mod_cast hs0
      positivity
    by_cases h0 : ((epbsSystem ep V).trace r).endCut (4 * r.1.ΔAC * b.slot - 1) = 0
    · rw [h0]; exact hpos
    · have := cutTime_endCut_le (r := r) h0
      linarith
  -- `b` is held above the finalized tip at a read where a vote for it is in the view
  have held : ∀ u, 4 * r.1.ΔAC * b.slot ≤ u → u < 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC →
      (∀ k ∈ Hn, ∃ a : HeadVote (Fintype.card V), a.signer = k ∧ a.target.root = b.root ∧
        a ∈ ((localAt ep r v u).node.ac.headView
          (Goldilocks.Node.frame (localAt ep r v u).node) b.slot ⊤).support) →
      (localAt ep r v u).node.fg.tree ⊆ HonestBlocks r ∧ b ∈ (localAt ep r v u).node.fg.tree ∧
        (localAt ep r v u).node.fg.Anc (localAt ep r v u).node.fg.F b := by
    intro u h₀ h₁ hvotes
    have hHon := store_subset_honestBlocks hv (Nat.findGreatest_le _) (hreadAt u h₀ h₁).1
    obtain ⟨k₁, hk₁⟩ := hHne
    obtain ⟨a, -, har, ha⟩ := hvotes k₁ hk₁
    obtain ⟨X, ⟨hX, hFX⟩, hXr⟩ := root_of_support ha
    obtain rfl : X = b := hinj (hHon hX) hb (hXr.trans har)
    exact ⟨hHon, hX, hFX⟩
  obtain ⟨u, hu₀, hu₁, hvotes, hl, hlat, hlock⟩ := window_read_of_batch hv hinj v
    ⟨b.root, .pending⟩ hs0 Hn (fun _ => True) (fun _ _ _ _ _ => trivial) hHs hFault hseats hHn
    hHne hPH hAJ (P := fun a => a.target.root = b.root) le_rfl (by linarith) le_rfl harr hfast
    hslow (fun u h₀ h₁ a ha B hB hBr => by
      have hHon := store_subset_honestBlocks hv (Nat.findGreatest_le _) (hreadAt u h₀ h₁).1
      obtain rfl : B = b := hinj (hHon hB) hb (hBr.trans ha)
      exact hFB u h₀ h₁ hB)
    (fun u h₀ h₁ hvotes => by
      obtain ⟨hHon, hbt, hFb⟩ := held u h₀ h₁ hvotes
      obtain ⟨-, -, -, hTL, hh, hslot⟩ := hreadAt u h₀ h₁
      exact ⟨hHon, Or.inl rfl, ⟨b, hbt, rfl, hFb⟩, trivial,
        fun L st hst hT hx A' _ => (pending_domain_of_line hv hD (Nat.findGreatest_le _) hTL hbt
          (hh hbt) hslot L st hst hT hx A').2⟩)
  obtain ⟨-, hbt, hFb⟩ := held u hu₀ hu₁ hvotes
  obtain ⟨-, hread, hclock, hTL, hh, hslot⟩ := hreadAt u hu₀ hu₁
  have hDomU := (pending_domain_of_line hv hD (Nat.findGreatest_le _) hTL hbt (hh hbt) hslot
    (localAt ep r v u) (localAt ep r v u).node.fg
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v _)).1 subset_rfl ⟨b, hbt, rfl, hFb⟩
    (localAt ep r v u).node.ac).1
  obtain ⟨observed, -, hon⟩ := onChain_of_window hbt hFb hl hlat hlock hclock hDomU
  exact ⟨u, hu₀, hu₁, hread, observed, hon⟩

open Classical in
/-- **G4(b) conjunct 2 (OptimisticBeacon) for one proposal and reader, with the open inputs
named.** From the milestone's premises at `b` and `v` (valid, excuse-free run, a Healthy batch with
denominator 4, a recovered drained start, `v` ready at `t + 2Δ` and awake and joined over the
window): `b` is on `v`'s confirmed chain at an honest read of `[t, t + 2Δ)`. `b` is an honest
block since its proposer holds it right after proposing (`proposal_held_after`). The open inputs:
O1's fast part (`FastLocksComparable`, from `fastLocksComparable_of_runs`: the committee half and
seed carry at `b.slot - k`, the next-slot case, and a refinement of the proposal per high fast
lock, `hruns`) and slow part (`hslow`, SC), and the post-reset line
facts at the window's reads (`hline`: honest targets on `b`'s line, `b`'s height above the reset
height and `b` above the finalized tip when held). -/
theorem optimisticBeacon_of_parts (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {b : Beacon (Fintype.card V)} (hs0 : 0 < b.slot)
    (hHB : HealthyBatch ep r b.slot 4 ⟨b.root, .pending⟩)
    (hRD : RecoveredDrained ep r b.slot (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC)) (v : V)
    (hRR : ReadyRead ep r v (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC))
    (hAJ : Batch.AwakeJoined ep r v (4 * r.1.ΔAC * b.slot) (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC))
    {i : Nat} (hP : HonestProposal r i b) {H : Nat}
    (hFk : CommitteeHonestHalf r (b.slot - ep.k)) (hseed : SeedCarry r H (b.slot - ep.k) b)
    (hnext : NextSlotFastCarry r b)
    (hruns : ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
      r.2.cutTime n < slotStart r b.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
        b.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ b.slot →
        HighAt r H l.target.root → RunExtends r l.target ⟨b.root, .pending⟩)
    (hslow : ∀ l ∈ (Reads.atCut r v (((epbsSystem ep V).trace r).endCut
        (4 * r.1.ΔAC * b.slot - 1))).node.ac.locks, l.fast = false → b.slot ≤ l.expiry →
      NodesComparable r ⟨b.root, .pending⟩ l.target)
    (hline : ∀ g a, DrainedAt ep r g a b.slot (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) →
      ∀ u, 4 * r.1.ΔAC * b.slot ≤ u → u < 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC →
      HonestTargetsOnLineBefore r (resetHeight r g) b (((epbsSystem ep V).trace r).endCut u) ∧
      (b ∈ (localAt ep r v u).node.fg.tree →
        resetHeight r g + 1 ≤ ((localAt ep r v u).node.fg.σ b.root).h) ∧
      (b ∈ (localAt ep r v u).node.fg.tree →
        (localAt ep r v u).node.fg.Anc (localAt ep r v u).node.fg.F b)) :
    ∃ u, 4 * r.1.ΔAC * b.slot ≤ u ∧ u < 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC ∧
      HonestRead r v u ∧ ∃ status, OnChain ep r .confirmed v u b status := by
  have hΔ := r.1.ΔAC_pos
  obtain ⟨-, hfb, hPH⟩ := hHB
  obtain ⟨g, a, hD, -⟩ := hRD
  have hinj := honestBlocks_rootInj hv hnc
  have hb := proposal_mem_honestBlocks hv hP (proposal_held_after hv hnc hP hs0)
  have hFLC := fastLocksComparable_of_runs hv hnc hb hFk hseed hnext hruns
  have hτ : 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC ≤ r.2.horizon := hRR.2.1
  set Hn := (r.2.sel (.c1 b.slot)).filter
    (fun k => r.2.point.HonestAt (r.2.key k) (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC)) with hHn
  have hFault := honestSeats_fault hfb hτ
  have hHne : Hn.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [← hHn, he, Finset.sdiff_empty] at hFault
    omega
  exact optimisticBeacon_read hv hinj hb v Hn hs0 (Finset.filter_subset _ _) hFault
    (sel_c1_card hv b.slot) (fun k hk => (Finset.mem_filter.mp hk).2) hHne hPH hAJ
    (window_arrivals hv hinj hb hPH hRR Hn (Finset.filter_subset _ _)
      fun k hk => (Finset.mem_filter.mp hk).2)
    hFLC (readAt_honest hRR (by linarith)) hslow hD
    (fun u h₀ h₁ => (hline g a hD u h₀ h₁).2.2)
    fun u h₀ h₁ => ⟨readAt_honest hRR (by linarith), readAt_honestRead hRR hAJ h₀ h₁,
      readAt_slot hv hRR hAJ h₀ h₁, (hline g a hD u h₀ h₁).1, (hline g a hD u h₀ h₁).2.1,
      fun Y hY => (readAt_store_slot hv h₁ Y hY).trans (Nat.le_succ _)⟩

end Run

section Frozen

variable (ep : EpbsParams) {V : Type} [Fintype V] [DecidableEq V]

/-- The context of G4(b) conjunct 2 at a proposal: the run is valid and excuse-free with an
admissible availability predicate, `b` is proposed at event `i` with its proposer honest one delay
into the slot, and the batch is Healthy (denominator 4) with a recovered drained start. -/
def OptCtx (r : (epbsSystem ep V).Run) (avail : PayloadId → Time → Prop) (i : Nat)
    (b : Beacon (Fintype.card V)) : Prop :=
  (epbsSystem ep V).Valid r ∧ ¬ (epbsSystem ep V).Excuse r ∧ Relayed r avail ∧
    Proposed ep r i b ∧ HealthyBatch ep r b.slot 4 ⟨b.root, .pending⟩ ∧
    RecoveredDrained ep r b.slot (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) ∧
    r.2.point.HonestAt (r.2.key b.proposer) (4 * r.1.ΔAC * b.slot + r.1.ΔAC)

theorem optCtx_iff {r : (epbsSystem ep V).Run} {avail : PayloadId → Time → Prop}
    {i : Nat} {b : Beacon (Fintype.card V)} : OptCtx ep r avail i b ↔
      (epbsSystem ep V).Valid r ∧ ¬ (epbsSystem ep V).Excuse r ∧ Relayed r avail ∧
        Proposed ep r i b ∧ HealthyBatch ep r b.slot 4 ⟨b.root, .pending⟩ ∧
        RecoveredDrained ep r b.slot (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) ∧
        r.2.point.HonestAt (r.2.key b.proposer) (4 * r.1.ΔAC * b.slot + r.1.ΔAC) := Iff.rfl

/-- **G4(b) conjunct 2, OptimisticBeacon**, from its named inputs: the proposal's slot is
positive, the fast locks before the slot are comparable with `b` (`FastLocksComparable`,
through `fastLocksComparable_of_runs`: committee half, seed carry, next-slot case and per-lock
runs), the slow locks unexpired at the slot at each reader's window start are (SC), and the
post-reset line facts at each reader's
window reads hold (`hline`). -/
theorem optimisticBeacon_of_inputs
    (hs0 : ∀ (r : (epbsSystem ep V).Run) avail i b, OptCtx ep r avail i b → 0 < b.slot)
    (hFLC : ∀ (r : (epbsSystem ep V).Run) avail i b, OptCtx ep r avail i b →
      CommitteeHonestHalf r (b.slot - ep.k) ∧ NextSlotFastCarry r b ∧
      ∃ H, SeedCarry r H (b.slot - ep.k) b ∧
        ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
          r.2.cutTime n < slotStart r b.slot →
          ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
            b.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ b.slot →
            HighAt r H l.target.root → RunExtends r l.target ⟨b.root, .pending⟩)
    (hslow : ∀ (r : (epbsSystem ep V).Run) avail i b, OptCtx ep r avail i b → ∀ v,
      ReadyRead ep r v (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) →
      Batch.AwakeJoined ep r v (4 * r.1.ΔAC * b.slot) (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) →
      ∀ l ∈ (Reads.atCut r v (((epbsSystem ep V).trace r).endCut
        (4 * r.1.ΔAC * b.slot - 1))).node.ac.locks, l.fast = false → b.slot ≤ l.expiry →
        NodesComparable r ⟨b.root, .pending⟩ l.target)
    (hline : ∀ (r : (epbsSystem ep V).Run) avail i b, OptCtx ep r avail i b → ∀ v,
      ReadyRead ep r v (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) →
      Batch.AwakeJoined ep r v (4 * r.1.ΔAC * b.slot) (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) →
      ∀ g a, DrainedAt ep r g a b.slot (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) →
      ∀ u, 4 * r.1.ΔAC * b.slot ≤ u → u < 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC →
      HonestTargetsOnLineBefore r (resetHeight r g) b (((epbsSystem ep V).trace r).endCut u) ∧
      (b ∈ (localAt ep r v u).node.fg.tree →
        resetHeight r g + 1 ≤ ((localAt ep r v u).node.fg.σ b.root).h) ∧
      (b ∈ (localAt ep r v u).node.fg.tree →
        (localAt ep r v u).node.fg.Anc (localAt ep r v u).node.fg.F b)) :
    Batch.OptimisticBeacon (V := V) ep := by
  intro r hv hnc i b hP _ _ _ hHB hRD hprop v hRR hAJ
  let avail := availFromSamples r
  have hc : OptCtx ep r avail i b := ⟨hv, hnc, relayed_of_valid hv, hP, hHB, hRD, hprop⟩
  obtain ⟨hFk, hnext, H, hseed, hruns⟩ := hFLC r avail i b hc
  exact optimisticBeacon_of_parts hv hnc (hs0 r avail i b hc) hHB hRD v hRR hAJ
    (i := i) ⟨hP, hprop⟩ (H := H) hFk hseed hnext hruns
    (hslow r avail i b hc v hRR hAJ) (hline r avail i b hc v hRR hAJ)

end Frozen

end Consensus.EpbsGoldilocks

end
