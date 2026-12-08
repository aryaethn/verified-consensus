module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample

/-! # The confirmation record covers stored locks in the frame -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

namespace AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- Each stored lock with a root in the frame is below the latest confirmation. -/
def RecordCovers (Φ : Frame sp.n) (A : State sp.n) : Prop :=
  ∀ l ∈ A.locks, (∃ B ∈ Φ.tree, B.root = l.target.root) →
    Extends Φ l.target A.latestConfirmed

theorem recordCovers_iff : RecordCovers Φ A ↔
    ∀ l ∈ A.locks, (∃ B ∈ Φ.tree, B.root = l.target.root) →
      Extends Φ l.target A.latestConfirmed := Iff.rfl

private theorem covers_keep {B : State sp.n} (h : RecordCovers Φ A)
    (hl : B.locks = A.locks) (hc : B.latestConfirmed = A.latestConfirmed) : RecordCovers Φ B := by
  rw [recordCovers_iff, hl, hc]
  exact h

private theorem live_le_record (h : RecordCovers Φ A) {l : Lock} (hl : l ∈ live sp A Φ t) :
    Extends Φ l.target A.latestConfirmed := by
  obtain ⟨l₀, hl₀, -, hr, -, -, -, -, hp⟩ := mem_live hl
  exact hp.trans (h l₀ hl₀ hr)

private theorem extends_record {x y : Node} (hx : Extends Φ y x) :
    Extends Φ y (record sp A Φ x).latestConfirmed := by
  unfold record
  split
  · rename_i h
    exact hx.trans h
  · exact hx

variable (hTree : Φ.tree.Finite) (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
include hTree hRoot

private theorem live_le_unvetoed_record (h : RecordCovers Φ A) (hA : LockChain Φ A)
    {B : State sp.n} (hc : B.latestConfirmed = A.latestConfirmed)
    {x : Node} (hx : ¬ veto sp A Φ t x) {l : Lock} (hl : l ∈ live sp A Φ t) :
    Extends Φ l.target (record sp B Φ x).latestConfirmed := by
  have hlc := live_le_record h hl
  have hla := live_le_anchor hTree hRoot (live_comparable_of_chain hRoot hA) hl
  rcases comparable_of_not_veto hx with hxa | hax
  · rcases extends_total hRoot hla hxa with hlx | hxl
    · exact extends_record hlx
    · have hxc := hxl.trans hlc
      unfold record
      rw [hc]
      split
      · exact hc ▸ hlc
      · contradiction
  · exact extends_record (hla.trans hax)

private theorem covers_select (h : RecordCovers Φ A) (hA : LockChain Φ A)
    {D : Declaration sp.n Node} {x : Node}
    (hx : Confirmation.optimisticSelect sp Φ t (joined sp A t) (veto sp A Φ t) D = some x) :
    RecordCovers Φ {record sp A Φ x with
      locks := ⟨x, sp.slot t, true, fastExpiry sp A Φ t (sp.slot t)⟩ :: live sp A Φ t} := by
  have hn : ¬ veto sp A Φ t x := by
    unfold Confirmation.optimisticSelect at hx
    dsimp only at hx
    split at hx
    · exact (Confirmation.deepest_spec hx).1.2.1
    · contradiction
  intro l hl _
  rcases List.mem_cons.mp hl with rfl | hl
  · exact extends_record .refl
  · exact live_le_unvetoed_record hTree hRoot h hA rfl hn hl

private theorem covers_optimistic (h : RecordCovers Φ A) (hA : LockChain Φ A) :
    RecordCovers Φ (optimistic sp A Φ t) := by
  classical
  unfold optimistic
  dsimp only
  split_ifs
  · split
    · exact covers_keep h rfl rfl
    · rename_i x hx
      refine covers_keep (covers_select hTree hRoot h hA hx) rfl ?_
      unfold record
      split <;> rfl
  · split
    · exact h
    · exact covers_select hTree hRoot h hA (by assumption)

private theorem covers_regular (hAnch : ∀ y, (∃ B ∈ Φ.tree, B.root = y.root) →
      Extends Φ ⟨Φ.F.root, .pending⟩ y)
    (h : RecordCovers Φ A) (hA : LockChain Φ A) (s : Nat) :
    RecordCovers Φ (regular sp A Φ t s) := by
  classical
  unfold regular
  dsimp only
  split
  · exact covers_keep h rfl rfl
  · rename_i x hx
    intro l hl _
    rcases List.mem_append.mp hl with hn | hl
    · have hnew : Extends Φ l.target x ∧ ¬ veto sp A Φ t l.target := by
        rcases List.mem_append.mp hn with hf | hz
        · obtain ⟨y, hy, rfl⟩ := Option.mem_toList.mp hf |> Option.mem_map.mp
          have hp := (Confirmation.deepest_spec hy).1.1.2.2
          exact ⟨hp.1, hp.2⟩
        · obtain ⟨y, hy, rfl⟩ := Option.mem_toList.mp hz |> Option.mem_map.mp
          have hp := (Confirmation.deepest_spec hy).1.1.2.2
          exact ⟨hp.1, hp.2⟩
      split
      · rename_i hv
        have hax : ¬ Extends Φ (anchor sp A Φ t) x := hv.2
        rcases comparable_of_not_veto hnew.2 with hla | hal
        · cases ha : Confirmation.deepest Φ (fun y => ∃ m ∈ live sp A Φ t, m.target = y) with
          | none =>
            have he : anchor sp A Φ t = ⟨Φ.F.root, .pending⟩ := by
              unfold anchor
              rw [ha]
              rfl
            exact (hax (he ▸ hAnch x (root_of_extends (by assumption) hnew.1))).elim
          | some y =>
            obtain ⟨m, hm, hmy⟩ := (Confirmation.deepest_spec ha).1
            have he : anchor sp A Φ t = m.target := by
              unfold anchor
              rw [ha, hmy]
              rfl
            exact (he ▸ hla).trans (live_le_record h hm)
        · exact (hax (hal.trans hnew.1)).elim
      · exact extends_record hnew.1
    · split
      · exact live_le_record h hl
      · change Extends Φ l.target (record sp _ Φ x).latestConfirmed
        refine live_le_unvetoed_record hTree hRoot h hA ?_ (by assumption) hl
        rfl

private theorem covers_tryHead (hAnch : ∀ y, (∃ B ∈ Φ.tree, B.root = y.root) →
      Extends Φ ⟨Φ.F.root, .pending⟩ y)
    (h : RecordCovers Φ A) (hA : LockChain Φ A) (self : Fin sp.n) :
    RecordCovers Φ (tryHead sp A Φ t self).1 := by
  unfold tryHead
  dsimp only
  split
  · exact h
  have hw : RecordCovers Φ (walk sp A Φ t false).1 := by
    intro l hl _
    rw [walk_locks] at hl
    obtain ⟨l₀, hl₀, he | he⟩ := unlock_target hl
    · rw [he]
      exact (hAnch l₀.target (live_root hl₀)).trans (live_le_record h hl₀)
    · exact he.trans (live_le_record h hl₀)
  have hc : LockChain Φ (walk sp A Φ t false).1 :=
    lockChain_of_locks_eq (walk_locks false false) (lockChain_unlock hRoot hAnch hA _ _)
  generalize walk sp A Φ t false = w at hw hc ⊢
  obtain ⟨U, H, d⟩ := w
  dsimp only at hw hc ⊢
  split
  · exact h
  split
  · exact covers_keep hw rfl rfl
  · exact covers_optimistic hTree hRoot
      (covers_keep hw (receive_locks _).1 (receive_locks _).2)
      (lockChain_of_locks_eq ((receive_locks _).1.trans (show _ = U.locks from rfl)) hc)

private theorem covers_tick (hAnch : ∀ y, (∃ B ∈ Φ.tree, B.root = y.root) →
      Extends Φ ⟨Φ.F.root, .pending⟩ y)
    (h : RecordCovers Φ A) (hA : LockChain Φ A) (self : Fin sp.n) :
    RecordCovers Φ (tick sp A Φ t self).1 := by
  classical
  unfold tick
  dsimp only
  split
  · exact h
  split
  · exact covers_tryHead hTree hRoot hAnch h hA self
  split
  · generalize hU : (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)) = U
    have hUc : RecordCovers Φ U := by
      rw [← hU]
      split
      · exact h
      · exact covers_regular hTree hRoot hAnch h hA _
    split
    · exact covers_keep hUc (receive_locks _).1 (receive_locks _).2
    · exact hUc
  · exact h

omit hTree hRoot in
private theorem covers_step {Ψ : Frame sp.n}
    (hf : (eraseFrame Ψ).tree.Finite)
    (hr : Set.InjOn (fun B : Beacon sp.n => B.root) (eraseFrame Ψ).tree)
    (ha : ∀ y, (∃ B ∈ (eraseFrame Ψ).tree, B.root = y.root) →
      Extends (eraseFrame Ψ) ⟨(eraseFrame Ψ).F.root, .pending⟩ y)
    (h : RecordCovers (eraseFrame Ψ) A) (hc : LockChain (eraseFrame Ψ) A)
    (self : Fin sp.n) (c : (epbsAC sp).Call) :
    RecordCovers (eraseFrame Ψ) ((epbsAC sp).step self A Ψ t c).1 := by
  have he : RecordCovers (eraseFrame Ψ) (eraseState A) := covers_keep h rfl rfl
  have hce : LockChain (eraseFrame Ψ) (eraseState A) := lockChain_of_locks_eq (A := A) rfl hc
  cases c with
  | tick => exact covers_tick hf hr ha he hce self
  | proposal =>
    apply covers_keep he proposal_locks
    unfold proposal
    split <;> rfl
  | toFG => exact he
  | message m =>
    exact covers_tryHead hf hr ha (covers_optimistic hf hr
      (covers_keep he (receive_locks _).1 (receive_locks _).2)
      (lockChain_of_locks_eq (receive_locks _).1 hce)) (lockChain_optimistic hf hr
        (lockChain_of_locks_eq (receive_locks _).1 hce)) self
  | block B =>
    apply covers_tryHead hf hr ha (covers_optimistic hf hr ?_ ?_)
      (lockChain_optimistic hf hr ?_) self
    · split
      · exact he
      · exact covers_keep he rfl rfl
    all_goals
      split
      · exact hce
      · exact lockChain_of_locks_eq (A := eraseState A) rfl hce
  | restart => exact covers_keep he rfl rfl

omit hTree hRoot in
private theorem covers_frameStep {Ψ Ω : Frame sp.n} {B : Beacon sp.n}
    (hs : FrameStep Ψ B Ω)
    (hinj : Set.InjOn (fun X : Beacon sp.n => X.root) (insert B Ψ.tree))
    (hnew : ∀ l ∈ A.locks, l.target.root ≠ B.root)
    (h : RecordCovers (eraseFrame Ψ) A) : RecordCovers (eraseFrame Ω) A := by
  have hΩ : ∀ {X}, X ∈ Ω.tree → X ∈ insert B Ψ.tree ∧ Goldilocks.Anc (insert B Ψ.tree) Ω.F X :=
    fun hx => by rw [hs.tree_eq] at hx; exact hx
  intro l hl hRooted
  refine (extends_transport (Φ := eraseFrame Ψ) ?_ ?_ hRooted (h l hl ?_)).1
  · rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ hXY
    rw [hinj (Set.mem_insert_of_mem _ hX) (hΩ hY).1 hXY]
  · rintro _ ⟨Y, hY, rfl⟩ _ ⟨C, hC, rfl⟩ hpar
    refine ⟨C, ?_, rfl⟩
    rw [hs.tree_eq]
    exact ⟨Set.mem_insert_of_mem _ hC,
      (hΩ hY).2.tail ⟨(hΩ hY).1, Set.mem_insert_of_mem _ hC, hpar⟩⟩
  · obtain ⟨_, ⟨X, hX, rfl⟩, hXr⟩ := hRooted
    rcases (hΩ hX).1 with rfl | hx
    · exact (hnew l hl hXr.symm).elim
    · exact ⟨eraseBlock X, ⟨X, hx, rfl⟩, hXr⟩

end AC

namespace Family

open Model

private theorem recordCovers_acCall {ep : EpbsParams} {p : Public} {L : Local ep p}
    (hn : AC.NodeChain L.node) (h : AC.RecordCovers (eraseFrame (Node.frame L.node)) L.node.ac)
    (k : Fin p.n) (t : Time) (c : (epbsAC (params L)).Call) :
    let nd := (Node.acCall k L.node t c).1
    AC.RecordCovers (eraseFrame (Node.frame nd)) nd.ac := by
  obtain ⟨hr, hb, -, hc⟩ := AC.nodeChain_iff.mp hn
  exact AC.covers_step (AC.erase_finite hr) (AC.erase_injOn hr) (AC.erase_anchored hb) h hc k c

private theorem recordCovers_lift (ep : EpbsParams) (p : Public) (ok : Wire.Object p.n → Prop) :
    NodeLift ok (fun L : Local ep p =>
      AC.RecordCovers (eraseFrame (Node.frame L.node)) L.node.ac) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k own l hl
    change l ∈ ([] : List Lock) at hl
    cases hl
  · intro L U _ _ h _ he
    rw [he]
    exact h
  · intro L U _ _ h _ hf ⟨_, _, _, _, _, ha⟩
    change AC.RecordCovers (eraseFrame U.node.fg.toFrame) U.node.ac
    rw [hf, ha]
    exact AC.covers_keep h rfl rfl
  · intro L m hn _ h _
    exact recordCovers_acCall hn h L.key L.time (.message m)
  · intro L B hn _ h hbind
    classical
    unfold Node.onBlock
    dsimp only
    split
    · exact h
    split
    · exact h
    rename_i fg' hfg
    let L' : Local ep p := {L with node := {L.node with fg := fg'}}
    have hn' : AC.NodeChain L'.node := AC.nodeChain_fgBlock hn hfg hbind
    have hreach := (AC.nodeChain_iff.mp hn).1
    have hreach' := (AC.nodeChain_iff.mp hn').1
    have htree := (Store.tree_grows _ _ _ _ hreach).1 B fg' hfg
    have hcoh := (Store.accepted_tree _ _ _ _ hreach').2.1
    have hstep := (Store.accept_is_frame_step _ _ _ _ hreach).1 B fg' hfg
    have hnew := (store_onBlock_blocks hfg).1
    have h' : AC.RecordCovers (eraseFrame (Node.frame L'.node)) L'.node.ac := by
      apply AC.covers_frameStep hstep _ _ h
      · exact hcoh.1.mono (by rw [htree]; exact Set.insert_subset_insert fun _ h => h.1)
      · intro l hl he
        obtain ⟨X, hX, hXr⟩ := (AC.nodeChain_iff.mp hn).2.2.1 l hl
        change L.node.fg.blocks X.root = some X at hX
        rw [hXr, he, hnew] at hX
        cases hX
    exact recordCovers_acCall hn' h' L.key L.time (.block B)
  · intro L a hn _ h
    have hΦ := (Store.accept_is_frame_step _ _ _ _ (AC.nodeChain_iff.mp hn).1).2 a
    change AC.RecordCovers (eraseFrame (L.node.fg.onAttestation a).toFrame) L.node.ac
    rw [hΦ]
    exact h
  · intro L t hn _ h
    exact recordCovers_acCall hn h L.key t .tick
  · intro L k t hn _ h
    exact recordCovers_acCall hn h k t .restart

end Family

/-- At an event cut, the confirmation record is above every rooted stored lock target. This
implies the live-lock form without a separate expiry or clock hypothesis. -/
theorem storedLock_le_record_atCut {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    (r : (epbsSystem ep V).Run) (v : V) (k : Nat) :
    let L := Reads.atCut r v k
    let Φ := eraseFrame (Node.frame L.node)
    ∀ l ∈ L.node.ac.locks, (∃ B ∈ Φ.tree, B.root = l.target.root) →
      Extends Φ l.target L.node.ac.latestConfirmed := by
  have h := (Family.nodeLift_atCut r (Family.recordCovers_lift ep _ _) v k).1
  exact AC.recordCovers_iff.mp h

/-- A node below a rooted stored lock is below the latest confirmation. -/
theorem recordCovers_atCut {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} {v : V} {k : Nat} {x : Node} :
    let L := Reads.atCut r v k
    let Φ := eraseFrame (Node.frame L.node)
    ∀ l ∈ L.node.ac.locks, (∃ B ∈ Φ.tree, B.root = l.target.root) →
      Extends Φ x l.target → Extends Φ x L.node.ac.latestConfirmed := by
  intro L Φ l hl hr hx
  exact hx.trans (storedLock_le_record_atCut r v k l hl hr)

end Consensus.EpbsGoldilocks

end
