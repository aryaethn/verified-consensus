module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockStep
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant

/-! # Lock comparability in the honest tree

Every lock of a node stays comparable with a node `x` of the honest tree, through every engine
step before the regular confirmation, whether or not the node holds `x`'s beacon. One AC call
keeps every rooted lock target in a set `C` of nodes closed under ancestors and holding the
finalized tip (`AC.step_locksIn`): an unlock moves a target to an ancestor, and an optimistic
lock is an ancestor of the target of a ballot outside the faulty set. At a node, `C` is
comparability with `x` in the honest tree, which does not depend on the node's frame
(`lockComparable_step`). -/

public section

namespace Consensus.EpbsGoldilocks

namespace AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- Every lock unexpired at slot `σ` with a target rooted in the frame has its target in `C`. -/
def LocksIn (Φ : Frame sp.n) (C : Node → Prop) (σ : Nat) (A : State sp.n) : Prop :=
  ∀ l ∈ A.locks, σ ≤ l.expiry → (∃ B ∈ Φ.tree, B.root = l.target.root) → C l.target

theorem locksIn_iff {C : Node → Prop} {σ : Nat} : LocksIn Φ C σ A ↔
    ∀ l ∈ A.locks, σ ≤ l.expiry → (∃ B ∈ Φ.tree, B.root = l.target.root) → C l.target :=
  Iff.rfl

theorem locksIn_of_locks_eq {C : Node → Prop} {σ : Nat} {B : State sp.n} (h : B.locks = A.locks)
    (hA : LocksIn Φ C σ A) : LocksIn Φ C σ B := by
  unfold LocksIn; rw [h]; exact hA

/-- Every lock unexpired at slot `σ` with a rooted target is on `x`'s line. -/
abbrev LocksLine (Φ : Frame sp.n) (x : Node) (σ : Nat) (A : State sp.n) : Prop :=
  LocksIn Φ (fun y => Extends Φ x y ∨ Extends Φ y x) σ A

section Closed

variable {C : Node → Prop} (hC : ∀ z w, Extends Φ z w → C w → C z)
  (hCF : C ⟨Φ.F.root, .pending⟩)
include hC

theorem live_in (hA : LocksIn Φ C (sp.slot t) A) {l : Lock} (hl : l ∈ live sp A Φ t) :
    C l.target := by
  obtain ⟨l₀, h₀, he, hr, -, -, -, -, hx⟩ := mem_live hl
  exact hC _ _ hx (hA l₀ h₀ he hr)

include hCF in
theorem unlock_in (hA : LocksIn Φ C (sp.slot t) A) (V : Declaration sp.n Node) (batch : Nat) :
    LocksIn Φ C (sp.slot t) (unlock sp A Φ t V batch) := by
  intro l hl _ _
  obtain ⟨l₀, h₀, -, -, -, hkeep, hmove⟩ := unlock_locks hl
  by_cases hb : l₀.slot < batch
  · rcases hmove hb with h | ⟨x, hx, -, hxl, -⟩
    · rw [h]; exact hCF
    · rw [hx]; exact hC _ _ hxl (live_in hC hA h₀)
  · rw [hkeep (Nat.le_of_not_lt hb)]; exact live_in hC hA h₀

theorem optimistic_in (hA : LocksIn Φ C (sp.slot t) A) (seats F : Finset (Fin sp.n))
    (hseats : seats.card = sp.committeeSize) (hFault : 4 * (seats ∩ F).card < 3 * seats.card)
    (hPool : ∀ e ∈ A.heads, e.1.slot = sp.slot t → e.1.signer ∈ seats ∧
      (e.1.signer ∉ F → (∃ B ∈ Φ.tree, B.root = e.1.target.root) → C e.1.target)) :
    LocksIn Φ C (sp.slot t) (optimistic sp A Φ t) := by
  classical
  intro l hl he hr
  rcases optimistic_locks hl with h | h | ⟨-, hx⟩
  · exact hA l h he hr
  · exact live_in hC hA h
  · obtain ⟨V, hV⟩ : ∃ V, V = A.headView Φ (sp.slot t) ⊤ := ⟨_, rfl⟩
    rw [← hV] at hx
    have hq := Confirmation.actual_quorum_of_optimisticSelect hx (Relation.ReflTransGen.refl)
    by_contra hn
    have hsub : Confirmation.actual Φ { V with held := V.support } l.target ⊆ seats ∩ F := by
      intro k hk
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨ha, hxa, hra⟩ := Finset.mem_filter.mp ha
      rw [hV] at ha
      obtain ⟨u, hu, has⟩ := mem_headView_held (A := A) (Φ := Φ) (cut := ⊤)
        (s := sp.slot t) (Finset.mem_filter.mp ha).1
      refine Finset.mem_inter.mpr ⟨(hPool (a, u) hu has).1, ?_⟩
      by_contra hF
      exact hn (hC _ _ hxa ((hPool (a, u) hu has).2 hF hra))
    have := Finset.card_le_card hsub
    omega

include hCF in
theorem tryHead_in (hA : LocksIn Φ C (sp.slot t) A) (seats F : Finset (Fin sp.n))
    (hseats : seats.card = sp.committeeSize) (hFault : 4 * (seats ∩ F).card < 3 * seats.card)
    (self : Fin sp.n)
    (hPool : ∀ e ∈ (tryHead sp A Φ t self).1.heads, e.1.slot = sp.slot t → e.1.signer ∈ seats ∧
      (e.1.signer ∉ F → (∃ B ∈ Φ.tree, B.root = e.1.target.root) → C e.1.target)) :
    LocksIn Φ C (sp.slot t) (tryHead sp A Φ t self).1 := by
  revert hPool
  unfold tryHead
  dsimp only
  split
  · exact fun _ => hA
  have hw := walk_locks (sp := sp) (A := A) (Φ := Φ) (t := t) false false
  generalize walk sp A Φ t false = w at hw
  obtain ⟨U, H, d⟩ := w
  simp only [Bool.false_eq_true, ↓reduceIte] at hw
  have hU : LocksIn Φ C (sp.slot t) U := locksIn_of_locks_eq hw (unlock_in hC hCF hA _ _)
  dsimp only
  split
  · exact fun _ => hA
  split
  · exact fun _ => locksIn_of_locks_eq (A := U) rfl hU
  intro hPool
  refine optimistic_in hC (locksIn_of_locks_eq ((receive_locks _).1.trans rfl)
    (locksIn_of_locks_eq (A := U) rfl hU)) seats F hseats hFault fun e he => ?_
  exact hPool e (by rw [optimistic_pool]; exact he)

include hCF in
/-- **One AC call keeps every rooted lock target in `C`** before the regular confirmation time,
when the ballots of the slot it ends with are assigned and those outside `F` are in `C`. -/
theorem step_locksIn {Ψ : Frame sp.n} (hΦ : Φ = eraseFrame Ψ)
    (hA : LocksIn Φ C (sp.slot t) A)
    (seats F : Finset (Fin sp.n)) (hseats : seats.card = sp.committeeSize)
    (hFault : 4 * (seats ∩ F).card < 3 * seats.card) (self : Fin sp.n)
    (ht : t ≠ sp.ts (sp.slot t) + 2 * sp.Δ) (c : (epbsAC sp).Call) (hc : c ≠ .restart)
    (hPool : ∀ e ∈ ((epbsAC sp).step self A Ψ t c).1.heads, e.1.slot = sp.slot t →
      e.1.signer ∈ seats ∧
        (e.1.signer ∉ F → (∃ B ∈ Φ.tree, B.root = e.1.target.root) → C e.1.target)) :
    LocksIn Φ C (sp.slot t) ((epbsAC sp).step self A Ψ t c).1 := by
  subst hΦ
  have hE : LocksIn (eraseFrame Ψ) C (sp.slot t) (eraseState A) :=
    locksIn_of_locks_eq (A := A) rfl hA
  have hmsg : ∀ A₁ : State sp.n, LocksIn (eraseFrame Ψ) C (sp.slot t) A₁ →
      (∀ e ∈ (tryHead sp (optimistic sp A₁ (eraseFrame Ψ) t) (eraseFrame Ψ) t self).1.heads,
        e.1.slot = sp.slot t → e.1.signer ∈ seats ∧ (e.1.signer ∉ F →
          (∃ B ∈ (eraseFrame Ψ).tree, B.root = e.1.target.root) → C e.1.target)) →
      LocksIn (eraseFrame Ψ) C (sp.slot t)
        (tryHead sp (optimistic sp A₁ (eraseFrame Ψ) t) (eraseFrame Ψ) t self).1 :=
    fun A₁ h₁ hP => tryHead_in hC hCF (optimistic_in hC h₁ seats F hseats hFault fun e he =>
      hP e (tryHead_heads_sub self e (by rw [optimistic_pool]; exact he))) seats F hseats hFault
      self hP
  cases c with
  | tick =>
    revert hPool
    change (∀ e ∈ (tick sp (eraseState A) (eraseFrame Ψ) t self).1.heads, _) →
      LocksIn _ C (sp.slot t) (tick sp (eraseState A) (eraseFrame Ψ) t self).1
    unfold tick
    dsimp only
    simp only [ht, ↓reduceIte]
    split_ifs
    all_goals first
      | exact fun _ => hE
      | exact tryHead_in hC hCF hE seats F hseats hFault self
  | proposal =>
    exact locksIn_of_locks_eq (proposal_locks (sp := sp) (A := eraseState A)) hE
  | toFG => exact hE
  | message m => exact hmsg _ (locksIn_of_locks_eq (receive_locks m).1 hE) hPool
  | block B =>
    refine hmsg _ ?_ hPool
    split
    · exact hE
    · exact locksIn_of_locks_eq (A := eraseState A) rfl hE
  | restart => exact absurd rfl hc

end Closed

end AC

section Run

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- Comparability with `x` in the honest tree is closed under ancestors. -/
theorem nodesComparable_of_extends
    (hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r))
    {x z w : Node} {B₀ : Beacon (Fintype.card V)} (hc : NodesComparable r x w)
    (h : Extends ⟨HonestBlocks r, B₀, ∅⟩ z w) : NodesComparable r x z := by
  have key : ∀ {B : Beacon (Fintype.card V)}, B ∈ HonestBlocks r →
      (Extends ⟨HonestBlocks r, B, ∅⟩ x w ∨ Extends ⟨HonestBlocks r, B, ∅⟩ w x) →
      NodesComparable r x z := fun {B} hB hw => by
    rcases comparable_of_extends (Φ := ⟨HonestBlocks r, B, ∅⟩) hinj hw
      (extends_mono subset_rfl h) with h' | h'
    · exact nodesComparable_iff.mpr (Or.inl (runExtends_iff.mpr ⟨B, hB, h'⟩))
    · exact nodesComparable_iff.mpr (Or.inr (runExtends_iff.mpr ⟨B, hB, h'⟩))
  rcases nodesComparable_iff.mp hc with h₁ | h₁
  · obtain ⟨B, hB, h₁⟩ := runExtends_iff.mp h₁
    exact key hB (Or.inl h₁)
  · obtain ⟨B, hB, h₁⟩ := runExtends_iff.mp h₁
    exact key hB (Or.inr h₁)

/-- In a node's bound store inside the honest tree, a node rooted at a descendant of `A` extends
`A`'s PENDING node, in the honest tree. -/
theorem honest_extends_of_anc {L : Family.Local ep (Model.pubOf r.1)} (hn : AC.NodeChain L.node)
    (hHon : L.node.fg.tree ⊆ HonestBlocks r) {A : Beacon (Fintype.card V)} {y : Node}
    (hy : ∃ Y ∈ L.node.fg.tree, Y.root = y.root ∧ L.node.fg.Anc A Y)
    (B₀ : Beacon (Fintype.card V)) : Extends ⟨HonestBlocks r, B₀, ∅⟩ ⟨A.root, .pending⟩ y := by
  obtain ⟨-, hb, -, -⟩ := AC.nodeChain_iff.mp hn
  obtain ⟨Y, hY, hYr, hAY⟩ := hy
  have h : Extends (⟨{Y | Y ∈ L.node.fg.tree ∧ L.node.fg.Anc A Y}, A, ∅⟩ : Frame _)
      ⟨A.root, .pending⟩ y :=
    anchored_of_bound (Φ := (⟨{Y | Y ∈ L.node.fg.tree ∧ L.node.fg.Anc A Y}, A, ∅⟩ : Frame _))
      (fun C (hC : C ∈ L.node.fg.tree ∧ L.node.fg.Anc A C) =>
        Goldilocks.Anc.restrict .refl hC.2)
      (boundTree_iff.mpr fun C (hC : C ∈ L.node.fg.tree ∧ L.node.fg.Anc A C) Q
        (hQ : Q ∈ L.node.fg.tree ∧ L.node.fg.Anc A Q) hp => boundTree_iff.mp hb C hC.1 Q hQ.1 hp)
      ⟨Y, ⟨hY, hAY⟩, hYr⟩
  exact extends_mono (Φ := (⟨{Y | Y ∈ L.node.fg.tree ∧ L.node.fg.Anc A Y}, A, ∅⟩ : Frame _))
    (Ψ := ⟨HonestBlocks r, B₀, ∅⟩)
    (fun Y (hY : Y ∈ L.node.fg.tree ∧ L.node.fg.Anc A Y) => hHon hY.1) h

/-- **A node's finalized tip is below `x`** in the honest tree when the node's store holds `x`'s
beacon above it. -/
theorem finalized_comparable_of_anchored {L : Family.Local ep (Model.pubOf r.1)}
    (hn : AC.NodeChain L.node) (hHon : L.node.fg.tree ⊆ HonestBlocks r) {x : Node}
    (hx : ∃ X ∈ L.node.fg.tree, X.root = x.root ∧ L.node.fg.Anc L.node.fg.F X) :
    NodesComparable r x ⟨L.node.fg.F.root, .pending⟩ := by
  have hF := (Goldilocks.Store.cache_invariants _ _ _ L.node.fg (AC.nodeChain_iff.mp hn).1).1
  exact nodesComparable_iff.mpr (Or.inr (runExtends_iff.mpr
    ⟨L.node.fg.F, hHon hF, honest_extends_of_anc hn hHon hx L.node.fg.F⟩))

/-- **Locks comparable with `x` in the honest tree are on `x`'s line in the node's frame** when
the store holds `x`'s beacon above its finalized tip. -/
theorem locksLine_of_comparable {L : Family.Local ep (Model.pubOf r.1)}
    (hr : L.node.fg.Reachable (epbsAC (Family.params L)).genesisPayload)
    (hHon : L.node.fg.tree ⊆ HonestBlocks r)
    (hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r))
    {x : Node} {X : Beacon (Fintype.card V)} (hX : X ∈ L.node.fg.tree) (hXr : X.root = x.root)
    (hFX : L.node.fg.Anc L.node.fg.F X)
    {s : Nat}
    (h : AC.LocksIn (eraseFrame (Goldilocks.Node.frame L.node)) (NodesComparable r x) s L.node.ac) :
    AC.LocksLine (eraseFrame (Goldilocks.Node.frame L.node)) x s L.node.ac := by
  refine AC.locksIn_iff.mpr fun l hl he hroot => ?_
  have hc := AC.locksIn_iff.mp h l hl he hroot
  obtain ⟨_, ⟨B, ⟨hB, hFB⟩, rfl⟩, hBr⟩ := hroot
  rcases nodesComparable_iff.mp hc with h₁ | h₁
  · obtain ⟨B₀, -, h₁⟩ := runExtends_iff.mp h₁
    exact Or.inl (extends_erase_of_local hr (localExtends_of_extends hr hHon hinj h₁
      ⟨B, hB, hBr⟩) hX hXr hFX)
  · obtain ⟨B₀, -, h₁⟩ := runExtends_iff.mp h₁
    exact Or.inr (extends_erase_of_local hr (localExtends_of_extends hr hHon hinj h₁
      ⟨X, hX, hXr⟩) hB hBr hFB)

/-- **Every lock of a node is comparable with `x` in the honest tree**, when its store lies in
the honest tree, its finalized tip is comparable with `x` and the slot-`s` pool has the run-level
facts. -/
def LockComparable (r : (epbsSystem ep V).Run) (x : Node) (s : Nat)
    (seats F : Finset (Fin (Fintype.card V))) (L : Family.Local ep (Model.pubOf r.1)) : Prop :=
  L.node.fg.tree ⊆ HonestBlocks r → NodesComparable r x ⟨L.node.fg.F.root, .pending⟩ →
    PoolRun r x s seats F L.node.ac.heads →
    AC.LocksIn (eraseFrame (Goldilocks.Node.frame L.node)) (NodesComparable r x) s L.node.ac

theorem lockComparable_iff {x : Node} {s : Nat} {seats F : Finset (Fin (Fintype.card V))}
    {L : Family.Local ep (Model.pubOf r.1)} : LockComparable r x s seats F L ↔
      (L.node.fg.tree ⊆ HonestBlocks r → NodesComparable r x ⟨L.node.fg.F.root, .pending⟩ →
        PoolRun r x s seats F L.node.ac.heads →
        AC.LocksIn (eraseFrame (Goldilocks.Node.frame L.node)) (NodesComparable r x) s L.node.ac) :=
  Iff.rfl

theorem LockComparable.congr {x : Node} {s : Nat} {seats F : Finset (Fin (Fintype.card V))}
    {L U : Family.Local ep (Model.pubOf r.1)} (h : LockComparable r x s seats F L)
    (hn : U.node = L.node) : LockComparable r x s seats F U := by
  intro hH hF hP
  rw [hn] at hH hF hP ⊢
  exact h hH hF hP

/-- Comparability with `x` in the honest tree is closed under ancestors of a node's frame. -/
theorem nodesComparable_closed
    (hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r))
    {L : Family.Local ep (Model.pubOf r.1)} (hHon : L.node.fg.tree ⊆ HonestBlocks r) {x : Node} :
    ∀ z w, Extends (eraseFrame (Goldilocks.Node.frame L.node)) z w → NodesComparable r x w →
      NodesComparable r x z := fun _ _ h hw =>
  nodesComparable_of_extends hinj (B₀ := L.node.fg.F) hw
    (extends_mono hHon (localExtends_iff.mp (LocalExtends.of_erase h)))

/-- **One AC call of a node keeps its locks comparable with `x`** at a time of slot `s` before the
regular confirmation. -/
theorem lockComparable_acCall
    (hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r))
    {x : Node} {s : Nat} {seats F : Finset (Fin (Fintype.card V))}
    (hFault : 4 * (seats ∩ F).card < 3 * seats.card) {L : Family.Local ep (Model.pubOf r.1)}
    (hseats : seats.card = (Family.params L).committeeSize) (hn : AC.NodeChain L.node)
    {τ : Time} (hslot : (Family.params L).slot τ = s)
    (hτ : τ ≠ (Family.params L).ts s + 2 * (Family.params L).Δ)
    (c : (epbsAC (Family.params L)).Call) (hc : c ≠ .restart)
    (hq : LockComparable r x s seats F L) :
    LockComparable r x s seats F {L with node := (Goldilocks.Node.acCall L.key L.node τ c).1} := by
  intro hH hF hP
  obtain ⟨hr, hb, -, -⟩ := AC.nodeChain_iff.mp hn
  have hsub := (Compat.lockStep_iff.mp (Compat.lockStep_step (sp := Family.params L) (t := τ)
    (AC.erase_anchored hb) rfl L.node.ac L.key c hc)).1
  have hA := hq hH hF (hP.mono fun e he => hsub he)
  subst hslot
  exact AC.step_locksIn (sp := Family.params L) (Ψ := Goldilocks.Node.frame L.node)
    (nodesComparable_closed hinj hH) hF rfl hA seats F hseats hFault L.key hτ c hc
    fun e he hs => ⟨(poolRun_iff.mp hP e he hs).1, fun hk _ => (poolRun_iff.mp hP e he hs).2 hk⟩

/-- **Accepting a block keeps a node's locks comparable with `x`**: a lock target rooted in the
new frame was held, and rooted, before. -/
theorem lockComparable_fgBlock
    (hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r))
    {x : Node} {s : Nat} {seats F : Finset (Fin (Fintype.card V))}
    {L : Family.Local ep (Model.pubOf r.1)} (hn : AC.NodeChain L.node) {B : Beacon (Fintype.card V)}
    {fg' : Goldilocks.Store (Family.params L).toParams (Header (Fintype.card V))}
    (hfg : L.node.fg.onBlock B = some fg')
    (hbind : ∀ Q ∈ L.node.fg.tree, B.parent = some Q.root →
      B.acPayload.parentPayload = none ∨ B.acPayload.parentPayload = some Q.acPayload.bid.digest)
    (hq : LockComparable r x s seats F L) :
    LockComparable r x s seats F {L with node := {L.node with fg := fg'}} := by
  obtain ⟨hr, -, hheld, -⟩ := AC.nodeChain_iff.mp hn
  have hT : fg'.tree = insert B L.node.fg.tree :=
    (Goldilocks.Store.tree_grows _ _ _ L.node.fg hr).1 B fg' hfg
  have hFF := (Goldilocks.Store.finalized_monotone _ _ L.node.fg).1 B fg' hfg
  have hnM := AC.nodeChain_fgBlock hn hfg hbind
  have hr' := (AC.nodeChain_iff.mp hnM).1
  have hsubT : L.node.fg.tree ⊆ fg'.tree := by rw [hT]; exact Set.subset_insert _ _
  have hinj' := (Goldilocks.Store.accepted_tree _ _ _ fg' hr').2.1.1
  intro hH hF hP
  have hF' : NodesComparable r x ⟨L.node.fg.F.root, .pending⟩ :=
    nodesComparable_of_extends hinj hF (honest_extends_of_anc
      (L := {L with node := {L.node with fg := fg'}}) hnM hH
      ⟨fg'.F, (Goldilocks.Store.cache_invariants _ _ _ fg' hr').1, rfl, hFF⟩ L.node.fg.F)
  have hA := hq (fun _ h => hH (hsubT h)) hF' hP
  intro l hl he hrm
  obtain ⟨_, ⟨Y, ⟨hY, hFY⟩, rfl⟩, hYr⟩ := hrm
  obtain ⟨Z, hZ, hZr⟩ := hheld l hl
  obtain rfl : Y = Z := hinj' hY (hsubT hZ) (hYr.trans hZr.symm)
  exact hA l hl he ⟨eraseBlock Y, ⟨Y, ⟨hZ, store_anc_of_anc hr hsubT hinj' (hFF.trans hFY) hZ⟩,
    rfl⟩, hYr⟩

/-- **Every engine step keeps a node's locks comparable with `x`** at times of slot `s` before
the regular confirmation, whether or not the node holds `x`'s beacon. -/
theorem lockComparable_step
    (hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r))
    (x : Node) (s : Nat) (seats F : Finset (Fin (Fintype.card V)))
    (hseats : ∀ L : Family.Local ep (Model.pubOf r.1), seats.card = (Family.params L).committeeSize)
    (hFault : 4 * (seats ∩ F).card < 3 * seats.card) (ok : Wire.Object (Fintype.card V) → Prop) :
    Family.NodeStepOn ok (fun τ => ∀ L : Family.Local ep (Model.pubOf r.1),
      (Family.params L).slot τ = s ∧ τ ≠ (Family.params L).ts s + 2 * (Family.params L).Δ)
      (LockComparable r x s seats F) := by
  refine ⟨fun L U _ _ hq _ hn => hq.congr hn, ?_, ?_, ?_, ?_, ?_⟩
  · rintro L U _ _ hq _ hf ⟨tal, dec, rcp, inp, blk, ha⟩ hH hF hP
    rw [hf] at hH hF
    have hP' : PoolRun r x s seats F L.node.ac.heads := by rw [ha] at hP; exact hP
    have hA := hq hH hF hP'
    change AC.LocksIn (eraseFrame U.node.fg.toFrame) _ s U.node.ac
    rw [hf]
    exact AC.locksIn_of_locks_eq (by rw [ha]) hA
  · intro L m hn _ hq hG _
    exact (lockComparable_acCall hinj hFault (hseats L) hn (hG L).1 (hG L).2 (.message m) nofun
      hq).congr rfl
  · intro L B hn _ hq hG hbind
    unfold Goldilocks.Node.onBlock
    split
    · exact hq
    split
    · exact hq
    rename_i fg' hfg
    exact lockComparable_acCall (L := {L with node := {L.node with fg := fg'}}) hinj hFault
      (hseats _) (AC.nodeChain_fgBlock hn hfg hbind)
      (hG _).1 (hG _).2 (.block B) nofun (lockComparable_fgBlock hinj hn hfg hbind hq)
  · intro L a hn _ hq _ hH hF hP
    obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp hn
    have hT := (Goldilocks.Store.tree_grows _ _ _ L.node.fg hr).2 a
    have hFe := (Goldilocks.Store.finalized_monotone _ _ L.node.fg).2 a
    have hΦ := (Goldilocks.Store.accept_is_frame_step _ _ _ L.node.fg hr).2 a
    change (L.node.fg.onAttestation a).tree ⊆ _ at hH
    change NodesComparable r x ⟨(L.node.fg.onAttestation a).F.root, .pending⟩ at hF
    rw [hT] at hH
    rw [hFe] at hF
    have hA := hq hH hF hP
    change AC.LocksIn (eraseFrame (L.node.fg.onAttestation a).toFrame) _ s L.node.ac
    rw [hΦ]
    exact hA
  · intro L t hn _ hq hG
    exact lockComparable_acCall hinj hFault (hseats L) hn (hG L).1 (hG L).2 .tick nofun hq

end Run

end Consensus.EpbsGoldilocks

end
