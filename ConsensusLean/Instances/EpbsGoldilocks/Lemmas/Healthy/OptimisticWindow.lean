module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockStep
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant

/-! # The optimistic window: paths of the store above the finalized tip

A refined path of a node's store from a node whose beacon is above the finalized tip is a path of
the node's erased AC frame (`extends_erase_of_local`): every block on it descends from that
beacon. The window invariant of G4(b) conjunct 2 is stated on store paths, which survive the
store's growth, and read in the frame of each AC call through this lemma. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {p : Model.Public}

/-- **A store path above the finalized tip is a frame path.** -/
theorem extends_erase_of_local {L : Family.Local ep p}
    (hr : L.node.fg.Reachable (epbsAC (Family.params L)).genesisPayload) {x y : Node}
    (h : LocalExtends L x y) {X : Beacon p.n} (hX : X ∈ L.node.fg.tree) (hXr : X.root = x.root)
    (hFX : L.node.fg.Anc L.node.fg.F X) :
    Extends (eraseFrame (Goldilocks.Node.frame L.node)) x y := by
  have hcoh := (Goldilocks.Store.accepted_tree _ _ _ L.node.fg hr).2.1
  suffices key : Extends (eraseFrame (Goldilocks.Node.frame L.node)) x y ∧
      ∃ Y ∈ L.node.fg.tree, Y.root = y.root ∧ L.node.fg.Anc L.node.fg.F Y from key.1
  rw [localExtends_iff] at h
  induction h with
  | refl => exact ⟨.refl, X, hX, hXr, hFX⟩
  | @tail z w _ he ih =>
    obtain ⟨hp, Y, hY, hYr, hFY⟩ := ih
    obtain ⟨B, hB, hBr, he⟩ := he
    obtain rfl : B = Y := hcoh.1 hB hY (hBr.trans hYr.symm)
    have hBΦ : eraseBlock B ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree :=
      ⟨B, ⟨hB, hFY⟩, rfl⟩
    rcases he with he | ⟨hst, C, hC, hCr, hb⟩
    · exact ⟨hp.tail ⟨eraseBlock B, hBΦ, hBr, Or.inl he⟩, B, hB, he.2.1.symm, hFY⟩
    · have hFC : L.node.fg.Anc L.node.fg.F C := hFY.tail ⟨hB, hC, hb.1⟩
      have hCΦ : eraseBlock C ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree :=
        ⟨C, ⟨hC, hFC⟩, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hb
      exact ⟨hp.tail ⟨eraseBlock B, hBΦ, hBr, Or.inr ⟨hst, eraseBlock C, hCΦ, hCr, h1, h2, h3⟩⟩,
        C, hC, hCr, hFC⟩

/-- **A path of a tree is a store path** when the store's blocks lie in the tree with injective
roots and its end is rooted in the store: every block on the path is an ancestor of the end's,
and the store holds the parents of its blocks. -/
theorem localExtends_of_extends {L : Family.Local ep p}
    (hr : L.node.fg.Reachable (epbsAC (Family.params L)).genesisPayload) {T : Set (Beacon p.n)}
    (hLT : L.node.fg.tree ⊆ T) (hinj : Set.InjOn (fun B : Beacon p.n => B.root) T) {B₀ : Beacon p.n}
    {x y : Node} (h : Extends ⟨T, B₀, ∅⟩ x y) (hy : ∃ Y ∈ L.node.fg.tree, Y.root = y.root) :
    LocalExtends L x y := by
  rw [localExtends_iff]
  induction h with
  | refl => exact .refl
  | @tail w z _ he ih =>
    obtain ⟨Z, hZ, hZr⟩ := hy
    obtain ⟨B, hB, hBr, he⟩ := he
    rcases he with he | ⟨hst, C, hC, hCr, hb⟩
    · obtain rfl : B = Z := hinj hB (hLT hZ) (he.2.1.symm.trans hZr.symm)
      exact (ih ⟨B, hZ, hBr⟩).tail ⟨B, hZ, hBr, Or.inl he⟩
    · obtain rfl : C = Z := hinj hC (hLT hZ) (hCr.trans hZr.symm)
      obtain ⟨Q, hQ, hQr⟩ := Store.parent_held hr hZ hb.1
      obtain rfl : Q = B := hinj (hLT hQ) hB hQr
      exact (ih ⟨Q, hQ, hBr⟩).tail ⟨Q, hQ, hBr, Or.inr ⟨hst, C, hZ, hCr, hb⟩⟩

section Run

variable {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- The ballots of slot `s` in a pool are assigned to `seats`, and those of signers outside
`Fs` name nodes comparable with `x` in the honest tree. -/
def PoolRun (r : (epbsSystem ep V).Run) (x : Node) (s : Nat)
    (seats Fs : Finset (Fin (Fintype.card V))) (pool : Pool (Fintype.card V) Node) : Prop :=
  ∀ e ∈ pool, e.1.slot = s → e.1.signer ∈ seats ∧ (e.1.signer ∉ Fs → NodesComparable r x e.1.target)

theorem poolRun_iff {x : Node} {s : Nat} {seats Fs : Finset (Fin (Fintype.card V))}
    {pool : Pool (Fintype.card V) Node} : PoolRun r x s seats Fs pool ↔
      ∀ e ∈ pool, e.1.slot = s → e.1.signer ∈ seats ∧
        (e.1.signer ∉ Fs → NodesComparable r x e.1.target) := Iff.rfl

theorem PoolRun.mono {x : Node} {s : Nat} {seats Fs : Finset (Fin (Fintype.card V))}
    {pool pool' : Pool (Fintype.card V) Node} (h : PoolRun r x s seats Fs pool')
    (hsub : ∀ e ∈ pool, e ∈ pool') : PoolRun r x s seats Fs pool :=
  fun e he => h e (hsub e he)

/-- **The run-level pool condition in a call's frame.** At a node whose store lies in the honest
tree and holds `x`'s beacon above its finalized tip, honest pool ballots comparable with `x` in
the honest tree are comparable with it in the node's erased frame. -/
theorem poolOnLine_of_run {L : Family.Local ep (Model.pubOf r.1)}
    (hr : L.node.fg.Reachable (epbsAC (Family.params L)).genesisPayload)
    (hHon : L.node.fg.tree ⊆ HonestBlocks r)
    (hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r))
    {x : Node} {X : Beacon (Fintype.card V)} (hX : X ∈ L.node.fg.tree) (hXr : X.root = x.root)
    (hFX : L.node.fg.Anc L.node.fg.F X) {s : Nat} {seats Fs : Finset (Fin (Fintype.card V))}
    {pool : Pool (Fintype.card V) Node} (hP : PoolRun r x s seats Fs pool) :
    AC.PoolOnLine (eraseFrame (Goldilocks.Node.frame L.node)) x s seats Fs pool := by
  refine AC.poolOnLine_iff.mpr fun e he hs => ⟨(hP e he hs).1, fun hF hB => ?_⟩
  obtain ⟨_, ⟨B, ⟨hB, hFB⟩, rfl⟩, hBr⟩ := hB
  rcases nodesComparable_iff.mp ((hP e he hs).2 hF) with ⟨B₀, -, h⟩ | ⟨B₀, -, h⟩
  · exact Or.inl (extends_erase_of_local hr (localExtends_of_extends hr hHon hinj h ⟨B, hB, hBr⟩)
      hX hXr hFX)
  · exact Or.inr (extends_erase_of_local hr (localExtends_of_extends hr hHon hinj h ⟨X, hX, hXr⟩)
      hB hBr hFB)

/-- Ancestry in a larger tree, down to a block of a reachable store, is store ancestry. -/
theorem store_anc_of_anc {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
    {st : Goldilocks.Store P ACP} (hr : st.Reachable acp₀) {T : Set (Goldilocks.NodeBlock P ACP)}
    (hsub : st.tree ⊆ T) (hinj : Set.InjOn Goldilocks.Block.root T)
    {A Y : Goldilocks.NodeBlock P ACP} (h : Goldilocks.Anc T A Y)
    (hY : Y ∈ st.tree) : st.Anc A Y := by
  induction h with
  | refl => exact .refl
  | @tail Z Y _ he ih =>
    obtain ⟨hZ, hYT, hp⟩ := he
    obtain ⟨Q, hQ, hQr⟩ := Store.parent_held hr hY hp
    obtain rfl : Q = Z := hinj (hsub hQ) hZ hQr
    exact (ih hQ).tail ⟨hQ, hY, hp⟩

/-- The window invariant of the confirmation: the store holds `x`'s beacon, and when the store
is honest, the slot-`s` pool is on `x`'s line and `x`'s beacon is above the finalized tip, the
confirmation is a store path above `x`. -/
def LatestWin (r : (epbsSystem ep V).Run) (x : Node) (s : Nat)
    (seats Fs : Finset (Fin (Fintype.card V))) (L : Family.Local ep (Model.pubOf r.1)) : Prop :=
  (∃ X ∈ L.node.fg.tree, X.root = x.root) ∧
    (L.node.fg.tree ⊆ HonestBlocks r → PoolRun r x s seats Fs L.node.ac.heads →
      (∃ X ∈ L.node.fg.tree, X.root = x.root ∧ L.node.fg.Anc L.node.fg.F X) →
        LocalExtends L x L.node.ac.latestConfirmed)

/-- `LatestWin` reads only the node. -/
theorem LatestWin.congr {x : Node} {s : Nat} {seats Fs : Finset (Fin (Fintype.card V))}
    {L U : Family.Local ep (Model.pubOf r.1)} (h : LatestWin r x s seats Fs L)
    (hn : U.node = L.node) : LatestWin r x s seats Fs U := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨hn ▸ h1, fun hH hP hF => ?_⟩
  rw [hn] at hH hP hF
  rw [hn]
  exact LocalExtends.congr (L := L) (by rw [hn]) (h2 hH hP hF)

/-- The window invariant of the lock: a fact `R` about the AC state (for a FULL candidate, its
payload held), the store holds `x`'s beacon, and when the store lies in `T` with `x`'s beacon
above the finalized tip, a fast lock of slot `s`, unexpired at `s`, is a store path above `x`. -/
def LockWin (r : (epbsSystem ep V).Run) (x : Node) (s : Nat) (T : Set (Beacon (Fintype.card V)))
    (R : State (Fintype.card V) → Prop) (L : Family.Local ep (Model.pubOf r.1)) : Prop :=
  R L.node.ac ∧ (∃ X ∈ L.node.fg.tree, X.root = x.root) ∧
    (L.node.fg.tree ⊆ T → (∃ X ∈ L.node.fg.tree, X.root = x.root ∧ L.node.fg.Anc L.node.fg.F X) →
      ∃ l ∈ L.node.ac.locks, l.fast = true ∧ l.slot = s ∧ s ≤ l.expiry ∧ LocalExtends L x l.target)

theorem LockWin.congr {x : Node} {s : Nat} {T : Set (Beacon (Fintype.card V))}
    {R : State (Fintype.card V) → Prop} {L U : Family.Local ep (Model.pubOf r.1)}
    (h : LockWin r x s T R L) (hn : U.node = L.node) : LockWin r x s T R U := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨hn ▸ h0, hn ▸ h1, fun hT hF => ?_⟩
  rw [hn] at hT hF
  obtain ⟨l, hl, hrest⟩ := h2 hT hF
  rw [hn]
  exact ⟨l, hl, hrest.1, hrest.2.1, hrest.2.2.1, LocalExtends.congr (by rw [hn]) hrest.2.2.2⟩

end Run

end Consensus.EpbsGoldilocks

end
