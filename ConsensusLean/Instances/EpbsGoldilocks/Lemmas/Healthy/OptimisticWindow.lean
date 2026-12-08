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

/-- One AC call of a node keeps the confirmation a store path above `x`. -/
theorem latest_acCall
    (hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r))
    {x : Node} {s : Nat} {seats Fs : Finset (Fin (Fintype.card V))}
    {L : Family.Local ep (Model.pubOf r.1)}
    (hr : L.node.fg.Reachable (epbsAC (Family.params L)).genesisPayload)
    (hseats : seats.card = (Family.params L).committeeSize)
    (hFault : 4 * (seats ∩ Fs).card < 3 * seats.card)
    (hHon : L.node.fg.tree ⊆ HonestBlocks r) {X : Beacon (Fintype.card V)}
    (hX : X ∈ L.node.fg.tree) (hXr : X.root = x.root) (hFX : L.node.fg.Anc L.node.fg.F X)
    (hlat : LocalExtends L x L.node.ac.latestConfirmed) {τ : Time}
    (hslot : (Family.params L).slot τ = s)
    (hτ : τ ≠ (Family.params L).ts ((Family.params L).slot τ) + 2 * (Family.params L).Δ)
    (c : (epbsAC (Family.params L)).Call)
    (hP : PoolRun r x s seats Fs (Goldilocks.Node.acCall L.key L.node τ c).1.ac.heads) :
    LocalExtends {L with node := (Goldilocks.Node.acCall L.key L.node τ c).1} x
      (Goldilocks.Node.acCall L.key L.node τ c).1.ac.latestConfirmed := by
  have hΦ := extends_erase_of_local hr hlat hX hXr hFX
  have hpool := poolOnLine_of_run hr hHon hinj hX hXr hFX hP
  rw [← hslot] at hpool
  exact LocalExtends.of_erase (AC.step_latest_onLine (Ψ := Goldilocks.Node.frame L.node)
    (AC.erase_injOn hr) hΦ seats Fs hseats hFault L.key hτ c hpool)

/-- `LatestWin` reads only the node. -/
theorem LatestWin.congr {x : Node} {s : Nat} {seats Fs : Finset (Fin (Fintype.card V))}
    {L U : Family.Local ep (Model.pubOf r.1)} (h : LatestWin r x s seats Fs L)
    (hn : U.node = L.node) : LatestWin r x s seats Fs U := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨hn ▸ h1, fun hH hP hF => ?_⟩
  rw [hn] at hH hP hF
  rw [hn]
  exact LocalExtends.congr (L := L) (by rw [hn]) (h2 hH hP hF)

/-- **The confirmation window is carried by every engine step** at times of slot `s` before the
regular confirmation, with the committee fault bound. -/
theorem latestWin_step
    (hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r))
    (x : Node) (s : Nat) (seats Fs : Finset (Fin (Fintype.card V)))
    (hseats : ∀ L : Family.Local ep (Model.pubOf r.1), seats.card = (Family.params L).committeeSize)
    (hFault : 4 * (seats ∩ Fs).card < 3 * seats.card) (ok : Wire.Object (Fintype.card V) → Prop) :
    Family.NodeStepOn ok (fun τ => ∀ L : Family.Local ep (Model.pubOf r.1),
      (Family.params L).slot τ = s ∧
        τ ≠ (Family.params L).ts ((Family.params L).slot τ) + 2 * (Family.params L).Δ)
      (LatestWin r x s seats Fs) := by
  have hacc : ∀ (L : Family.Local ep (Model.pubOf r.1)) (τ : Time)
      (c : (epbsAC (Family.params L)).Call), c ≠ .restart → AC.NodeChain L.node →
      LatestWin r x s seats Fs L → ((Family.params L).slot τ = s ∧
        τ ≠ (Family.params L).ts ((Family.params L).slot τ) + 2 * (Family.params L).Δ) →
      LatestWin r x s seats Fs {L with node := (Goldilocks.Node.acCall L.key L.node τ c).1} := by
    intro L τ c hc hn hq hg
    obtain ⟨hr, hb, -, -⟩ := AC.nodeChain_iff.mp hn
    refine ⟨hq.1, fun hH hP hF => ?_⟩
    have hsub := (Compat.lockStep_iff.mp (Compat.lockStep_step (t := τ) (AC.erase_anchored hb) rfl
      L.node.ac L.key c hc)).1
    obtain ⟨X, hX, hXr, hFX⟩ := hF
    exact latest_acCall hinj hr (hseats L) hFault hH hX hXr hFX
      (hq.2 hH (hP.mono fun e he => hsub he) ⟨X, hX, hXr, hFX⟩) hg.1 hg.2 c hP
  refine ⟨fun L U _ _ hq _ hn => hq.congr hn, ?_, ?_, ?_, ?_, ?_⟩
  · rintro L U _ _ hq _ hf ⟨tal, dec, rcp, inp, blk, ha⟩
    obtain ⟨h1, h2⟩ := hq
    refine ⟨hf ▸ h1, fun hH hP hF => ?_⟩
    rw [hf] at hH hF
    have hP' : PoolRun r x s seats Fs L.node.ac.heads := by rw [ha] at hP; exact hP
    have := h2 hH hP' hF
    rw [ha]
    exact LocalExtends.congr hf this
  · intro L m hn _ hq hG _
    exact (hacc L L.time (.message m) nofun hn hq (hG L)).congr rfl
  · intro L B hn _ hq hG hbind
    obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp hn
    unfold Goldilocks.Node.onBlock
    split
    · exact hq
    split
    · exact hq
    rename_i fg' hfg
    have hT : fg'.tree = insert B L.node.fg.tree :=
      (Goldilocks.Store.tree_grows _ _ _ L.node.fg hr).1 B fg' hfg
    have hFF := (Goldilocks.Store.finalized_monotone _ _ L.node.fg).1 B fg' hfg
    let M : Family.Local ep (Model.pubOf r.1) := {L with node := {L.node with fg := fg'}}
    have hnM : AC.NodeChain M.node := AC.nodeChain_fgBlock hn hfg hbind
    have hr' := (AC.nodeChain_iff.mp hnM).1
    have hsubT : L.node.fg.tree ⊆ fg'.tree := by rw [hT]; exact Set.subset_insert _ _
    have hinj' := (Goldilocks.Store.accepted_tree _ _ _ fg' hr').2.1.1
    have hM : LatestWin r x s seats Fs M := by
      obtain ⟨⟨X, hX, hXr⟩, h2⟩ := hq
      refine ⟨⟨X, hsubT hX, hXr⟩, fun hH hP hF => ?_⟩
      obtain ⟨X', hX', hX'r, hFX'⟩ := hF
      obtain rfl : X' = X := hinj' hX' (hsubT hX) (hX'r.trans hXr.symm)
      have hFX : L.node.fg.Anc L.node.fg.F X' :=
        store_anc_of_anc hr hsubT hinj' (hFF.trans hFX') hX
      exact LocalExtends.mono (L := L) (U := M) hsubT
        (h2 (fun _ h => hH (hsubT h)) hP ⟨X', hX, hX'r, hFX⟩)
    exact (hacc M L.time (.block B) nofun hnM hM (hG M)).congr rfl
  · intro L a hn _ hq _
    obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp hn
    have hT := (Goldilocks.Store.tree_grows _ _ _ L.node.fg hr).2 a
    have hF := (Goldilocks.Store.finalized_monotone _ _ L.node.fg).2 a
    obtain ⟨h1, h2⟩ := hq
    refine ⟨by change ∃ X ∈ (L.node.fg.onAttestation a).tree, _; rw [hT]; exact h1,
      fun hH hP hF' => ?_⟩
    change (L.node.fg.onAttestation a).tree ⊆ _ at hH
    change ∃ X ∈ (L.node.fg.onAttestation a).tree, X.root = x.root ∧
      Goldilocks.Anc (L.node.fg.onAttestation a).tree (L.node.fg.onAttestation a).F X at hF'
    rw [hT, hF] at hF'
    rw [hT] at hH
    have := h2 hH hP hF'
    rw [localExtends_iff] at this ⊢
    change Extends ⟨(L.node.fg.onAttestation a).tree, (L.node.fg.onAttestation a).F, ∅⟩ x _
    rw [hT, hF]
    exact this
  · intro L t hn _ hq hG
    exact hacc L t .tick nofun hn hq (hG L)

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

/-- **The lock window is carried by every engine step** at times of slot `s` before the regular
confirmation, when `R` is carried by every engine step and every reachable store inside `T`
holding `x`'s beacon above its finalized tip has `x` in the domain of its erased frame, for every
AC state growing the envelopes and observations of a node state satisfying `R`. -/
theorem lockWin_step (x : Node) (s : Nat) (T : Set (Beacon (Fintype.card V)))
    (R : State (Fintype.card V) → Prop) (ok : Wire.Object (Fintype.card V) → Prop)
    (hR : Family.NodeStepOn ok (fun τ => ∀ L : Family.Local ep (Model.pubOf r.1),
      (Family.params L).slot τ = s ∧
        τ ≠ (Family.params L).ts ((Family.params L).slot τ) + 2 * (Family.params L).Δ)
      (fun L : Family.Local ep (Model.pubOf r.1) => R L.node.ac))
    (hDom : ∀ (L : Family.Local ep (Model.pubOf r.1))
      (st : Goldilocks.Store (Family.params L).toParams (Header (Fintype.card V))),
      R L.node.ac → st.Reachable (epbsAC (Family.params L)).genesisPayload → st.tree ⊆ T →
      (∃ X ∈ st.tree, X.root = x.root ∧ st.Anc st.F X) →
      ∀ A' : State (Fintype.card V), AC.GrowsPayload L.node.ac A' →
        AC.domain (Family.params L) A' (eraseFrame st.toFrame) (eraseFrame st.toFrame).tree x) :
    Family.NodeStepOn ok (fun τ => ∀ L : Family.Local ep (Model.pubOf r.1),
      (Family.params L).slot τ = s ∧
        τ ≠ (Family.params L).ts ((Family.params L).slot τ) + 2 * (Family.params L).Δ)
      (LockWin r x s T R) := by
  have hacc : ∀ (L : Family.Local ep (Model.pubOf r.1)) (τ : Time)
      (c : (epbsAC (Family.params L)).Call), AC.NodeChain L.node → R L.node.ac →
      (L.node.fg.tree ⊆ T → (∃ X ∈ L.node.fg.tree, X.root = x.root ∧
        L.node.fg.Anc L.node.fg.F X) → ∃ l ∈ L.node.ac.locks, l.fast = true ∧ l.slot = s ∧
          s ≤ l.expiry ∧ LocalExtends L x l.target) →
      ((Family.params L).slot τ = s ∧
        τ ≠ (Family.params L).ts ((Family.params L).slot τ) + 2 * (Family.params L).Δ) →
      let U : Family.Local ep (Model.pubOf r.1) :=
        {L with node := (Goldilocks.Node.acCall L.key L.node τ c).1}
      U.node.fg.tree ⊆ T → (∃ X ∈ U.node.fg.tree, X.root = x.root ∧
        U.node.fg.Anc U.node.fg.F X) → ∃ l ∈ U.node.ac.locks, l.fast = true ∧ l.slot = s ∧
          s ≤ l.expiry ∧ LocalExtends U x l.target := by
    intro L τ c hn hRL hq hg U hT hF
    obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp hn
    obtain ⟨X, hX, hXr, hFX⟩ := hF
    obtain ⟨l, hl, hf, hs, he, hxl⟩ := hq hT ⟨X, hX, hXr, hFX⟩
    have hA : AC.LockAbove (eraseFrame (Goldilocks.Node.frame L.node)) x
        ((Family.params L).slot τ) L.node.ac :=
      AC.lockAbove_iff.mpr
        ⟨l, hl, hf, hg.1 ▸ hs, hg.1 ▸ he, extends_erase_of_local hr hxl hX hXr hFX⟩
    obtain ⟨l', hl', hf', hs', he', hxl'⟩ := AC.lockAbove_iff.mp <|
      AC.step_lockAbove (Ψ := Goldilocks.Node.frame L.node) (AC.erase_finite hr)
        (AC.erase_injOn hr) ⟨eraseBlock X, ⟨X, ⟨hX, hFX⟩, rfl⟩, hXr⟩
        (hDom L L.node.fg hRL hr hT ⟨X, hX, hXr, hFX⟩) hA L.key hg.2 c
    exact ⟨l', hl', hf', hg.1 ▸ hs', hg.1 ▸ he', LocalExtends.of_erase hxl'⟩
  refine ⟨fun L U hn hs hq hk hnn => hq.congr hnn, ?_, ?_, ?_, ?_, ?_⟩
  · rintro L U hn hs hq hk hf ⟨tal, dec, rcp, inp, blk, ha⟩
    obtain ⟨h0, h1, h2⟩ := hq
    refine ⟨hR.keep L U hn hs h0 hk hf ⟨tal, dec, rcp, inp, blk, ha⟩, hf ▸ h1, fun hT hF => ?_⟩
    rw [hf] at hT hF
    obtain ⟨l, hl, hrest⟩ := h2 hT hF
    refine ⟨l, by rw [ha]; exact hl, hrest.1, hrest.2.1, hrest.2.2.1, ?_⟩
    exact LocalExtends.congr hf hrest.2.2.2
  · intro L m hn hs hq hG hc
    exact (show LockWin r x s T R {L with node := (Goldilocks.Node.acCall L.key L.node L.time
      (.message m)).1} from ⟨hR.message L m hn hs hq.1 hG hc, hq.2.1,
        hacc L L.time (.message m) hn hq.1 hq.2.2 (hG L)⟩).congr rfl
  · intro L B hn hs hq hG hbind
    have hR' := hR.block L B hn hs hq.1 hG hbind
    obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp hn
    unfold Goldilocks.Node.onBlock at hR' ⊢
    split
    · exact hq
    next hfut =>
    split
    · exact hq
    next fg' hfg =>
    have hR'' :
        R (Goldilocks.Node.acCall L.key {L.node with fg := fg'} L.time (.block B)).1.ac := by
      simpa only [hfut, hfg, ↓reduceIte] using hR'
    have hT : fg'.tree = insert B L.node.fg.tree :=
      (Goldilocks.Store.tree_grows _ _ _ L.node.fg hr).1 B fg' hfg
    have hFF := (Goldilocks.Store.finalized_monotone _ _ L.node.fg).1 B fg' hfg
    let M : Family.Local ep (Model.pubOf r.1) := {L with node := {L.node with fg := fg'}}
    have hnM : AC.NodeChain M.node := AC.nodeChain_fgBlock hn hfg hbind
    have hr' := (AC.nodeChain_iff.mp hnM).1
    have hsubT : L.node.fg.tree ⊆ fg'.tree := by rw [hT]; exact Set.subset_insert _ _
    have hinj' := (Goldilocks.Store.accepted_tree _ _ _ fg' hr').2.1.1
    obtain ⟨h0, ⟨X, hX, hXr⟩, h2⟩ := hq
    have hM : M.node.fg.tree ⊆ T → (∃ X ∈ M.node.fg.tree, X.root = x.root ∧
        M.node.fg.Anc M.node.fg.F X) → ∃ l ∈ M.node.ac.locks, l.fast = true ∧ l.slot = s ∧
          s ≤ l.expiry ∧ LocalExtends M x l.target := by
      intro hTT hF
      obtain ⟨X', hX', hX'r, hFX'⟩ := hF
      obtain rfl : X' = X := hinj' hX' (hsubT hX) (hX'r.trans hXr.symm)
      have hFX : L.node.fg.Anc L.node.fg.F X' :=
        store_anc_of_anc hr hsubT hinj' (hFF.trans hFX') hX
      obtain ⟨l, hl, hrest⟩ := h2 (fun _ h => hTT (hsubT h)) ⟨X', hX, hX'r, hFX⟩
      exact ⟨l, hl, hrest.1, hrest.2.1, hrest.2.2.1,
        LocalExtends.mono (L := L) (U := M) hsubT hrest.2.2.2⟩
    exact ⟨hR'', ⟨X, by
      change X ∈ fg'.tree; exact hsubT hX, hXr⟩, hacc M L.time (.block B) hnM h0 hM (hG M)⟩
  · intro L a hn hs hq hG
    have hR' := hR.attestation L a hn hs hq.1 hG
    obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp hn
    have hT := (Goldilocks.Store.tree_grows _ _ _ L.node.fg hr).2 a
    have hF := (Goldilocks.Store.finalized_monotone _ _ L.node.fg).2 a
    obtain ⟨h0, h1, h2⟩ := hq
    refine ⟨hR', by change ∃ X ∈ (L.node.fg.onAttestation a).tree, _; rw [hT]; exact h1,
      fun hTT hF' => ?_⟩
    change (L.node.fg.onAttestation a).tree ⊆ _ at hTT
    change ∃ X ∈ (L.node.fg.onAttestation a).tree, X.root = x.root ∧
      Goldilocks.Anc (L.node.fg.onAttestation a).tree (L.node.fg.onAttestation a).F X at hF'
    rw [hT, hF] at hF'
    rw [hT] at hTT
    obtain ⟨l, hl, hrest⟩ := h2 hTT hF'
    refine ⟨l, hl, hrest.1, hrest.2.1, hrest.2.2.1, ?_⟩
    have := hrest.2.2.2
    rw [localExtends_iff] at this ⊢
    change Extends ⟨(L.node.fg.onAttestation a).tree, (L.node.fg.onAttestation a).F, ∅⟩ x _
    rw [hT, hF]
    exact this
  · intro L t hn hs hq hG
    exact ⟨hR.tick L t hn hs hq.1 hG, hq.2.1, hacc L t .tick hn hq.1 hq.2.2 (hG L)⟩

end Run

end Consensus.EpbsGoldilocks

end
