module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Model.Objects

/-! # Fast locks across one event, at node level

`Moved r P0 T L`: every fast lock of the node state `L` is a fast lock of the earlier state `P0`
of the same slot, moved down to a store ancestor, or a new write of a slot whose start is at most
`T`, counted by half of the committee with ballots in `L`'s pool whose targets descend from the
lock's target in `L`'s store. It holds at `P0` and is kept by every node event but a restart, at
calls whose clock is in `[0, T]` (`moved_step`). -/

public section

namespace Consensus.EpbsGoldilocks.Compat

open Goldilocks Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **Refined ancestry is store ancestry.** In the erased frame of a reachable store, a refined
path from a node named by a held block ends at a node named by a held descendant. -/
theorem store_anc_of_extends {sp : Goldilocks.AC.ACParams}
    {st : Goldilocks.Store sp.toParams (Header sp.n)}
    (hr : st.Reachable (epbsAC sp).genesisPayload) {x y : Node}
    (hx : ∃ X ∈ st.tree, X.root = x.root) (h : Extends (eraseFrame st.toFrame) x y) :
    ∃ X ∈ st.tree, X.root = x.root ∧ ∃ Y ∈ st.tree, Y.root = y.root ∧ st.Anc X Y := by
  rcases h.cases_head with rfl | ⟨c, hc, -⟩
  · obtain ⟨X, hX, hXr⟩ := hx
    exact ⟨X, hX, hXr, X, hX, hXr, .refl⟩
  obtain ⟨B, ⟨X₀, hX₀, rfl⟩, hBr, -⟩ := hc
  have hinj := (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.1.1
  have hx' : x = ⟨(eraseBlock X₀).root, x.status⟩ := by
    cases x; simp only [Node.mk.injEq, and_true]; exact hBr.symm
  rw [hx'] at h
  obtain ⟨C, hC, hCr, hAC⟩ := anc_of_extends (AC.erase_injOn hr) ⟨X₀, hX₀, rfl⟩ h
  obtain ⟨C₀, hC₀, rfl, hXC⟩ :=
    anc_of_anc_erase (hinj.mono (fun _ h => h.1 : st.toFrame.tree ⊆ st.tree)) hX₀ hAC
  exact ⟨X₀, hX₀.1, hBr, C₀, hC₀.1, hCr, Goldilocks.Anc.mono (fun _ h => h.1) hXC⟩

/-- **A restart event** keeps the key and resets the node by `Node.restart`. -/
theorem atCut_succ_restart {r : (epbsSystem ep V).Run} {v : V} {j : Nat} {t : Time}
    (he : r.2.events[j]? = some (.restart v t)) :
    (Reads.atCut r v (j + 1)).key = (Reads.atCut r v j).key ∧
      (Reads.atCut r v (j + 1)).node =
        (Goldilocks.Node.restart (r.2.ownKey v) (Reads.atCut r v j).node t).1 := by
  unfold Reads.atCut
  rw [r.2.stateBefore_succ he]
  simp only [Model.Run.step]
  rw [Function.update_self]
  exact ⟨rfl, rfl⟩

/-- Fast locks of `L` moved from `P0` or newly counted, with slot start at most `T`. -/
def Moved (r : (epbsSystem ep V).Run) (P0 : Local ep (Model.pubOf r.1)) (T : Time)
    (L : Local ep (Model.pubOf r.1)) : Prop :=
  ∀ l ∈ L.node.ac.locks, l.fast = true →
    (∃ l₀ ∈ P0.node.ac.locks, l₀.fast = true ∧ l₀.slot = l.slot ∧
      ∃ R ∈ L.node.fg.tree, R.root = l.target.root ∧ ∃ R₀ ∈ L.node.fg.tree,
        R₀.root = l₀.target.root ∧ L.node.fg.Anc R R₀) ∨
    (4 * r.1.ΔAC * l.slot ≤ T ∧ ∃ S : Finset (Fin (Fintype.card V)),
      min (Fintype.card V) ep.headSeats ≤ 2 * S.card ∧
      ∀ k ∈ S, ∃ a : HeadVote (Fintype.card V), ∃ u, a.signer = k ∧ a.slot = l.slot ∧
        (a, u) ∈ L.node.ac.heads ∧ ∃ R ∈ L.node.fg.tree, R.root = l.target.root ∧
          ∃ T' ∈ L.node.fg.tree, T'.root = a.target.root ∧ L.node.fg.Anc R T')

theorem moved_iff {r : (epbsSystem ep V).Run} {P0 : Local ep (Model.pubOf r.1)} {T : Time}
    {L : Local ep (Model.pubOf r.1)} : Moved r P0 T L ↔
    ∀ l ∈ L.node.ac.locks, l.fast = true →
      (∃ l₀ ∈ P0.node.ac.locks, l₀.fast = true ∧ l₀.slot = l.slot ∧
        ∃ R ∈ L.node.fg.tree, R.root = l.target.root ∧ ∃ R₀ ∈ L.node.fg.tree,
          R₀.root = l₀.target.root ∧ L.node.fg.Anc R R₀) ∨
      (4 * r.1.ΔAC * l.slot ≤ T ∧ ∃ S : Finset (Fin (Fintype.card V)),
        min (Fintype.card V) ep.headSeats ≤ 2 * S.card ∧
        ∀ k ∈ S, ∃ a : HeadVote (Fintype.card V), ∃ u, a.signer = k ∧ a.slot = l.slot ∧
          (a, u) ∈ L.node.ac.heads ∧ ∃ R ∈ L.node.fg.tree, R.root = l.target.root ∧
            ∃ T' ∈ L.node.fg.tree, T'.root = a.target.root ∧ L.node.fg.Anc R T') := Iff.rfl

variable {r : (epbsSystem ep V).Run} {P0 : Local ep (Model.pubOf r.1)} {T : Time}

/-- `P0` is moved from itself: each lock stays at its held target. -/
theorem moved_refl (h : AC.NodeChain (sp := params P0) P0.node) : Moved r P0 T P0 := by
  intro l hl hf
  obtain ⟨X, hX, hXr⟩ := (AC.nodeChain_iff.mp h).2.2.1 l hl
  exact Or.inl ⟨l, hl, hf, rfl, X, hX, hXr, X, hX, hXr, .refl⟩

/-- The relation reads the locks, the pool and the store; the store may grow. -/
theorem Moved.grow {L U : Local ep (Model.pubOf r.1)} (h : Moved r P0 T L)
    (hl : U.node.ac.locks = L.node.ac.locks) (hh : L.node.ac.heads ⊆ U.node.ac.heads)
    (ht : L.node.fg.tree ⊆ U.node.fg.tree) : Moved r P0 T U := by
  intro l hlU hf
  rcases h l (hl ▸ hlU) hf with
    ⟨l₀, h₀, hf₀, hs₀, R, hR, hRr, R₀, hR₀, hR₀r, hRR₀⟩ | ⟨hT, S, hc, hS⟩
  · exact Or.inl ⟨l₀, h₀, hf₀, hs₀, R, ht hR, hRr, R₀, ht hR₀, hR₀r, Goldilocks.Anc.mono ht hRR₀⟩
  · refine Or.inr ⟨hT, S, hc, fun k hk => ?_⟩
    obtain ⟨a, u, h1, h2, h3, R, hR, hRr, T', hT', hT'r, hRT⟩ := hS k hk
    exact ⟨a, u, h1, h2, hh h3, R, ht hR, hRr, T', ht hT', hT'r, Goldilocks.Anc.mono ht hRT⟩

/-- **One lock step at a fixed store.** A node change that keeps the store and takes the AC state
through a `LockStep` at a clock in `[0, T]` keeps `Moved`, given the node chain after it. -/
theorem Moved.lockStep {L U : Local ep (Model.pubOf r.1)} (h : Moved r P0 T L)
    (hf : U.node.fg = L.node.fg) {t : Time} (ht : 0 ≤ t ∧ t ≤ T)
    (hs : LockStep (sp := params L) (eraseFrame (Goldilocks.Node.frame L.node)) t L.node.ac
      U.node.ac)
    (hU : AC.NodeChain (sp := params U) U.node) : Moved r P0 T U := by
  obtain ⟨hr, -, hheld, -⟩ := AC.nodeChain_iff.mp hU
  have hinj := (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.1.1
  have hr' : L.node.fg.Reachable (epbsAC (params L)).genesisPayload := hf ▸ hr
  obtain ⟨hh, hstep⟩ := lockStep_iff.mp hs
  intro l hl hfl
  obtain ⟨X, hX, hXr⟩ := hheld l hl
  have hXL : ∃ X ∈ L.node.fg.tree, X.root = l.target.root := ⟨X, hf ▸ hX, hXr⟩
  rcases hstep l hl hfl with ⟨l₁, h₁, hf₁, hs₁, hx₁⟩ | ⟨hslot, S, hc, hS⟩
  · obtain ⟨X, hX, hXr, Y, hY, hYr, hXY⟩ := store_anc_of_extends hr' hXL hx₁
    rcases h l₁ h₁ hf₁ with
      ⟨l₀, h₀, hf₀, hs₀, R, hR, hRr, R₀, hR₀, hR₀r, hRR₀⟩ | ⟨hT, S, hc, hS⟩
    · obtain rfl : R = Y := hinj (hf ▸ hR) (hf ▸ hY) (hRr.trans hYr.symm)
      refine Or.inl ⟨l₀, h₀, hf₀, hs₀.trans hs₁, X, hf ▸ hX, hXr, R₀, hf ▸ hR₀, hR₀r, ?_⟩
      rw [hf]; exact hXY.trans hRR₀
    · refine Or.inr ⟨hs₁ ▸ hT, S, hc, fun k hk => ?_⟩
      obtain ⟨a, u, h1, h2, h3, R, hR, hRr, T', hT', hT'r, hRT⟩ := hS k hk
      obtain rfl : R = Y := hinj (hf ▸ hR) (hf ▸ hY) (hRr.trans hYr.symm)
      refine ⟨a, u, h1, h2.trans hs₁, hh h3, X, hf ▸ hX, hXr, T', hf ▸ hT', hT'r, ?_⟩
      rw [hf]; exact hXY.trans hRT
  · refine Or.inr ⟨?_, S, hc, fun k hk => ?_⟩
    · have hle : (l.slot : Int) ≤ (params L).slot t := by
        rcases hslot with h | h <;> omega
      have := (ProtocolBlocks.ts_le_iff_le_slot (params L) ht.1 l.slot).2 hle
      exact this.trans ht.2
    · obtain ⟨a, u, h1, h2, h3, h4⟩ := hS k hk
      obtain ⟨X, hX, hXr, Y, hY, hYr, hXY⟩ := store_anc_of_extends hr' hXL h4
      refine ⟨a, u, h1, h2, h3, X, hf ▸ hX, hXr, Y, hf ▸ hY, hYr, ?_⟩
      rw [hf]; exact hXY

/-- **`Moved` lifts through node events** whose clocks are in `[0, T]`. -/
theorem moved_step (r : (epbsSystem ep V).Run) (P0 : Local ep (Model.pubOf r.1)) (T : Time)
    (ok : Wire.Object (Model.pubOf r.1).n → Prop) :
    NodeStepOn ok (fun τ => 0 ≤ τ ∧ τ ≤ T) (Moved r P0 T) := by
  have acStep : ∀ (L : Local ep (Model.pubOf r.1)) (t : Time) (c : (epbsAC (params L)).Call),
      c ≠ .restart → AC.NodeChain (sp := params L) L.node → Moved r P0 T L → 0 ≤ t ∧ t ≤ T →
      Moved r P0 T {L with node := (Goldilocks.Node.acCall L.key L.node t c).1} := by
    intro L t c hc hn hq ht
    obtain ⟨-, hb, -, -⟩ := AC.nodeChain_iff.mp hn
    obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp hn
    exact hq.lockStep rfl ht (lockStep_step (AC.erase_anchored hb) rfl L.node.ac L.key c hc)
      (AC.nodeChain_acCall hn _ _ _)
  refine ⟨fun L U _ _ hq _ hn => hq.grow (by rw [hn]) (by rw [hn]) (by rw [hn]),
    fun L U _ _ hq _ hf ⟨tal, dec, rcp, inp, blk, ha⟩ =>
      hq.grow (by rw [ha]) (by rw [ha]) (by rw [hf]),
    fun L m hn _ hq hG _ => acStep L L.time (.message m) nofun hn hq hG,
    fun L B hn _ hq hG hbind => ?_,
    fun L a hn _ hq _ => hq.grow rfl (fun _ h => h)
      (by
        change L.node.fg.tree ⊆ (L.node.fg.onAttestation a).tree
        rw [(Goldilocks.Store.tree_grows _ _ _ L.node.fg (AC.nodeChain_iff.mp hn).1).2 a]),
    fun L t hn _ hq hG => acStep L t .tick nofun hn hq hG⟩
  unfold Goldilocks.Node.onBlock
  split
  · exact hq
  split
  · exact hq
  rename_i fg' hfg
  have hr := (AC.nodeChain_iff.mp hn).1
  have hT : fg'.tree = insert B L.node.fg.tree :=
    (Goldilocks.Store.tree_grows _ _ _ L.node.fg hr).1 B fg' hfg
  let L' : Local ep (Model.pubOf r.1) := {L with node := {L.node with fg := fg'}}
  have hq' : Moved r P0 T L' :=
    hq.grow rfl (fun _ h => h) (by
      change L.node.fg.tree ⊆ fg'.tree
      rw [hT]
      exact Set.subset_insert _ _)
  exact acStep L' L.time (.block B) nofun (AC.nodeChain_fgBlock hn hfg hbind) hq' hG

/-- The pool and the store of `L` contain those of `A`. -/
def Grows {p : Model.Public} (A L : Local ep p) : Prop :=
  A.node.ac.heads ⊆ L.node.ac.heads ∧ A.node.fg.tree ⊆ L.node.fg.tree

theorem grows_iff {p : Model.Public} {A L : Local ep p} :
    Grows A L ↔ A.node.ac.heads ⊆ L.node.ac.heads ∧ A.node.fg.tree ⊆ L.node.fg.tree := Iff.rfl

theorem grows_refl {p : Model.Public} (A : Local ep p) : Grows A A :=
  ⟨fun _ h => h, fun _ h => h⟩

theorem Grows.trans {p : Model.Public} {A B C : Local ep p} (h₁ : Grows A B) (h₂ : Grows B C) :
    Grows A C :=
  ⟨List.Subset.trans h₁.1 h₂.1, h₁.2.trans h₂.2⟩

/-- **The pool and the store only grow** through node events but restarts. -/
theorem grows_step {p : Model.Public} (A : Local ep p) (ok : Wire.Object p.n → Prop)
    (G : Time → Prop) : NodeStepOn ok G (Grows A) := by
  have acStep : ∀ (L : Local ep p) (nd : Goldilocks.NodeState (epbsAC (params L))) (t : Time)
      (c : (epbsAC (params L)).Call), c ≠ .restart → AC.NodeChain (sp := params L) nd →
      Grows A {L with node := nd} →
      Grows A {L with node := (Goldilocks.Node.acCall L.key nd t c).1} := by
    intro L nd t c hc hn hq
    obtain ⟨-, hb, -, -⟩ := AC.nodeChain_iff.mp hn
    have hs := (lockStep_iff.mp (lockStep_step (t := t) (AC.erase_anchored hb) rfl nd.ac L.key
      c hc)).1
    exact ⟨fun e he => hs (hq.1 he), hq.2⟩
  refine ⟨fun L U _ _ hq _ hn => ?_, fun L U _ _ hq _ hf ⟨tal, dec, rcp, inp, blk, ha⟩ => ?_,
    fun L m hn _ hq _ _ => acStep L L.node L.time (.message m) nofun hn hq,
    fun L B hn _ hq _ hbind => ?_, fun L a hn _ hq _ => ⟨hq.1, ?_⟩,
    fun L t hn _ hq _ => acStep L L.node t .tick nofun hn hq⟩
  · rw [grows_iff, hn]; exact hq
  · rw [grows_iff, ha, hf]; exact hq
  · unfold Goldilocks.Node.onBlock
    split
    · exact hq
    split
    · exact hq
    rename_i fg' hfg
    have hr := (AC.nodeChain_iff.mp hn).1
    have hT : fg'.tree = insert B L.node.fg.tree :=
      (Goldilocks.Store.tree_grows _ _ _ L.node.fg hr).1 B fg' hfg
    refine acStep L {L.node with fg := fg'} L.time (.block B) nofun
      (AC.nodeChain_fgBlock hn hfg hbind) ⟨hq.1, ?_⟩
    change A.node.fg.tree ⊆ fg'.tree
    rw [hT]
    exact hq.2.trans (Set.subset_insert _ _)
  · change A.node.fg.tree ⊆ (L.node.fg.onAttestation a).tree
    rw [(Goldilocks.Store.tree_grows _ _ _ L.node.fg (AC.nodeChain_iff.mp hn).1).2 a]
    exact hq.2

end Consensus.EpbsGoldilocks.Compat

end
