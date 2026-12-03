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

/-- How a fast lock new in the event was written, at the event's time `T`: optimistic (before
`ts + 2Δ` of its slot), or regular (at `ts + 2Δ` of the next slot) with a confirmed block `W` at
or above the lock's target in `L`'s store, the participants `P` of the view (covering every
ballot of the slot in `P0`'s pool, each with a ballot of the slot in `L`'s pool), and the
supporters `M ⊆ P` of `W`, a strict majority of `P`, each with a ballot of the slot in `L`'s pool
whose target descends from `W`. -/
def WriteKind (r : (epbsSystem ep V).Run) (P0 : Local ep (Model.pubOf r.1)) (T : Time)
    (L : Local ep (Model.pubOf r.1)) (l : Lock) : Prop :=
  T < 4 * r.1.ΔAC * l.slot + 2 * r.1.ΔAC ∨
  (T = 4 * r.1.ΔAC * (l.slot + 1) + 2 * r.1.ΔAC ∧ ∃ W ∈ L.node.fg.tree,
    (∃ X ∈ L.node.fg.tree, X.root = l.target.root ∧ L.node.fg.Anc X W) ∧
    ∃ P M : Finset (Fin (Fintype.card V)), M ⊆ P ∧ P.card < 2 * M.card ∧
      (∀ e ∈ P0.node.ac.heads, e.1.slot = l.slot → e.1.signer ∈ P) ∧
      (∀ k ∈ P, ∃ c : HeadVote (Fintype.card V), ∃ u, (c, u) ∈ L.node.ac.heads ∧
        c.signer = k ∧ c.slot = l.slot) ∧
      ∀ k ∈ M, ∃ c : HeadVote (Fintype.card V), ∃ u, (c, u) ∈ L.node.ac.heads ∧
        c.signer = k ∧ c.slot = l.slot ∧
        ∃ T' ∈ L.node.fg.tree, T'.root = c.target.root ∧ L.node.fg.Anc W T')

theorem writeKind_iff {r : (epbsSystem ep V).Run} {P0 : Local ep (Model.pubOf r.1)} {T : Time}
    {L : Local ep (Model.pubOf r.1)} {l : Lock} : WriteKind r P0 T L l ↔
    (T < 4 * r.1.ΔAC * l.slot + 2 * r.1.ΔAC ∨
    (T = 4 * r.1.ΔAC * (l.slot + 1) + 2 * r.1.ΔAC ∧ ∃ W ∈ L.node.fg.tree,
      (∃ X ∈ L.node.fg.tree, X.root = l.target.root ∧ L.node.fg.Anc X W) ∧
      ∃ P M : Finset (Fin (Fintype.card V)), M ⊆ P ∧ P.card < 2 * M.card ∧
        (∀ e ∈ P0.node.ac.heads, e.1.slot = l.slot → e.1.signer ∈ P) ∧
        (∀ k ∈ P, ∃ c : HeadVote (Fintype.card V), ∃ u, (c, u) ∈ L.node.ac.heads ∧
          c.signer = k ∧ c.slot = l.slot) ∧
        ∀ k ∈ M, ∃ c : HeadVote (Fintype.card V), ∃ u, (c, u) ∈ L.node.ac.heads ∧
          c.signer = k ∧ c.slot = l.slot ∧
          ∃ T' ∈ L.node.fg.tree, T'.root = c.target.root ∧ L.node.fg.Anc W T')) := Iff.rfl

/-- Fast locks of `L` moved from `P0`, or new writes at the event's time `T`: slot start at most
`T`, counted by half of the committee with ballots in `L`'s pool whose targets descend from the
lock's target in `L`'s store, and written as `WriteKind` says. -/
def Moved (r : (epbsSystem ep V).Run) (P0 : Local ep (Model.pubOf r.1)) (T : Time)
    (L : Local ep (Model.pubOf r.1)) : Prop :=
  ∀ l ∈ L.node.ac.locks, l.fast = true →
    (∃ l₀ ∈ P0.node.ac.locks, l₀.fast = true ∧ l₀.slot = l.slot ∧
      ∃ R ∈ L.node.fg.tree, R.root = l.target.root ∧ ∃ R₀ ∈ L.node.fg.tree,
        R₀.root = l₀.target.root ∧ L.node.fg.Anc R R₀) ∨
    ((4 * r.1.ΔAC * l.slot ≤ T ∧ ∃ S : Finset (Fin (Fintype.card V)),
      min (Fintype.card V) ep.headSeats ≤ 2 * S.card ∧
      ∀ k ∈ S, ∃ a : HeadVote (Fintype.card V), ∃ u, a.signer = k ∧ a.slot = l.slot ∧
        (a, u) ∈ L.node.ac.heads ∧ ∃ R ∈ L.node.fg.tree, R.root = l.target.root ∧
          ∃ T' ∈ L.node.fg.tree, T'.root = a.target.root ∧ L.node.fg.Anc R T') ∧
      WriteKind r P0 T L l)

theorem moved_iff {r : (epbsSystem ep V).Run} {P0 : Local ep (Model.pubOf r.1)} {T : Time}
    {L : Local ep (Model.pubOf r.1)} : Moved r P0 T L ↔
    ∀ l ∈ L.node.ac.locks, l.fast = true →
      (∃ l₀ ∈ P0.node.ac.locks, l₀.fast = true ∧ l₀.slot = l.slot ∧
        ∃ R ∈ L.node.fg.tree, R.root = l.target.root ∧ ∃ R₀ ∈ L.node.fg.tree,
          R₀.root = l₀.target.root ∧ L.node.fg.Anc R R₀) ∨
      ((4 * r.1.ΔAC * l.slot ≤ T ∧ ∃ S : Finset (Fin (Fintype.card V)),
        min (Fintype.card V) ep.headSeats ≤ 2 * S.card ∧
        ∀ k ∈ S, ∃ a : HeadVote (Fintype.card V), ∃ u, a.signer = k ∧ a.slot = l.slot ∧
          (a, u) ∈ L.node.ac.heads ∧ ∃ R ∈ L.node.fg.tree, R.root = l.target.root ∧
            ∃ T' ∈ L.node.fg.tree, T'.root = a.target.root ∧ L.node.fg.Anc R T') ∧
        WriteKind r P0 T L l) := Iff.rfl

variable {r : (epbsSystem ep V).Run} {P0 : Local ep (Model.pubOf r.1)} {T : Time}

/-- A write kind survives pool and store growth and moving the lock down to a store ancestor of
the same slot. -/
theorem WriteKind.mono {L U : Local ep (Model.pubOf r.1)} {l l' : Lock}
    (h : WriteKind r P0 T L l) (hh : L.node.ac.heads ⊆ U.node.ac.heads)
    (ht : L.node.fg.tree ⊆ U.node.fg.tree) (hinj : Set.InjOn Goldilocks.Block.root U.node.fg.tree)
    (hs : l'.slot = l.slot)
    (hX : ∃ X ∈ U.node.fg.tree, X.root = l'.target.root ∧ ∃ Y ∈ U.node.fg.tree,
      Y.root = l.target.root ∧ U.node.fg.Anc X Y) : WriteKind r P0 T U l' := by
  rcases h with h | ⟨hT, W, hW, ⟨X₀, hX₀, hX₀r, hX₀W⟩, P, M, hMP, hc, hcov, hP, hM⟩
  · exact Or.inl (hs ▸ h)
  obtain ⟨X, hX, hXr, Y, hY, hYr, hXY⟩ := hX
  obtain rfl : X₀ = Y := hinj (ht hX₀) hY (hX₀r.trans hYr.symm)
  refine Or.inr ⟨hs ▸ hT, W, ht hW, ⟨X, hX, hXr, hXY.trans (Goldilocks.Anc.mono ht hX₀W)⟩,
    P, M, hMP, hc, fun e he hes => hcov e he (hes.trans hs), fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨c, u, h1, h2, h3⟩ := hP k hk
    exact ⟨c, u, hh h1, h2, h3.trans hs.symm⟩
  · obtain ⟨c, u, h1, h2, h3, T', hT', hT'r, hWT⟩ := hM k hk
    exact ⟨c, u, hh h1, h2, h3.trans hs.symm, T', ht hT', hT'r, Goldilocks.Anc.mono ht hWT⟩

/-- A write kind survives pool and store growth. -/
theorem WriteKind.grow {L U : Local ep (Model.pubOf r.1)} {l : Lock}
    (h : WriteKind r P0 T L l) (hh : L.node.ac.heads ⊆ U.node.ac.heads)
    (ht : L.node.fg.tree ⊆ U.node.fg.tree) : WriteKind r P0 T U l := by
  rcases h with h | ⟨hT, W, hW, ⟨X₀, hX₀, hX₀r, hX₀W⟩, P, M, hMP, hc, hcov, hP, hM⟩
  · exact Or.inl h
  refine Or.inr ⟨hT, W, ht hW, ⟨X₀, ht hX₀, hX₀r, Goldilocks.Anc.mono ht hX₀W⟩,
    P, M, hMP, hc, hcov, fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨c, u, h1, h2, h3⟩ := hP k hk
    exact ⟨c, u, hh h1, h2, h3⟩
  · obtain ⟨c, u, h1, h2, h3, T', hT', hT'r, hWT⟩ := hM k hk
    exact ⟨c, u, hh h1, h2, h3, T', ht hT', hT'r, Goldilocks.Anc.mono ht hWT⟩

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
    ⟨l₀, h₀, hf₀, hs₀, R, hR, hRr, R₀, hR₀, hR₀r, hRR₀⟩ | ⟨⟨hT, S, hc, hS⟩, hk⟩
  · exact Or.inl ⟨l₀, h₀, hf₀, hs₀, R, ht hR, hRr, R₀, ht hR₀, hR₀r, Goldilocks.Anc.mono ht hRR₀⟩
  · refine Or.inr ⟨⟨hT, S, hc, fun k hk => ?_⟩, ?_⟩
    · obtain ⟨a, u, h1, h2, h3, R, hR, hRr, T', hT', hT'r, hRT⟩ := hS k hk
      exact ⟨a, u, h1, h2, hh h3, R, ht hR, hRr, T', ht hT', hT'r, Goldilocks.Anc.mono ht hRT⟩
    · exact hk.grow hh ht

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

set_option linter.unusedSectionVars false in
/-- The AC clock arithmetic of the run: slot starts are multiples of `4ΔAC`. -/
private theorem ts_eq (L : Local ep (Model.pubOf r.1)) (x : Int) :
    (params L).ts x = 4 * r.1.ΔAC * x := rfl

/-- **One lock step at a fixed store.** A node change that keeps the store and takes the AC state
through a `LockStep` at the event's time `T ≥ 0` keeps `Moved`, given the node chain after it and
`P0`'s pool in `L`'s. -/
theorem Moved.lockStep {L U : Local ep (Model.pubOf r.1)} (h : Moved r P0 T L)
    (hf : U.node.fg = L.node.fg) (hT0 : 0 ≤ T)
    (hs : LockStep (sp := params L) (eraseFrame (Goldilocks.Node.frame L.node)) T L.node.ac
      U.node.ac)
    (hP0 : P0.node.ac.heads ⊆ L.node.ac.heads)
    (hU : AC.NodeChain (sp := params U) U.node) : Moved r P0 T U := by
  obtain ⟨hr, -, hheld, -⟩ := AC.nodeChain_iff.mp hU
  have hinj := (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.1.1
  have hr' : L.node.fg.Reachable (epbsAC (params L)).genesisPayload := hf ▸ hr
  have hinjL : Set.InjOn Goldilocks.Block.root L.node.fg.tree := hf ▸ hinj
  obtain ⟨hh, hstep⟩ := lockStep_iff.mp hs
  have htU : L.node.fg.tree ⊆ U.node.fg.tree := by rw [hf]
  intro l hl hfl
  obtain ⟨X, hX, hXr⟩ := hheld l hl
  have hXL : ∃ X ∈ L.node.fg.tree, X.root = l.target.root := ⟨X, hf ▸ hX, hXr⟩
  rcases hstep l hl hfl with ⟨l₁, h₁, hf₁, hs₁, hx₁⟩ | hw
  · obtain ⟨X, hX, hXr, Y, hY, hYr, hXY⟩ := store_anc_of_extends hr' hXL hx₁
    rcases h l₁ h₁ hf₁ with
      ⟨l₀, h₀, hf₀, hs₀, R, hR, hRr, R₀, hR₀, hR₀r, hRR₀⟩ | ⟨⟨hT, S, hc, hS⟩, hk⟩
    · obtain rfl : R = Y := hinjL hR hY (hRr.trans hYr.symm)
      refine Or.inl ⟨l₀, h₀, hf₀, hs₀.trans hs₁, X, hf ▸ hX, hXr, R₀, hf ▸ hR₀, hR₀r, ?_⟩
      rw [hf]; exact hXY.trans hRR₀
    · refine Or.inr ⟨⟨hs₁ ▸ hT, S, hc, fun k hk => ?_⟩,
        hk.mono hh htU hinj hs₁.symm ⟨X, htU hX, hXr, Y, htU hY, hYr, by rw [hf]; exact hXY⟩⟩
      obtain ⟨a, u, h1, h2, h3, R, hR, hRr, T', hT', hT'r, hRT⟩ := hS k hk
      obtain rfl : R = Y := hinjL hR hY (hRr.trans hYr.symm)
      refine ⟨a, u, h1, h2.trans hs₁, hh h3, X, hf ▸ hX, hXr, T', hf ▸ hT', hT'r, ?_⟩
      rw [hf]; exact hXY.trans hRT
  · obtain ⟨⟨S, hc, hS⟩, hkind⟩ := newWrite_iff.mp hw
    have hle : (l.slot : Int) ≤ (params L).slot T := by
      rcases hkind with ⟨h1, -⟩ | ⟨-, h1, -⟩ <;> omega
    have hslotT := (ProtocolBlocks.ts_le_iff_le_slot (params L) hT0 l.slot).2 hle
    rw [ts_eq] at hslotT
    refine Or.inr ⟨⟨hslotT, S, hc, fun k hk => ?_⟩, ?_⟩
    · obtain ⟨a, u, h1, h2, h3, h4⟩ := hS k hk
      obtain ⟨X, hX, hXr, Y, hY, hYr, hXY⟩ := store_anc_of_extends hr' hXL h4
      refine ⟨a, u, h1, h2, h3, X, hf ▸ hX, hXr, Y, hf ▸ hY, hYr, ?_⟩
      rw [hf]; exact hXY
    · rcases hkind with ⟨h1, h2⟩ | ⟨h1, h2, W, hW, P, M, hMP, hc', hcov, hP, hM⟩
      · left
        rw [ts_eq, ← h1] at h2
        exact h2
      · obtain ⟨X, hX, hXr, Y, hY, hYr, hXY⟩ := store_anc_of_extends hr' hXL hW
        refine Or.inr ⟨?_, Y, htU hY, ⟨X, htU hX, hXr, by rw [hf]; exact hXY⟩, P, M, hMP, hc',
          fun e he hes => hcov e (hP0 he) hes, fun k hk => ?_, fun k hk => ?_⟩
        · have hΔ : (params L).Δ = r.1.ΔAC := rfl
          rw [h1, ts_eq, ← h2, hΔ]
          push_cast
          ring
        · exact hP k hk
        · obtain ⟨c, u, h3, h4, h5, h6⟩ := hM k hk
          obtain ⟨Y', hY', hY'r, T', hT', hT'r, hYT⟩ := store_anc_of_extends hr' ⟨Y, hY, hYr⟩ h6
          obtain rfl : Y' = Y := hinjL hY' hY (hY'r.trans hYr.symm)
          refine ⟨c, u, h3, h4, h5, T', htU hT', hT'r, ?_⟩
          rw [hf]; exact hYT

/-- The pool entries of `L` not in `P0`'s are stamped `T`. -/
def Stamp {p : Model.Public} (P0 : Local ep p) (T : Time) (L : Local ep p) : Prop :=
  ∀ e ∈ L.node.ac.heads, e ∈ P0.node.ac.heads ∨ e.2 = T

theorem stamp_iff {p : Model.Public} {P0 L : Local ep p} {T : Time} :
    Stamp P0 T L ↔ ∀ e ∈ L.node.ac.heads, e ∈ P0.node.ac.heads ∨ e.2 = T := Iff.rfl

/-- **`Moved`, with `P0`'s pool and store kept, and new pool entries stamped `T`**, lifts through
node events whose calls are at the event's time `T ≥ 0`. -/
theorem moved_step (r : (epbsSystem ep V).Run) (P0 : Local ep (Model.pubOf r.1)) {T : Time}
    (hT0 : 0 ≤ T) (ok : Wire.Object (Model.pubOf r.1).n → Prop) :
    NodeStepOn ok (fun τ => τ = T)
      (fun L => Moved r P0 T L ∧ Grows P0 L ∧ Stamp P0 T L) := by
  have HG := grows_step P0 ok (fun τ => τ = T)
  have acStep : ∀ (L : Local ep (Model.pubOf r.1)) (nd : Goldilocks.NodeState (epbsAC (params L)))
      (c : (epbsAC (params L)).Call), c ≠ .restart → AC.NodeChain (sp := params L) nd →
      Moved r P0 T {L with node := nd} → Grows P0 {L with node := nd} →
      Stamp P0 T {L with node := nd} →
      Moved r P0 T {L with node := (Goldilocks.Node.acCall L.key nd T c).1} ∧
        Stamp P0 T {L with node := (Goldilocks.Node.acCall L.key nd T c).1} := by
    intro L nd c hc hn hq hg hst
    obtain ⟨-, hb, -, -⟩ := AC.nodeChain_iff.mp hn
    refine ⟨Moved.lockStep (L := {L with node := nd}) hq rfl hT0
      (lockStep_step (AC.erase_anchored hb) rfl nd.ac L.key c hc) hg.1
      (AC.nodeChain_acCall hn _ _ _), fun e he => ?_⟩
    rcases step_heads_stamp (t := T) nd.ac (Goldilocks.Node.frame nd) L.key c hc e he with h | h
    · exact hst e h
    · exact Or.inr h
  refine ⟨fun L U hc hs hq hk hn => ⟨hq.1.grow (by rw [hn]) (by rw [hn]) (by rw [hn]),
      HG.frame L U hc hs hq.2.1 hk hn, by rw [stamp_iff, hn]; exact hq.2.2⟩,
    fun L U hc hs hq hk hf hac => ?_,
    fun L m hn hs hq hG hm => ?_,
    fun L B hn hs hq hG hbind => ?_,
    fun L a hn hs hq hG => ?_,
    fun L t hn hs hq hG => ?_⟩
  · obtain ⟨tal, dec, rcp, inp, blk, ha⟩ := hac
    exact ⟨hq.1.grow (by rw [ha]) (by rw [ha]) (by rw [hf]),
      HG.keep L U hc hs hq.2.1 hk hf ⟨tal, dec, rcp, inp, blk, ha⟩,
      by rw [stamp_iff, ha]; exact hq.2.2⟩
  · subst hG
    obtain ⟨h1, h2⟩ := acStep L L.node (.message m) nofun hn hq.1 hq.2.1 hq.2.2
    exact ⟨h1, HG.message L m hn hs hq.2.1 rfl hm, h2⟩
  · subst hG
    have hg := HG.block L B hn hs hq.2.1 rfl hbind
    revert hg
    unfold Goldilocks.Node.onBlock
    split
    · exact fun hg => ⟨hq.1, hg, hq.2.2⟩
    split
    · exact fun hg => ⟨hq.1, hg, hq.2.2⟩
    rename_i fg' hfg
    intro hg
    have hr := (AC.nodeChain_iff.mp hn).1
    have hT : fg'.tree = insert B L.node.fg.tree :=
      (Goldilocks.Store.tree_grows _ _ _ L.node.fg hr).1 B fg' hfg
    let L' : Local ep (Model.pubOf r.1) := {L with node := {L.node with fg := fg'}}
    have hsub : L.node.fg.tree ⊆ L'.node.fg.tree := by
      change L.node.fg.tree ⊆ fg'.tree
      rw [hT]
      exact Set.subset_insert _ _
    obtain ⟨h1, h2⟩ := acStep L {L.node with fg := fg'} (.block B) nofun
      (AC.nodeChain_fgBlock hn hfg hbind) (hq.1.grow rfl (fun _ h => h) hsub)
      ⟨hq.2.1.1, hq.2.1.2.trans hsub⟩ hq.2.2
    exact ⟨h1, hg, h2⟩
  · have hsub : L.node.fg.tree ⊆ (Goldilocks.Node.onAttestation L.node a).1.fg.tree := by
      change L.node.fg.tree ⊆ (L.node.fg.onAttestation a).tree
      rw [(Goldilocks.Store.tree_grows _ _ _ L.node.fg (AC.nodeChain_iff.mp hn).1).2 a]
    exact ⟨hq.1.grow rfl (fun _ h => h) hsub, HG.attestation L a hn hs hq.2.1 hG, hq.2.2⟩
  · subst hG
    obtain ⟨h1, h2⟩ := acStep L L.node .tick nofun hn hq.1 hq.2.1 hq.2.2
    exact ⟨h1, HG.tick L _ hn hs hq.2.1 rfl, h2⟩

end Consensus.EpbsGoldilocks.Compat

end
