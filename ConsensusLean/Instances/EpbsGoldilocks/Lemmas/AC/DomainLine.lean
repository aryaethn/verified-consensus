module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain

/-! # The walk domain on the line below a node

`AC.domain sp A Φ S` holds at every node `y` below a node `x` once the beacons on `x`'s line are
viable in `S`, each FULL node on the line has a ready payload in `A` (a held binding envelope and
its sample), and a refined `x` itself is a viable head or has a viable child binding its status.
A refined node strictly below `x` gets its child from the line (`domain_on_line`). The lemma is
parametric in the walk's state, frame and domain set, so the proposer walk (`S = Φ.tree`, the
proposal read) and a voter walk (its restricted `S` and freeze) both instantiate it. -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n}

/-- **The domain on the line below `x`.** In a frame with injective roots, let every beacon whose
PENDING node is below `x` be in `Φ.viableTree S`, every beacon whose FULL node is below `x` have a
ready payload in `A`, and, for a refined `x`, its beacon be a viable head or have a viable child
binding `x`'s status. Then every node below `x` is in `domain sp A Φ S`. -/
theorem domain_on_line (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    {S : Set (Beacon sp.n)} {x : Node} (hx : ∃ B ∈ Φ.tree, B.root = x.root)
    (hViable : ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .pending⟩ x → B ∈ Φ.viableTree S)
    (hReady : ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ x → ReadyPayload B A.holds A.sampled id)
    (hTop : x.status ≠ .pending → ∀ B ∈ Φ.tree, B.root = x.root →
      B ∈ Φ.viableHeads ∨ ∃ C ∈ Φ.viableTree S, ChildBinds B C x.status) :
    ∀ y, Extends Φ y x → domain sp A Φ S y := by
  intro y hy
  obtain ⟨B, hB, hBr⟩ := root_of_extends_left hx hy
  have hye : y = ⟨B.root, y.status⟩ := by rw [hBr]
  -- the beacon's PENDING node is below `x`
  have hpend : Extends Φ ⟨B.root, .pending⟩ x := by
    by_cases hs : y.status = .pending
    · rw [hye, hs] at hy; exact hy
    · exact Relation.ReflTransGen.head ⟨B, hB, rfl, Or.inl ⟨rfl, hBr.symm, hs⟩⟩ hy
  refine ⟨B, hViable B hB hpend, hBr, ?_⟩
  by_cases hs : y.status = .pending
  · exact Or.inl hs
  refine Or.inr ⟨fun hf => hReady B hB (by rw [hye, hf] at hy; exact hy), ?_⟩
  rcases hy.cases_head with he | ⟨w, hw, hwx⟩
  · -- `y = x`
    have := hTop (he ▸ hs) B hB (hBr.trans (congrArg Node.root he))
    rwa [← he] at this
  · -- the first edge out of a refined node is a child edge
    obtain ⟨B', hB', hB'r, hsplit | ⟨hwp, C, hC, hCw, hbind⟩⟩ := hw
    · exact absurd hsplit.1 hs
    obtain rfl : B' = B := hRoot hB' hB (hB'r.trans hBr.symm)
    have hCx : Extends Φ ⟨C.root, .pending⟩ x := by
      have : w = ⟨C.root, .pending⟩ := by
        calc w = ⟨w.root, w.status⟩ := rfl
          _ = _ := by rw [hCw, hwp]
      rw [← this]; exact hwx
    exact Or.inr ⟨C, hViable C hC hCx, hbind⟩

/-- **Viability on the line from a viable top.** In a frame whose blocks all extend `Φ.F`, with `x`
of beacon `bx ∈ Φ.viableTree Φ.tree`, every beacon whose PENDING node is below `x` is in
`Φ.viableTree Φ.tree` (it is an ancestor of `bx`, and so below the same viable head). -/
theorem viable_on_line (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (hRooted : ∀ B ∈ Φ.tree, Φ.Anc Φ.F B) {x : Node} {bx : Beacon sp.n}
    (hbx : bx ∈ Φ.viableTree Φ.tree) (hxb : x.root = bx.root) :
    ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .pending⟩ x → B ∈ Φ.viableTree Φ.tree := by
  intro B hB hBx
  obtain ⟨C, hC, hCr, hBC⟩ := anc_of_extends hRoot hB hBx
  obtain rfl : C = bx := hRoot hC hbx.1 (hCr.trans hxb)
  obtain ⟨-, -, W, hW, hWv, hCW⟩ := hbx
  exact ⟨hB, hRooted B hB, W, hW, hWv, hBC.trans hCW⟩

/-- **The domain on the line below `x`, over the whole tree** (the proposer walk's
`AC.domain sp A Φ Φ.tree`): `domain_on_line` with the line's viability from a viable top beacon. -/
theorem domain_on_line_tree (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (hRooted : ∀ B ∈ Φ.tree, Φ.Anc Φ.F B) {x : Node} {bx : Beacon sp.n}
    (hbx : bx ∈ Φ.viableTree Φ.tree) (hxb : x.root = bx.root)
    (hReady : ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ x → ReadyPayload B A.holds A.sampled id)
    (hTop : x.status ≠ .pending →
      bx ∈ Φ.viableHeads ∨ ∃ C ∈ Φ.viableTree Φ.tree, ChildBinds bx C x.status) :
    ∀ y, Extends Φ y x → domain sp A Φ Φ.tree y :=
  domain_on_line hRoot ⟨bx, hbx.1, hxb.symm⟩ (viable_on_line hRoot hRooted hbx hxb) hReady
    (fun hs B hB hBr => by
      obtain rfl : B = bx := hRoot hB hbx.1 (hBr.trans hxb)
      exact hTop hs)

/-- **The domain on the line below a node already in the domain.** If `x` itself is in
`domain sp A Φ Φ.tree` (for instance a live lock target, or the anchor, which is one), its beacon
is viable and a refined `x` is resolved there, so only the ready payloads of the FULL nodes on the
line are needed for every node below `x`. -/
theorem domain_on_line_of_endpoint (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (hRooted : ∀ B ∈ Φ.tree, Φ.Anc Φ.F B) {x : Node} (hx : domain sp A Φ Φ.tree x)
    (hReady : ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ x → ReadyPayload B A.holds A.sampled id) :
    ∀ y, Extends Φ y x → domain sp A Φ Φ.tree y := by
  obtain ⟨bx, hbx, hxb, hres⟩ := hx
  refine domain_on_line_tree hRoot hRooted hbx hxb.symm hReady fun hs => ?_
  rcases hres with h | ⟨-, h⟩
  · exact absurd h hs
  · exact h

end Consensus.EpbsGoldilocks.AC

end
