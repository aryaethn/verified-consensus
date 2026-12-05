module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CoverThrough
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastFrameAnchor

/-! # The cast walk passes the line of an honest fast lock

Run assembly of the fast-lock origins of the start-prefix pair, in particular the optimistic one
(a slot-`s - 1` lock, so `l.slot + 1 = a.slot`): `CastVoterCover` (proved by C-AC's
`castVoterCover_holds`, taken here as a premise) gives a
wildcard cover of `⟨b, PENDING⟩` for the lock's block `b` in the cast views, and
`walk_through_of_cover` passes the raw cast walk through every node between the recorded anchor
and `⟨b, PENDING⟩`. A refined target of an older beacon needs the status carried as well; this
assembly covers nodes below the block's PENDING node. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The cast walk passes the line of an honest fast lock.** Given `CastVoterCover` and its
premises for a joint lock `l` of the block `P` and the honest cast of `a` at event `j` (tally `q`,
cast state `A`), let `b` be `P`'s block in the cast frame and `x` (of beacon `bx`) a node between
the recorded anchor and `⟨b, PENDING⟩`. With the walk domain on the way to `x` and older splits
there, `x` is below the raw cast walk head. -/
theorem cast_through_of_jointLock (hv : (epbsSystem ep V).Valid r) {σ : Nat} {g z aR : Time}
    {u : Nat} (hCover : CastVoterCover r σ g z)
    (hD : DrainedAt ep r g aR u z) (hCH : CommitteeHonestHalf r σ) (hgσ : g ≤ 4 * r.1.ΔAC * σ)
    {l : Lock} {n : Nat} (hl : JointLock r σ l n) (hn : n ≤ r.2.events.length)
    (hnz : r.2.cutTime n ≤ z) {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r)
    (hPr : P.root = l.target.root) {a : HeadVote (Fintype.card V)} {j : Nat}
    (ha : EmittedAt r a j) (hjz : r.2.cutTime (j + 1) ≤ z) (hlt : l.slot < a.slot)
    (hprior : ∀ c j', j' < j → EmittedAt r c j' → l.slot < c.slot →
      BallotAbove r l.target.root c)
    (hRH : RelayedHeads r (a.slot - 1) (r.2.key a.signer) j)
    (hRR : RelayedResolved r (a.slot - 1) (r.2.key a.signer) j)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {A : State (Fintype.card V)} (hCS : CastState r (r.2.key a.signer) j q a A)
    {aq : Node} {dq : Node → Prop} (hqd : q.walkDomain = some (aq, dq))
    (hTree : q.frame.tree.Finite) {b : Beacon (Fintype.card V)} (hb : b ∈ q.frame.tree)
    (hbr : b.root = P.root) {x : Node} {bx : Beacon (Fintype.card V)} (hbx : bx ∈ q.frame.tree)
    (hxb : x.root = bx.root) (hax : Extends q.frame aq x)
    (hxy : Extends q.frame x ⟨b.root, .pending⟩)
    (hDom : ∀ B C st, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C st →
      Extends q.frame aq ⟨B.root, st⟩ → Extends q.frame ⟨C.root, .pending⟩ x →
      dq ⟨C.root, .pending⟩ ∧ dq ⟨B.root, st⟩ ∧
        B.slot + 2 ≤ (Family.params (Reads.atCut r (r.2.key a.signer) j)).slot q.time)
    (hHere : x.status ≠ .pending → dq x ∧
      bx.slot + 2 ≤ (Family.params (Reads.atCut r (r.2.key a.signer) j)).slot q.time) :
    Extends q.frame x (AC.walk (Family.params (Reads.atCut r (r.2.key a.signer) j)) A q.frame
      q.time false).2.1 := by
  have hcs := castState_iff.mp hCS
  have hRoot := hcs.2.2.2.2.2.1
  have hA := hcs.2.2.2.2.2.2.1
  have hV := (walk_head_eq hA hqd).1
  have hFb := castFrame_anchored hv hq hqa (x := ⟨b.root, .pending⟩) ⟨b, hb, rfl⟩
  obtain ⟨S, -, hS, hBad⟩ := castVoterCover_iff.mp hCover aR u hD hCH hgσ
    l n hl hn hnz P hP hPr a j ha hjz hlt hprior hRH hRR q hq hqa hqh A hCS b hb hbr hFb
  rw [← hV] at hS hBad
  exact walk_through_of_cover hA hqd hTree hRoot hbx hxb hax hxy S hS hBad hDom hHere

end Consensus.EpbsGoldilocks

end
