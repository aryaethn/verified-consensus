module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.MajorityThrough
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryRun
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ReadMajority
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SuccessorCover

/-! # The cast walk passes a node that every honest previous-slot ballot carries

Run assembly of the tested-regular-lock origin of the start-prefix pair. In a drained run the
honest seats of the previous slot hold, in the cast's views, one supported ballot each and more
than half of the participants (`honestViewMajorityH_of_drained`). When every such ballot is
above `x` in the honest tree (the ballot carry of the proposer's anchor lock), it is above `x` in
the cast frame (`runExtends_in_cast`), and the raw cast walk head is above `x`
(`walk_through_of_majority`), given the walk domain on the way. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The cast walk passes a node carried by every honest previous-slot ballot.** In a drained
run, let `y`, honest after event `i`, record the voter tally `q` of slot `q.slot ≥ 1` with an
emitted HEAD, read through `hA` and `hqd`, with `g ≤ ts(q.slot - 1)` and the freeze
`ts(q.slot) + 3Δ` within `z`, and the shape facts `hFB` and `hShape` of the honest slot-`q.slot`
ballots. Let `x` (of beacon `b`) be above `aq` in the cast frame, and every honest-at-horizon
slot-`q.slot` ballot be above `x` in the honest tree. With the walk domain on the way to `x` and
older splits there (`hDom`, `hHere`), `x` is below the raw cast walk head. -/
theorem cast_through_of_honest_carry (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {y : V} {i : Nat} (hi : i < r.2.events.length)
    (hy : r.2.point.HonestAt y (r.2.cutTime (i + 1))) {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y i) {a : HeadVote (Fintype.card V)}
    (ha : q.emittedHead = some a) (hk : q.kind = .voter) (hs1 : 1 ≤ q.slot)
    (hg : g ≤ 4 * r.1.ΔAC * (q.slot - 1 : Nat)) (hdz : 4 * r.1.ΔAC * q.slot + 3 * r.1.ΔAC ≤ z)
    (hFB : ∀ c j, EmittedAt r c j → c.slot = q.slot →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = c.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y (i + 1)).node.fg.F B)
    (hShape : ∀ c j, EmittedAt r c j → c.slot = q.slot →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = c.target.root →
        B.slot ≤ c.slot ∧ (B.slot = c.slot → c.target.status = .pending))
    {A : State (Fintype.card V)} (hA : WalkInput (Family.params (Reads.atCut r y i)) q false A)
    {aq : Node} {dq : Node → Prop} (hqd : q.walkDomain = some (aq, dq))
    (hTree : q.frame.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) q.frame.tree)
    {x : Node} {b : Beacon (Fintype.card V)} (hb : b ∈ q.frame.tree) (hxb : x.root = b.root)
    (hax : Extends q.frame aq x)
    (hCarry : ∀ c j, EmittedAt r c j → c.slot = q.slot →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → RunExtends r x c.target)
    (hDom : ∀ B C st, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C st →
      Extends q.frame aq ⟨B.root, st⟩ → Extends q.frame ⟨C.root, .pending⟩ x →
      dq ⟨C.root, .pending⟩ ∧ dq ⟨B.root, st⟩ ∧
        B.slot + 2 ≤ (Family.params (Reads.atCut r y i)).slot q.time)
    (hHere : x.status ≠ .pending → dq x ∧
      b.slot + 2 ≤ (Family.params (Reads.atCut r y i)).slot q.time) :
    Extends q.frame x
      (AC.walk (Family.params (Reads.atCut r y i)) A q.frame q.time false).2.1 := by
  obtain ⟨H, hHP, hPH, -, hH⟩ :=
    honestViewMajorityH_iff.mp (honestViewMajorityH_of_drained hv hnc hD) y i q q.slot
      hi hy hq hk rfl hs1 hg hdz hFB hShape
  refine walk_through_of_majority hA hqd hTree hRoot hb hxb hax H q.heads.participants hHP
    subset_rfl hPH (fun k hk => ?_) hDom hHere
  obtain ⟨-, hkh, c, hc, hck, hcs, hcsu, hu, hct, j, -, hcj⟩ := hH k hk
  refine ⟨c, hc, hck, hcsu, ?_, hu⟩
  exact runExtends_in_cast hv hnc hq ha hi hy (hCarry c j hcj hcs (hck ▸ hkh))
    ⟨b, hb, hxb.symm⟩ hct

end Consensus.EpbsGoldilocks

end
