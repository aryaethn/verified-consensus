module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryRun
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.DeclCorrespondence
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Carry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun

/-! # The AC carry step for the joint locks, at the cast

`JointCarryStep` (Joint.lean) is the induction step of the carry of a joint lock into a later
honest HEAD ballot: stock's transfers, `first_transfer_stored` and `next_transfer_from`
(Goldilocks/Lemmas/Growing/AC/Transfer.lean:139, Next.lean:18), as used by the clean
fast-source induction (Goldilocks/Lemmas/Growing/Healing/Clean/FastVotes.lean:96-121).

The beacon-level argument is `AC.tryHead_carry` (Carry.lean), at the state `A` that the
emitting `tryHead` reads (`walkInput_of_head_cast_decl`). This file reduces the run-level step to
that call:
* the vote-domain disjunction: when the lock's beacon `P` is below the voter's finalized block
  at the cut, or at the cast, the ballot is above `P` (`ballotAbove_of_le_F`, and the first
  disjunct of `CastCover`), as in stock's first branch (FastVotes.lean:83-85);
* otherwise `CastCover` supplies `tryHead_carry`'s premises in the cast frame, and the
  conclusion, ancestry in the erased cast frame, is moved to the honest blocks
  (`ballotAbove_of_cast`). -/

public section

namespace Consensus.EpbsGoldilocks

open Family FGProjection.RunCuts

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The cast state** of the HEAD ballot `a` emitted by `v` at event `j` through tally `q`: the
state `A` its `tryHead` reads, with the facts `walkInput_of_head_cast_decl` gives. -/
def CastState (r : (epbsSystem ep V).Run) (v : V) (j : Nat) (q : Tally (Fintype.card V))
    (a : HeadVote (Fintype.card V)) (A : State (Fintype.card V)) : Prop :=
  let sp := Family.params (Reads.atCut r v j)
  let L := (Reads.atCut r v j).node.ac
  let L' := (Reads.atCut r v (j+1)).node.ac
  (L.heads ⊆ A.heads ∧ (∀ e ∈ L.blocks, e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) ∧
    (∀ x ∈ L.envelopes, x ∈ A.envelopes) ∧ ∀ x ∈ L.observations, x ∈ A.observations) ∧
    q.kind = .voter ∧ a.slot = sp.slot q.time ∧
    q.time ≤ sp.ts (sp.slot q.time) + sp.Δ ∧ AC.joined sp A q.time ∧
    Set.InjOn Goldilocks.Block.root q.frame.tree ∧
    WalkInput sp q false A ∧ A.heads ⊆ L'.heads ∧ A.ptc ⊆ L'.ptc ∧
    (∀ B ∈ q.frame.tree, ∃ t, (B,t) ∈ A.blocks) ∧
    (∀ B t, (B,t) ∈ A.blocks → ∀ D ∈ q.frame.tree, D.root = B.root → D = B) ∧
    (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head a) ∧
    A.proposalReceipts ⊆ L'.proposalReceipts ∧
    A.envelopes ⊆ L'.envelopes ∧ A.observations ⊆ L'.observations ∧
    ∀ B ∈ q.frame.tree, A.declarations B.root = declOf B

theorem castState_iff {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    {a : HeadVote (Fintype.card V)} {A : State (Fintype.card V)} :
    CastState r v j q a A ↔
      let sp := Family.params (Reads.atCut r v j)
      let L := (Reads.atCut r v j).node.ac
      let L' := (Reads.atCut r v (j+1)).node.ac
      (L.heads ⊆ A.heads ∧ (∀ e ∈ L.blocks, e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) ∧
        (∀ x ∈ L.envelopes, x ∈ A.envelopes) ∧ ∀ x ∈ L.observations, x ∈ A.observations) ∧
        q.kind = .voter ∧ a.slot = sp.slot q.time ∧
        q.time ≤ sp.ts (sp.slot q.time) + sp.Δ ∧ AC.joined sp A q.time ∧
        Set.InjOn Goldilocks.Block.root q.frame.tree ∧
        WalkInput sp q false A ∧ A.heads ⊆ L'.heads ∧ A.ptc ⊆ L'.ptc ∧
        (∀ B ∈ q.frame.tree, ∃ t, (B,t) ∈ A.blocks) ∧
        (∀ B t, (B,t) ∈ A.blocks → ∀ D ∈ q.frame.tree, D.root = B.root → D = B) ∧
        (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head a) ∧
        A.proposalReceipts ⊆ L'.proposalReceipts ∧
        A.envelopes ⊆ L'.envelopes ∧ A.observations ⊆ L'.observations ∧
        ∀ B ∈ q.frame.tree, A.declarations B.root = declOf B := Iff.rfl

/-- Every emitted HEAD has a cast state. -/
theorem castState_of_tally (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (hqa : q.emittedHead = some a) :
    ∃ A, CastState r v j q a A :=
  walkInput_of_head_cast_decl r hv hq hqa

/-- **The cast frame** of an emitted HEAD is the erasure of a store between the voter's stores at
the cut and the next cut: finite, root-injective, holding its root, and anchored at it. -/
theorem castFrame_facts (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (hqa : q.emittedHead = some a) :
    ∃ st : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams
        (epbsAC (Family.params (Reads.atCut r v j))).Payload,
      q.frame = eraseFrame st.toFrame ∧ st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree ∧
      Goldilocks.Anc (Reads.atCut r v (j + 1)).node.fg.tree (Reads.atCut r v j).node.fg.F st.F ∧
      q.frame.tree.Finite ∧ Set.InjOn Goldilocks.Block.root q.frame.tree ∧
      q.frame.F ∈ q.frame.tree ∧
      ∀ y : Node, (∃ B ∈ q.frame.tree, B.root = y.root) →
        Extends q.frame ⟨q.frame.F.root, .pending⟩ y := by
  obtain ⟨-, -, -, hfa⟩ := mem_talliesAt hv hq hqa
  obtain ⟨st, hst, hT, hA, -, -⟩ := frameAbove_iff.mp hfa
  obtain ⟨hreach, hbound, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r v (j + 1))
  have hfin := (Goldilocks.Store.accepted_tree _ _ _ _ hreach).1
  have hinj := (Goldilocks.Store.accepted_tree _ _ _ _ hreach).2.1.1
  obtain ⟨A, -, -, -, -, -, hRoot, -⟩ := castState_of_tally hv hq hqa
  refine ⟨st, hst, fun X h => hT X h, hA, ?_, hRoot, cast_frame_F_mem r hv hq hqa, ?_⟩
  · rw [hst]
    exact (hfin.subset fun X h => hT X h.1).image _
  · intro y hy
    rw [hst] at hy ⊢
    exact AC.erase_anchored (boundTree_iff.mpr fun C hC P hP =>
      boundTree_iff.mp hbound C (hT C hC) P (hT P hP)) y hy

/-- **A cast above `b` in the cast frame is above `P`.** If the target of the HEAD ballot `a`,
emitted through tally `q`, extends in the cast frame the PENDING node of a frame block `b` with
`P`'s root, the target names an honest block descending from `P`. -/
theorem ballotAbove_of_cast (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {a : HeadVote (Fintype.card V)} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j) (hqa : q.emittedHead = some a)
    (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) {b : Beacon (Fintype.card V)}
    (hb : b ∈ q.frame.tree) (hbr : b.root = P.root)
    (hext : Extends q.frame ⟨b.root, .pending⟩ a.target) : BallotAbove r P.root a := by
  obtain ⟨st, hst, hT, -, -, hRoot, -, -⟩ := castFrame_facts hv hq hqa
  obtain ⟨C, hC, hCr, hbC⟩ := anc_of_extends hRoot hb hext
  obtain ⟨hreach, -, -, -⟩ :=
    AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key a.signer) (j + 1))
  have hinj := (Goldilocks.Store.accepted_tree _ _ _ _ hreach).2.1.1
  have hRoot₀ : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) st.toFrame.tree :=
    fun _ hX _ hY he => hinj (hT hX.1) (hT hY.1) he
  rw [hst] at hb hbC hC
  obtain ⟨b₀, hb₀, rfl⟩ := hb
  obtain ⟨C₀, hC₀, rfl, hbC₀⟩ := anc_of_anc_erase hRoot₀ hb₀ hbC
  have hcut : r.2.cutTime (j + 1) = q.time := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hq hqa
    simp only [Model.Run.cutTime, hev]; exact het
  have hsub := store_subset_honestBlocks hv (z := r.2.key a.signer) (k := j + 1)
    (emittedAt_lt_length hv (emittedAt_iff.mpr ⟨q, hq, hqa, hqh⟩)) (hcut ▸ hqh)
  have hb₀H : b₀ ∈ HonestBlocks r := hsub (hT hb₀.1)
  obtain rfl : b₀ = P := (heldBlocks_coherent hv hnc).1 (honestBlocks_subset_held hb₀H)
    (honestBlocks_subset_held hP) hbr
  refine ballotAbove_iff.mpr ⟨b₀, hP, rfl, C₀, hsub (hT hC₀.1), hCr, ?_⟩
  exact Goldilocks.Anc.mono (fun _ h => hsub (hT h.1)) hbC₀

/-- **Named input: the carry premises at the cast.** For a lock of `Q` with beacon `P`, an honest
HEAD ballot `a` of a later slot emitted at event `j`, under the premises of `LockCarryStep`, with
the voter's finalized block at the cut strictly below `P`, and for every cast state `A` of `a`:
some block `b` of the cast frame has `P`'s root, and either `b` is at or below the cast frame's
root, or `tryHead_carry`'s premises hold at `b`. -/
def CastCover (r : (epbsSystem ep V).Run) (H : Nat) (Q : Lock → Nat → Prop) : Prop :=
  ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
    ∀ a j, EmittedAt r a j → l.slot < a.slot →
      (∀ v, r.2.point.HonestAt v (r.2.cutTime j) →
        let st := (Reads.atCut r v j).node.fg
        ∀ W ∈ st.tree, st.Anc st.F W → st.Anc W P → H + 1 ≤ (st.σ W.root).h →
          W ∈ st.toFrame.viableTree st.tree) →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      RelayedHeads r (a.slot - 1) (r.2.key a.signer) j →
      RelayedResolved r (a.slot - 1) (r.2.key a.signer) j →
      LineSampled r P a.slot (r.2.key a.signer) j →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key a.signer) j).node.fg.F P →
      ¬ Goldilocks.Anc (HonestBlocks r) P (Reads.atCut r (r.2.key a.signer) j).node.fg.F →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        r.2.point.HonestAt (r.2.key a.signer) q.time →
      ∀ A, CastState r (r.2.key a.signer) j q a A →
        let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
        let Φ := q.frame
        let t := q.time
        ∃ b ∈ Φ.tree, b.root = P.root ∧
          (Extends Φ ⟨b.root, .pending⟩ ⟨Φ.F.root, .pending⟩ ∨
            (b.slot < sp.slot t ∧ Extends Φ ⟨Φ.F.root, .pending⟩ ⟨b.root, .pending⟩ ∧
            (∃ S : Finset (Fin sp.n), sp.committeeSize ≤ 2 * S.card ∧
              (∀ k ∈ S, k ∈ (AC.views sp A Φ t false).participants ∧
                (1 < ((AC.views sp A Φ t false).held.filter
                    fun (v : HeadVote sp.n) => v.signer = k).card ∨
                  ∃ c ∈ (AC.views sp A Φ t false).held, c.signer = k ∧
                    c ∈ (AC.views sp A Φ t false).support ∧
                    Extends Φ ⟨b.root, .pending⟩ c.target)) ∧
              ((AC.views sp A Φ t false).participants.filter fun k => k ∉ S ∨
                1 < ((AC.views sp A Φ t false).held.filter
                  fun (v : HeadVote sp.n) => v.signer = k).card).card < S.card) ∧
            (∀ l ∈ A.locks, sp.slot t - 1 ≤ l.slot → sp.slot t ≤ l.expiry →
              (∃ B ∈ Φ.tree, B.root = l.target.root) →
                Extends Φ ⟨b.root, .pending⟩ l.target ∨ Extends Φ l.target ⟨b.root, .pending⟩) ∧
            (∀ a d, (AC.walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
              ∀ x, Extends Φ ⟨Φ.F.root, .pending⟩ x → Extends Φ x ⟨b.root, .pending⟩ → d x) ∧
            (∀ C ∈ Φ.tree, Extends Φ ⟨C.root, .full⟩ ⟨b.root, .pending⟩ →
              ReadyPayload C A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
                (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id)))

/-- **Named input (C-AC): the voter cover at the cast** for the joint locks of slot at least
`σ` (stock's three cover sources: the honest seats of the batch committee, `next_transfer_from`;
an optimistic lock's three-quarter quorum, `optimistic_transfer_stored`; a regular lock's counted
supporters, `first_transfer_stored`). Under the fault bound from `σ` on, the healthy regime from
`g ≤ ts σ`, a drain to `z` within the horizon, for a joint lock `l` with beacon `P`, an honest
HEAD `a` of a later slot emitted at event `j` by `z`, the earlier honest ballots of later slots
above `P`, the relayed and resolved ballots of slot `a.slot − 1`, and at a cast state `A` a
frame block `b` with `P`'s root at or above the frame's root: a set `S` of at least half of the
committee, each a participant of the voter's merged view that equivocates there or holds a
resolved ballot at or above `b`, outnumbering the participants outside `S` or equivocating. -/
def CastVoterCover (r : (epbsSystem ep V).Run) (σ : Nat) (g z : Time) : Prop :=
  CommitteeHonestHalf r σ →
  (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r →
  g ≤ 4 * r.1.ΔAC * σ → z ≤ r.2.horizon →
  ∀ l n, JointLock r σ l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
    ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      RelayedHeads r (a.slot - 1) (r.2.key a.signer) j →
      RelayedResolved r (a.slot - 1) (r.2.key a.signer) j →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        r.2.point.HonestAt (r.2.key a.signer) q.time →
      ∀ A, CastState r (r.2.key a.signer) j q a A →
        let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
        let Φ := q.frame
        let t := q.time
        ∀ b ∈ Φ.tree, b.root = P.root →
          Extends Φ ⟨Φ.F.root, .pending⟩ ⟨b.root, .pending⟩ →
          ∃ S : Finset (Fin sp.n), sp.committeeSize ≤ 2 * S.card ∧
            (∀ k ∈ S, k ∈ (AC.views sp A Φ t false).participants ∧
              (1 < ((AC.views sp A Φ t false).held.filter
                  fun (v : HeadVote sp.n) => v.signer = k).card ∨
                ∃ c ∈ (AC.views sp A Φ t false).held, c.signer = k ∧
                  c ∈ (AC.views sp A Φ t false).support ∧
                  Extends Φ ⟨b.root, .pending⟩ c.target)) ∧
            ((AC.views sp A Φ t false).participants.filter fun k => k ∉ S ∨
              1 < ((AC.views sp A Φ t false).held.filter
                fun (v : HeadVote sp.n) => v.signer = k).card).card < S.card

theorem castVoterCover_iff {σ : Nat} {g z : Time} : CastVoterCover r σ g z ↔
    CommitteeHonestHalf r σ →
    (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r →
    g ≤ 4 * r.1.ΔAC * σ → z ≤ r.2.horizon →
    ∀ l n, JointLock r σ l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
      ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
        (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
        RelayedHeads r (a.slot - 1) (r.2.key a.signer) j →
        RelayedResolved r (a.slot - 1) (r.2.key a.signer) j →
        ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
          r.2.point.HonestAt (r.2.key a.signer) q.time →
        ∀ A, CastState r (r.2.key a.signer) j q a A →
          let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
          let Φ := q.frame
          let t := q.time
          ∀ b ∈ Φ.tree, b.root = P.root →
            Extends Φ ⟨Φ.F.root, .pending⟩ ⟨b.root, .pending⟩ →
            ∃ S : Finset (Fin sp.n), sp.committeeSize ≤ 2 * S.card ∧
              (∀ k ∈ S, k ∈ (AC.views sp A Φ t false).participants ∧
                (1 < ((AC.views sp A Φ t false).held.filter
                    fun (v : HeadVote sp.n) => v.signer = k).card ∨
                  ∃ c ∈ (AC.views sp A Φ t false).held, c.signer = k ∧
                    c ∈ (AC.views sp A Φ t false).support ∧
                    Extends Φ ⟨b.root, .pending⟩ c.target)) ∧
              ((AC.views sp A Φ t false).participants.filter fun k => k ∉ S ∨
                1 < ((AC.views sp A Φ t false).held.filter
                  fun (v : HeadVote sp.n) => v.signer = k).card).card < S.card := Iff.rfl

/-- **The carry step from the cast premises.** `LockCarryStep` for `Q` follows from
`CastCover`: below the voter's finalized block at the cut the ballot is above `P`
(`ballotAbove_of_le_F`); otherwise the cast is above `b`, either through the cast frame's root
(every emitted target extends it) or by `AC.tryHead_carry`, and so above `P`
(`ballotAbove_of_cast`). -/
theorem lockCarryStep_of_castCover (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {H : Nat} {Q : Lock → Nat → Prop}
    (hC : CastCover r H Q) : LockCarryStep r H Q := by
  refine lockCarryStep_iff.mpr ?_
  intro l n hl P hP hPr a j ha hlt hvia hprior hRH hRR hLS hFcmp
  rw [← hPr]
  by_cases hPF : Goldilocks.Anc (HonestBlocks r) P (Reads.atCut r (r.2.key a.signer) j).node.fg.F
  · exact ballotAbove_of_le_F hv ha hP hPF
  have hFP := hFcmp.resolve_left hPF
  obtain ⟨q, hq, hqa, hqh⟩ := emittedAt_iff.mp ha
  obtain ⟨A, hA⟩ := castState_of_tally hv hq hqa
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨self, e, he, hm⟩, -⟩ := id hA
  obtain ⟨-, -, -, -, hTree, hRoot, hF, hAnch⟩ := castFrame_facts hv hq hqa
  obtain ⟨b, hb, hbr, hcase⟩ := hC l n hl P hP hPr a j ha hlt hvia hprior hRH hRR (hLS hFP) hFP
    hPF q hq hqa hqh A hA
  refine ballotAbove_of_cast hv hnc hq hqa hqh hP hb hbr ?_
  rcases hcase with hbF | ⟨hbs, hFb, ⟨S, hc, hS, hCount⟩, hLocks, hWalk, hReady⟩
  · obtain ⟨B, hB, hBr⟩ := tryHead_target_root A q.frame q.time self hF e he a hm
    exact hbF.trans (hAnch a.target ⟨B, hB, hBr⟩)
  · exact AC.tryHead_carry hTree hRoot hF hb hbs hFb S hc hS hCount hLocks hWalk hAnch hReady
      self e he a hm

end Consensus.EpbsGoldilocks

end
