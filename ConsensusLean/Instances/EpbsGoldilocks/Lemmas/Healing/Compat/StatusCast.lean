module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCarry
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusVote
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusChoice
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput

/-! # The status carry step from the voter's cast (`StatusCarryStep`)

`statusCarryStep_of_cast` proves the named step of the status carry (StatusCarry.lean) from two
run-level inputs about the honest HEAD cast of the later ballot `c`, read in the tally `q` that
records the cast's walk (`WalkInput`, Milestones/Statements/Agree.lean:25):

* `CastFrameStore`: the cast's frame is the erased frame of a reachable, status-bound store of
  honest blocks (as at every cut, `frame_wellFormed_atCut`, LockRun.lean);
* `StatusCast`: the source's beacon `B` is in that frame, the walk's recorded anchor is not
  above `⟨B, PENDING⟩` or already above the source, the source is in the recorded walk domain,
  the recorded beacon votes carry a cover for the source's status, and the voter sampled every
  FULL edge at or below the source before its HEAD deadline.

The source's beacon is at least two slots below `c`: a counted honest ballot of the source's slot
is above the source (`RefinedCountedBefore`), and an honest HEAD names a block of slot at most its
own, below it when refined (`HonestTargetSlot`, TargetSlot.lean). The step is then the frame
lemma `tryHead_target_status` (StatusVote.lean): the beacon carry puts `c` above `⟨B, PENDING⟩`,
so the walk passes `B` and elects the carried status there. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Named input: cast frames are erased store frames.** The frame recorded with an honest HEAD
cast is the erased frame of a reachable store whose parent edges bind statuses and whose blocks
are honest. -/
def CastFrameStore (r : (epbsSystem ep V).Run) : Prop :=
  ∀ v j (q : Tally (Fintype.card V)) c, q ∈ Reads.talliesAt r v j → q.emittedHead = some c →
    r.2.point.HonestAt v (r.2.cutTime (j + 1)) →
    ∃ st : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams
        (Header (Fintype.card V)),
      st.Reachable (epbsAC (Family.params (Reads.atCut r v j))).genesisPayload ∧
      BoundTree st.tree ∧ st.tree ⊆ HonestBlocks r ∧ q.frame = eraseFrame st.toFrame

theorem castFrameStore_iff : CastFrameStore r ↔
    ∀ v j (q : Tally (Fintype.card V)) c, q ∈ Reads.talliesAt r v j → q.emittedHead = some c →
      r.2.point.HonestAt v (r.2.cutTime (j + 1)) →
      ∃ st : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams
          (Header (Fintype.card V)),
        st.Reachable (epbsAC (Family.params (Reads.atCut r v j))).genesisPayload ∧
        BoundTree st.tree ∧ st.tree ⊆ HonestBlocks r ∧ q.frame = eraseFrame st.toFrame :=
  Iff.rfl

/-- **Named input: the status cover at a later cast.** For a FULL or EMPTY source `L` of `Q` and
an honest HEAD `c` of a later slot above `L`'s beacon (with the carry for earlier ballots), read
in the tally `q` recording `c`'s cast at event `j`: `L`'s beacon `B` is in `q`'s frame; the
recorded anchor is not above `⟨B, PENDING⟩` or is above `L.target`, and `L.target` is in the
recorded domain; the recorded beacon votes carry a cover for `L.target`
(`chooseStatus_of_carried_cover`); and every FULL edge at or below `L.target` was sampled before
`c`'s deadline (FULL-domain retention). -/
def StatusCastAt (r : (epbsSystem ep V).Run) (L : Lock)
    (c : HeadVote (Fintype.card V)) (j : Nat) (q : Tally (Fintype.card V)) : Prop :=
      ∃ B ∈ q.frame.tree, B.root = L.target.root ∧
        (∀ a d, q.walkDomain = some (a, d) →
          (¬ Extends q.frame ⟨B.root, .pending⟩ a ∨ a = ⟨B.root, .pending⟩ ∨
            Extends q.frame L.target a) ∧ d L.target) ∧
        ((∃ S K : Finset (Fin (Fintype.card V)), S ⊆ K ∧ q.heads.participants ⊆ K ∧
          (∀ i ∈ S, 1 < (q.heads.held.filter fun v => v.signer = i).card ∨
          ∃ v ∈ q.heads.held, v.signer = i ∧ v ∈ q.heads.support ∧
            Extends q.frame L.target v.target) ∧
          K.card + (S.filter fun i => 1 < (q.heads.held.filter fun v => v.signer = i).card).card <
            2 * S.card) ∨ RunExtends r L.target ⟨q.frame.F.root, .pending⟩) ∧
        ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ L.target →
          ReadyPayload C
            (fun p => ∃ u, (p, u) ∈ (Reads.atCut r (r.2.key c.signer) j).node.ac.envelopes)
            (fun p => ∃ u < (Family.params (Reads.atCut r (r.2.key c.signer) j)).ts c.slot +
              (Family.params (Reads.atCut r (r.2.key c.signer) j)).Δ,
              (⟨p.slot, p.root, p.payload⟩, u) ∈
                (Reads.atCut r (r.2.key c.signer) j).node.ac.observations) id

/-- The status-cast input for every later cast above a non-pending family source. -/
def StatusCast (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (z : Time) : Prop :=
  ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z →
    L.slot < c.slot → BallotAbove r L.target.root c → StatusPrior r Q z j →
    ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
      (∃ B ∈ q.frame.tree, B.root = L.target.root) → StatusCastAt r L c j q

theorem statusCast_iff {Q : Lock → Nat → Prop} {z : Time} : StatusCast r Q z ↔
  ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z →
    L.slot < c.slot →
    BallotAbove r L.target.root c →
    StatusPrior r Q z j →
    ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
      (∃ B ∈ q.frame.tree, B.root = L.target.root) →
      ∃ B ∈ q.frame.tree, B.root = L.target.root ∧
        (∀ a d, q.walkDomain = some (a, d) →
          (¬ Extends q.frame ⟨B.root, .pending⟩ a ∨ a = ⟨B.root, .pending⟩ ∨
            Extends q.frame L.target a) ∧ d L.target) ∧
        ((∃ S K : Finset (Fin (Fintype.card V)), S ⊆ K ∧ q.heads.participants ⊆ K ∧
          (∀ i ∈ S, 1 < (q.heads.held.filter fun v => v.signer = i).card ∨
          ∃ v ∈ q.heads.held, v.signer = i ∧ v ∈ q.heads.support ∧
            Extends q.frame L.target v.target) ∧
          K.card + (S.filter fun i => 1 < (q.heads.held.filter fun v => v.signer = i).card).card <
            2 * S.card) ∨ RunExtends r L.target ⟨q.frame.F.root, .pending⟩) ∧
        ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ L.target →
          ReadyPayload C
            (fun p => ∃ u, (p, u) ∈ (Reads.atCut r (r.2.key c.signer) j).node.ac.envelopes)
            (fun p => ∃ u < (Family.params (Reads.atCut r (r.2.key c.signer) j)).ts c.slot +
              (Family.params (Reads.atCut r (r.2.key c.signer) j)).Δ,
              (⟨p.slot, p.root, p.payload⟩, u) ∈
                (Reads.atCut r (r.2.key c.signer) j).node.ac.observations) id := Iff.rfl

theorem statusCastAt_iff {L : Lock} {c : HeadVote (Fintype.card V)} {j : Nat}
    {q : Tally (Fintype.card V)} : StatusCastAt r L c j q ↔
      ∃ B ∈ q.frame.tree, B.root = L.target.root ∧
        (∀ a d, q.walkDomain = some (a, d) →
          (¬ Extends q.frame ⟨B.root, .pending⟩ a ∨ a = ⟨B.root, .pending⟩ ∨
            Extends q.frame L.target a) ∧ d L.target) ∧
        ((∃ S K : Finset (Fin (Fintype.card V)), S ⊆ K ∧ q.heads.participants ⊆ K ∧
          (∀ i ∈ S, 1 < (q.heads.held.filter fun v => v.signer = i).card ∨
          ∃ v ∈ q.heads.held, v.signer = i ∧ v ∈ q.heads.support ∧
            Extends q.frame L.target v.target) ∧
          K.card + (S.filter fun i => 1 < (q.heads.held.filter fun v => v.signer = i).card).card <
            2 * S.card) ∨ RunExtends r L.target ⟨q.frame.F.root, .pending⟩) ∧
        ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ L.target →
          ReadyPayload C
            (fun p => ∃ u, (p, u) ∈ (Reads.atCut r (r.2.key c.signer) j).node.ac.envelopes)
            (fun p => ∃ u < (Family.params (Reads.atCut r (r.2.key c.signer) j)).ts c.slot +
              (Family.params (Reads.atCut r (r.2.key c.signer) j)).Δ,
              (⟨p.slot, p.root, p.payload⟩, u) ∈
                (Reads.atCut r (r.2.key c.signer) j).node.ac.observations) id := Iff.rfl

/-- **Named input: the source's beacon in the cast frame, or finalized past.** At a later cast
above the source, either the source's beacon is in the cast frame (above the voter's finalized
block), or the voter's finalized block is already above the source with its status: the refined
`⟨F, PENDING⟩` of the cast frame extends `L.target` in the honest tree. Comparability of the
voter's finalized block with the source's beacon is the Joint lane's `VoterFinalizedOnLine`
(discharged by `voterFinalizedOnLine_of_drained`, CarryRun.lean); the second case further needs
FG finality to respect the source's status. -/
def StatusFinalCase (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (z : Time) : Prop :=
  ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
    r.2.cutTime (j + 1) ≤ z → L.slot < c.slot → BallotAbove r L.target.root c →
    StatusPrior r Q z j →
    ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
      (∃ B ∈ q.frame.tree, B.root = L.target.root) ∨
        RunExtends r L.target ⟨q.frame.F.root, .pending⟩

theorem statusFinalCase_iff {Q : Lock → Nat → Prop} {z : Time} : StatusFinalCase r Q z ↔
    ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
      r.2.cutTime (j + 1) ≤ z → L.slot < c.slot → BallotAbove r L.target.root c →
      StatusPrior r Q z j →
      ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
        (∃ B ∈ q.frame.tree, B.root = L.target.root) ∨
          RunExtends r L.target ⟨q.frame.F.root, .pending⟩ := Iff.rfl

/-! ### Frame facts -/

/-- In a status-bound frame, beacon ancestry is refined ancestry of the PENDING nodes. -/
theorem extends_pending_of_anc_bound {n : Nat} {Φ : Frame n} (hBound : BoundTree Φ.tree)
    {X C : Beacon n} (h : Φ.Anc X C) :
    Extends Φ ⟨X.root, .pending⟩ ⟨C.root, .pending⟩ := by
  induction h with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨hP, hC, hpar⟩ := he
    obtain ⟨st, hbind⟩ := boundTree_iff.mp hBound _ hC _ hP hpar
    have hst : st ≠ .pending := by intro h; subst h; exact hbind.2.2
    have e₁ : RefinedEdge Φ ⟨_, .pending⟩ ⟨_, st⟩ := ⟨_, hP, rfl, Or.inl ⟨rfl, rfl, hst⟩⟩
    have e₂ : RefinedEdge Φ ⟨_, st⟩ ⟨_, .pending⟩ := ⟨_, hP, rfl, Or.inr ⟨rfl, _, hC, rfl, hbind⟩⟩
    exact (ih.tail e₁).tail e₂

private theorem honest_injOn (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) :
    Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
  (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held

/-- **Honest ancestry down to a block of a reachable store of honest blocks is store ancestry**
(`store_anc_of_honest_anc` for any such store): the store holds the parent chain of its blocks. -/
theorem reachable_anc_of_honest_anc
    (hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r)) {v : V}
    {j : Nat}
    {st : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams (Header (Fintype.card V))}
    (hr : st.Reachable (epbsAC (Family.params (Reads.atCut r v j))).genesisPayload)
    (hsub : st.tree ⊆ HonestBlocks r) {X Y : Beacon (Fintype.card V)}
    (h : Goldilocks.Anc (HonestBlocks r) X Y) (hY : Y ∈ st.tree) : st.Anc X Y := by
  induction h with
  | refl => exact .refl
  | tail _ hYC ih =>
    rcases ((Goldilocks.Store.accepted_tree _ _ _ _ hr).2.2.2 _ hY).cases_tail with
      hg | ⟨Z, -, hZ⟩
    · exact absurd hYC.2.2 (by rw [hg]; simp [Goldilocks.Params.genesisBlock])
    · obtain rfl : Z = _ :=
        hinj (hsub hZ.1) hYC.1 (Option.some.inj (hZ.2.2.symm.trans hYC.2.2))
      exact (ih hZ.1).tail hZ

/-- **A ballot above `B` is above `⟨B, PENDING⟩` in an erased store frame** holding `B` and the
ballot's target beacon. -/
theorem frame_extends_of_ballotAbove
    (hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r)) {v : V}
    {j : Nat}
    {st : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams (Header (Fintype.card V))}
    (hr : st.Reachable (epbsAC (Family.params (Reads.atCut r v j))).genesisPayload)
    (hb : BoundTree st.tree) (hsub : st.tree ⊆ HonestBlocks r) {B : Beacon (Fintype.card V)}
    (hB : B ∈ (eraseFrame st.toFrame).tree) {c : HeadVote (Fintype.card V)}
    (hT : ∃ T ∈ (eraseFrame st.toFrame).tree, T.root = c.target.root)
    (hab : BallotAbove r B.root c) :
    Extends (eraseFrame st.toFrame) ⟨B.root, .pending⟩ c.target := by
  obtain ⟨R, hR, hRr, T, hTH, hTr, hRT⟩ := ballotAbove_iff.mp hab
  obtain ⟨B₀, ⟨hB₀, hFB₀⟩, rfl⟩ := hB
  obtain ⟨_, ⟨T₀, ⟨hT₀, -⟩, rfl⟩, hT₀r⟩ := hT
  obtain rfl : R = B₀ := hinj hR (hsub hB₀) (hRr.trans (root_of_erase rfl).symm)
  obtain rfl : T = T₀ := hinj hTH (hsub hT₀) (hTr.trans hT₀r.symm)
  have hanc := reachable_anc_of_honest_anc hinj hr hsub hRT hT₀
  have hfr : st.toFrame.Anc R T := Goldilocks.Anc.restrict hFB₀ hanc
  have hbound : BoundTree (eraseFrame st.toFrame).tree :=
    boundTree_erase (boundTree_iff.mpr fun C hC P hP => boundTree_iff.mp hb C hC.1 P hP.1)
  have h := extends_pending_of_anc_bound hbound (anc_erase hfr)
  have hc : c.target = ⟨(eraseBlock T).root, c.target.status⟩ := by
    cases hct : c.target; rw [hct] at hT₀r; simp only [Node.mk.injEq, and_true]; exact hT₀r.symm
  rw [hc]
  have hTmem : eraseBlock T ∈ (eraseFrame st.toFrame).tree := ⟨T, ⟨hT₀, hFB₀.trans hanc⟩, rfl⟩
  exact h.trans (split_extends hTmem _ _ (fun h => (h rfl).elim))

/-- The walk records its beacon votes in the tally it pushes. -/
theorem walk_head_heads {sp : Goldilocks.AC.ACParams} (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (p : Bool) :
    ∃ q', (AC.walk sp A Φ t p).1.tallies.head? = some q' ∧ q'.heads = AC.views sp A Φ t p := by
  unfold AC.walk
  exact ⟨_, rfl, rfl⟩

/-! ### The step -/

/-- **One status carry step from the voter's cast**, with its source and prior fixed. -/
theorem statusCarry_at_cast (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {Q : Lock → Nat → Prop} {z : Time}
    (hFS : CastFrameStore r) (hC : RefinedCountedBefore r Q) (hTS : HonestTargetSlot r)
    (hFin : StatusFinalCase r Q z) {L : Lock} {n : Nat} (hL : Q L n)
    (hst : L.target.status ≠ .pending) {c : HeadVote (Fintype.card V)} {j : Nat}
    (hc : EmittedAt r c j) (hjz : r.2.cutTime (j + 1) ≤ z) (hlt : L.slot < c.slot)
    (hab : BallotAbove r L.target.root c) (hprior : StatusPrior r Q z j)
    (hSC : ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
      (∃ B ∈ q.frame.tree, B.root = L.target.root) → StatusCastAt r L c j q) :
    RunExtends r L.target c.target := by
  classical
  obtain ⟨q, hq, hqe, hhon⟩ := emittedAt_iff.mp hc
  obtain ⟨ev, hev, -⟩ := cast_event r hv hq hqe
  have hi : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hqt := (tally_frame_retained r.2 (show r.2.ExecutionValid from hv) _ j hi q hq).1
  obtain ⟨st, hr, hb, hsub, hfr⟩ := hFS _ j q c hq hqe (hqt ▸ hhon)
  obtain ⟨A, ⟨-, -, hEnv, hObs⟩, -, hslot, -, -, hinj, hWI, -, -, -, -, ⟨self, e, he, hem⟩, -⟩ :=
    walkInput_of_head_cast_lower r hv hq hqe
  have hTree : q.frame.tree.Finite := hfr ▸ AC.erase_finite hr
  have hF : q.frame.F ∈ q.frame.tree := hfr ▸ AC.erase_F_mem hr
  have hAnch : ∀ y : Node, (∃ B ∈ q.frame.tree, B.root = y.root) →
      Extends q.frame ⟨q.frame.F.root, .pending⟩ y := hfr ▸ AC.erase_anchored hb
  rcases statusFinalCase_iff.mp hFin L n hL hst c j hc hjz hlt hab hprior q hq hqe with
    hBf | hfin
  swap
  · -- the voter's finalized block is above the source, with its status
    exact runExtends_trans hfin (runExtends_of_tally hv hi (hqt ▸ hhon) hq
      (hAnch _ (tryHead_target_root A q.frame q.time self hF e he c hem)))
  obtain ⟨B, hB, hBr, hW, hcov, hReady⟩ := hSC q hq hqe hBf
  rcases hcov with ⟨S, K, hSK, hVK, hCarry, hMargin⟩ | hfin
  swap
  · -- the voter's finalized block is above the source, with its status
    exact runExtends_trans hfin (runExtends_of_tally hv hi (hqt ▸ hhon) hq
      (hAnch _ (tryHead_target_root A q.frame q.time self hF e he c hem)))
  -- the cast frame
  -- the source's beacon is below the source's slot
  have hBs : B.slot + 2 ≤ c.slot := by
    have hinj := honest_injOn hv hnc
    have hB' := hB
    rw [hfr] at hB'
    obtain ⟨B₀, ⟨hB₀, -⟩, rfl⟩ := hB'
    obtain ⟨⟨R, hR, hRr⟩, a, j', -, ha', has, hext⟩ := refinedCountedBefore_iff.mp hC L n hL
    obtain rfl : R = B₀ := hinj hR (hsub hB₀) (hRr.trans hBr.symm)
    obtain ⟨F0, -, hE⟩ := runExtends_iff.mp hext
    have hlt : R.slot < L.slot := by
      rcases root_or_slot_lt hinj hE (Φ := ⟨HonestBlocks r, F0, ∅⟩) hR hRr with
        ⟨hr, hp | he⟩ | ⟨C, hC', hCr, hlt⟩
      · exact (hst hp).elim
      · obtain ⟨h1, h2⟩ := honestTargetSlot_iff.mp hTS a j' ha' R hR (hRr.trans hr.symm)
        rw [← has]
        refine lt_of_le_of_ne h1 fun heq => hst ?_
        rw [he]; exact h2 heq
      · exact has ▸ lt_of_lt_of_le hlt (honestTargetSlot_iff.mp hTS a j' ha' C hC' hCr).1
    change R.slot + 2 ≤ c.slot
    omega
  -- the source's status as `if full then FULL else EMPTY`
  let full := decide (L.target.status = .full)
  have hLt : L.target = ⟨B.root, if full then .full else .empty⟩ := by
    cases hT : L.target with
    | mk root status =>
      rw [hT] at hst hBr
      cases status <;> simp_all [full]
  rw [hLt] at hW hCarry hReady
  -- the recorded walk is the cast's walk
  obtain ⟨q', hq', hq'h⟩ := walk_head_heads A q.frame q.time false
  rw [hWI] at hq'
  obtain rfl := (Option.some.inj hq').symm
  have hWalk : ∀ a d, (AC.walk _ A q.frame q.time false).1.tallies.head?.bind
      Tally.walkDomain = some (a, d) →
      (¬ Extends q.frame ⟨B.root, .pending⟩ a ∨ a = ⟨B.root, .pending⟩ ∨
        Extends q.frame ⟨B.root, if full then .full else .empty⟩ a) ∧
      d ⟨B.root, if full then .full else .empty⟩ := by
    intro a d h
    rw [hWI] at h
    exact hW a d h
  have hh : q.heads = AC.views _ A q.frame q.time false := hq'h
  rw [hh] at hVK hCarry hMargin
  have hReady' : ∀ C ∈ q.frame.tree,
      Extends q.frame ⟨C.root, .full⟩ ⟨B.root, if full then .full else .empty⟩ →
      ReadyPayload C A.holds (fun p => ∃ u < (Family.params (Reads.atCut r (r.2.key c.signer) j)).ts
        ((Family.params (Reads.atCut r (r.2.key c.signer) j)).slot q.time) +
          (Family.params (Reads.atCut r (r.2.key c.signer) j)).Δ,
        (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id := by
    intro C hC hext
    obtain ⟨P, ⟨u, hu⟩, hbind, u', hu', hobs⟩ := hReady C hC hext
    exact ⟨P, ⟨u, hEnv _ hu⟩, hbind, u', hslot ▸ hu', hObs _ hobs⟩
  -- the beacon carry, in the cast frame
  have hT := tryHead_target_root A q.frame q.time self hF e he c hem
  have hab' : Extends q.frame ⟨B.root, .pending⟩ c.target := by
    rw [hfr] at hB hT ⊢
    exact frame_extends_of_ballotAbove (honest_injOn hv hnc) hr hb hsub hB hT (hBr ▸ hab)
  have h := tryHead_target_status hTree hinj hF hAnch hB (hslot ▸ hBs) full hWalk S K hSK hVK
    hCarry hMargin hReady' self e he c hem hab'
  rw [← hLt] at h
  -- back to the run
  exact runExtends_of_tally hv hi (hqt ▸ hhon) hq h

/-- **The status carry step from the voter's cast.** -/
theorem statusCarryStep_of_cast (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {Q : Lock → Nat → Prop} {z : Time}
    (hFS : CastFrameStore r) (hC : RefinedCountedBefore r Q) (hTS : HonestTargetSlot r)
    (hFin : StatusFinalCase r Q z) (hSC : StatusCast r Q z) : StatusCarryStep r Q z :=
  statusCarryStep_iff.mpr fun L n hL hst c j hc hjz hlt hab hprior =>
    statusCarry_at_cast hv hnc hFS hC hTS hFin hL hst hc hjz hlt hab hprior
      (fun q hq hqe hBf => statusCastAt_iff.mpr
        (statusCast_iff.mp hSC L n hL hst c j hc hjz hlt hab hprior q hq hqe hBf))

/-- **`StatusCarried` from the voter's casts.** -/
theorem statusCarried_of_cast (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {Q : Lock → Nat → Prop} {z : Time}
    (hFS : CastFrameStore r) (hC : RefinedCountedBefore r Q) (hTS : HonestTargetSlot r)
    (hFin : StatusFinalCase r Q z) (hSC : StatusCast r Q z) :
    StatusCarried r Q z :=
  statusCarried_of_step (statusCarryStep_of_cast hv hnc hFS hC hTS hFin hSC)

end Consensus.EpbsGoldilocks

end
