module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticCastCover
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Votes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusFirst
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTallyNative
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RefinedAncestry
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The voter cover at the cast

`CastVoterCover` (JointCarry.lean): at the state `A` the emitting `tryHead` of a later honest
HEAD reads, a set `S` of at least half the committee, each member equivocating or holding a
resolved ballot above the lock's block `b`, outnumbering the participants outside `S`. Stock
Goldilocks' transfers supply it: the next transfer from the previous slot's honest votes
(Goldilocks/Lemmas/Growing/AC/Next.lean:18-34), the first transfer from the lock's own write
(Transfer.lean:112-139).

* Next transfer (`a.slot - 1 > l.slot`): `S` is the seats of committee `a.slot - 1` honest at
  the horizon, more than half of it (`CommitteeHonestHalf`). Each casts a ballot of slot
  `a.slot - 1` (`honest_seat_casts`), above the lock (the induction hypothesis `hprior`), pooled
  and resolved at the cast before the freeze (`RelayedHeads`, `RelayedResolved`), so held and
  supported in the cast's views (`honest_votes_in_early_view`); honest seats emit once, and every
  held ballot of an honest seat was emitted, so none equivocates; every participant is a seat. -/

set_option linter.style.longFile 1600

public section

namespace Consensus.EpbsGoldilocks

open Family FGProjection.RunCuts

/-! ### The run -/

section Run

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **An honest HEAD's target shape** (`emitted_target_slot_le`, `emitted_target_pending`, C-rows'
TargetSlot.lean): every honest block of its target root is of its slot or earlier, and of its
slot only for a PENDING target. -/
theorem emitted_target_shape (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {c : HeadVote (Fintype.card V)} {j : Nat} (hc : EmittedAt r c j)
    {T : Beacon (Fintype.card V)} (hT : T ∈ HonestBlocks r) (hTr : T.root = c.target.root) :
    T.slot ≤ c.slot ∧ (T.slot = c.slot → c.target.status = .pending) := by
  have hcoh := heldBlocks_coherent hv hnc
  obtain ⟨T', hT', hT'r, hT's⟩ := emitted_target_slot_le hv hc
  obtain ⟨Q, hQ, hQa, hQh⟩ := emittedAt_iff.mp hc
  have hjl := emittedAt_lt_length hv hc
  have hcut : r.2.cutTime (j + 1) = Q.time := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hQ hQa
    simp only [Model.Run.cutTime, hev]; exact het
  have hT'H := store_subset_honestBlocks hv (z := r.2.key c.signer) (k := j + 1) hjl
    (hcut ▸ hQh) hT'
  obtain rfl : T' = T := hcoh.1 (honestBlocks_subset_held hT'H) (honestBlocks_subset_held hT)
    (hT'r.trans hTr.symm)
  exact ⟨hT's, fun hs => emitted_target_pending hv hc hT' hT'r hs⟩

/-- **An honest seat's ballot of the previous slot covers the lock at the cast.** An honest ballot
`c` of slot `a.slot - 1`, above the lock (`hprior`), pooled and resolved at the voter's cut
before the freeze (`RelayedHeads`, `RelayedResolved`; the pair case is impossible, honest seats
emitting once): `ballot_cover`. -/
private theorem seat_cover (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) {b : Beacon (Fintype.card V)}
    (hb : b ∈ q.frame.tree) (hbr : b.root = P.root) {l : Lock} (hPr : P.root = l.target.root)
    (hprior : ∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot →
      BallotAbove r l.target.root b)
    (hRH : RelayedHeads r (a.slot - 1) (r.2.key a.signer) j)
    (hRR : RelayedResolved r (a.slot - 1) (r.2.key a.signer) j)
    {c : HeadVote (Fintype.card V)} {jc : Nat} (hc : EmittedAt r c jc)
    (hcs : c.slot = a.slot - 1) (hlc : l.slot < c.slot)
    (hck : r.2.point.HonestAt (r.2.key c.signer) r.2.horizon) :
    c ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time false).held ∧
      c ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time false).support ∧
      Extends q.frame ⟨b.root, .pending⟩ c.target := by
  have hcoh := heldBlocks_coherent hv hnc
  obtain ⟨-, -, -, -, -, -, -, -, hFjP, -⟩ := castStore_facts hv hnc hq hqa hqh hP hb hbr
  have hjl : j < r.2.events.length := emittedAt_lt_length hv ha
  have hjH : r.2.cutTime j ≤ r.2.horizon := by
    have h1 := cutTime_le hv (Nat.le_succ j) (by omega : j + 1 ≤ r.2.events.length)
    have h2 : r.2.cutTime (j + 1) ≤ r.2.horizon := by
      simp only [Model.Run.cutTime, List.getElem?_eq_getElem hjl]
      exact ((show r.2.ExecutionValid from hv).in_horizon _ (List.getElem_mem hjl)).2
    exact h1.trans h2
  have hcj : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime j) :=
    fun hf => hck (r.2.point.faultyAt_mono hjH hf)
  have hjc : jc < j := by
    by_contra hn
    have h1 := cutTime_le hv (show j + 1 ≤ jc + 1 by omega)
      (by have := emittedAt_lt_length hv hc; omega)
    have h2 := emittedAt_time_lt hv hc ha (by omega)
    linarith
  obtain ⟨R, hR, hRr, T, hT, hTr, hRT⟩ := ballotAbove_iff.mp (hprior c jc hjc hc hlc)
  have hRP : R = P := hcoh.1 (honestBlocks_subset_held hR) (honestBlocks_subset_held hP)
    (hRr.trans hPr.symm)
  rw [hRP] at hRT
  refine ballot_cover hv hnc ha hq hqa hqh hA hP hb hbr (by omega) hcs ?_ hT hTr hRT
    (emitted_target_shape hv hnc hc hT hTr)
    (relayedResolved_iff.mp hRR c jc hc hcs T hT hTr (hFjP.trans hRT))
  rcases relayedHeads_iff.mp hRH c jc hc hcs with h |
      ⟨c₁, c₂, -, h1, -, hk1, -, hs1, -, ⟨u₁, -, hm1⟩, -⟩
  · exact h
  · obtain ⟨j₁, -, he₁⟩ := pool_ballot_emitted hv (i := j) hjl.le hm1 (by rw [hk1]; exact hcj)
    exact absurd (honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) c₁ c j₁ jc he₁ hc hk1
      (hs1.trans hcs.symm)) h1

open Family CallLog in
/-- **A regular read's support is early**: an honest regular tally of event `i` reads the
erased pre-event state in the pre-event erased frame, and supports only ballots in its early
view (cut `ts s + 2Δ`) there (`regularTally_native`). -/
private theorem regular_early (hv : (epbsSystem ep V).Valid r) {w : V} {i : Nat}
    {R : Tally (Fintype.card V)} (hR : R ∈ Reads.talliesAt r w i) (hk : R.kind = .regular) :
    let L := Reads.atCut r w i
    R.frame = eraseFrame (Goldilocks.Node.frame L.node) ∧
      R.heads.support ⊆ ((eraseState L.node.ac).headView
        (eraseFrame (Goldilocks.Node.frame L.node)) R.slot
        (.of (4 * r.1.ΔAC * R.slot + 2 * r.1.ΔAC))).support := by
  intro L
  obtain ⟨t, s, -, -, -, -, hRe⟩ := regularTally_native (y := w) (i := i)
    ((mem_talliesAt_iff hv).trans (by simp only [tallyDelta_eq]))
    (fun {e} he {ℓ} hℓ => eventLog_ac_step r hv he hℓ) hR hk
  subst hRe
  exact ⟨rfl, fun a ha => ha⟩

omit [Fintype V] [DecidableEq V] in
/-- Ancestry into a parentless block is equality. -/
private theorem anc_parentless {n : Nat} {S : Set (Beacon n)} {B C : Beacon n}
    (h : Goldilocks.Anc S B C) (hC : C.parent = none) : B = C := by
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨D, -, hDC⟩
  · rfl
  · obtain ⟨-, -, hp⟩ := hDC
    rw [hC] at hp
    cases hp

/-- **A ballot above a non-genesis node of an honest read's frame is off genesis.** -/
private theorem target_off_genesis (hv : (epbsSystem ep V).Valid r) {w : V} {i : Nat}
    {R : Tally (Fintype.card V)} (hR : R ∈ Reads.talliesAt r w i) (hk : R.kind = .regular)
    {f y : Node} (hfy : Extends R.frame f y) {Bf : Beacon (Fintype.card V)}
    (hBf : Bf ∈ R.frame.tree) (hBfr : Bf.root = f.root)
    (hfg : f.root ≠ (Family.params (Reads.atCut r w i)).genesisRoot) :
    y.root ≠ (Family.params (Reads.atCut r w i)).genesisRoot := by
  intro hyg
  obtain ⟨hf, -⟩ := regular_early hv hR hk
  have hinj := erased_frame_root_unique (Reads.atCut r w i)
  rw [hf] at hfy hBf
  have hfy' : Extends (eraseFrame (Goldilocks.Node.frame (Reads.atCut r w i).node))
      ⟨Bf.root, f.status⟩ y := by rw [hBfr]; exact hfy
  obtain ⟨C, hC, hCr, hBC⟩ := anc_of_extends (fun B hB C hC h => hinj B hB C hC h) hBf hfy'
  obtain ⟨D, hD, rfl⟩ := hC
  have hacc := Goldilocks.Store.accepted_tree _ _ _ _
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w i)).1
  have hDg := hacc.2.1.1 hD.1 hacc.2.2.1 (show D.root = _ from hCr.trans hyg)
  have hpar : (eraseBlock D).parent = none := by rw [hDg]; rfl
  have := anc_parentless hBC hpar
  exact hfg (hBfr.symm.trans (congrArg Goldilocks.Block.root this |>.trans hCr |>.trans hyg))

/-- Refined extension in the honest tree, from an honest block at its start, reaches an honest
block at its end. -/
private theorem honest_anc_of_runExtends (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {y z : Node} (h : RunExtends r y z)
    {Y Z : Beacon (Fintype.card V)} (hY : Y ∈ HonestBlocks r) (hYr : Y.root = y.root)
    (hZ : Z ∈ HonestBlocks r) (hZr : Z.root = z.root) : Goldilocks.Anc (HonestBlocks r) Y Z := by
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  obtain ⟨C₀, -, hext⟩ := runExtends_iff.mp h
  have hext' : Extends ⟨HonestBlocks r, C₀, ∅⟩ ⟨Y.root, y.status⟩ z := by rw [hYr]; exact hext
  obtain ⟨C, hC, hCr, hYC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, C₀, ∅⟩) hinj hY hext'
  obtain rfl : C = Z := hinj hC hZ (hCr.trans hZr.symm)
  exact hYC

/-- `regularMajority_successor_cover` (SuccessorCover.lean) keeping the cover's size: the cover
is the read's score set at `p`. -/
private theorem regular_score_cover {n : Nat} (R M : Declaration n Node)
    (p q : Node → Prop) (hRM : ∀ a ∈ R.support, HoldsOrEquivocates M a)
    (hMR : ∀ a ∈ M.held, HoldsOrEquivocates R a)
    (hSupport : ∀ a ∈ R.support, p a.target → (∀ b ∈ M.held, b.signer = a.signer → b = a) →
      a ∈ M.support ∧ q a.target)
    (hR : R.participants.card < 2 * R.score p) :
    ∃ S : Finset (Fin n), M.participants.card < 2 * S.card ∧ R.score p ≤ S.card ∧
      ∀ k ∈ S, ∃ a ∈ M.held, a.signer = k ∧ a ∈ M.support ∧ q a.target ∧
        ∀ b ∈ M.held, b.signer = k → b = a := by
  classical
  have relay {D : Declaration n Node} {a : HeadVote n} (ha : HoldsOrEquivocates D a) :
      a.signer ∈ D.participants ∧
      ((D.held.filter fun b => b.signer = a.signer).card ≤ 1 → a ∈ D.held) := by
    rcases holdsOrEquivocates_iff.mp ha with h | ⟨b, hb, c, hc, hbc, -, -, hba, hca, -⟩
    · exact ⟨Finset.mem_image.mpr ⟨a, h, rfl⟩, fun _ => h⟩
    · refine ⟨Finset.mem_image.mpr ⟨b, hb, hba⟩, fun h => ?_⟩
      exact (hbc (Finset.card_le_one.mp h b (Finset.mem_filter.mpr ⟨hb, hba⟩)
        c (Finset.mem_filter.mpr ⟨hc, hca⟩))).elim
  have hpart : M.participants ⊆ R.participants := by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    exact (relay (hMR a ha)).1
  let S := R.participants.filter fun k =>
    let own := R.held.filter fun a => a.signer = k
    if 1 < own.card then false = true else ∃ a ∈ own, a ∈ R.support ∧ p a.target
  have hscore : R.score p ≤ S.card := by
    unfold Declaration.score
    apply Finset.card_le_card
    intro k hk
    simp only [S, Finset.mem_filter] at hk ⊢
    exact hk
  refine ⟨S, (Finset.card_le_card hpart).trans_lt (hR.trans_le (by omega)), hscore,
    fun k hk => ?_⟩
  have hs := (Finset.mem_filter.mp hk).2
  dsimp only at hs
  split at hs
  · cases hs
  rename_i hsize
  obtain ⟨a, haOwn, hSa, hpa⟩ := hs
  obtain ⟨ha, rfl⟩ := Finset.mem_filter.mp haOwn
  have huniq : ∀ b ∈ M.held, b.signer = a.signer → b = a := by
    intro b hb hba
    have hc : (R.held.filter fun c => c.signer = b.signer).card ≤ 1 := by
      rw [hba]; omega
    exact Finset.card_le_one.mp (Nat.le_of_not_gt hsize)
      b (Finset.mem_filter.mpr ⟨(relay (hMR b hb)).2 hc, hba⟩) a
      (Finset.mem_filter.mpr ⟨ha, rfl⟩)
  have haM : a ∈ M.held := by
    apply (relay (hRM a hSa)).2
    exact Finset.card_le_one.mpr fun b hb c hc =>
      (huniq b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2).trans
        (huniq c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2).symm
  obtain ⟨hMa, hqa⟩ := hSupport a hSa hpa huniq
  exact ⟨a, haM, rfl, hMa, hqa, huniq⟩

/-- The score grows with its positive predicate. -/
private theorem score_mono {n : Nat} (d : Declaration n Node) {p p' : Node → Prop}
    (h : ∀ y, p y → p' y) : d.score p ≤ d.score p' := by
  classical
  unfold Declaration.score
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter] at hk ⊢
  refine ⟨hk.1, ?_⟩
  have h2 := hk.2
  split_ifs at h2 ⊢
  obtain ⟨v, hv, hs, hp⟩ := h2
  exact ⟨v, hv, hs, h _ hp⟩

/-- A node of a frame block's root extends the block's PENDING node. -/
private theorem extends_pending_target {n : Nat} {Φ : Frame n} {b : Beacon n} (hb : b ∈ Φ.tree)
    {y : Node} (hy : b.root = y.root) : Extends Φ ⟨b.root, .pending⟩ y := by
  by_cases hs : y.status = .pending
  · have : y = ⟨b.root, .pending⟩ := by cases y; simp_all
    rw [this]
  · exact Relation.ReflTransGen.single ⟨b, hb, rfl, Or.inl ⟨rfl, hy.symm, hs⟩⟩

/-- The regular read's majority above `f` transfers to the next cast, preserving any
refined prefix `y` below `f`. No half-committee lower bound on the score is needed, and `f` may
be of the genesis root (`regularSupport_in_successor_any`). -/
theorem regular_score_cover_at_any (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    {v₀ : V} {j' s : Nat} {q' : Tally (Fintype.card V)} {x' : Node}
    (hRR : RegularRead r v₀ j' q' s x') (hj'z : evtTime r j' ≤ z)
    (hg : g ≤ 4 * r.1.ΔAC * s)
    (hrs : ∀ k ≤ j', RestartAt r v₀ k → evtTime r k ≤ 4 * r.1.ΔAC * s)
    {f y : Node} (hfx : Extends q'.frame f x')
    (hyf : RunExtends r y f) {P : Beacon (Fintype.card V)}
    (hP : P ∈ HonestBlocks r) (hPr : P.root = y.root)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hbs : a.slot = s + 1)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    {b : Beacon (Fintype.card V)} (hb : b ∈ q.frame.tree) (hbr : b.root = P.root) :
    let M := AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time false
    ∃ S : Finset (Fin (Fintype.card V)), M.participants.card < 2 * S.card ∧
      q'.heads.score (Extends q'.frame f) ≤ S.card ∧
      ∀ k ∈ S, ∃ c ∈ M.held, c.signer = k ∧ c ∈ M.support ∧ Extends q.frame y c.target ∧
        ∀ d ∈ M.held, d.signer = k → d = c := by
  intro M
  obtain ⟨hj'l, hv₀, hq', hkreg, hq's, hgc⟩ := regularRead_iff.mp hRR
  obtain ⟨⟨hLH, hLB, hLE, -⟩, -, has, -, -, -, -, hAH, -, -, hKeyed, -⟩ := castState_iff.mp hA
  have hjl1 : j + 1 ≤ r.2.events.length := emittedAt_lt_length hv ha
  have hcut : r.2.cutTime (j + 1) = q.time := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hq hqa
    simp only [Model.Run.cutTime, hev]; exact het
  have hvh : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (j + 1)) := hcut ▸ hqh
  have hcoh := heldBlocks_coherent hv hnc
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  obtain ⟨st, hst, hstH, -, -, _, hFP, -, hFPv, -⟩ := castStore_facts hv hnc hq hqa hqh hP hb hbr
  have hsubv := store_subset_honestBlocks hv (z := v₀) (k := j' + 1) (Nat.succ_le_of_lt hj'l) hv₀
  have hsubv' : (Reads.atCut r v₀ j').node.fg.tree ⊆ HonestBlocks r :=
    (store_grows_atCut_succ v₀).trans hsubv
  have hRM := regularRead_relayed_to_castView hv hnet (A := A) (Q := q) hRR hg ha hbs hjz has hLH
  have hMR := regularRead_holds_castView_of_service hv hnet (A := A) (w := q)
    hRR hj'z hg hrs ha hbs has hAH
  have hscore : q'.heads.participants.card < 2 * q'.heads.score (Extends q'.frame f) :=
    ((Confirmation.deepest_spec (hq's.symm ▸ hgc)).1.2).trans_le (Nat.mul_le_mul_left 2
      (score_mono _ fun _ hy => hfx.trans hy))
  apply regular_score_cover q'.heads M (Extends q'.frame f) (Extends q.frame y) hRM hMR _ hscore
  intro c hc hfc huniq
  have hyc := runExtends_trans hyf (runExtends_of_tally hv hj'l hv₀ hq' hfc)
  have hearly := (regular_early hv hq' hkreg).2 hc
  rw [hq's] at hearly
  have hline : ∀ B ∈ (Reads.atCut r v₀ j').node.fg.tree, B.root = c.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key a.signer) j).node.fg.F B ∧
      (B ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree →
        ∀ F ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree,
          F.root = q.frame.F.root →
          (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.Anc F B) := by
    intro B hB hBr
    have hPB := honest_anc_of_runExtends hv hnc hyc hP hPr (hsubv' hB) hBr
    refine ⟨hFPv.trans hPB, fun hBpost F hF hFr => ?_⟩
    have hFH := store_subset_honestBlocks hv hjl1 hvh hF
    have hstF : st.F ∈ HonestBlocks r := by
      by_cases he : st.F = P
      · exact he ▸ hP
      · exact hstH (Goldilocks.Anc.mem hFP he).1
    have hFr' : F.root = st.F.root := by rw [hFr, hst]; rfl
    obtain rfl : F = st.F := hinj hFH hstF hFr'
    exact store_anc_of_held_anc hcoh
      (Goldilocks.Anc.mono honestBlocks_subset_held ((hFP.mono hstH).trans hPB)) hBpost
  obtain ⟨hsu, hy⟩ := regularSupport_in_successor_any hv hnc hnet hRR hg ha hbs hjz hq hqa
    hLH hLB hLE hKeyed has hc hearly huniq
    (fun B hB _ hBg u hu => stamp_of_block_entry hv hnc hB hBg hu) hline
  exact ⟨hsu, runExtends_in_cast hv hnc hq hqa hjl1 hvh hyc ⟨b, hb, hbr.trans hPr⟩ hy⟩

/-- `regular_score_cover_at_any` under its original off-genesis premises. -/
theorem regular_score_cover_at (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    {v₀ : V} {j' s : Nat} {q' : Tally (Fintype.card V)} {x' : Node}
    (hRR : RegularRead r v₀ j' q' s x') (hj'z : evtTime r j' ≤ z)
    (hg : g ≤ 4 * r.1.ΔAC * s)
    (hrs : ∀ k ≤ j', RestartAt r v₀ k → evtTime r k ≤ 4 * r.1.ΔAC * s)
    {f y : Node} (hfx : Extends q'.frame f x')
    (_hFB : ∃ B ∈ q'.frame.tree, B.root = f.root) (_hfg : f.root ≠ ep.genesisRoot)
    (hyf : RunExtends r y f) {P : Beacon (Fintype.card V)}
    (hP : P ∈ HonestBlocks r) (hPr : P.root = y.root)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hbs : a.slot = s + 1)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    {b : Beacon (Fintype.card V)} (hb : b ∈ q.frame.tree) (hbr : b.root = P.root) :
    let M := AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time false
    ∃ S : Finset (Fin (Fintype.card V)), M.participants.card < 2 * S.card ∧
      q'.heads.score (Extends q'.frame f) ≤ S.card ∧
      ∀ k ∈ S, ∃ c ∈ M.held, c.signer = k ∧ c ∈ M.support ∧ Extends q.frame y c.target ∧
        ∀ d ∈ M.held, d.signer = k → d = c :=
  regular_score_cover_at_any hv hnc hnet hRR hj'z hg hrs hfx hyf hP hPr ha hjz hbs hq hqa hqh hA
    hb hbr

/-- **The first transfer's cover at the cast.** For a fast lock `l` written by an honest read
`q'` of slot `l.slot` (`WrittenBy`, `FastWriter`), held at a cut `n` by `z`, an honest block `P`
at `l.target`'s root with erasure `b` in the cast frame, and an honest HEAD `a` of slot
`l.slot + 1` cast by `z` at its cast state `A`: at least half the committee, each member
equivocating in the cast's views or holding a supported ballot there above `l.target`,
outnumbering the participants outside the set or equivocating. A regular writer's score set at
its fast node (stock Transfer.lean:112-139); an optimistic writer's three-quarter quorum of
supporters, whose faulty members are fewer than half the committee (`CommitteeHonestHalf`). -/
theorem first_transfer_cover_of_service (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time}
    (hnet : NetService r g z) (hzH : z ≤ r.2.horizon) {σ : Nat} (hCH : CommitteeHonestHalf r σ)
    (hgσ : g ≤ 4 * r.1.ΔAC * σ) {l : Lock} {n : Nat} (hσl : σ ≤ l.slot)
    (hnl : n ≤ r.2.events.length) (hnz : r.2.cutTime n ≤ z)
    {v₀ : V} {j' : Nat} {q' : Tally (Fintype.card V)} {x : Node}
    (hW : WrittenBy r l n v₀ j' q' x) (hFW : FastWriter r l v₀ j' q') (hlfast : l.fast = true)
    (hrs : ∀ k ≤ j', RestartAt r v₀ k → evtTime r k ≤ 4 * r.1.ΔAC * l.slot)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = l.target.root)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hls : a.slot = l.slot + 1)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    {b : Beacon (Fintype.card V)} (hb : b ∈ q.frame.tree) (hbr : b.root = P.root) :
    let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
    let Φ := q.frame
    let t := q.time
    ∃ S : Finset (Fin sp.n), sp.committeeSize ≤ 2 * S.card ∧
      (∀ k ∈ S, k ∈ (AC.views sp A Φ t false).participants ∧
        (1 < ((AC.views sp A Φ t false).held.filter
            fun (v : HeadVote sp.n) => v.signer = k).card ∨
          ∃ c ∈ (AC.views sp A Φ t false).held, c.signer = k ∧
            c ∈ (AC.views sp A Φ t false).support ∧ Extends Φ l.target c.target)) ∧
      ((AC.views sp A Φ t false).participants.filter fun k => k ∉ S ∨
        1 < ((AC.views sp A Φ t false).held.filter
          fun (v : HeadVote sp.n) => v.signer = k).card).card < S.card := by
  intro sp Φ t
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨hj'n, hj'l, hv₀, hq', hq's, hRP, hconf, hlx⟩ := writtenBy_iff.mp hW
  rcases Compat.confirms_iff.mp hconf with ⟨hkreg, -⟩ | ⟨hkopt, -⟩
  · -- a regular writer: its score set at the fast node `f`
    obtain ⟨f, x', hlf, hfx, hc', hCf, ⟨Bf, hBf, hBfr⟩, hfg⟩ := fastWriter_iff.mp hFW hkreg hlfast
    have hgc : Confirmation.getConfirmation q'.frame q'.slot q'.heads = some x' := by
      rcases Compat.confirms_iff.mp hc' with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · rw [hkreg] at h; cases h
    have hRR : RegularRead r v₀ j' q' l.slot x' :=
      regularRead_iff.mpr ⟨hj'l, hv₀, hq', hkreg, hq's, hq's ▸ hgc⟩
    have hg' : g ≤ 4 * r.1.ΔAC * l.slot :=
      hgσ.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hσl) (by linarith))
    have hj'z : evtTime r j' ≤ z :=
      (cutTime_le hv (Nat.succ_le_of_lt hj'n) hnl).trans hnz
    obtain ⟨S, hSp, hSs, hSm⟩ : ∃ S : Finset (Fin sp.n),
        (AC.views sp A Φ t false).participants.card < 2 * S.card ∧
        q'.heads.score (Extends q'.frame f) ≤ S.card ∧
        ∀ k ∈ S, ∃ c ∈ (AC.views sp A Φ t false).held, c.signer = k ∧
          c ∈ (AC.views sp A Φ t false).support ∧ Extends Φ l.target c.target ∧
          ∀ d ∈ (AC.views sp A Φ t false).held, d.signer = k → d = c :=
      regular_score_cover_at hv hnc hnet hRR hj'z hg' hrs hfx
        ⟨Bf, hBf, hBfr⟩ hfg hlf hP hPr ha hjz hls hq hqa hqh hA hb hbr
    have hCf' : min (Fintype.card V) ep.headSeats ≤
        2 * q'.heads.score (Extends q'.frame f) := hCf
    have hSsub : S ⊆ (AC.views sp A Φ t false).participants := fun k hk =>
      let ⟨c, hc, hck, _⟩ := hSm k hk
      Finset.mem_image.mpr ⟨c, hc, hck⟩
    refine ⟨S, ?_, fun k hk => ?_, ?_⟩
    · change min (Fintype.card V) ep.headSeats ≤ 2 * S.card
      omega
    · obtain ⟨c, hc, hck, hsu, hext, -⟩ := hSm k hk
      exact ⟨hSsub hk, Or.inr ⟨c, hc, hck, hsu, hext⟩⟩
    · refine (Finset.card_le_card (t := (AC.views sp A Φ t false).participants \ S)
        fun k hk => ?_).trans_lt ?_
      · obtain ⟨hkp, hko⟩ := Finset.mem_filter.mp hk
        refine Finset.mem_sdiff.mpr ⟨hkp, fun hkS => ?_⟩
        rcases hko with h | h
        · exact h hkS
        · obtain ⟨c, -, -, -, -, huniq⟩ := hSm k hkS
          exact absurd (signer_filter_card_le_one _ k c huniq) (by omega)
      · rw [Finset.card_sdiff_of_subset hSsub]
        omega
  · exact optimistic_cast_cover hv hnc hnet hzH hCH hgσ hσl hW hkopt
      (runExtends_iff.mpr ⟨P, hP, .refl⟩) hP hPr
      ha hjz hls hq hqa hqh hA hb hbr

/-- The first-transfer cover in a drained run. -/
theorem first_transfer_cover (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {σ : Nat} (hCH : CommitteeHonestHalf r σ)
    (hgσ : g ≤ 4 * r.1.ΔAC * σ) {l : Lock} {n : Nat} (hσl : σ ≤ l.slot)
    (hnl : n ≤ r.2.events.length) (hnz : r.2.cutTime n ≤ z)
    {v₀ : V} {j' : Nat} {q' : Tally (Fintype.card V)} {x : Node}
    (hW : WrittenBy r l n v₀ j' q' x) (hFW : FastWriter r l v₀ j' q') (hlfast : l.fast = true)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = l.target.root)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hls : a.slot = l.slot + 1)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    {b : Beacon (Fintype.card V)} (hb : b ∈ q.frame.tree) (hbr : b.root = P.root) :
    let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
    let Φ := q.frame
    let t := q.time
    ∃ S : Finset (Fin sp.n), sp.committeeSize ≤ 2 * S.card ∧
      (∀ k ∈ S, k ∈ (AC.views sp A Φ t false).participants ∧
        (1 < ((AC.views sp A Φ t false).held.filter
            fun (v : HeadVote sp.n) => v.signer = k).card ∨
          ∃ c ∈ (AC.views sp A Φ t false).held, c.signer = k ∧
            c ∈ (AC.views sp A Φ t false).support ∧ Extends Φ l.target c.target)) ∧
      ((AC.views sp A Φ t false).participants.filter fun k => k ∉ S ∨
        1 < ((AC.views sp A Φ t false).held.filter
          fun (v : HeadVote sp.n) => v.signer = k).card).card < S.card := by
  refine first_transfer_cover_of_service hv hnc hD.2.2.2.1.1 hD.2.2.2.2.2 hCH
    hgσ hσl hnl hnz hW hFW hlfast ?_ hP hPr ha hjz hls hq hqa hqh hA hb hbr
  intro k hk hr
  obtain ⟨hj'n, hj'l, hv₀, -⟩ := writtenBy_iff.mp hW
  have hle := Family.evtTime_le_evtTime hv hk hj'l
  have hj'z := (cutTime_le hv (Nat.succ_le_of_lt hj'n) hnl).trans hnz
  have hhon : r.2.point.HonestAt v₀ (evtTime r k) :=
    fun hf => hv₀ (r.2.point.faultyAt_mono hle hf)
  obtain ⟨-, -, -, -, -, hrestart⟩ := hD.2.2.2.1
  have hΔ := r.1.ΔAC_pos
  have hg : g ≤ 4 * r.1.ΔAC * l.slot :=
    hgσ.trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hσl) (by linarith))
  exact (hrestart v₀ k hhon hr (hle.trans hj'z)).trans (max_le hg (by positivity))

/-- **`seat_cover` with a slot floor**: the lock enters only through its root `ρ` and its slot
`m`. An honest ballot `c` of slot `a.slot - 1` above `m`, where every earlier honest ballot above
`m` is above `ρ`, is held and supported in the cast's views and above the frame block `b` of `ρ`. -/
theorem seat_cover_floor (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) {b : Beacon (Fintype.card V)}
    (hb : b ∈ q.frame.tree) (hbr : b.root = P.root) {ρ m : Nat} (hPr : P.root = ρ)
    (hprior : ∀ b j', j' < j → EmittedAt r b j' → m < b.slot → BallotAbove r ρ b)
    (hRH : RelayedHeads r (a.slot - 1) (r.2.key a.signer) j)
    (hRR : RelayedResolved r (a.slot - 1) (r.2.key a.signer) j)
    {c : HeadVote (Fintype.card V)} {jc : Nat} (hc : EmittedAt r c jc)
    (hcs : c.slot = a.slot - 1) (hlc : m < c.slot)
    (hck : r.2.point.HonestAt (r.2.key c.signer) r.2.horizon) :
    c ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time false).held ∧
      c ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time false).support ∧
      Extends q.frame ⟨b.root, .pending⟩ c.target :=
  seat_cover (l := ⟨⟨ρ, .pending⟩, m, false, 0⟩) hv hnc ha hq hqa hqh hA hP hb hbr hPr hprior hRH
    hRR hc hcs hlc hck

/-- **The later-slot voter cover** (the next transfer, stock Goldilocks/Lemmas/Growing/AC/
Next.lean:18-34). In a drained run with the committee bound from `σ`, at an honest HEAD `a`
cast by `z` at its cast state `A`, for a slot floor `m` with `σ ≤ m` and `m + 1 < a.slot`, an
honest block `P` with erasure `b` in the cast frame, and every earlier honest ballot above `m`
above `P` (`hprior`), with the cast's relays: the seats of committee `a.slot - 1` honest at the
horizon, more than half of it, each hold one ballot in the cast's views, supported and above
`b`, and outnumber the other participants. -/
theorem laterSlot_voterCover_of_service (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time}
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hzH : z ≤ r.2.horizon) {σ : Nat} (hCH : CommitteeHonestHalf r σ)
    (hgσ : g ≤ 4 * r.1.ΔAC * σ) {m : Nat} (hσl : σ ≤ m)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hnext : m + 1 < a.slot)
    (hprior : ∀ b j', j' < j → EmittedAt r b j' → m < b.slot → BallotAbove r P.root b)
    (hRH : RelayedHeads r (a.slot - 1) (r.2.key a.signer) j)
    (hRR : RelayedResolved r (a.slot - 1) (r.2.key a.signer) j)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    {b : Beacon (Fintype.card V)} (hb : b ∈ q.frame.tree) (hbr : b.root = P.root) :
    let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
    let Φ := q.frame
    let t := q.time
    ∃ S : Finset (Fin sp.n), sp.committeeSize ≤ 2 * S.card ∧
      (∀ k ∈ S, k ∈ (AC.views sp A Φ t false).participants ∧
        (1 < ((AC.views sp A Φ t false).held.filter
            fun (v : HeadVote sp.n) => v.signer = k).card ∨
          ∃ c ∈ (AC.views sp A Φ t false).held, c.signer = k ∧
            c ∈ (AC.views sp A Φ t false).support ∧
            Extends Φ ⟨b.root, .pending⟩ c.target)) ∧
      ((AC.views sp A Φ t false).participants.filter fun k => k ∉ S ∨
        1 < ((AC.views sp A Φ t false).held.filter
          fun (v : HeadVote sp.n) => v.signer = k).card).card < S.card := by
  intro sp Φ t
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hPr : P.root = P.root := rfl
  let _ : DecidablePred fun k : Fin (Fintype.card V) =>
      r.2.point.HonestAt (r.2.key k) r.2.horizon := Classical.decPred _
  set S := (r.2.sel (.c1 (a.slot - 1))).filter
    (fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon) with hSdef
  have hawake : ∀ v t, max g 0 ≤ t → t ≤ r.2.horizon → r.2.point.HonestAt v t →
      r.1.awake v t = true := hH.2.1.2
  have hta := (emittedAt_time hv ha).1
  have hcast : (4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC : Time) ≤ z := by
    have h1 : ((a.slot - 1 : Nat) : Int) = (a.slot : Int) - 1 := by omega
    rw [h1]
    linarith
  have hgs : g ≤ 4 * r.1.ΔAC * ((a.slot - 1 : Nat) - 1 : Nat) := by
    refine hgσ.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact_mod_cast (show σ ≤ a.slot - 1 - 1 by omega)
  -- each horizon-honest seat holds one ballot, supported and above `b`
  have seat : ∀ k ∈ S, ∃ c ∈ (AC.views sp A Φ t false).held, c.signer = k ∧
      c ∈ (AC.views sp A Φ t false).support ∧ Extends Φ ⟨b.root, .pending⟩ c.target ∧
      ∀ c' ∈ (AC.views sp A Φ t false).held, c'.signer = k → c' = c := by
    intro k hk
    obtain ⟨hkS, hkh⟩ := Finset.mem_filter.mp hk
    obtain ⟨c, jc, hc, hck, hcs⟩ := honest_seat_casts hv hzH hawake (a.slot - 1) (by omega)
      hgs hcast k hkS hkh
    have hck' : r.2.point.HonestAt (r.2.key c.signer) r.2.horizon := hck ▸ hkh
    obtain ⟨h1, h2, h3⟩ := seat_cover_floor hv hnc ha hq hqa hqh hA hP hb hbr hPr hprior hRH hRR hc
      hcs (by omega) hck'
    exact ⟨c, h1, hck, h2, h3, fun c' hc' hk' =>
      views_seat_unique hv ha hA hc hcs hck' hc' (hk'.trans hck.symm)⟩
  have own : ∀ k : Fin sp.n, k ∈ S → ((AC.views sp A Φ t false).held.filter
      fun (v : HeadVote sp.n) => v.signer = k).card ≤ 1 := by
    intro k hk
    obtain ⟨c, -, -, -, -, huniq⟩ := seat k hk
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    obtain ⟨hx, hxk⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy, hyk⟩ := Finset.mem_filter.mp hy
    exact (huniq x hx hxk).trans (huniq y hy hyk).symm
  have hsub := views_participants_seated hv hA
  have hcard : (r.2.sel (.c1 (a.slot - 1))).card = min (Fintype.card V) ep.headSeats := by
    have h := (show r.2.ExecutionValid from hv).selValid (.c1 (a.slot - 1))
    change (r.2.sel (.c1 (a.slot - 1))).card = min ep.headSeats (Fintype.card V) at h
    rw [h, min_comm]
  have hhalf := committeeHonestHalf_iff.mp hCH (a.slot - 1) (by omega) (by
    have h1 : ((a.slot - 1 : Nat) : Int) = (a.slot : Int) - 1 := by omega
    rw [h1]; linarith)
  have hsplit : S.card + ((r.2.sel (.c1 (a.slot - 1))).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card =
      (r.2.sel (.c1 (a.slot - 1))).card := by
    rw [hSdef]
    convert Finset.card_filter_add_card_filter_not (s := r.2.sel (.c1 (a.slot - 1)))
      (fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon)
  have hhalf' : 2 * ((r.2.sel (.c1 (a.slot - 1))).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card <
      min (Fintype.card V) ep.headSeats := by
    convert hhalf
  have hSsub : S ⊆ r.2.sel (.c1 (a.slot - 1)) := Finset.filter_subset _ _
  refine ⟨S, ?_, fun k hk => ?_, ?_⟩
  · change min (Fintype.card V) ep.headSeats ≤ 2 * S.card
    omega
  · obtain ⟨c, hc, hck, hcs, hext, -⟩ := seat k hk
    exact ⟨Finset.mem_image.mpr ⟨c, hc, hck⟩, Or.inr ⟨c, hc, hck, hcs, hext⟩⟩
  · have hlt : (r.2.sel (.c1 (a.slot - 1)) \ S).card < S.card := by
      rw [Finset.card_sdiff_of_subset hSsub]; omega
    refine lt_of_le_of_lt (Finset.card_le_card fun k hk => ?_) hlt
    simp only [Finset.mem_filter] at hk
    obtain ⟨hkp, hko⟩ := hk
    refine Finset.mem_sdiff.mpr ⟨hsub hkp, fun hkS => ?_⟩
    rcases hko with h | h
    · exact h hkS
    · exact absurd (own k hkS) (by omega)

/-- The later-slot voter cover in a drained run. -/
theorem laterSlot_voterCover (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {σ : Nat} (hCH : CommitteeHonestHalf r σ)
    (hgσ : g ≤ 4 * r.1.ΔAC * σ) {m : Nat} (hσl : σ ≤ m)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hnext : m + 1 < a.slot)
    (hprior : ∀ b j', j' < j → EmittedAt r b j' → m < b.slot → BallotAbove r P.root b)
    (hRH : RelayedHeads r (a.slot - 1) (r.2.key a.signer) j)
    (hRR : RelayedResolved r (a.slot - 1) (r.2.key a.signer) j)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    {b : Beacon (Fintype.card V)} (hb : b ∈ q.frame.tree) (hbr : b.root = P.root) :
    let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
    let Φ := q.frame
    let t := q.time
    ∃ S : Finset (Fin sp.n), sp.committeeSize ≤ 2 * S.card ∧
      (∀ k ∈ S, k ∈ (AC.views sp A Φ t false).participants ∧
        (1 < ((AC.views sp A Φ t false).held.filter
            fun (v : HeadVote sp.n) => v.signer = k).card ∨
          ∃ c ∈ (AC.views sp A Φ t false).held, c.signer = k ∧
            c ∈ (AC.views sp A Φ t false).support ∧
            Extends Φ ⟨b.root, .pending⟩ c.target)) ∧
      ((AC.views sp A Φ t false).participants.filter fun k => k ∉ S ∨
        1 < ((AC.views sp A Φ t false).held.filter
          fun (v : HeadVote sp.n) => v.signer = k).card).card < S.card :=
  laterSlot_voterCover_of_service hv hnc hD.2.2.1 hD.2.2.2.2.2 hCH hgσ hσl
    hP ha hjz hnext hprior hRH hRR hq hqa hqh hA hb hbr

/-- **The voter cover at the cast** (`CastVoterCover`). The next transfer: the seats of committee
`a.slot - 1` honest at the horizon. -/
theorem castVoterCover_holds (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {σ : Nat} {g z : Time} : CastVoterCover r σ g z := by
  refine castVoterCover_iff.mpr ?_
  intro aR u hD hCH hgσ l n hl hnl hnz P hP hPr a j ha hjz hlt hprior hRH hRR q hq hqa hqh A hA sp
    Φ t b hb hbr hFb
  have hH := hD.2.2.1
  have hzH : z ≤ r.2.horizon := hD.2.2.2.2.2
  have hnet : NetService r g z := hD.2.2.2.1.1
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hσl := jointLock_slot_ge hl
  by_cases hnext : l.slot + 1 < a.slot
  · exact laterSlot_voterCover hv hnc hD hCH hgσ hσl hP ha hjz hnext
      (fun b j' hj' hb' hs => hPr ▸ hprior b j' hj' hb' hs) hRH hRR hq hqa hqh hA hb hbr
  · -- the first transfer: the lock's writing read is of the previous slot
    have hls : a.slot = l.slot + 1 := by omega
    obtain ⟨v₀, j', q', x, hW, -, hFW⟩ := jointLock_writer_fast hv hl
    have hlfast : l.fast = true := by
      rcases jointLock_iff.mp hl with h | ⟨_, _, _, _, _, _, _, _, _, _, _, hf, _⟩
      · obtain ⟨-, -, -, -, hf, -⟩ := honestFastLock_iff.mp h
        exact hf
      · exact hf
    obtain ⟨S, hle, hcov, hlt⟩ := first_transfer_cover hv hnc hD hCH hgσ hσl hnl hnz hW hFW
      hlfast hP hPr ha hjz hls hq hqa hqh hA hb hbr
    refine ⟨S, hle, fun k hk => ?_, hlt⟩
    obtain ⟨hp, h | ⟨c, hc, hck, hsu, hext⟩⟩ := hcov k hk
    · exact ⟨hp, Or.inl h⟩
    · exact ⟨hp, Or.inr ⟨c, hc, hck, hsu,
        (extends_pending_target hb (hbr.trans hPr)).trans hext⟩⟩


/-- **The first-successor cover of a fast source** (`StatusFirstCountFast`), from each fast
source's writing read (`WrittenBy`, `FastWriter`; `lock_writer_atCut_fast`,
`jointLock_writer_fast`), under the committee bound from `σ`: the source's block in the cast
frame is the erasure of an honest store block, and `first_transfer_cover` at the cast state
gives the cover; the cast's views are its tally's (`WalkInput`). Stock's optimistic and regular
first transfers, Transfer.lean:112-139. -/
theorem statusFirstCountFast_of_writers (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {σ : Nat} (hCH : CommitteeHonestHalf r σ)
    (hgσ : g ≤ 4 * r.1.ΔAC * σ) {Q : Lock → Nat → Prop} (hσ : ∀ L n, Q L n → σ ≤ L.slot)
    (hQn : ∀ L n, Q L n → n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z)
    (hW : ∀ L n, Q L n → L.fast = true →
      ∃ v j q x, WrittenBy r L n v j q x ∧ FastWriter r L v j q) :
    StatusFirstCountFast r Q z := by
  refine statusFirstCountFast_iff.mpr (statusFirstCount_iff.mpr ?_)
  intro L n ⟨hL, hf⟩ _ c j hc hjz h1 _ q hq hqe hBf
  obtain ⟨v₀, j', q', x, hWr, hFW⟩ := hW L n hL hf
  obtain ⟨hnl, hnz⟩ := hQn L n hL
  have hi : j < r.2.events.length := emittedAt_lt_length hv hc
  have hvh : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (j + 1)) := by
    obtain ⟨q₀, hq₀, -, hhon⟩ := emittedAt_iff.mp hc
    exact (tally_frame_retained r.2 (show r.2.ExecutionValid from hv) _ j hi q₀ hq₀).1 ▸ hhon
  have hqh : r.2.point.HonestAt (r.2.key c.signer) q.time := by
    rw [(tally_frame_retained r.2 (show r.2.ExecutionValid from hv) _ j hi q hq).1]
    exact hvh
  obtain ⟨st, hst, hT, -⟩ := castFrame_facts hv hq hqe
  obtain ⟨B, hB, hBr⟩ := hBf
  have hB' := hB
  rw [hst] at hB'
  obtain ⟨B₀, ⟨hB₀, -⟩, rfl⟩ := hB'
  have hP : B₀ ∈ HonestBlocks r :=
    store_subset_honestBlocks hv (Nat.succ_le_of_lt hi) hvh (hT hB₀)
  obtain ⟨A, hA⟩ := castState_of_tally hv hq hqe
  obtain ⟨-, -, -, -, -, -, hWI, -⟩ := castState_iff.mp hA
  have hV : AC.views (Family.params (Reads.atCut r (r.2.key c.signer) j)) A q.frame q.time
      false = q.heads := by
    obtain ⟨q'', hq'', hq''h, -⟩ := walk_head_fields A q.frame q.time
    rw [hWI] at hq''
    obtain rfl := (Option.some.inj hq'').symm
    exact hq''h.symm
  obtain ⟨S, -, hcov, hlt⟩ := first_transfer_cover hv hnc hD hCH hgσ (hσ L n hL) hnl hnz hWr hFW
    hf hP hBr hc hjz h1 hq hqe hqh hA hB rfl
  rw [hV] at hcov hlt
  exact Or.inl ⟨S, hcov, hlt⟩

end Run

end Consensus.EpbsGoldilocks

end
