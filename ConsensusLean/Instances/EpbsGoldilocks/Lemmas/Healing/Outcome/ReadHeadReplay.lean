module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Votes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Carry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.RegularSupport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.OldOrigin
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

/-! # Exact raw head coverage at a read cut

The live-lock and vote cases use the stored local clock, frame and state of the read.
Neither case asserts that its inputs persist or that the cut has collected a quorum. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

private theorem read_head_frame (r : (epbsSystem ep V).Run) (y : V) (k : Nat) :
    let Φ := Goldilocks.Node.frame (Reads.atCut r y k).node
    Φ.tree.Finite ∧ Set.InjOn (fun C => C.root) Φ.tree ∧ Φ.F ∈ Φ.tree := by
  classical
  have held := Family.frame_header_retained r y k
  let retained := ((Reads.atCut r y k).node.ac.blocks.map Prod.fst).toFinset
  exact ⟨(Finset.finite_toSet retained).subset (fun C hC => List.mem_toFinset.mpr (held C hC)),
    fun _ hC _ hD he => (Family.retained_headers r y k).2 _ (held _ hC) _ (held _ hD) he,
    ⟨(blockCorrespondence_iff.mp (blockCorrespondence_atCut r y k)).2.2.2, .refl⟩⟩

/-- A domain prefix of an unexpired stored lock is below the raw output if every live target
is comparable with that prefix. This does not require the reader to have any votes. -/
theorem headReadAtCut_extends_of_live_lock {y : V} {k : Nat} {x : Node} {l₀ : Lock}
    (h : let L := Reads.atCut r y k
      let sp := Family.params L
      let Φ := Goldilocks.Node.frame L.node
      AC.domain sp L.node.ac Φ Φ.tree x ∧ l₀ ∈ L.node.ac.locks ∧ sp.slot L.time ≤ l₀.expiry ∧
        (∃ C ∈ Φ.tree, C.root = l₀.target.root) ∧ Extends Φ x l₀.target ∧
        ∀ l ∈ AC.live sp L.node.ac Φ L.time, Extends Φ x l.target ∨ Extends Φ l.target x) :
    Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) x (headReadAtCut r y k) := by
  obtain ⟨hTree, hRoot, hF⟩ := read_head_frame r y k
  obtain ⟨hDom, hStored, hExpiry, hHeld, hPath, hAll⟩ := h
  obtain ⟨l, hl, -, -, -, hxl⟩ := AC.exists_live hTree hRoot hStored hExpiry hHeld hDom hPath
  exact (AC.extends_anchor hTree hRoot hAll hl hxl).trans (outputHead_extends_anchor hF)

open Classical in
/-- A strict majority of unique resolved votes for an exact refined prefix forces the raw
walk along that prefix. Only splits the walk may read need domain and age evidence; a fresh
FULL split additionally needs its held payload. A PENDING endpoint needs no terminal split. -/
theorem headReadAtCut_extends_of_majority {y : V} {k : Nat} {x : Node}
    (h : let L := Reads.atCut r y k
      let sp := Family.params L
      let Φ := Goldilocks.Node.frame L.node
      let s := sp.slot L.time
      let W := if sp.ts s + 2 * sp.Δ ≤ L.time then L.node.ac.headView Φ s ⊤
        else AC.views sp L.node.ac Φ L.time true
      let a := AC.anchor sp L.node.ac Φ L.time
      (Extends Φ x a ∨ Extends Φ a x) ∧
        (∀ u, Extends Φ a u → Extends Φ u x → AC.domain sp L.node.ac Φ Φ.tree u) ∧
        (∀ C ∈ Φ.tree, ∀ st, st ≠ .pending → Extends Φ a ⟨C.root, st⟩ →
          Extends Φ ⟨C.root, st⟩ x → C.slot < s ∧
            (s = C.slot + 1 → st = .full → FullHeld L.node.ac.holds id C)) ∧
        ∃ S : Finset (Fin sp.n), S ⊆ W.participants ∧ W.participants.card < 2 * S.card ∧
          ∀ v ∈ S, ∃ c ∈ W.held, c.signer = v ∧ c ∈ W.support ∧ Extends Φ x c.target ∧
            ∀ d ∈ W.held, d.signer = v → d = c) :
    Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) x (headReadAtCut r y k) := by
  let L := Reads.atCut r y k
  let sp := Family.params L
  let Φ := Goldilocks.Node.frame L.node
  let s := sp.slot L.time
  let W := if sp.ts s + 2 * sp.Δ ≤ L.time then L.node.ac.headView Φ s ⊤
    else AC.views sp L.node.ac Φ L.time true
  let a := AC.anchor sp L.node.ac Φ L.time
  let H := AC.views sp L.node.ac Φ L.time false
  let P := AC.splitCount sp L.node.ac Φ s false
  let dom := AC.domain sp L.node.ac Φ Φ.tree
  obtain ⟨hTree, hRoot, hF⟩ := read_head_frame r y k
  obtain ⟨hCmp, hDom, hSplit, S, hPart, hMaj, hVotes⟩ := h
  change S ⊆ W.participants at hPart
  change W.participants.card < 2 * S.card at hMaj
  rcases hCmp with hxa | hax
  · exact hxa.trans (outputHead_extends_anchor hF)
  have ha := AC.anchor_root (sp := sp) (A := L.node.ac) (t := L.time) hF
  obtain ⟨b, hb, hbx⟩ := root_of_extends ha hax
  obtain ⟨hA, hAr⟩ := AC.beacon_spec (sp := sp) Φ (x := a) ha
  have hAn : (⟨(AC.beacon sp Φ a).root, a.status⟩ : Node) = a := by rw [hAr]
  have hCover : ∀ v ∈ S, v ∈ W.participants ∧
      (1 < (W.held.filter fun c => c.signer = v).card ∨
        ∃ c ∈ W.held, c.signer = v ∧ c ∈ W.support ∧ Extends Φ x c.target) := by
    intro v hv
    obtain ⟨c, hc, hcv, hsup, hxc, _⟩ := hVotes v hv
    exact ⟨hPart hv, Or.inr ⟨c, hc, hcv, hsup, hxc⟩⟩
  have hBad : (W.participants.filter fun v => v ∉ S ∨
      1 < (W.held.filter fun c => c.signer = v).card).card < S.card := by
    have hsub : (W.participants.filter fun v => v ∉ S ∨
        1 < (W.held.filter fun c => c.signer = v).card) ⊆ W.participants \ S := by
      intro v hv
      obtain ⟨hp, h | h⟩ := Finset.mem_filter.mp hv
      · exact Finset.mem_sdiff.mpr ⟨hp, h⟩
      refine Finset.mem_sdiff.mpr ⟨hp, fun hvS => ?_⟩
      obtain ⟨c, -, -, -, -, hu⟩ := hVotes v hvS
      exact (not_lt_of_ge (Finset.card_le_one.mpr fun d hd e he =>
        (hu d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2).trans
          (hu e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2).symm)) h
    have hc := Finset.card_sdiff_add_card_eq_card hPart
    have hl := Finset.card_le_card hsub
    omega
  have up {u : Node} (hu : Extends Φ u x) : S.card ≤ W.score (Extends Φ u) true :=
    (AC.score_bounds_cover (sp := sp) hRoot S hCover).1 hu
  have down {u : Node} (hux : ¬ Extends Φ u x) (hxu : ¬ Extends Φ x u) :
      W.score (Extends Φ u) true < S.card :=
    ((AC.score_bounds_cover (sp := sp) hRoot S hCover).2 hux hxu).trans_lt hBad
  have pick (C : Beacon sp.n) (hC : C ∈ Φ.tree) (st : Status) (hst : st ≠ .pending)
      (hac : Extends Φ a ⟨C.root, st⟩) (hcx : Extends Φ ⟨C.root, st⟩ x) :
      chooseStatus Φ a s C H (P C) dom L.node.ac.holds id W = st := by
    obtain ⟨hs, hHeld⟩ := hSplit C hC st hst hac hcx
    have hD := hDom _ hac hcx
    have own := up hcx
    have other (u : Status) (hu : u ≠ .pending) (hne : u ≠ st) :
        W.score (Extends Φ ⟨C.root, u⟩) true < S.card :=
      down (fun h => hne (split_exclusive hRoot hC hu h hcx hst))
        (fun h => hne (split_exclusive hRoot hC hu .refl (hcx.trans h) hst))
    unfold chooseStatus
    rw [ite_eq_right (not_le_of_gt hs)]
    cases st with
    | pending => exact (hst rfl).elim
    | full =>
      have ho := other .empty (by decide) (by decide)
      have hlt : W.score (Extends Φ ⟨C.root, .empty⟩) true <
          W.score (Extends Φ ⟨C.root, .full⟩) true := ho.trans_le own
      split
      · rename_i hFresh
        rw [ite_eq_left ⟨hD, hHeld hFresh rfl⟩, ite_eq_left (Or.inr (Or.inl hlt))]
      · unfold ForkChoice.olderStatus
        exact ite_eq_left ⟨⟨hD, Or.inr (by omega)⟩, Or.inr hlt.le⟩
    | empty =>
      have ho := other .full (by decide) (by decide)
      have hlt : W.score (Extends Φ ⟨C.root, .full⟩) true <
          W.score (Extends Φ ⟨C.root, .empty⟩) true := ho.trans_le own
      split
      · by_cases hf : dom ⟨C.root, .full⟩ ∧ FullHeld L.node.ac.holds id C
        · rw [ite_eq_left hf, ite_eq_right ?_]
          rintro (hn | hl | ⟨he, _⟩)
          · exact hn hD
          · exact hlt.asymm hl
          · exact hlt.ne he.symm
        · rw [ite_eq_right hf, ite_eq_left hD]
      · unfold ForkChoice.olderStatus
        rw [ite_eq_right ?_, ite_eq_left hD]
        rintro ⟨-, hn | he⟩
        · exact hn hD
        · exact hlt.not_ge he
  change Extends Φ x (headWalk Φ a s H P W dom L.node.ac.holds id Φ.tree.ncard
    (AC.beacon sp Φ a) a.status)
  refine headWalk_through_edges (Φ := Φ) hTree hRoot (a₀ := a) hb hbx.symm ?_ ?_ ?_ _ _ _ hA
    (by rw [hAn]) (by rwa [hAn]) ?_
  · intro C D st hC hD hCD hac hdx
    have hcd : Extends Φ ⟨C.root, st⟩ ⟨D.root, .pending⟩ :=
      .single ⟨C, hC, rfl, Or.inr ⟨rfl, D, hD, rfl, hCD⟩⟩
    have hst : st ≠ .pending := fun h => by rw [h] at hCD; exact hCD.2.2
    exact pick C hC st hst hac (hcd.trans hdx)
  · intro C D st hC hD hCD hac hdx
    have hcd : Extends Φ ⟨C.root, st⟩ ⟨D.root, .pending⟩ :=
      .single ⟨C, hC, rfl, Or.inr ⟨rfl, D, hD, rfl, hCD⟩⟩
    have hs := up hdx
    refine ⟨⟨hDom _ (hac.trans hcd) hdx, Or.inr (Or.inr (by omega))⟩, fun E hE hCE hne => ?_⟩
    exact (down (fun h => hne (child_unique hRoot hC hE hD hCE hCD h hdx))
      (fun h => hne (child_unique hRoot hC hE hD hCE hCD .refl (hdx.trans h)))).trans_le hs
  · intro hs
    have hx : (⟨b.root, x.status⟩ : Node) = x := by rw [hbx]
    exact pick b hb x.status hs (hx.symm ▸ hax) (hx.symm ▸ .refl)
  · exact (AC.rank_pending_le (sp := sp) (Φ := Φ) hTree b).trans (Nat.le_add_left _ _)

private theorem held_top_iff {n : Nat} {A : State n} {Φ : Frame n} {s : Nat} {a : HeadVote n} :
    a ∈ (A.headView Φ s ⊤).held ↔ ∃ t, (a, t) ∈ A.heads ∧ a.slot = s := by
  classical
  unfold State.headView Pool.read
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a', t⟩, ⟨hm, hs, -⟩, rfl⟩
    exact ⟨t, hm, hs⟩
  · rintro ⟨t, hm, hs⟩
    exact ⟨(a, t), ⟨hm, hs, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)⟩, rfl⟩

private theorem support_top {n : Nat} {A : State n} {Φ : Frame n} {s : Nat} {c : Time}
    {a : HeadVote n} (h : a ∈ (A.headView Φ s (Goldilocks.AC.ETime.of c)).support) :
    a ∈ (A.headView Φ s ⊤).support := by
  classical
  unfold State.headView Pool.read at h ⊢
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at h ⊢
  obtain ⟨⟨p, ⟨hp, hs, -⟩, rfl⟩, hres⟩ := h
  exact ⟨⟨p, ⟨hp, hs, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)⟩, rfl⟩, hres.trans_le le_top⟩

private theorem raw_of_erased {n : Nat} {Φ : Frame n} {x y : Node}
    (h : Extends (eraseFrame Φ) x y) : Extends Φ x y := by
  induction h with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨_, ⟨B, hB, rfl⟩, hr, hc⟩ := he
    refine ih.tail ⟨B, hB, hr, ?_⟩
    rcases hc with hc | ⟨hp, _, ⟨C, hC, rfl⟩, hCr, hbind⟩
    · exact Or.inl hc
    · exact Or.inr ⟨hp, C, hC, hCr, hbind⟩

/-- A retained writer lock anchors its domain prefixes even in a partial score view.
Comparability follows from the reader's stored lock chain. -/
theorem readAnchor_extends_of_stored_lock {y : V} {k : Nat} {x : Node} {l₀ : Lock}
    (h : let L := Reads.atCut r y k
      let sp := Family.params L
      let Φ := Goldilocks.Node.frame L.node
      AC.domain sp L.node.ac Φ Φ.tree x ∧ l₀ ∈ L.node.ac.locks ∧ sp.slot L.time ≤ l₀.expiry ∧
        (∃ C ∈ Φ.tree, C.root = l₀.target.root) ∧ Extends Φ x l₀.target) :
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    Extends Φ x (AC.anchor (Family.params L) L.node.ac Φ L.time) := by
  let L := Reads.atCut r y k
  let Φ := Goldilocks.Node.frame L.node
  obtain ⟨hx, h₀, he₀, hr₀, hxl⟩ := h
  obtain ⟨hTree, hRoot, -⟩ := read_head_frame r y k
  have hChain := (Family.frame_wellFormed_atCut r y k).2.2.2.2
  obtain ⟨l₁, hl₁, -, -, -, hx₁⟩ := AC.exists_live hTree hRoot h₀ he₀ hr₀ hx hxl
  refine AC.extends_anchor hTree hRoot (fun l hl => ?_) hl₁ hx₁
  obtain ⟨m, hm, -, hrm, -, -, -, -, hlm⟩ := AC.mem_live hl
  have erased {w : Node} (hw : ∃ C ∈ Φ.tree, C.root = w.root) :
      ∃ C ∈ (eraseFrame Φ).tree, C.root = w.root := by
    obtain ⟨C, hC, hr⟩ := hw
    exact ⟨eraseBlock C, ⟨C, hC, rfl⟩, hr⟩
  have hm₀ := AC.locksComparable_iff.mp (AC.lockChain_iff.mp hChain) l₀ h₀ m hm
    (erased hr₀) (erased hrm)
  exact AC.comparable_ancestors hRoot (hm₀.imp raw_of_erased raw_of_erased) hxl hlm

open Family in
/-- From a serviced call at or after `ts(s) + 2Δ`, a horizon-honest cast remains held and
supported at a later honest cut with no intervening restart. The reader's finalized root
must still be at or below the target, independent of delivery. -/
theorem headView_top_of_drained_cast (hclean : CleanRun r) {g z : Time}
    (hnet : NetService r g z) {y : V} {i k : Nat} (hc : IsCall r y i) (hik : i < k)
    (hk : HonestCut r y k) (hkH : r.2.cutTime k ≤ r.2.horizon)
    (hiz : evtTime r i ≤ z) {a : HeadVote (Fintype.card V)} {j : Nat}
    (he : EmittedAt r a j) (haH : r.2.point.HonestAt (r.2.key a.signer) r.2.horizon)
    (hg : g ≤ 4 * r.1.ΔAC * a.slot) (hi : 4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC ≤ evtTime r i)
    (hrs : ∀ l < k, RestartAt r y l → evtTime r l ≤ 4 * r.1.ΔAC * a.slot)
    (hF : RunExtends r ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ a.target) :
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    let W := L.node.ac.headView Φ a.slot ⊤
    a ∈ W.held ∧ a ∈ W.support ∧ ∃ D ∈ Φ.tree, D.root = a.target.root := by
  classical
  intro L Φ W
  have hv := hclean.1
  have hΔ := r.1.ΔAC_pos
  obtain ⟨q, hq, hqa, hhon⟩ := emittedAt_iff.mp he
  obtain ⟨hSend, htime, -, hsend⟩ := head_cast_sends hv hq hqa
  have hiK : evtTime r i ≤ r.2.cutTime k := cutTime_le hv hik hk.1
  have hy : r.2.point.HonestAt y (evtTime r i) := fun hf => hk.2 (r.2.point.faultyAt_mono hiK hf)
  have hrsi : ∀ l ≤ i, RestartAt r y l → evtTime r l ≤ 4 * r.1.ΔAC * a.slot :=
    fun l hl => hrs l (hl.trans_lt hik)
  have hmax : max (max (evtTime r j) g) (4 * r.1.ΔAC * a.slot) ≤
      4 * r.1.ΔAC * a.slot + r.1.ΔAC :=
    max_le (max_le hsend (by linarith)) (by linarith)
  have heq (b : HeadVote (Fintype.card V)) (hb : b.signer = a.signer) (hs : b.slot = a.slot)
      {t : Time} (hm : (b, t) ∈ (Reads.atCut r y i).node.ac.heads) : b = a := by
    obtain ⟨l, -, hbE⟩ := pool_ballot_emitted hv hc.1.le hm (hb ▸ fun hf =>
      haH (r.2.point.faultyAt_mono ((cutTime_le hv hik.le hk.1).trans hkH) hf))
    exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) b a l j hbE he hb hs
  obtain ⟨t, ht, hm⟩ : ∃ t < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC,
      (a, t) ∈ (Reads.atCut r y i).node.ac.heads := by
    rcases head_held_before_call hv hnet (htime ▸ hhon) hSend
      (T := 4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC) (by linarith) (by linarith)
      hy hc hiz hi hrsi with
      h | ⟨b, c, hbc, -, -, hb, hc', hs, hs', ⟨_, -, hm⟩, _, -, hm'⟩
    · obtain ⟨t, ht, hm⟩ := h
      exact ⟨t, by linarith, hm⟩
    · exact (hbc ((heq b hb hs hm).trans (heq c hc' hs' hm').symm)).elim
  have hmk := heads_persist hv y hik.le (fun l hli hlk w hw => by
    have h := hrs l hlk (atCut_succ_restart (r := r) y hw).2.1
    have := evtTime_le_evtTime hv hli (hlk.trans_le hk.1)
    linarith) _ hm
  have hcut : HonestCut r (r.2.key a.signer) (j + 1) :=
    ⟨hSend.2.1, show r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) from htime ▸ hhon⟩
  have hstore := store_subset_honestBlocks hv hk.1 hk.2
  have hcaster := store_subset_honestBlocks hv hcut.1 hcut.2
  have hFk := Goldilocks.Anc.mono hstore (F_anc_le hv y hik.le)
  have hanc (D : Beacon (Fintype.card V)) (hD : D ∈ HonestBlocks r) (hDr : D.root = a.target.root) :
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y k).node.fg.F D := by
    have hInj := (heldBlocks_coherent hv hclean.2).1.mono (honestBlocks_subset_held (r := r))
    obtain ⟨R, -, h⟩ := runExtends_iff.mp hF
    have hFkH := hstore (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y k)).2.2.2
    obtain ⟨T, hT, hTr, hFT⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, R, ∅⟩) hInj hFkH h
    rwa [hInj hT hD (hTr.trans hDr.symm)] at hFT
  obtain ⟨D, hD, hDr, hDi, ⟨tb, htb, hb⟩, henv⟩ :=
    cast_target_relayed_early hv hnet hq hqa hhon rfl hg hy hc hiz (by linarith) hrsi
      (fun D hD hDr => hFk.trans (hanc D (hcaster hD) hDr))
  have hDk := fg_blocks_mono hv y hik.le hDi
  obtain ⟨hInj, hOrder⟩ := heldBlocks_coherent hv hclean.2
  have hCoherent : Goldilocks.Coherent (HonestBlocks r) :=
    ⟨hInj.mono honestBlocks_subset_held,
      fun B hB C hC => hOrder B (honestBlocks_subset_held hB) C (honestBlocks_subset_held hC)⟩
  have hDΦ : D ∈ Φ.tree :=
    ⟨hDk, store_anc_of_honest_anc hCoherent hstore (hanc D (hcaster hD) hDr) hDk⟩
  have hs := emitted_target_shape hv hclean.2 he (hcaster hD) hDr
  have hbk := blocks_persist hv y hik.le hb
  have hsupport := honest_votes_in_early_view (A := L.node.ac) (Φ := Φ) rfl ⟨t, ht, hmk⟩
    ⟨D, hDΦ, hDr, hs⟩ ⟨eraseBlock D, tb, hbk, hDr, by linarith⟩ (fun hf => by
      obtain ⟨E, p, hp, hE, hBind⟩ := henv hf
      exact ⟨E, p, eraseBlock D, tb, envelope_mono r.2 hv y hik.le hk.1 hE,
        by linarith, hbk, hDr, hBind⟩)
  exact ⟨held_top_iff.mpr ⟨t, hmk, rfl⟩, support_top hsupport, D, hDΦ, hDr⟩

open Family Classical in
/-- After a tick at or after `ts(s) + 2Δ` is in the read's prefix, the top-cutoff view has a strict
majority of unique resolved casts above `x`. The explicit floor premise keeps `x` and
the casts above the reader's current FG root; network delivery alone does not ensure this. -/
theorem headView_top_majority_of_tick (hclean : CleanRun r) {g b z : Time} {u : Nat}
    (hD : DrainedAt ep r g b u z) {y : V} {i k s : Nat} {x : Node}
    (hs : 1 ≤ s) (hg : g ≤ 4 * r.1.ΔAC * (s - 1 : Nat))
    {τ : Time} (htick : r.2.events[i]? = some (.tick y τ))
    (hτ : 4 * r.1.ΔAC * s + 2 * r.1.ΔAC ≤ τ) (hik : i < k)
    (hk : HonestCut r y k) (hkz : r.2.cutTime k ≤ z)
    (hFx : RunExtends r ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ x)
    (hx : ∃ X ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, X.root = x.root)
    (hcasts : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → RunExtends r x a.target) :
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    let W := L.node.ac.headView Φ s ⊤
    ∃ S : Finset (Fin (Fintype.card V)), S ⊆ W.participants ∧ W.participants.card < 2 * S.card ∧
      ∀ v ∈ S, ∃ a ∈ W.held, a.signer = v ∧ a ∈ W.support ∧ Extends Φ x a.target ∧
        ∀ c ∈ W.held, c.signer = v → c = a := by
  intro L Φ W
  have hv := hclean.1
  have hΔ := r.1.ΔAC_pos
  have hstart : g ≤ 4 * r.1.ΔAC * s := hg.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le s 1) (by positivity))
  have hi : evtTime r i = τ := evtTime_of htick
  have hiz := (cutTime_le hv hik hk.1).trans hkz
  have hsH : 4 * r.1.ΔAC * s + r.1.ΔAC ≤ r.2.horizon := by
    have := hD.2.2.2.2.2
    have hτz : τ ≤ z := hi ▸ hiz
    linarith
  have hkH := hkz.trans hD.2.2.2.2.2
  let S := (r.2.sel (.c1 s)).filter fun v => r.2.point.HonestAt (r.2.key v) r.2.horizon
  have seat : ∀ v ∈ S, ∃ a ∈ W.held, a.signer = v ∧ a ∈ W.support ∧ Extends Φ x a.target ∧
      ∀ c ∈ W.held, c.signer = v → c = a := by
    intro v hmem
    obtain ⟨hsel, hHon⟩ := Finset.mem_filter.mp hmem
    obtain ⟨a, j, he, hav, has, -⟩ := honest_seat_casts_by hv hD.2.2.1.2.1.2 hs hg hsH hsel hHon
    have haH := hav ▸ hHon
    have hxv := hcasts a j he has haH
    obtain ⟨hh, hsup, hroot⟩ := headView_top_of_drained_cast hclean hD.2.2.2.1.1
      (tick_isCall hv htick) hik hk hkH hiz he haH (by rwa [has]) (by rw [has, hi]; exact hτ)
      (fun l hl hr => by
        have hlk : evtTime r l ≤ r.2.cutTime k := cutTime_le hv hl hk.1
        have hRestart := hD.2.2.2.1.2.2.2.2.2 y l
          (fun hf => hk.2 (r.2.point.faultyAt_mono hlk hf)) hr (hlk.trans hkz)
        rw [has]
        exact hRestart.trans (max_le hstart (by positivity))) (runExtends_trans hFx hxv)
    rw [has] at hh hsup
    have reach := (AC.nodeChain_iff.mp (nodeChain_atCut r y k)).1
    refine ⟨a, hh, hav, hsup,
      raw_of_erased (runExtends_to_frame hv hclean.2 reach
        (store_subset_honestBlocks hv hk.1 hk.2) hx hroot hxv), ?_⟩
    intro c hch hcv
    obtain ⟨t, hpool, hcs⟩ := held_top_iff.mp hch
    obtain ⟨l, -, hc⟩ := pool_ballot_emitted hv hk.1 hpool
      (hcv ▸ fun hf => hHon (r.2.point.faultyAt_mono hkH hf))
    exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) c a l j hc he
      (hcv.trans hav.symm) (hcs.trans has.symm)
  refine ⟨S, fun v hv => ?_, ?_, seat⟩
  · obtain ⟨a, ha, hav, -⟩ := seat v hv
    exact Finset.mem_image.mpr ⟨a, ha, hav⟩
  have hsub : W.participants ⊆ r.2.sel (.c1 s) := by
    intro v hv'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv'
    obtain ⟨t, hpool, has⟩ := held_top_iff.mp ha
    exact has ▸ (Compat.seated_iff.mp (Compat.seated_atCut hv y k)).2 (a, t) hpool
  have hcard : (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) :=
    (show r.2.ExecutionValid from hv).selValid (.c1 s)
  have hne : (r.2.sel (.c1 s)).Nonempty := Finset.card_pos.mp (by
    rw [hcard]; exact lt_min ep.headSeats_pos (Fintype.card_pos_iff.mpr ⟨y⟩))
  have hzH := hD.2.2.2.2.2
  have hSM := seatHonestMajority_iff.mp (seatHonestMajority_of_healthy hD.2.2.1 (s := s)
    (max_le (by linarith) (by positivity)) (by linarith)) hne
  let bad := ((r.2.sel (.c1 s)).filter fun v => ¬ r.2.point.HonestAt (r.2.key v) r.2.horizon).card
  have hsplit : S.card + bad = (r.2.sel (.c1 s)).card := Finset.card_filter_add_card_filter_not
    (s := r.2.sel (.c1 s)) (fun v => r.2.point.HonestAt (r.2.key v) r.2.horizon)
  refine (Finset.card_le_card hsub).trans_lt ?_
  change 2 * bad < (r.2.sel (.c1 s)).card at hSM
  rw [← hsplit] at hSM
  exact hsplit.symm.trans_lt (show S.card + bad < 2 * S.card by omega)

open Family in
/-- `headView_top_majority_of_tick` at the freeze tick `ts(s) + 3Δ`. -/
theorem headView_top_majority_of_drained (hclean : CleanRun r) {g b z : Time} {u : Nat}
    (hD : DrainedAt ep r g b u z) {y : V} {i k s : Nat} {x : Node}
    (hs : 1 ≤ s) (hg : g ≤ 4 * r.1.ΔAC * (s - 1 : Nat))
    (htick : r.2.events[i]? = some (.tick y (4 * r.1.ΔAC * s + 3 * r.1.ΔAC))) (hik : i < k)
    (hk : HonestCut r y k) (hkz : r.2.cutTime k ≤ z)
    (hFx : RunExtends r ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ x)
    (hx : ∃ X ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, X.root = x.root)
    (hcasts : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → RunExtends r x a.target) :
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    let W := L.node.ac.headView Φ s ⊤
    ∃ S : Finset (Fin (Fintype.card V)), S ⊆ W.participants ∧ W.participants.card < 2 * S.card ∧
      ∀ v ∈ S, ∃ a ∈ W.held, a.signer = v ∧ a ∈ W.support ∧ Extends Φ x a.target ∧
        ∀ c ∈ W.held, c.signer = v → c = a :=
  headView_top_majority_of_tick hclean hD hs hg htick (by linarith [r.1.ΔAC_pos]) hik hk hkz
    hFx hx hcasts

private theorem score_view_window {sp : Goldilocks.AC.ACParams} (A : State sp.n) (Φ : Frame sp.n)
    {t : Time} {m : Nat} (ht₀ : sp.ts ((m + 1 : Nat) : Int) + 2 * sp.Δ ≤ t)
    (ht₁ : t < sp.ts ((m + 2 : Nat) : Int) + 2 * sp.Δ) :
    (if sp.ts (sp.slot t) + 2 * sp.Δ ≤ t then A.headView Φ (sp.slot t) ⊤
      else AC.views sp A Φ t true) = A.headView Φ (m + 1) ⊤ := by
  have hd := ProtocolBlocks.four_delta_pos sp
  have hΔ : 0 < sp.Δ := by linarith
  have hts : ∀ a : Int, sp.ts a = 4 * sp.Δ * a := fun _ => rfl
  rw [hts] at ht₀ ht₁
  push_cast at ht₀ ht₁
  have hn : 0 ≤ t := le_trans (by positivity) ht₀
  have hlo : ((m + 1 : Nat) : Int) ≤ sp.slot t :=
    (ProtocolBlocks.ts_le_iff_le_slot sp hn _).mp (by rw [hts]; push_cast; linarith)
  have hhi : ¬ ((m + 3 : Nat) : Int) ≤ sp.slot t := fun h => by
    have := (ProtocolBlocks.ts_le_iff_le_slot sp hn _).mpr h
    rw [hts] at this; push_cast at this; linarith
  by_cases h₁ : sp.slot t = m + 1
  · rw [h₁, ite_eq_left (by rw [hts]; push_cast; linarith)]
  · have h₂ : sp.slot t = m + 2 := by omega
    rw [h₂, ite_eq_right (by rw [hts]; push_cast; intro h; linarith)]
    unfold AC.views
    simp only [h₂, show m + 2 ≠ 0 by omega, show m + 2 - 1 = m + 1 by omega, dite_false,
      dite_true, ite_true]

open Family in
/-- Complete-window raw replay. A tick at or after `ts(m+1) + 2Δ` supplies receipt evidence,
and the stored
clock selects the score slot (including the early part of the next slot). Neither premise
is inferred from the end-cut clock alone. -/
theorem headReadAtCut_extends_of_drained_tick (hclean : CleanRun r) {g b z : Time} {u : Nat}
    (hD : DrainedAt ep r g b u z) {y : V} {i k m : Nat} {x : Node}
    (hg : g ≤ 4 * r.1.ΔAC * m)
    {τ : Time} (htick : r.2.events[i]? = some (.tick y τ))
    (hτ : 4 * r.1.ΔAC * (m + 1 : Nat) + 2 * r.1.ΔAC ≤ τ)
    (hik : i < k) (hk : HonestCut r y k) (hkz : r.2.cutTime k ≤ z)
    (hFx : RunExtends r ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ x)
    (hx : ∃ X ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, X.root = x.root)
    (hcasts : ∀ a j, EmittedAt r a j → a.slot = m + 1 →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → RunExtends r x a.target)
    (hwalk : let L := Reads.atCut r y k
      let sp := params L
      let Φ := Goldilocks.Node.frame L.node
      let t := L.time
      let a := AC.anchor sp L.node.ac Φ t
      sp.ts ((m + 1 : Nat) : Int) + 2 * sp.Δ ≤ t ∧ t < sp.ts ((m + 2 : Nat) : Int) + 2 * sp.Δ ∧
        (Extends Φ x a ∨ Extends Φ a x) ∧
        (∀ w, Extends Φ a w → Extends Φ w x → AC.domain sp L.node.ac Φ Φ.tree w) ∧
        (∀ C ∈ Φ.tree, ∀ st, st ≠ .pending → Extends Φ a ⟨C.root, st⟩ →
          Extends Φ ⟨C.root, st⟩ x → C.slot < sp.slot t ∧
          (sp.slot t = C.slot + 1 → st = .full → FullHeld L.node.ac.holds id C))) :
    Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) x (headReadAtCut r y k) := by
  obtain ⟨ht₀, ht₁, hcmp, hdom, hsplit⟩ := hwalk
  have hview := score_view_window (sp := params (Reads.atCut r y k))
    (Reads.atCut r y k).node.ac (Goldilocks.Node.frame (Reads.atCut r y k).node) ht₀ ht₁
  refine headReadAtCut_extends_of_majority ⟨hcmp, hdom, hsplit, ?_⟩
  rw [hview]
  exact headView_top_majority_of_tick hclean hD (by omega) (by rwa [Nat.add_sub_cancel])
    htick hτ hik hk hkz hFx hx hcasts


open Family in
/-- `headReadAtCut_extends_of_drained_tick` at the freeze tick `ts(m+1) + 3Δ`. -/
theorem headReadAtCut_extends_of_drained_window (hclean : CleanRun r) {g b z : Time} {u : Nat}
    (hD : DrainedAt ep r g b u z) {y : V} {i k m : Nat} {x : Node}
    (hg : g ≤ 4 * r.1.ΔAC * m)
    (htick : r.2.events[i]? = some (.tick y (4 * r.1.ΔAC * (m + 1 : Nat) + 3 * r.1.ΔAC)))
    (hik : i < k) (hk : HonestCut r y k) (hkz : r.2.cutTime k ≤ z)
    (hFx : RunExtends r ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ x)
    (hx : ∃ X ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, X.root = x.root)
    (hcasts : ∀ a j, EmittedAt r a j → a.slot = m + 1 →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → RunExtends r x a.target)
    (hwalk : let L := Reads.atCut r y k
      let sp := params L
      let Φ := Goldilocks.Node.frame L.node
      let t := L.time
      let a := AC.anchor sp L.node.ac Φ t
      sp.ts ((m + 1 : Nat) : Int) + 2 * sp.Δ ≤ t ∧ t < sp.ts ((m + 2 : Nat) : Int) + 2 * sp.Δ ∧
        (Extends Φ x a ∨ Extends Φ a x) ∧
        (∀ w, Extends Φ a w → Extends Φ w x → AC.domain sp L.node.ac Φ Φ.tree w) ∧
        (∀ C ∈ Φ.tree, ∀ st, st ≠ .pending → Extends Φ a ⟨C.root, st⟩ →
          Extends Φ ⟨C.root, st⟩ x → C.slot < sp.slot t ∧
          (sp.slot t = C.slot + 1 → st = .full → FullHeld L.node.ac.holds id C))) :
    Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) x (headReadAtCut r y k) :=
  headReadAtCut_extends_of_drained_tick hclean hD hg htick (by linarith [r.1.ΔAC_pos]) hik hk
    hkz hFx hx hcasts hwalk

end Consensus.EpbsGoldilocks
