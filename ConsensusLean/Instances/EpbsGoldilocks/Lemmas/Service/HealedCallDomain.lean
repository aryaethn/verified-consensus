module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusDrained
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SelectionStableProof
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.FullDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HonestCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusNoSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.FGLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable

/-! # The domain of a recent healed write at the later calls of its reader

After an honest optimistic write of slot `m ≥ slot(g) + 2` stores a lock `seed` with
`x ⪯ seed.target` and `x` high, every later AC call of the writer before a drained read keeps `x`
itself in its domain, as long as the call frame still holds `x`'s block above its finalized block.

Every honest FG attestation above the reset height is sourced by a high joint lock `l`, and
`l.target` is refined-comparable with `x` (`seed_nodesComparable`): an older or newer lock is
carried by the other's counted ballot at the refined level (`StatusCarried`), and a lock of the
same slot is comparable with the seed (`boundedSource_sameSlot`). So every high honest target is at
or below `x`'s block or at or above a child binding `x`'s status, which puts `x`'s block on a
viable line of the call store (`viable_line_substore`; for PENDING `x`, the beacon line of
`ProtocolBlocks.mem_viableTree_of_line`). A FULL `x` also needs its payload ready at the call;
below the lock target that is the call store's FULL edge. -/

public section

namespace Consensus.EpbsGoldilocks

open Family Goldilocks FGProjection.RunCuts

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- The high source locks held by a cut no later than `z` (the family of `StatusCarried` in a
drained run). -/
private abbrev HighByZ (r : (epbsSystem ep V).Run) (g z : Time) (L : Lock) (n : Nat) : Prop :=
  HighSourceLock r ((g / (4 * r.1.ΔAC)).toNat + 2) (resetHeight r g) L n ∧
    n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z

private theorem g_le_floor_two (g d : Time) (hd : 0 < d) :
    g ≤ d * ((g / d).toNat + 2 : Nat) :=
  (g_lt_slot_start g d hd).le.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ _) hd.le)

/-- **Every high source lock is refined-comparable with a prefix of another.** For two high
source locks `L` and `K` held by `z` in a drained admissible run, and `x ⪯ K.target`,
`L.target` and `x` are comparable in the honest refined tree. -/
private theorem seed_nodesComparable (clean : CleanRun r) [Nonempty V] {g aR z : Time} {u : Nat}
    (drained : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (adm : Relayed r avail) {L K : Lock} {n n' : Nat} (hL : HighByZ r g z L n)
    (hK : HighByZ r g z K n') {x : Node} (hx : RunExtends r x K.target) :
    NodesComparable r L.target x := by
  have hv := clean.1
  have hnc := clean.2
  have hgσ := g_le_floor_two g (4 * r.1.ΔAC) (Int.mul_pos (by decide) r.1.ΔAC_pos)
  have hF₂ := committeeHonestHalf_of_healthy_gst hv drained.2.2.1 hgσ
  have hSC : StatusCarried r (HighByZ r g z) z :=
    statusCarried_of_drained_resetHigh hv hnc drained adm
  -- `A`'s target is extended by the counted ballot of the newer lock `B`
  have carry {A B : Lock} {a b : Nat} (hA : HighByZ r g z A a) (hB : HighByZ r g z B b)
      (hlt : A.slot < B.slot) :
      ∃ c : HeadVote (Fintype.card V), RunExtends r A.target c.target ∧
        RunExtends r B.target c.target := by
    obtain ⟨-, c, jc, hjc, hc, hcs, hBc, -⟩ :=
      boundedHighSource_counted hv hnc drained hF₂ hB.1 hB.2.1 hB.2.2
    have hcz : r.2.cutTime (jc + 1) ≤ z := (cutTime_le hv hjc hB.2.1).trans hB.2.2
    have hBA := ballotAbove_of_boundedHighSource hv hnc drained A a hA hA.2.2 c jc hc hcz
      (hcs ▸ hlt)
    exact ⟨c, runExtends_of_ballotAbove hv hnc hBA fun hst =>
      statusCarried_iff.mp hSC A a B b hA hB hlt hst c jc hc hcz hcs hBc hBA, hBc⟩
  rcases lt_trichotomy L.slot K.slot with hlt | heq | hgt
  · obtain ⟨c, hLc, hKc⟩ := carry hL hK hlt
    exact nodesComparable_of_common hv hnc hLc (runExtends_trans hx hKc)
  · rcases nodesComparable_iff.mp <| boundedSource_sameSlot hv hnc drained.2.2.2.1.1 hF₂ hgσ
        (highSourceLock_iff.mp hL.1).1 (highSourceLock_iff.mp hK.1).1 hL.2.1 hK.2.1 hL.2.2 hK.2.2
        heq with h | h
    · exact nodesComparable_of_common hv hnc h hx
    · exact nodesComparable_iff.mpr (Or.inr (runExtends_trans hx h))
  · obtain ⟨c, hKc, hLc⟩ := carry hK hL hgt
    exact nodesComparable_of_common hv hnc hLc (runExtends_trans hx hKc)

/-- A high joint lock of slot at least `slot(g) + 3` held by `z` is a high source lock of slot at
least `slot(g) + 2` held by `z`. -/
private theorem highByZ_of_highLock {g z : Time} {l : Lock} {n : Nat}
    (h : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n)
    (hz : r.2.cutTime n ≤ z) : HighByZ r g z l n := by
  obtain ⟨hJ, hH⟩ := highLock_iff.mp h
  rcases jointLock_iff.mp hJ with hfl |
      ⟨v, j, t, pre, post, rfl, he, hw, hds, hvH, hl, hf, hσ⟩
  · obtain ⟨hi, v, hvi, hl, -, hσ⟩ := honestFastLock_iff.mp hfl
    exact ⟨highSourceLock_iff.mpr ⟨sourceLock_iff.mpr (Or.inr ⟨hi, v, hvi, hl, by omega⟩), hH⟩,
      hi, hz⟩
  · refine ⟨highSourceLock_iff.mpr ⟨sourceLock_iff.mpr (Or.inl (jointLock_iff.mpr
      (Or.inr ⟨v, j, t, pre, post, rfl, he, hw, hds, hvH, hl, hf, by omega⟩))), hH⟩,
      (List.getElem?_eq_some_iff.mp he).1, hz⟩

/-- **The high honest attestations before a cut by `z` are on `x`'s refined line**: each names
a held block below the honest block of a lock target refined-comparable with `x`. -/
private theorem highAtt_line (clean : CleanRun r) [Nonempty V] {g aR z : Time} {u : Nat}
    (drained : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (adm : Relayed r avail) {K : Lock} {n' : Nat} (hK : HighByZ r g z K n') {x : Node}
    (hx : RunExtends r x K.target) {k₀ : Nat} (hk₀ : k₀ ≤ r.2.events.length)
    (hk₀z : r.2.cutTime k₀ ≤ z) :
    ∀ j₀ < k₀, ∀ w t o, r.2.SendsAt w j₀ t → o ∈ r.2.releasesAt j₀ →
      r.2.point.HonestAt w r.2.horizon →
      ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → resetHeight r g < a.h →
        ∃ T ∈ HeldBlocks r, T.root = a.T ∧ ∃ l : Lock, NodesComparable r l.target x ∧
          ∃ P ∈ HonestBlocks r, P.root = l.target.root ∧ Goldilocks.Anc (HeldBlocks r) T P := by
  intro j₀ hj₀ w t o hs ho hw a hm hH
  have hv := clean.1
  have hnc := clean.2
  have hcoh := heldBlocks_coherent hv hnc
  have hF₃ := committeeHonestHalf_of_healthy_gst hv drained.2.2.1
    (g_le_floor g _ (Int.mul_pos (by decide) r.1.ΔAC_pos))
  obtain ⟨l, hl, T, hT, hTr, L, hL, hLr, hTL⟩ :=
    attSourcedByLock_iff.mp (attSourcedByLock_high hv hnc (resetCut_le_horizon drained)
      (highSourceFloor_of hv hnc drained hF₃)) j₀ w t o hs ho hw a hm hH
  have hlz : HighByZ r g z l (j₀ + 1) :=
    highByZ_of_highLock hl ((cutTime_le hv hj₀ hk₀).trans hk₀z)
  have hgσ := g_le_floor_two g (4 * r.1.ΔAC) (Int.mul_pos (by decide) r.1.ΔAC_pos)
  obtain ⟨⟨P, hP, hPr⟩, -⟩ := boundedHighSource_counted hv hnc drained
    (committeeHonestHalf_of_healthy_gst hv drained.2.2.1 hgσ) hlz.1 hlz.2.1 hlz.2.2
  obtain rfl : L = P := hcoh.1 hL (honestBlocks_subset_held hP) (hLr.trans hPr.symm)
  exact ⟨T, hT, hTr, l, seed_nodesComparable clean drained adm hlz hK hx, L, hP, hPr, hTL⟩

/-- **Beacon facts of a refined comparison.** For honest blocks `P` and `X` naming `l.target`
and `x`: either `P ⪯ X`, or `X ⪯ P` and, when `x` is FULL or EMPTY and `P ≠ X`, an honest
child of `X` binding `x`'s status is below `P`. -/
private theorem beacon_of_nodesComparable (clean : CleanRun r) {x y : Node}
    {X P : Beacon (Fintype.card V)} (hX : X ∈ HonestBlocks r) (hXr : X.root = x.root)
    (hP : P ∈ HonestBlocks r) (hPr : P.root = y.root) (h : NodesComparable r y x) :
    Goldilocks.Anc (HonestBlocks r) P X ∨
      (Goldilocks.Anc (HonestBlocks r) X P ∧ (x.status ≠ .pending → P ≠ X →
        ∃ C ∈ HonestBlocks r, ChildBinds X C x.status ∧ Goldilocks.Anc (HonestBlocks r) C P)) := by
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent clean.1 clean.2).1.mono honestBlocks_subset_held
  obtain ⟨xr, xs⟩ := x
  obtain ⟨yr, ys⟩ := y
  change X.root = xr at hXr
  change P.root = yr at hPr
  subst hXr hPr
  rcases nodesComparable_iff.mp h with h | h <;> obtain ⟨F0, -, h⟩ := runExtends_iff.mp h
  · obtain ⟨C, hC, hCr, hPC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F0, ∅⟩) hinj hP h
    obtain rfl : C = X := hinj hC hX hCr
    exact Or.inl hPC
  · obtain ⟨C, hC, hCr, hXC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F0, ∅⟩) hinj hX h
    obtain rfl : C = P := hinj hC hP hCr
    refine Or.inr ⟨hXC, fun hst hne => ?_⟩
    obtain ⟨st, D, hD, hbind, hxs, hDP⟩ := extends_child (Φ := ⟨HonestBlocks r, F0, ∅⟩) hinj hX h
      (fun he => hne (hinj hC hX he))
    obtain rfl : xs = st := hxs.resolve_left hst
    obtain ⟨E, hE, hEr, hDE⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F0, ∅⟩) hinj hD hDP
    obtain rfl : E = C := hinj hE hC hEr
    exact ⟨D, hD, hbind, hDE⟩

/-- **The call domain of a recent healed write.** The seed supplies the high line;
the current target `w ⪰ x` need only be rooted in the call frame. A strict FULL prefix has
its payload ready from the edge toward `w`; a terminal FULL prefix needs readiness as input. -/
theorem recentHealedCall_domain_of_rooted (clean : CleanRun r) {g aR z : Time} {u : Nat}
    (drained : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (adm : Relayed r avail) {y : V} {e k m : Nat} {x : Node} {seed : Lock}
    (hHigh : HighAt r (resetHeight r g) x.root)
    (hseed : seed ∈ (Reads.atCut r y (e + 1)).node.ac.locks) (hslot : seed.slot = m)
    (hσ : (g / (4 * r.1.ΔAC)).toNat + 2 ≤ m) (hxs : RunExtends r x seed.target)
    (hk : HonestCut r y k) (hkz : r.2.cutTime k ≤ z)
    {j p : Nat} (hej : e + 1 ≤ j) (hjk : j < k)
    {en : LogEntry (params (Reads.atCut r y j))} {ℓ : ACLabel (epbsAC (params (Reads.atCut r y j)))}
    (he : (eventLog r y j)[p]? = some en) (hc : en.cut = .ac ℓ)
    {w : Node} (hw : ∃ W ∈ (eraseFrame ℓ.frame).tree, W.root = w.root) (hxw : RunExtends r x w)
    (hroot : ∃ X ∈ (eraseFrame ℓ.frame).tree,
      (eraseFrame ℓ.frame).Anc (eraseFrame ℓ.frame).F X ∧ X.root = x.root)
    (hready : x.status = .full → w = x → ∀ B ∈ (eraseFrame ℓ.frame).tree, B.root = x.root →
      ReadyPayload B en.acPre.holds en.acPre.sampled id) :
    let Φ := eraseFrame ℓ.frame
    Extends Φ x w ∧ AC.domain (params (Reads.atCut r y j)) en.acPre Φ Φ.tree x := by
  intro Φ
  have : Nonempty V := ⟨y⟩
  have hv := clean.1
  have hnc := clean.2
  have hcoh := heldBlocks_coherent hv hnc
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
  have hjl : j < r.2.events.length := by have := hk.1; omega
  have hj1z : r.2.cutTime (j + 1) ≤ z := (cutTime_le hv hjk hk.1).trans hkz
  have hyj : r.2.point.HonestAt y (evtTime r j) := (honestCut_of_le hv hjk hk).2
  -- the seed is a high source lock held by `z`
  have hye := honestCut_of_le hv (show e + 1 ≤ k by omega) hk
  have hseedH : HighAt r (resetHeight r g) seed.target.root := by
    obtain ⟨S, hS, hSr⟩ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (e + 1))).2.2.1 seed
      hseed
    obtain ⟨xr, xs⟩ := x
    exact highAt_of_runExtends hv hnc hHigh hxs hye.1 hye.2 ⟨S, hS, hSr⟩
  have hK : HighByZ r g z seed (e + 1) :=
    ⟨highSourceLock_iff.mpr ⟨sourceLock_iff.mpr (Or.inr ⟨hye.1, y, hye.2, hseed, hslot ▸ hσ⟩),
      hseedH⟩, hye.1, (cutTime_le hv (by omega) hk.1).trans hkz⟩
  have hline := highAtt_line clean drained adm hK hxs (k₀ := j + 1) (by omega) hj1z
  -- the call store and `x`'s block in it
  set st := fgBeforeCall r y j p with hst
  have hr := reachable_fgBeforeCall (r := r) y j p
  have hhi : st.tree ⊆ (Reads.atCut r y (j + 1)).node.fg.tree :=
    (fgBeforeCall_tree_bounds (r := r) y j p).2
  have hsub : st.tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv hjl hyj
  have hheld : ∀ B ∈ st.tree, B ∈ HeldBlocks r := fun B h => honestBlocks_subset_held (hsub h)
  have hΦ : ℓ.frame = st.toFrame := acCall_frame_eq_replay he hc
  change Extends (eraseFrame ℓ.frame) x w ∧
    AC.domain (params (Reads.atCut r y j)) en.acPre (eraseFrame ℓ.frame)
      (eraseFrame ℓ.frame).tree x
  rw [hΦ] at hroot hw ⊢
  obtain ⟨_, ⟨X, ⟨hX, hFX⟩, rfl⟩, -, hXr⟩ := hroot
  change X.root = x.root at hXr
  have hXH := hsub hX
  have hh : resetHeight r g + 1 ≤ (st.σ X.root).h :=
    cast_high_of_highAt hv hnc hr hhi hX (hXr ▸ hHigh)
  -- `w`'s block is in the call frame, so `x ⪯ w` there
  have hxw' : Extends (eraseFrame st.toFrame) x w := by
    exact frame_extends_of_runExtends hinj hr hsub ⟨_, ⟨X, ⟨hX, hFX⟩, rfl⟩, hXr⟩ hw hxw
  refine ⟨hxw', ?_⟩
  have frame_anc : ∀ {B W : Beacon (Fintype.card V)}, st.Anc st.F B → st.Anc B W →
      st.toFrame.Anc B W := by
    intro B W hFB hBW
    induction hBW with
    | refl => exact .refl
    | @tail Y W' hBY hYW ih =>
      exact ih.tail ⟨⟨hYW.1, hFB.trans hBY⟩, ⟨hYW.2.1, (hFB.trans hBY).tail hYW⟩, hYW.2.2⟩
  by_cases hp : x.status = .pending
  · -- PENDING: the beacon line through `X`
    have hT : ∀ Y ∈ st.tree, ∀ a ∈ Y.fgPayload,
        a.val ∈ ({v | r.2.point.HonestAt (r.2.key v) r.2.horizon} :
          Set (Fin (Fintype.card V))) → resetHeight r g < a.h →
        ∀ E ∈ st.tree, E.root = a.T → st.Anc E X ∨ st.Anc X E := by
      intro Y hY a ha haH hH E hE hEr
      obtain ⟨j₀, hj₀, t, o, hs, ho, hom⟩ := held_att_released hv hn (hhi hY) ha haH
      obtain ⟨T, hT, hTr, l, hcmp, P, hP, hPr, hTP⟩ := hline j₀ hj₀ _ t o hs ho haH a hom hH
      obtain rfl : T = E := hcoh.1 hT (hheld E hE) (hTr.trans hEr.symm)
      have hcmp' : Goldilocks.Anc (HeldBlocks r) T X ∨ Goldilocks.Anc (HeldBlocks r) X T := by
        rcases beacon_of_nodesComparable clean hXH hXr hP hPr hcmp with hPX | ⟨hXP, -⟩
        · exact Or.inl (hTP.trans (hPX.mono honestBlocks_subset_held))
        · exact anc_comparable_of_common hcoh.1 hTP (hXP.mono honestBlocks_subset_held)
      rcases hcmp' with h | h
      · exact Or.inl (storeAnc_of_held_anc hcoh hr hheld h hX)
      · exact Or.inr (storeAnc_of_held_anc hcoh hr hheld h hE)
    obtain ⟨-, hFX', W, hW, hWv, hXW⟩ := ProtocolBlocks.mem_viableTree_of_line hr
      (drained_faulty_lt_q drained (Reads.atCut r y j)) (resetHeight r g) hT hX hFX .refl hh
    refine ⟨eraseBlock X, ⟨⟨X, ⟨hX, hFX⟩, rfl⟩, anc_erase hFX', eraseBlock W,
      ⟨W, ⟨hWv.1, hWv.2.1⟩, rfl⟩, ⟨W, hWv, rfl⟩, anc_erase hXW⟩, hXr, Or.inl hp⟩
  · -- FULL or EMPTY: the refined line through `X` and a child binding `x`'s status
    have hCst : ∀ j₀ < j + 1, ∀ w t o, r.2.SendsAt w j₀ t → o ∈ r.2.releasesAt j₀ →
        r.2.point.HonestAt w r.2.horizon →
        ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) →
          resetHeight r g < a.h →
          ∀ z' i, i ≤ r.2.events.length → let st' := (Reads.atCut r z' i).node.fg
            ∀ E ∈ st'.tree, E.root = a.T → X ∈ st'.tree →
              st'.Anc E X ∨ ∃ C ∈ st'.tree, ChildBinds X C x.status ∧ st'.Anc C E := by
      intro j₀ hj₀ w' t o hs ho hw' a hm hH z' i _ st' E hE hEr hXs
      obtain ⟨T, hT, hTr, l, hcmp, P, hP, hPr, hTP⟩ := hline j₀ hj₀ w' t o hs ho hw' a hm hH
      have hEh : E ∈ HeldBlocks r := mem_heldBlocks.mpr ⟨z', i, hE⟩
      obtain rfl : T = E := hcoh.1 hT hEh (hTr.trans hEr.symm)
      have below (h : Goldilocks.Anc (HeldBlocks r) T X) :
          st'.Anc T X ∨ ∃ C ∈ st'.tree, ChildBinds X C x.status ∧ st'.Anc C T :=
        Or.inl (store_anc_of_held_anc hcoh h hXs)
      rcases beacon_of_nodesComparable clean hXH hXr hP hPr hcmp with hPX | ⟨-, hchild⟩
      · exact below (hTP.trans (hPX.mono honestBlocks_subset_held))
      by_cases hPX : P = X
      · exact below (hPX ▸ hTP)
      obtain ⟨C, hC, hbind, hCP⟩ := hchild hp hPX
      rcases anc_comparable_of_common hcoh.1 hTP (hCP.mono honestBlocks_subset_held) with
        hTC | hCT
      · rcases hTC.cases_tail with hTC' | ⟨D, hTD, hDC⟩
        · exact Or.inr ⟨C, hTC' ▸ hE, hbind, hTC' ▸ .refl⟩
        · obtain rfl : D = X := hcoh.1 hDC.1 (honestBlocks_subset_held hXH)
            (Option.some.inj (hDC.2.2.symm.trans hbind.1))
          exact below hTD
      · have hCT' := store_anc_of_held_anc hcoh hCT hE
        have hCs : C ∈ st'.tree := by
          by_cases h : C = T
          · exact h ▸ hE
          · exact (Goldilocks.Anc.mem hCT' h).1
        exact Or.inr ⟨C, hCs, hbind, hCT'⟩
    have hTk : st.tree ⊆ (Reads.atCut r y (j + 1)).node.fg.tree := hhi
    obtain ⟨hbV, hTop⟩ := viable_line_substore hv drained (k := j + 1) (by omega) hCst st hr hTk hX
      hFX hh (S := (eraseFrame st.toFrame).tree) (fun _ => ⟨X, ⟨hX, hFX⟩, rfl⟩)
      (fun _ _ _ _ _ _ _ _ B hB hXB _ => ⟨B, ⟨hB, hFX.trans hXB⟩, rfl⟩)
    -- readiness: a FULL edge of the call store toward `w`, or the premise when `w = x`
    have hXℓ : eraseBlock X ∈ (eraseFrame ℓ.frame).tree := by
      rw [hΦ]; exact ⟨X, ⟨hX, hFX⟩, rfl⟩
    have hR : x.status = .full →
        ReadyPayload (eraseBlock X) en.acPre.holds en.acPre.sampled id := by
      intro hf
      by_cases hwx : w = x
      · exact hready hf hwx _ hXℓ hXr
      · have hxe : x = ⟨(eraseBlock X).root, .full⟩ := by
          obtain ⟨xr, xs⟩ := x
          change xs = .full at hf
          change X.root = xr at hXr
          rw [hf, ← hXr]; rfl
        have hxwℓ : Extends (eraseFrame ℓ.frame) x w := by rw [hΦ]; exact hxw'
        exact armed_call_ready_below hv he hc hxwℓ (Ne.symm hwx) _ hXℓ (hxe ▸ .refl)
    exact ⟨eraseBlock X, hbV, hXr, Or.inr ⟨hR, hTop⟩⟩

/-- **The call witness of a recent healed write.** A retargeted seed in the pre-state
supplies the rooted target; the domain witness is exactly `x`. -/
theorem recentHealedCall_domain (clean : CleanRun r) {g aR z : Time} {u : Nat}
    (drained : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (adm : Relayed r avail) {y : V} {e k m : Nat} {x : Node} {seed : Lock}
    (hHigh : HighAt r (resetHeight r g) x.root)
    (hseed : seed ∈ (Reads.atCut r y (e + 1)).node.ac.locks) (hslot : seed.slot = m)
    (hσ : (g / (4 * r.1.ΔAC)).toNat + 2 ≤ m) (hxs : RunExtends r x seed.target)
    (hk : HonestCut r y k) (hkz : r.2.cutTime k ≤ z)
    {j p : Nat} (hej : e + 1 ≤ j) (hjk : j < k)
    {en : LogEntry (params (Reads.atCut r y j))} {ℓ : ACLabel (epbsAC (params (Reads.atCut r y j)))}
    (he : (eventLog r y j)[p]? = some en) (hc : en.cut = .ac ℓ)
    {w : Node} (hw : { seed with target := w } ∈ en.acPre.locks) (hxw : RunExtends r x w)
    (hroot : ∃ X ∈ (eraseFrame ℓ.frame).tree,
      (eraseFrame ℓ.frame).Anc (eraseFrame ℓ.frame).F X ∧ X.root = x.root)
    (hready : x.status = .full → w = x → ∀ B ∈ (eraseFrame ℓ.frame).tree, B.root = x.root →
      ReadyPayload B en.acPre.holds en.acPre.sampled id) :
    let Φ := eraseFrame ℓ.frame
    ∃ a, Extends Φ x a ∧ Extends Φ a w ∧
      AC.domain (params (Reads.atCut r y j)) en.acPre Φ Φ.tree a := by
  have hrw : ∃ W ∈ (eraseFrame ℓ.frame).tree, W.root = w.root := by
    rw [acCall_frame_eq_replay he hc]
    obtain ⟨W, hW, hWr⟩ := (entry_lockChain clean.1 y j p en he).1 _ hw
    have hr := reachable_fgBeforeCall (r := r) y j p
    have hsub := fgBeforeCall_honestBlocks clean.1 (hjk.trans_le hk.1)
      (honestCut_of_le clean.1 hjk hk).2 (p := p)
    have hinj := (heldBlocks_coherent clean.1 clean.2).1.mono (honestBlocks_subset_held (r := r))
    have hx := (acCall_frame_eq_replay he hc) ▸ hroot
    obtain ⟨X, hX, _, hXr⟩ := hx
    exact ⟨eraseBlock W, frame_mem_of_runExtends hinj hr hsub hW ⟨X, hX, hXr⟩ hWr.symm hxw, hWr⟩
  obtain ⟨hpath, hdom⟩ := recentHealedCall_domain_of_rooted clean drained adm hHigh hseed hslot
    hσ hxs hk hkz hej hjk he hc hrw hxw hroot hready
  exact ⟨x, .refl, hpath, hdom⟩

/-- **The call witness for the PENDING prefix of a recent healed write** (`recentHealedCall_domain`
at `⟨x.root, PENDING⟩`): no payload readiness is needed, so this covers a terminal FULL `x` held as
the lock target before the writer has sampled its payload. -/
theorem recentHealedCall_domain_pending (clean : CleanRun r) {g aR z : Time} {u : Nat}
    (drained : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (adm : Relayed r avail) {y : V} {e k m : Nat} {x : Node} {seed : Lock}
    (hHigh : HighAt r (resetHeight r g) x.root)
    (hseed : seed ∈ (Reads.atCut r y (e + 1)).node.ac.locks) (hslot : seed.slot = m)
    (hσ : (g / (4 * r.1.ΔAC)).toNat + 2 ≤ m) (hxs : RunExtends r x seed.target)
    (hk : HonestCut r y k) (hkz : r.2.cutTime k ≤ z)
    {j p : Nat} (hej : e + 1 ≤ j) (hjk : j < k)
    {en : LogEntry (params (Reads.atCut r y j))} {ℓ : ACLabel (epbsAC (params (Reads.atCut r y j)))}
    (he : (eventLog r y j)[p]? = some en) (hc : en.cut = .ac ℓ)
    {w : Node} (hw : { seed with target := w } ∈ en.acPre.locks) (hxw : RunExtends r x w)
    (hroot : ∃ X ∈ (eraseFrame ℓ.frame).tree,
      (eraseFrame ℓ.frame).Anc (eraseFrame ℓ.frame).F X ∧ X.root = x.root) :
    let Φ := eraseFrame ℓ.frame
    ∃ a, Extends Φ ⟨x.root, .pending⟩ a ∧ Extends Φ a w ∧
      AC.domain (params (Reads.atCut r y j)) en.acPre Φ Φ.tree a := by
  have hpx : RunExtends r ⟨x.root, .pending⟩ x := by
    obtain ⟨v, i, hi, hvi, X, hX, hXr, -⟩ := highAt_iff.mp hHigh
    have hXH := store_subset_honestBlocks clean.1 hi hvi hX
    refine runExtends_iff.mpr ⟨X, hXH, ?_⟩
    obtain ⟨xr, xs⟩ := x
    change X.root = xr at hXr
    cases xs with
    | pending => exact .refl
    | full => exact .single ⟨X, hXH, hXr, Or.inl ⟨rfl, hXr.symm, by simp⟩⟩
    | empty => exact .single ⟨X, hXH, hXr, Or.inl ⟨rfl, hXr.symm, by simp⟩⟩
  exact recentHealedCall_domain (x := ⟨x.root, .pending⟩) clean drained adm hHigh hseed hslot hσ
    (runExtends_trans hpx hxs) hk hkz hej hjk he hc hw (runExtends_trans hpx hxw) hroot
    (fun h => Status.noConfusion h)

end Consensus.EpbsGoldilocks

end
