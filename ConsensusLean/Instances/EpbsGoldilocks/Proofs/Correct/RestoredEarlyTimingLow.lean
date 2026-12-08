module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCastService
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredWalkHighArm
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WalkStable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Prefix
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Lemmas.Model.Laws

/-! # The early restored cast's frozen line in the low regime

`h(Bx) + 3 ≤ hmax`: the early caster's current-slot head is viable and in the walk's domain set;
every store block at height `≥ h(Bx) + 2` is above `Bx` (its entry at `h(Bx) + 1` is honestly
named, hence comparable with `P`), and that entry gives `P`'s binding. Consumed by
`restored_early_timing` (`RestoredNamedEntryHeld.lean`).

Shared with the middle regime:
* `anc_of_height_ge`: at an honest call whose honest rows are comparable with `X`, every store
  block at least two heights above `X`'s block `Bx` (with `F ⪯ Bx` in the run) extends `Bx`.
* `early_cast_viable_current_slot`: an early cast's call store has a viable current-slot block
  above its finalized tip. The walk stops at its anchor's beacon or at a beacon of its domain,
  both below a viable head; the early gate makes that beacon current-slot, and the cast store
  holds no later slot. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- A head walk stops at its start or at a beacon its domain admits as PENDING. -/
private theorem headWalk_stop_of {n : Nat} {Φ : Frame n} (a : Node) (s : Nat)
    (H Vd : Declaration n Node) (Pc : Beacon n → PtcCount n) (dom : Node → Prop)
    (held : Envelope n → Prop) (Q : Beacon n → Prop)
    (hQ : ∀ C ∈ Φ.tree, dom ⟨C.root, .pending⟩ → Q C) :
    ∀ (fuel : Nat) (B : Beacon n) (i : Status), Q B →
      ∃ C, Q C ∧ C.root = (headWalk Φ a s H Pc Vd dom held id fuel B i).root := by
  classical
  intro fuel
  induction fuel with
  | zero => intro B i hB; rw [headWalk]; exact ⟨B, hB, rfl⟩
  | succ k ih =>
    intro B i hB
    rw [headWalk]
    dsimp only
    generalize (if i = .pending then chooseStatus Φ a s B H (Pc B) dom held id Vd else i) = st
    split
    · rename_i h
      exact ih h.choose .pending (hQ _ h.choose_spec.1.1 h.choose_spec.1.2.1)
    · exact ⟨B, hB, rfl⟩

open Classical in
/-- **The voter walk's head is below a viable head** when the finalized tip is in the viable
tree: the anchor is the finalized tip or a live target in the whole-tree domain, and every
further step enters a domain beacon. -/
private theorem walk_head_below_viable {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} (hinj : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (hF : Φ.F ∈ Φ.viableTree Φ.tree) :
    ∃ W ∈ Φ.tree, W ∈ Φ.viableHeads ∧
      Φ.Anc (AC.beacon sp Φ (AC.walk sp A Φ t false).2.1) W := by
  let Q : Beacon sp.n → Prop := fun C => C ∈ Φ.tree ∧ ∃ W ∈ Φ.tree, W ∈ Φ.viableHeads ∧ Φ.Anc C W
  have ofVT : ∀ {S : Set (Beacon sp.n)}, S ⊆ Φ.tree → ∀ C ∈ Φ.viableTree S, Q C := by
    rintro S hS C ⟨hC, -, W, hW, hWv, hCW⟩
    exact ⟨hS hC, W, hS hW, hWv, hCW⟩
  have ofDom : ∀ {A' : State sp.n} {S : Set (Beacon sp.n)}, S ⊆ Φ.tree → ∀ {x : Node} {C},
      C ∈ Φ.tree → C.root = x.root → AC.domain sp A' Φ S x → Q C := by
    intro A' S hS x C hC hCr hd
    obtain ⟨B, hB, hBr, -⟩ := hd
    obtain rfl : B = C := hinj (hS hB.1) hC (hBr.trans hCr.symm)
    exact ofVT hS B hB
  have hQa : ∀ U : State sp.n, Q (AC.beacon sp Φ (AC.anchor sp U Φ t)) := by
    intro U
    rcases AC.anchor_cases (sp := sp) (A := U) (Φ := Φ) (t := t) with h | ⟨l, hl, h⟩
    · rw [h, beacon_of_root sp hinj hF.1 rfl]
      exact ofVT subset_rfl _ hF
    · obtain ⟨_, _, _, _, _, _, _, hd, _⟩ := AC.mem_live hl
      rw [← h]
      obtain ⟨B, hB, hBr, -⟩ := hd
      rw [beacon_of_root sp hinj hB.1 hBr]
      exact ofVT subset_rfl B hB
  have hstop : ∃ C, Q C ∧ C.root = (AC.walk sp A Φ t false).2.1.root := by
    unfold AC.walk
    dsimp only
    refine headWalk_stop_of _ _ _ _ _ _ _ Q ?_ _ _ _ (hQa _)
    intro C hC hd
    rcases hd.1 with ⟨hd, -⟩ | ⟨-, -, -, hd⟩
    · refine ofDom ?_ hC rfl hd
      split
      · exact subset_rfl
      · exact fun _ h => h.1
    · exact ofDom subset_rfl hC rfl hd
  obtain ⟨C, ⟨hC, hCW⟩, hCr⟩ := hstop
  rw [beacon_of_root sp hinj hC hCr]
  exact hCW

/-- Honest run ancestry between two blocks of an honest call store is store ancestry. -/
private theorem store_anc_of_run {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {y : V} {i p : Nat}
    (hHon : (fgBeforeCall r y i p).tree ⊆ HonestBlocks r) {X Y : Beacon (Fintype.card V)}
    (hX : X ∈ (fgBeforeCall r y i p).tree) (hY : Y ∈ (fgBeforeCall r y i p).tree)
    {s₁ s₂ : Status} (h : RunExtends r ⟨X.root, s₁⟩ ⟨Y.root, s₂⟩) :
    (fgBeforeCall r y i p).Anc X Y := by
  have hinj := honestBlocks_root_inj clean
  obtain ⟨F0, -, h⟩ := runExtends_iff.mp h
  obtain ⟨Y', hY', hY'r, hXY'⟩ :=
    anc_of_extends (Φ := ⟨HonestBlocks r, F0, ∅⟩) hinj (hHon hX) h
  obtain rfl : Y' = Y := hinj hY' (hHon hY) hY'r
  exact reachable_anc_of_honest_anc hinj (reachable_fgBeforeCall (r := r) y i p) hHon hXY' hY

open Classical FGProjection.RunCuts in
/-- **Every store block two heights above a protected block extends it.** At an honest call
`(y, i, p)` whose honest rows are all comparable with `X`, let `Bx` be `X`'s block. A block `W`
with `h(Bx) + 2 ≤ h(W)` has an honestly named entry at height `h(Bx) + 1` below it; that entry
is comparable with `X`, and it is not below `Bx` (its height is larger), so it is above `Bx`. -/
theorem anc_of_height_ge {r : (epbsSystem ep V).Run} (clean : CleanRun r) {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) {y : V} {i p : Nat} (hi : HonestCut r y (i + 1)) {X : Node}
    (rows : ∀ Y ∈ (fgBeforeCall r y i p).tree, ∀ row ∈ Y.fgPayload,
      r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (i + 1)) →
      CompatibleNodes r X ⟨row.T, .pending⟩)
    {Bx : Beacon (Fintype.card V)} (hBx : Bx ∈ (fgBeforeCall r y i p).tree)
    (hBxr : Bx.root = X.root) {W : Beacon (Fintype.card V)}
    (hW : W ∈ (fgBeforeCall r y i p).tree)
    (hWh : ((fgBeforeCall r y i p).σ Bx.root).h + 2 ≤ ((fgBeforeCall r y i p).σ W.root).h) :
    (fgBeforeCall r y i p).Anc Bx W := by
  have hr := reachable_fgBeforeCall (r := r) y i p
  have hHon : (fgBeforeCall r y i p).tree ⊆ HonestBlocks r :=
    fun _ h => store_subset_honestBlocks clean.1 hi.1 hi.2 ((fgBeforeCall_tree_bounds y i p).2 h)
  have toSt := fun {A B : Beacon (Fintype.card V)} (hA : A ∈ (fgBeforeCall r y i p).tree)
    (hB : B ∈ (fgBeforeCall r y i p).tree) {s₁ s₂ : Status}
    (h : RunExtends r ⟨A.root, s₁⟩ ⟨B.root, s₂⟩) => store_anc_of_run clean hHon hA hB h
  obtain ⟨xr, xs⟩ := X
  change Bx.root = xr at hBxr
  subst hBxr
  generalize fgBeforeCall r y i p = st at *
  have hstcoh := (Goldilocks.Store.accepted_tree _ _ _ st hr).2.1
  let tc := r.2.cutTime (i + 1)
  let H : Set (Fin (Fintype.card V)) := {k | r.2.point.HonestAt (r.2.key k) tc}
  have hq : Hᶜ.ncard < (Family.params (Reads.atCut r y i)).toParams.fg.q := by
    have hEq : Hᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt tc) : Set V) := by
      ext k
      simp [H, EnvPoint.HonestAt]
    rw [hEq, Set.ncard_preimage_of_injective_subset_range r.2.key.injective, Set.ncard_coe_finset]
    · have htrace := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r clean.1
      exact outage_fg_faults_lt hout (htrace.cutTime_mono 0 (i + 1) (Nat.zero_le _) hi.1)
        (htrace.cutTime_le_horizon (i + 1) hi.1)
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  obtain ⟨Z, -, hZW, hZh, Y', hY', a', ha', haH', -, haT'⟩ :=
    entry_att_of_lt hr hq hW ((st.σ Bx.root).h + 1) (by omega) (by omega)
  obtain ⟨E', hE', hE'W, hE'h, hE'T⟩ := Goldilocks.Store.entry_at_height _ _ hr hW
    (h := (st.σ Bx.root).h + 1) (by omega) (by omega)
  have hZT : (st.σ Z.root).Th = E'.root := by
    rcases Anc.total hstcoh hZW hE'W with h | h
    · exact (Healing.Th_eq_of_anc hr h (by omega)).symm.trans hE'T
    · exact (Healing.Th_eq_of_anc hr h (by omega)).trans hE'T
  have hcmp := rows Y' hY' a' ha' haH'
  rw [haT', hZT] at hcmp
  rcases hcmp with h | h
  · exact (toSt hBx hE' h).trans hE'W
  · have := Healing.h_le_of_store_anc hr (toSt hE' hBx h)
    omega

open Classical FGProjection.RunCuts in
/-- **An early cast's call store has a viable current-slot block above its finalized tip.**
Let `y` cast the HEAD `v` of slot `s + 1` at entry `p` of event `i`, before `ts (s + 1) + Δ`,
with every honest row of the call store `st` comparable with `P`, `P` above `st.F` in the run,
and `P`'s block `Bx` at least two heights below `hmax`. The `hmax` block extends `Bx`
(`anc_of_height_ge`), so `st.F` is in the viable tree; the voter walk then stops below a viable
head, at a current-slot beacon (the early gate), and the store holds no later slot. -/
theorem early_cast_viable_current_slot {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁)
    {v : HeadVote (Fintype.card V)} {i p s : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i)
    (hqv : q.emittedHead = some v) (cast : HonestHeadAt r (r.2.key v.signer) i p v)
    (slot : v.slot = s + 1)
    (early : evtTime r i < 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC) {P : Node}
    (rows : ∀ Y ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree, ∀ row ∈ Y.fgPayload,
      r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (i + 1)) →
      CompatibleNodes r P ⟨row.T, .pending⟩)
    (floor : RunExtends r ⟨(fgBeforeCall r (r.2.key v.signer) i p).F.root, .pending⟩ P)
    {Bx : Beacon (Fintype.card V)}
    (hBx : Bx ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree) (hBxr : Bx.root = P.root)
    (hdeep : ((fgBeforeCall r (r.2.key v.signer) i p).σ Bx.root).h + 2 ≤
      (fgBeforeCall r (r.2.key v.signer) i p).hmax) :
    let st := fgBeforeCall r (r.2.key v.signer) i p
    let sp := Family.params (Reads.atCut r (r.2.key v.signer) i)
    ∃ W ∈ st.tree, st.Anc st.F W ∧ st.IsViable W ∧ W.slot = sp.slot q.time := by
  intro st sp
  have hv := clean.1
  obtain ⟨hil, hy, e, he, ℓ, hcut, em, hem, hm⟩ := honestHeadAt_iff.mp cast
  have hi : HonestCut r (r.2.key v.signer) (i + 1) := ⟨Nat.succ_le_of_lt hil, hy⟩
  have hr := reachable_fgBeforeCall (r := r) (r.2.key v.signer) i p
  have hHon : st.tree ⊆ HonestBlocks r :=
    fun _ h => store_subset_honestBlocks hv hi.1 hi.2
      ((fgBeforeCall_tree_bounds (r.2.key v.signer) i p).2 h)
  have hinjst : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) st.tree :=
    (Goldilocks.Store.accepted_tree _ _ _ st hr).2.1.1
  have hinjF : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) st.toFrame.tree :=
    fun _ h _ h' e => hinjst h.1 h'.1 e
  have hFst := (Store.cache_invariants _ _ _ _ hr).1
  -- `Bx` is above the finalized tip
  have hFBx : st.Anc st.F Bx := by
    obtain ⟨pr, ps⟩ := P
    change Bx.root = pr at hBxr
    subst hBxr
    exact store_anc_of_run clean hHon hFst hBx floor
  -- the times of the cast
  have hqt : q.time = evtTime r i := by
    obtain ⟨e', he', ht⟩ := cast_event r hv hq hqv
    have hc : r.2.cutTime (i + 1) = e'.time := by simp only [Model.Run.cutTime, he']
    change q.time = r.2.cutTime (i + 1)
    rw [hc, ht]
  have hcs : sp.slot q.time = v.slot := (cast_times hv hq hqv (by omega)).1
  -- the finalized tip is in the viable tree
  obtain ⟨W₀, hW₀, hW₀h⟩ : ∃ W ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree,
      ((fgBeforeCall r (r.2.key v.signer) i p).σ W.root).h =
        (fgBeforeCall r (r.2.key v.signer) i p).hmax := by
    obtain ⟨-, _, _, _, _, ⟨W, hW, hWh⟩, _⟩ := Store.cache_invariants _ _ _ st hr
    exact ⟨W, hW, hWh⟩
  have hBxW₀ := anc_of_height_ge clean hout hi rows hBx hBxr hW₀ (by omega)
  let Φ := eraseFrame st.toFrame
  have hinjΦ : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) Φ.tree := AC.erase_injOn hr
  have hFW₀ := hFBx.trans hBxW₀
  have hFv : Φ.F ∈ Φ.viableTree Φ.tree :=
    ⟨⟨st.F, ⟨hFst, .refl⟩, rfl⟩, .refl, eraseBlock W₀, ⟨W₀, ⟨hW₀, hFW₀⟩, rfl⟩,
      ⟨W₀, ⟨hW₀, hFW₀, Store.isViable_of_hmax_le hW₀h.ge⟩, rfl⟩,
      anc_erase (Φ := st.toFrame) (Goldilocks.Anc.restrict .refl hFW₀)⟩
  -- the walk of the cast
  obtain ⟨self, A, -, hem', -, -, -, -, -, -, -, -⟩ :=
    eventLog_head_tally hv (List.mem_of_getElem? he) hcut hem hm
  have hfr : eraseFrame ℓ.frame = Φ := by rw [acCall_frame_eq_replay he hcut]
  rw [hfr] at hem'
  have hearly : evtTime r i < sp.ts (sp.slot (evtTime r i)) + sp.Δ := by
    rw [← hqt, hcs, slot, hqt]
    exact early
  have hslotH : (AC.beacon sp Φ (AC.walk sp A Φ (evtTime r i) false).2.1).slot =
      sp.slot (evtTime r i) := by
    unfold AC.tryHead at hem'
    dsimp only at hem'
    split at hem'
    · cases hem'
    have hd := AC.walk_head_beacon (sp := sp) A Φ (evtTime r i) false
    rcases hw : AC.walk sp A Φ (evtTime r i) false with ⟨U, X, d⟩
    rw [hw] at hem' hd
    dsimp only at hem' hd ⊢
    split at hem'
    · cases hem'
    rename_i hgate
    have hwins := not_or.mp (not_or.mp (not_and.mp hgate hearly)).2
    rw [← hd]
    exact Classical.not_not.mp hwins.1
  obtain ⟨W', hW', hW'v, hHW'⟩ := walk_head_below_viable (A := A) (t := evtTime r i) hinjΦ hFv
  -- back to the store
  obtain ⟨Bh, hBh, hBhe⟩ := (AC.beacon_mem (sp := sp) (Φ := Φ)
    (AC.walk sp A Φ (evtTime r i) false).2.1).elim id (fun h => h ▸ ⟨st.F, ⟨hFst, .refl⟩, rfl⟩)
  rw [← hBhe] at hHW' hslotH
  obtain ⟨W, hW, hWe, hBhW⟩ := anc_of_anc_erase hinjF hBh hHW'
  obtain ⟨W₂, ⟨hW₂, hFW₂, hW₂v⟩, hW₂e⟩ := hW'v
  obtain rfl : W₂ = W := hinjF ⟨hW₂, hFW₂⟩ hW (root_of_erase (hW₂e.trans hWe.symm))
  refine ⟨W₂, hW₂, hFW₂, hW₂v, ?_⟩
  have hb : BoundTree st.tree := by
    have hN := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key v.signer) (i + 1))).2.1
    have hsub := (fgBeforeCall_tree_bounds (r := r) (r.2.key v.signer) i p).2
    exact boundTree_iff.mpr fun C hC P hP => boundTree_iff.mp hN C (hsub hC) P (hsub hP)
  have hle := castCut_slot_le hv hq hqv W₂ ((fgBeforeCall_tree_bounds (r.2.key v.signer) i p).2 hW₂)
  have hge : Bh.slot ≤ W₂.slot := by
    rcases AC.slot_lt_of_store_anc hb (Goldilocks.Anc.mono (fun _ h => h.1) hBhW) with h | h
    · rw [h]
    · exact h.le
  have hBhs : Bh.slot = sp.slot (evtTime r i) := hslotH
  rw [hcs]
  rw [← hqt, hcs] at hBhs
  omega

open Classical in
/-- **Low regime** (`h(Bx) + 3 ≤ hmax`): the early caster's current-slot head line. -/
theorem restored_early_timing_low
    {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {avail : PayloadId → Time → Prop} (_adm : Relayed r avail) {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) (_pre : ACServiceBefore r b₀) (_post : PostStopService r b₁)
    {v : HeadVote (Fintype.card V)} {i p s : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i)
    (hqv : q.emittedHead = some v) (cast : HonestHeadAt r (r.2.key v.signer) i p v)
    (slot : v.slot = s + 1)
    (_awake : r.2.point.AwakeOnClosed (r.2.key v.signer) (4 * r.1.ΔAC * s) (evtTime r i))
    (_restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (early : evtTime r i < 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC) {P : Node}
    (rowsAll : ∀ x n p', n ≤ i → HonestCut r x (n + 1) →
      ∀ Y ∈ (fgBeforeCall r x n p').tree, ∀ row ∈ Y.fgPayload,
        r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (n + 1)) →
        CompatibleNodes r P ⟨row.T, .pending⟩)
    (_scored : ∀ (w : HeadVote (Fintype.card V)) (k : Nat) (qw : Tally (Fintype.card V)),
      k ≤ i → qw ∈ Reads.talliesAt r (r.2.key w.signer) k → qw.emittedHead = some w →
      w.slot = s + 1 → r.2.point.HonestAt (r.2.key w.signer) (evtTime r k) →
      ∃ H O : Finset (Fin (Fintype.card V)), O.card < H.card ∧ H ⊆ qw.heads.participants ∧
        qw.heads.participants ⊆ H ∪ O ∧
        ∀ c ∈ qw.heads.held, c.signer ∈ H → ∃ m, EmittedAt r c m ∧
          RunExtends r P c.target ∧ evtTime r m ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (floor : RunExtends r ⟨(fgBeforeCall r (r.2.key v.signer) i p).F.root, .pending⟩ P)
    {A : State (Fintype.card V)}
    (_hKeep : ∀ e ∈ (Reads.atCut r (r.2.key v.signer) i).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks)
    {Bx : Beacon (Fintype.card V)}
    (hBx : Bx ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree) (hBxr : Bx.root = P.root)
    (_hBxv : ¬ (fgBeforeCall r (r.2.key v.signer) i p).IsViable Bx)
    (hlow : ((fgBeforeCall r (r.2.key v.signer) i p).σ Bx.root).h + 3 ≤
      (fgBeforeCall r (r.2.key v.signer) i p).hmax) :
    let st := fgBeforeCall r (r.2.key v.signer) i p
    let sp := Family.params (Reads.atCut r (r.2.key v.signer) i)
    ∃ W ∈ st.tree, st.Anc st.F W ∧ st.IsViable W ∧ st.Anc Bx W ∧
      (P.status ≠ .pending → RunExtends r P ⟨W.root, .pending⟩) ∧
      ∀ B ∈ st.tree, st.Anc B W →
        A.targetStamp ⟨B.root, .pending⟩ <
          Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
        ∃ C ∈ st.tree, st.Anc st.F C ∧ C.slot = sp.slot q.time ∧ st.Anc B C := by
  obtain ⟨hil, hy, -⟩ := honestHeadAt_iff.mp cast
  have hi : HonestCut r (r.2.key v.signer) (i + 1) := ⟨Nat.succ_le_of_lt hil, hy⟩
  have rows := rowsAll _ i p le_rfl hi
  obtain ⟨W, hW, -, hWv, hWs⟩ := early_cast_viable_current_slot clean hout hq hqv cast slot early
    rows floor hBx hBxr (by omega)
  have hWh : ((fgBeforeCall r (r.2.key v.signer) i p).σ Bx.root).h + 2 ≤
      ((fgBeforeCall r (r.2.key v.signer) i p).σ W.root).h := by
    rcases hWv with h | ⟨h, -⟩ <;> omega
  have hBxW := anc_of_height_ge clean hout hi rows hBx hBxr hW hWh
  have hFBx : (fgBeforeCall r (r.2.key v.signer) i p).Anc
      (fgBeforeCall r (r.2.key v.signer) i p).F Bx := by
    have hHon : (fgBeforeCall r (r.2.key v.signer) i p).tree ⊆ HonestBlocks r := fun _ h =>
      store_subset_honestBlocks clean.1 hi.1 hi.2
        ((fgBeforeCall_tree_bounds (r.2.key v.signer) i p).2 h)
    obtain ⟨pr, ps⟩ := P
    change Bx.root = pr at hBxr
    subst hBxr
    exact store_anc_of_run clean hHon
      (Store.cache_invariants _ _ _ _ (reachable_fgBeforeCall (r := r) _ i p)).1 hBx floor
  exact timing_of_current_slot_head clean hout hi hBx hBxr hFBx rows hlow hW hWv hBxW hWs

end Consensus.EpbsGoldilocks.Correct

end
