module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockRowRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TreeConsistent
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.FG.Delivery
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Linarith

public section

/-! # NetService block row from Healthy

An honest acceptance of `B` at `τ` is in every honest reader's tree, accepted before
`D = max τ g + Δ`, when `B` is above the reader's finalized block. Induction on the ancestors of
`B` in the acceptor's tree, by slot: each ancestor's acceptor releases its signed wrapper
(`acceptance_publication`); Healthy has the reader hold it by `D − 1` with no restart after the
receipt; the item is then tracked, and seen at the first event at or after `D` once its parent is
stored and its payload ready; the event that first saw it logged a block call that accepts, by the
reader's finalized ancestry. -/

namespace Consensus.EpbsGoldilocks

open Family Wire Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- The full replay of an event's call log is the store after the event. To be supplied by the
call-store replay (`Lemmas/Healing/Reset/CallStore.lean`, its `ShareFrame.replay`). -/
def CallReplayFull (r : (epbsSystem ep V).Run) : Prop :=
  ∀ y i, fgBeforeCall r y i (eventLog r y i).length = (Reads.atCut r y (i + 1)).node.fg

theorem callReplayFull_iff (r : (epbsSystem ep V).Run) : CallReplayFull r ↔
    ∀ y i, fgBeforeCall r y i (eventLog r y i).length = (Reads.atCut r y (i + 1)).node.fg :=
  Iff.rfl

/-- A property false at `0` and true at `m` first becomes true at some step before `m`. -/
theorem exists_first_step {P : Nat → Prop} (h0 : ¬ P 0) {m : Nat} (hm : P m) :
    ∃ l < m, ¬ P l ∧ P (l + 1) := by
  induction m with
  | zero => exact absurd hm h0
  | succ m ih =>
    by_cases h : P m
    · obtain ⟨l, hl, h1, h2⟩ := ih h
      exact ⟨l, by omega, h1, h2⟩
    · exact ⟨m, by omega, h, hm⟩

section Ancestry

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}

/-- Inside a root-injective set holding a reachable store's tree, ancestry of a stored block is
ancestry in the tree. -/
theorem anc_tree_of_anc {U : Set (NodeBlock P ACP)}
    (hinj : ∀ ⦃X⦄, X ∈ U → ∀ ⦃Y⦄, Y ∈ U → X.root = Y.root → X = Y)
    {st : Store P ACP} (hr : st.Reachable acp₀) (hsub : st.tree ⊆ U) {C X : NodeBlock P ACP}
    (h : Anc U C X) (hX : X ∈ st.tree) : Anc st.tree C X := by
  induction h with
  | refl => exact .refl
  | @tail Y X _ hYX ih =>
    obtain ⟨hYU, -, hp⟩ := hYX
    obtain ⟨Y', hY', hY'r, -⟩ := hr.step_σ hX hp
    obtain rfl : Y' = Y := hinj (hsub hY') hYU hY'r
    exact (ih hY').tail ⟨hY', hX, hp⟩

theorem mem_tree_of_anc {U : Set (NodeBlock P ACP)}
    (hinj : ∀ ⦃X⦄, X ∈ U → ∀ ⦃Y⦄, Y ∈ U → X.root = Y.root → X = Y)
    {st : Store P ACP} (hr : st.Reachable acp₀) (hsub : st.tree ⊆ U) {C X : NodeBlock P ACP}
    (h : Anc U C X) (hX : X ∈ st.tree) : C ∈ st.tree := by
  have ha := anc_tree_of_anc hinj hr hsub h hX
  by_cases hCX : C = X
  · exact hCX ▸ hX
  · exact (ha.mem hCX).1

end Ancestry

section Final

variable {r : (epbsSystem ep V).Run}

/-- Within an event, a later call's store holds an earlier call's tree, with its finalized block
below. -/
theorem fgBeforeCall_mono (y : V) (i : Nat) {p q : Nat} (h : p ≤ q) :
    (fgBeforeCall r y i p).tree ⊆ (fgBeforeCall r y i q).tree ∧
      (fgBeforeCall r y i q).Anc (fgBeforeCall r y i p).F (fgBeforeCall r y i q).F := by
  induction q, h using Nat.le_induction with
  | base => exact ⟨fun _ h => h, .refl⟩
  | succ q _ ih =>
    have hr := reachable_fgBeforeCall (r := r) y i q
    have step : ∀ {st : Store _ _}, st = fgBeforeCall r y i q → ∀ (st' : Store _ _),
        st.tree ⊆ st'.tree → st'.Anc st.F st'.F →
        (fgBeforeCall r y i p).tree ⊆ st'.tree ∧ st'.Anc (fgBeforeCall r y i p).F st'.F := by
      rintro st rfl st' h1 h2
      exact ⟨ih.1.trans h1, (Anc.mono h1 ih.2).trans h2⟩
    unfold fgBeforeCall
    rw [List.take_add_one]
    cases (eventLog r y i)[q]? with
    | none => simp only [Option.toList_none, List.append_nil]; exact ih
    | some e =>
      simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases hc : e.cut with
      | ac l => exact ih
      | fg l =>
        cases l with
        | block B acc =>
          cases acc with
          | false => exact ih
          | true =>
            refine step rfl (((fgBeforeCall r y i q).onBlock B).getD (fgBeforeCall r y i q))
              ?_ ?_
            · cases hB : (fgBeforeCall r y i q).onBlock B with
              | none => exact fun _ h => h
              | some st'' =>
                rw [Option.getD_some, (Store.tree_grows _ _ _ _ hr).1 B st'' hB]
                exact Set.subset_insert _ _
            · cases hB : (fgBeforeCall r y i q).onBlock B with
              | none => exact .refl
              | some st'' =>
                rw [Option.getD_some]
                exact (Store.finalized_monotone _ _ _).1 B st'' hB
        | attestation a =>
          refine step rfl ((fgBeforeCall r y i q).onAttestation a)
            ((Store.tree_grows _ _ _ _ hr).2 a ▸ fun _ h => h) ?_
          rw [(Store.finalized_monotone _ _ _).2 a]
          exact .refl
        | attest B sg => exact ih

/-- **The finalized block moves down the tree**: from a call's store at event `l` to the store at
any later cut `j`. -/
theorem fgBeforeCall_F_anc (hrf : CallReplayFull r) (y : V) {l : Nat} (p : Nat) {j : Nat}
    (hlj : l < j) :
    (fgBeforeCall r y l p).tree ⊆ (Reads.atCut r y j).node.fg.tree ∧
      (Reads.atCut r y j).node.fg.Anc (fgBeforeCall r y l p).F (Reads.atCut r y j).node.fg.F := by
  induction j, hlj using Nat.le_induction with
  | base =>
    rw [← (callReplayFull_iff r).mp hrf y l]
    by_cases hp : p ≤ (eventLog r y l).length
    · exact fgBeforeCall_mono y l hp
    · have : fgBeforeCall r y l p = fgBeforeCall r y l (eventLog r y l).length := by
        unfold fgBeforeCall
        rw [List.take_of_length_le (by omega), List.take_length]
      rw [this]
      exact ⟨fun _ h => h, .refl⟩
  | succ j hj ih =>
    have h0 : fgBeforeCall r y j 0 = (Reads.atCut r y j).node.fg := by
      simp [fgBeforeCall]
    have hstep := fgBeforeCall_mono (r := r) y j (Nat.zero_le (eventLog r y j).length)
    rw [h0, (callReplayFull_iff r).mp hrf y j] at hstep
    exact ⟨ih.1.trans hstep.1, (Anc.mono hstep.1 ih.2).trans hstep.2⟩

/-- **A logged block call on an ancestor of a block above the reader's later finalized block
leaves it in the reader's tree.** The call store's finalized block is below the later one
(`fgBeforeCall_F_anc`), so it is comparable with the ancestor in the held blocks: below it, the
call accepts (`accepted_of_logged_call`, the parent being stored before the call); above it, the
ancestor is already stored. -/
theorem tree_of_logged_call (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    (hrf : CallReplayFull r) {x : V} {i₀ p₀ : Nat} {e₀} {C : Beacon (Fintype.card V)}
    (he₀ : (eventLog r x i₀)[p₀]? = some e₀) (hc₀ : e₀.cut = .fg (.block C true))
    {y : V} {l p : Nat} {e} {acc : Bool}
    (he : (eventLog r y l)[p]? = some e) (hc : e.cut = .fg (.block C acc))
    {j : Nat} (hlj : l < j) {B : Beacon (Fintype.card V)}
    (hCB : Anc (FGProjection.RunCuts.HeldBlocks r) C B)
    (hFB : Anc (FGProjection.RunCuts.HeldBlocks r) (Reads.atCut r y j).node.fg.F B) :
    C ∈ (Reads.atCut r y (l + 1)).node.fg.tree := by
  have hU := FGProjection.RunCuts.held_coherent r hv hnc
    (S := FGProjection.RunCuts.HeldBlocks r) (fun _ h => h)
  have held : ∀ {w k} {X : Beacon (Fintype.card V)}, X ∈ (Reads.atCut r w k).node.fg.tree →
      X ∈ FGProjection.RunCuts.HeldBlocks r :=
    fun h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨_, _, h⟩
  have hbd := fgBeforeCall_tree_bounds (r := r) y l p
  have hsub : (fgBeforeCall r y l p).tree ⊆ FGProjection.RunCuts.HeldBlocks r :=
    fun _ h => held (hbd.2 h)
  have hr := reachable_fgBeforeCall (r := r) y l p
  have hFm : (fgBeforeCall r y l p).F ∈ (fgBeforeCall r y l p).tree :=
    (Store.cache_invariants _ _ _ _ hr).1
  obtain ⟨-, hFF⟩ := fgBeforeCall_F_anc hrf y p hlj
  have hF'B := (Anc.mono (fun _ h => held h) hFF).trans hFB
  rcases Anc.total hU hF'B hCB with hle | hle
  · by_cases hCs : C ∈ (fgBeforeCall r y l p).tree
    · exact hbd.2 hCs
    rcases Relation.ReflTransGen.cases_tail hle with heq | ⟨Y, hFY, hYC⟩
    · exact absurd (heq ▸ hFm) hCs
    obtain ⟨hYU, -, hpar⟩ := hYC
    obtain ⟨pr, hp, hpr⟩ := fgBeforeCall_parent_of_blockCall he hc
    obtain ⟨Z, hZ⟩ := Option.isSome_iff_exists.mp hpr
    have hZr := Goldilocks.Store.Reachable.blocks_root hr hZ
    have hZt : Z ∈ (fgBeforeCall r y l p).tree := by
      change (fgBeforeCall r y l p).blocks Z.root = some Z
      rw [hZr]; exact hZ
    obtain rfl : Z = Y := hU.1 (hsub hZt) hYU
      (hZr.trans (Option.some.inj (hp.symm.trans hpar)))
    have hFY' := anc_tree_of_anc (fun _ hX _ hY h => hU.1 hX hY h) hr hsub hFY hZt
    exact accepted_of_logged_call hv hnc he₀ hc₀ he hc
      (Store.anc_insert_of_parent hZt hFY' hpar)
  · exact hbd.2 (mem_tree_of_anc (fun _ hX _ hY h => hU.1 hX hY h) hr hsub hle hFm)

end Final

section Served

variable {r : (epbsSystem ep V).Run}

/-- **Every ancestor of an honest acceptance is in the reader's tree at the first event at or
after the deadline.** Strong induction on the slot of an ancestor `C` of `B` in the acceptor's
tree; `m ≤ j` is an event at or after `D = max τ g + Δ`. -/
theorem served_ancestor (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {avail : PayloadId → Time → Prop} (hadm : Admissible ep r avail) {g : Time}
    (hh : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hne : NoEarlyCopy r) (hnw : NewWrapperReleased r) (hop : OwnPartsNow r)
    (hsn : SeenNotFuture r) (hrf : CallReplayFull r) {z : Time} (hz : z ≤ r.2.horizon)
    {x : V} {i : Nat} (hx : r.2.point.HonestAt x (evtTime r i)) (hil : i < r.2.events.length)
    {B : Beacon (Fintype.card V)}
    {y : V} {j : Nat} (hy : r.2.point.HonestAt y (evtTime r j)) (hc : IsCall r y j)
    (hzj : evtTime r j ≤ z) (hd : max (evtTime r i) g + r.1.ΔAC ≤ evtTime r j)
    (hFB : Anc (FGProjection.RunCuts.HeldBlocks r) (Reads.atCut r y j).node.fg.F B)
    {m : Nat} (hmj : m ≤ j) (hm : max (evtTime r i) g + r.1.ΔAC ≤ evtTime r m) :
    ∀ s (C : Beacon (Fintype.card V)), C.slot = s → C ∈ (Reads.atCut r x (i + 1)).node.fg.tree →
      Anc (FGProjection.RunCuts.HeldBlocks r) C B → C ∈ (Reads.atCut r y m).node.fg.tree := by
  classical
  have hU := FGProjection.RunCuts.held_coherent r hv hnc
    (S := FGProjection.RunCuts.HeldBlocks r) (fun _ h => h)
  have held : ∀ {w k} {X : Beacon (Fintype.card V)}, X ∈ (Reads.atCut r w k).node.fg.tree →
      X ∈ FGProjection.RunCuts.HeldBlocks r :=
    fun h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨_, _, h⟩
  have hjl : j < r.2.events.length := hc.1
  have hml : m < r.2.events.length := by omega
  have hΔ : (1 : Int) ≤ r.1.ΔAC := Int.add_one_le_of_lt r.1.ΔAC_pos
  have hjh : evtTime r j ≤ r.2.horizon :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon (j+1) hjl
  have hmsg : MsgRow r g z := (msgRow_iff r g z).mpr (netService_message hv hh hne hz)
  -- an event before the deadline of an earlier source is before `m`
  have before_m : ∀ {k}, k < r.2.events.length →
      evtTime r k < max (evtTime r i) g + r.1.ΔAC → k < m := by
    intro k hk hlt
    by_contra hkm
    have := evtTime_mono hv (Nat.le_of_not_lt hkm) hk
    linarith
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro C hCs hCx hCB
  -- genesis is in every tree
  rcases tree_first x hCx with hC0 | ⟨iC, hiC, hn1, hn2⟩
  · have hb0 : (Reads.atCut r y 0).node.fg.blocks C.root = some C := hC0
    exact fg_blocks_mono hv y (Nat.zero_le m) hb0
  obtain ⟨hAC, -⟩ := new_block hv x hn1 hn2
  have hiCl : iC < r.2.events.length := hAC.1
  have hτC : evtTime r iC ≤ evtTime r i := evtTime_mono hv (by omega) hil
  have hxC : r.2.point.HonestAt x (evtTime r iC) := honestAt_of_le hτC hx
  have hτC0 := evtTime_nonneg hv iC
  have hiCm : iC < m := before_m hiCl (by linarith [le_max_left (evtTime r i) g])
  have hCt : C ∈ (Reads.atCut r x (iC + 1)).node.fg.tree := accept_tree hv hAC
  -- publication of the acceptor's wrapper
  obtain ⟨O, hO, hs, hnf, hsig, o, ho, hio⟩ := acceptance_publication hv hnw hxC hAC
  obtain ⟨it, key, sl, hmsgo, hauth, hchk, hbeacon⟩ := (CallLog.itemOf_iff _ _ _).mp hio
  -- the parent, consistent with `C`
  obtain ⟨P, hPb, hcons⟩ := (treeConsistent_iff _).mp (treeConsistent_atCut r x (iC + 1))
    C.root C hCt _ (show C.parent = some (parentRoot ep.genesisRoot it.parent) by
      rw [← hbeacon]; rfl)
  have hPr : P.root = parentRoot ep.genesisRoot it.parent :=
    Goldilocks.Store.Reachable.blocks_root (reachable_atCut x (iC + 1)) hPb
  have hPt : P ∈ (Reads.atCut r x (iC + 1)).node.fg.tree := by
    change (Reads.atCut r x (iC + 1)).node.fg.blocks P.root = some P
    rw [hPr]; exact hPb
  have hpar : C.parent = some P.root := by rw [hPr, ← hbeacon]; rfl
  have hPC : P.slot < C.slot := hU.2 P (held hPt) C (held hCt) hpar
  have hPB : Anc (FGProjection.RunCuts.HeldBlocks r) P B :=
    Relation.ReflTransGen.head ⟨held hPt, held hCt, hpar⟩ hCB
  have hPy : P ∈ (Reads.atCut r y m).node.fg.tree :=
    ih P.slot (hCs ▸ hPC) P rfl (held_atCut_mono x (by omega) hPt) hPB
  -- the reader holds the wrapper by `d`, with no wake after the receipt
  have hdD : max (evtTime r iC) g + r.1.ΔAC - 1 < max (evtTime r i) g + r.1.ΔAC := by
    have := max_le_max hτC (le_refl g); linarith
  have hheld := held_of_healthy hh ⟨iC, hs, hO⟩ hxC hnf hτC0 (by linarith)
    (honestAt_of_le (by linarith) hy)
  obtain ⟨t', ht', hsr, hwake⟩ := hheld
  rcases hsr with ⟨k, hsk, hOk⟩ | ⟨k0, hek⟩
  · -- the reader released it itself: it is the acceptor
    have hyx : y = x := by
      rcases release_signer hsk hOk with h | h <;> rw [hsig] at h
      · cases h
      · exact (r.2.key.symm.injective (Option.some.inj h)).symm
    subst hyx
    exact held_atCut_mono y (by omega) hCt
  have hk0t : evtTime r k0 = t' := evtTime_of_getElem hek
  have hk0l : k0 < r.2.events.length := (List.getElem?_eq_some_iff.mp hek).1
  have hk0m : k0 < m := before_m hk0l (by rw [hk0t]; linarith)
  -- the item is tracked from the receipt to `m`
  have hnfut := not_futureSlot_of_released hv hop hsn hxC hs hO hsig (Or.inl ho) hek
  have hslot : it.slot ≤ (params (Reads.atCut r y k0)).slot t' := by
    by_contra hlt
    exact hnfut (Or.inr (Or.inr ⟨it, hmsgo, Nat.lt_of_not_le hlt⟩))
  have hT0 := tracked_of_deliver hv hek hmsgo
    (Model.Obj.Contains.step ho (Model.Obj.Contains.refl o)) hslot
  have hnr : ∀ l, k0 + 1 ≤ l → l < m → ∀ t, r.2.events[l]? ≠ some (.restart y t) := by
    intro l h1 h2 t hl
    have hll : l < r.2.events.length := (List.getElem?_eq_some_iff.mp hl).1
    have hkey := List.pairwise_iff_getElem.mp hv.sorted k0 l hk0l hll (by omega)
    rw [(List.getElem?_eq_some_iff.mp hek).2, (List.getElem?_eq_some_iff.mp hl).2] at hkey
    have htt : t' < t := by
      rcases hkey with h | ⟨-, h⟩
      · exact h
      · simp [Model.Event.phase] at h
    have hmem : Model.Event.restart y t ∈ r.2.events := List.mem_of_getElem? hl
    have hg := restart_event_le_gst_of_healthy hv hh hmem
    have hwk := (hv.restart_at_wake y t hmem).2
    refine hwake t htt ?_ hwk
    have := le_max_right (evtTime r iC) g
    have := le_max_left (evtTime r iC) g
    rcases le_total g 0 with hg0 | hg0
    · rw [max_eq_right hg0] at hg; linarith
    · rw [max_eq_left hg0] at hg; linarith
  have hTm := tracked_persist hv y hmsgo (by omega) hT0 hnr
  -- the parent is stored at the reader at `m`, with its payload ready if bound FULL
  have hPm : (Reads.atCut r y m).node.fg.blocks (parentRoot ep.genesisRoot it.parent) = some P :=
    hPr ▸ hPy
  have hpp : C.acPayload.parentPayload = it.header.parentPayload := by rw [← hbeacon]; rfl
  have hready : it.header.parentPayload = some P.acPayload.bid.digest →
      ReadyPayload P (Reads.atCut r y m).node.ac.holds (Reads.atCut r y m).node.ac.sampled
        id := by
    intro hf
    obtain ⟨Q, hb, i', hi'l, hlt, ⟨u, hu⟩, receipt, -, hsm⟩ :=
      reader_sample_before_msg hv hadm hh hmsg hxC hAC hpar (hPr ▸ hPb) (hpp.trans hf) hy hc
        hzj (by have := max_le_max hτC (le_refl g); linarith)
    have hi'm : i' ≤ m := by
      by_contra hn
      have h1 : r.2.cutTime (m + 1) ≤ r.2.cutTime i' :=
        ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
        (m + 1) i' (by omega) hi'l
      have h2 : r.2.cutTime (m + 1) = evtTime r m := rfl
      have := max_le_max hτC (le_refl g)
      linarith
    refine ⟨Q, ⟨u, envelope_mono r.2 hv y hi'm hml.le hu⟩, hb, receipt, ?_⟩
    have := samples_mono r.2 y hi'm hsm
    rw [payloadId_of_binds hb, envelopePayload_eq] at this
    exact this
  have hseen := seen_of_tracked_ready hv y m hmsgo hTm hPm
    (by rw [← hbeacon] at hPC; exact hPC) hready
  -- the event that first saw the item logged a block call on `C`, or found it stored
  have h0 : o ∉ (Reads.atCut r y 0).seen := by
    have : (Reads.atCut r y 0).seen = [] := rfl
    rw [this]; exact List.not_mem_nil
  obtain ⟨l, hlm, hl0, hl1⟩ := exists_first_step (P := fun k => o ∈ (Reads.atCut r y k).seen) h0
    hseen
  have hparent : ∀ P', (Reads.atCut r y (l + 1)).node.fg.blocks
      (parentRoot ep.genesisRoot it.parent) = some P' →
      it.header.parentPayload = none ∨
        it.header.parentPayload = some P'.acPayload.bid.digest := by
    intro P' hP'
    have hP'r := Goldilocks.Store.Reachable.blocks_root (reachable_atCut y (l + 1)) hP'
    have hP't : P' ∈ (Reads.atCut r y (l + 1)).node.fg.tree := by
      change (Reads.atCut r y (l + 1)).node.fg.blocks P'.root = some P'
      rw [hP'r]; exact hP'
    obtain rfl : P' = P := hU.1 (held hP't) (held hPt) (hP'r.trans hPr.symm)
    rw [← hpp]
    exact (consistentWith_iff (p := Model.pubOf r.1) C P').mp hcons
  have hlog := ((CallLog.itemLogged_iff _ _ _ _).mp (eventLog_itemLogged r y l)).2 o hl1 hl0
    it key sl hmsgo hauth hchk hparent
  rw [hbeacon] at hlog
  have hCl : C ∈ (Reads.atCut r y (l + 1)).node.fg.tree := by
    rcases hlog with ⟨X, hX⟩ | ⟨e, he, acc, hce⟩
    · have hXr := Goldilocks.Store.Reachable.blocks_root (reachable_atCut y (l + 1)) hX
      have hXt : X ∈ (Reads.atCut r y (l + 1)).node.fg.tree := by
        change (Reads.atCut r y (l + 1)).node.fg.blocks X.root = some X
        rw [hXr]; exact hX
      obtain rfl : X = C := hU.1 (held hXt) (held hCt) hXr
      exact hXt
    · obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp he
      obtain ⟨-, e₀, he₀, hc₀⟩ := hAC
      obtain ⟨p₀, hp₀⟩ := List.mem_iff_getElem?.mp he₀
      exact tree_of_logged_call hv hnc hrf hp₀ hc₀ hp hce (by omega) hCB hFB
  exact held_atCut_mono y (by omega) hCl

/-- **Block row of NetService from Healthy**, given `NoEarlyCopy`, `NewWrapperReleased`,
`OwnPartsNow`, `SeenNotFuture` and `CallReplayFull`. With `D = max τ g + Δ` and `m` the first
event at or after `D`, `B` is in the reader's tree at `m` (`served_ancestor`), so it was accepted
at an event before `m`, hence before `D`. Open: an honest node's own block call refused by its own
store. -/
theorem netService_block (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {avail : PayloadId → Time → Prop}
    (hadm : Admissible ep r avail) {g : Time}
    (hh : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hne : NoEarlyCopy r) (hnw : NewWrapperReleased r) (hop : OwnPartsNow r)
    (hsn : SeenNotFuture r) (hrf : CallReplayFull r) {z : Time} (hz : z ≤ r.2.horizon) :
    ∀ x i B, r.2.point.HonestAt x (evtTime r i) → (AcceptAt r x i B ∨ OwnBlockAt r x i B) →
    ∀ y j, r.2.point.HonestAt y (evtTime r j) → IsCall r y j → evtTime r j ≤ z →
      deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j →
      Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F B →
      ∃ k ≤ j, AcceptAt r y k B ∧ evtTime r k < deadline r y k (max (evtTime r i) g) r.1.ΔAC := by
  classical
  intro x i B hx hB y j hy hc hzj hdl hF
  have hA : AcceptAt r x i B := by
    rcases hB with hA | ⟨hil, e, he, o, it, s, acc, -, -, -, hcut⟩
    · exact hA
    · cases acc with
      | true => exact ⟨hil, e, he, hcut⟩
      | false => sorry
  have hil : i < r.2.events.length := hA.1
  have hτ0 := evtTime_nonneg hv i
  have hga : max g 0 ≤ max (evtTime r i) g :=
    max_le (le_max_right _ _) (hτ0.trans (le_max_left _ _))
  have hdeq : ∀ k, deadline r y k (max (evtTime r i) g) r.1.ΔAC =
      max (evtTime r i) g + r.1.ΔAC := fun k => deadline_eq_of_healthy hv hh y k hga _
  rw [hdeq] at hdl
  have hex : ∃ k, max (evtTime r i) g + r.1.ΔAC ≤ evtTime r k := ⟨j, hdl⟩
  let m := Nat.find hex
  have hm : max (evtTime r i) g + r.1.ΔAC ≤ evtTime r m := Nat.find_spec hex
  have hmj : m ≤ j := Nat.find_min' hex hdl
  have hFB : Anc (FGProjection.RunCuts.HeldBlocks r) (Reads.atCut r y j).node.fg.F B :=
    Anc.mono (fun X (hX : X ∈ HonestBlocks r) => by
      obtain ⟨w, k, _, _, _, _, _, hX⟩ := hX
      exact FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, k, hX⟩) hF
  have hBm := served_ancestor hv hnc hadm hh hne hnw hop hsn hrf hz hx hil hy hc hzj hdl hFB
    hmj hm B.slot B rfl (accept_tree hv hA) .refl
  rcases tree_first y hBm with hB0 | ⟨k, hkm, h1, h2⟩
  · exfalso
    have hb0 : (Reads.atCut r x 0).node.fg.blocks B.root = some B := hB0
    exact acceptAt_root_new hA B (fg_blocks_mono hv x (Nat.zero_le i) hb0)
  · refine ⟨k, by omega, (new_block hv y h1 h2).1, ?_⟩
    rw [hdeq]
    exact not_le.mp (Nat.find_min hex hkm)

end Served

end Consensus.EpbsGoldilocks

end
