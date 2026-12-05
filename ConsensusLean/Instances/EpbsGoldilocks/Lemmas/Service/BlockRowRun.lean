module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockRelay
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Tracked
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.WrapLog
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TreeWrapped
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.FG.Delivery
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant

public section

/-! # NetService block row from Healthy: assembly

Plan of the block row for an honest acceptance (or own block) `B` at event `i` of `x`, read by an
honest `y` at a call `j` past `D = max τ g + Δ` with `B` above `y`'s finalized block:

1. **Publication** (`block_publication`): `x` releases at event `i` its signed forward wrapper of
   `B`, which nests its wrappers of every non-genesis ancestor, so its parts hold the accepted
   item object of each ancestor. Open.
2. **Holding**: under Healthy the wrapper is held by `y` by `D − 1` (`held_of_healthy`), with no
   restart of `y` after its receipt.
3. **Acceptance at the call** (`accepted_of_blockCall`): a block call of `y` on `B` at a store
   that holds `B`'s parent with `B` above the finalized block puts `B` in `y`'s tree, since an
   honest store accepted `B`.
4. **Retry** (`Lemmas/Service/Tracked`): the received item stays seen or queued; once the parent
   is stored and its payload ready (`reader_sample_before`), it is seen (`seen_of_tracked_ready`),
   so its ingest made the block call of step 3. Induction on the parent, as stock
   `block_service_psync_at` (Goldilocks Lemmas/Growing/Obligations/Network/PSync.lean:355).

`BlockRefused` is the refusal half of the call-store replay (`fgBeforeCall`): a logged refused
block call is refused by the replayed store before it (`fgBeforeCall_of_refused_block` in
`Lemmas/Healing/Reset/CallStore.lean`). -/

namespace Consensus.EpbsGoldilocks

open Family Wire

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- Every logged refused block call is refused by the replayed store before it. -/
def BlockRefused (r : (epbsSystem ep V).Run) : Prop :=
  ∀ y i p e (B : Beacon (Fintype.card V)), (eventLog r y i)[p]? = some e →
    e.cut = .fg (.block B false) → (fgBeforeCall r y i p).onBlock B = none

theorem blockRefused_iff (r : (epbsSystem ep V).Run) : BlockRefused r ↔
    ∀ y i p e (B : Beacon (Fintype.card V)), (eventLog r y i)[p]? = some e →
      e.cut = .fg (.block B false) → (fgBeforeCall r y i p).onBlock B = none := Iff.rfl

/-- The call-store replay records refusals. -/
theorem blockRefused (r : (epbsSystem ep V).Run) : BlockRefused r :=
  fun _ _ _ _ _ he hb => fgBeforeCall_of_refused_block he hb

/-- **Step 3: a block call on an accepted block, at a store holding its parent below the
finalized block, leaves the block in the caller's tree.** Another store accepted `B` at its own
call; both stores are reachable and hold only coherent blocks, so `y`'s store accepts too
(ProtocolBlocks `onBlock_accepts_of_accepted`), and a refused logged call would contradict
`BlockRefused`. -/
theorem accepted_of_blockCall {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {x : V} {i₀ p₀ : Nat} {e₀} {B : Beacon (Fintype.card V)}
    (he₀ : (eventLog r x i₀)[p₀]? = some e₀) (hc₀ : e₀.cut = .fg (.block B true))
    {y : V} {i p : Nat} {e} {acc : Bool}
    (he : (eventLog r y i)[p]? = some e) (hc : e.cut = .fg (.block B acc))
    {pr : Nat} (hp : B.parent = some pr) (hpr : ((fgBeforeCall r y i p).blocks pr).isSome)
    (hF : Goldilocks.Anc (insert B (fgBeforeCall r y i p).tree) (fgBeforeCall r y i p).F B) :
    B ∈ (Reads.atCut r y (i + 1)).node.fg.tree := by
  have hil : i < r.2.events.length := lt_length_of_mem_eventLog (List.mem_of_getElem? he)
  have hi₀l : i₀ < r.2.events.length := lt_length_of_mem_eventLog (List.mem_of_getElem? he₀)
  have hA₀ : AcceptAt r x i₀ B := ⟨hi₀l, e₀, List.mem_of_getElem? he₀, hc₀⟩
  have hBx : B ∈ (Reads.atCut r x (i₀ + 1)).node.fg.tree := accept_tree hv hA₀
  have hinj := (FGProjection.RunCuts.held_coherent r hv hnc
    (S := FGProjection.RunCuts.HeldBlocks r) (fun _ h => h)).1
  have hbound := (fgBeforeCall_tree_bounds (r := r) y i p).2
  have held : ∀ {w k} {X : Beacon (Fintype.card V)}, X ∈ (Reads.atCut r w k).node.fg.tree →
      X ∈ FGProjection.RunCuts.HeldBlocks r :=
    fun h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨_, _, h⟩
  cases hnew : (fgBeforeCall r y i p).blocks B.root with
  | some X =>
    have hXr := Goldilocks.Store.Reachable.blocks_root (reachable_fgBeforeCall y i p) hnew
    have hXt : X ∈ (fgBeforeCall r y i p).tree := by
      change (fgBeforeCall r y i p).blocks X.root = some X
      rw [hXr]; exact hnew
    have hXB : X = B := hinj (held (hbound hXt)) (held hBx) hXr
    exact hXB ▸ hbound hXt
  | none =>
    have hbound₀ := (fgBeforeCall_tree_bounds (r := r) x i₀ p₀).2
    have hacc : ((fgBeforeCall r x i₀ p₀).onBlock B).isSome := by
      rw [fgBeforeCall_of_accepted_block he₀ hc₀]; rfl
    have hon : ((fgBeforeCall r y i p).onBlock B).isSome :=
      Goldilocks.Store.onBlock_accepts_of_accepted (reachable_fgBeforeCall y i p)
        (reachable_fgBeforeCall x i₀ p₀)
        (fun X hX Y hY hXY => hinj (held (hbound hX)) (held (hbound₀ hY)) hXY)
        hp hpr hnew hF hacc
    cases acc with
    | true => exact accept_tree hv ⟨hil, e, List.mem_of_getElem? he, hc⟩
    | false =>
      rw [blockRefused r y i p e B he hc] at hon
      cases hon

/-- **Step 3 at a logged call**: the parent of a logged block call is stored before it
(`fgBeforeCall_parent_of_blockCall`), so only the finalized ancestry is needed. -/
theorem accepted_of_logged_call {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {x : V} {i₀ p₀ : Nat} {e₀} {B : Beacon (Fintype.card V)}
    (he₀ : (eventLog r x i₀)[p₀]? = some e₀) (hc₀ : e₀.cut = .fg (.block B true))
    {y : V} {i p : Nat} {e} {acc : Bool}
    (he : (eventLog r y i)[p]? = some e) (hc : e.cut = .fg (.block B acc))
    (hF : Goldilocks.Anc (insert B (fgBeforeCall r y i p).tree) (fgBeforeCall r y i p).F B) :
    B ∈ (Reads.atCut r y (i + 1)).node.fg.tree := by
  obtain ⟨pr, hp, hpr⟩ := fgBeforeCall_parent_of_blockCall he hc
  exact accepted_of_blockCall hv hnc he₀ hc₀ he hc hp hpr hF

/-- **The wrapper map at every cut**: each entry is a signed `forward` wrapper of a block in the
node's tree, carrying an item object naming the block and, for a non-genesis parent, a wrapper of
the parent that is itself in the map. -/
theorem wrapper_atCut {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) (y : V)
    (k : Nat) : ∀ e ∈ (Reads.atCut r y k).wrappers, ∃ A ∈ (Reads.atCut r y k).node.fg.tree,
      A.root = e.1 ∧ ∃ t parts,
        e.2 = .mk (.signed (Reads.atCut r y k).key .localDuty) (.data (.forward t)) parts ∧
        (∃ o ∈ parts, CallLog.ItemOf (ep := ep) o A) ∧
        ∀ ρ, A.parent = some ρ → ρ ≠ ep.genesisRoot →
          ∃ W ∈ parts, (ρ, W) ∈ (Reads.atCut r y k).wrappers := by
  induction k with
  | zero => intro e he; cases he
  | succ k ih =>
    intro e he
    have hw := (CallLog.wrapNew_iff _ _ _).mp (eventLog_wrapNew r y k)
    by_cases hold : e ∈ (Reads.atCut r y k).wrappers
    · obtain ⟨A, hA, hr, t, parts, he', ho, hp⟩ := ih e hold
      refine ⟨A, fg_blocks_mono hv y (Nat.le_succ k) hA, hr, t, parts, hw.2.1 ▸ he', ho,
        fun ρ h1 h2 => (hp ρ h1 h2).imp fun W hW => ⟨hW.1, hw.1 hW.2⟩⟩
    · obtain ⟨A, hr, ⟨le, hle, hc⟩, t, parts, he', ho, hp⟩ :=
        (CallLog.wrapEntry_iff _ _ _ _).mp (hw.2.2 e he hold)
      have hA : AcceptAt r y k A := ⟨lt_length_of_mem_eventLog hle, le, hle, hc⟩
      exact ⟨A, accept_tree hv hA, hr, t, parts, he', ho, hp⟩

/-- Every wrapper an honest node adds to its map in an event is released, as that object, at the
same event. To be supplied by lane H2's forward-drain and release-guard invariants. -/
def NewWrapperReleased (r : (epbsSystem ep V).Run) : Prop :=
  ∀ x i (e : Nat × Object (Fintype.card V)), r.2.point.HonestAt x (evtTime r i) →
    e ∈ (Reads.atCut r x (i + 1)).wrappers → e ∉ (Reads.atCut r x i).wrappers →
    r.2.SendsAt x i (evtTime r i) ∧ e.2 ∈ r.2.releasesAt i

theorem newWrapperReleased_iff (r : (epbsSystem ep V).Run) : NewWrapperReleased r ↔
    ∀ x i (e : Nat × Object (Fintype.card V)), r.2.point.HonestAt x (evtTime r i) →
      e ∈ (Reads.atCut r x (i + 1)).wrappers → e ∉ (Reads.atCut r x i).wrappers →
      r.2.SendsAt x i (evtTime r i) ∧ e.2 ∈ r.2.releasesAt i := Iff.rfl

/-- An accepted block's root is not stored before the event. -/
theorem acceptAt_root_new {r : (epbsSystem ep V).Run} {x : V} {i : Nat}
    {B : Beacon (Fintype.card V)} (hA : AcceptAt r x i B) (X : Beacon (Fintype.card V)) :
    (Reads.atCut r x i).node.fg.blocks B.root ≠ some X := by
  obtain ⟨-, e, he, hc⟩ := hA
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨-, -, -, hnew, -⟩ :=
    Goldilocks.Store.onBlock_eq_some (fgBeforeCall_of_accepted_block hp hc)
  intro hX
  have hXr := Goldilocks.Store.Reachable.blocks_root (reachable_atCut x i) hX
  have hXt : X ∈ (Reads.atCut r x i).node.fg.tree := by
    change (Reads.atCut r x i).node.fg.blocks X.root = some X
    rw [hXr]; exact hX
  have hXt' := (fgBeforeCall_tree_bounds (r := r) x i p).1 hXt
  change (fgBeforeCall r x i p).blocks X.root = some X at hXt'
  rw [hXr, hnew] at hXt'
  cases hXt'

/-- **Step 1 for an acceptance: publication.** The acceptor releases at the same event its
signed wrapper of the block, which carries the item object it accepted. -/
theorem acceptance_publication {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnw : NewWrapperReleased r) {x : V} {i : Nat} {B : Beacon (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hA : AcceptAt r x i B) :
    ∃ O : (Model.protoOf (epbsFamily ep) r.1).Object, O ∈ r.2.releasesAt i ∧
      r.2.SendsAt x i (evtTime r i) ∧ ¬ (Model.protoOf (epbsFamily ep) r.1).isFGAtt O ∧
      ∃ o ∈ O.parts, CallLog.ItemOf (ep := ep) o B := by
  have hB1 : (Reads.atCut r x (i + 1)).node.fg.blocks B.root = some B := accept_tree hv hA
  have hg : B.root ≠ ep.genesisRoot := by
    intro hg
    have h0 : ∃ G, (Reads.atCut r x 0).node.fg.blocks ep.genesisRoot = some G := by
      change ∃ G, (if ep.genesisRoot = ep.genesisRoot then some _ else none) = some G
      exact ⟨_, ite_eq_left_of_eq_true _ _ (eq_true rfl)⟩
    obtain ⟨G, hG⟩ := h0
    exact acceptAt_root_new hA G (hg ▸ fg_blocks_mono hv x (Nat.zero_le i) hG)
  obtain ⟨W, hW⟩ :=
    (Family.treeWrapped_iff _).mp (Family.treeWrapped_atCut r x (i + 1)) B.root B hB1 hg
  have hnew : (B.root, W) ∉ (Reads.atCut r x i).wrappers := by
    intro h
    obtain ⟨A, hA', hr, -⟩ := wrapper_atCut hv x i _ h
    have hA'' : (Reads.atCut r x i).node.fg.blocks A.root = some A := hA'
    rw [hr] at hA''
    exact acceptAt_root_new hA A hA''
  obtain ⟨hs, hrel⟩ := (newWrapperReleased_iff r).mp hnw x i _ hx hW hnew
  obtain ⟨A, hA1, hr, t, parts, hWe, ⟨o, ho, hio⟩, -⟩ := wrapper_atCut hv x (i + 1) _ hW
  have hA1' : (Reads.atCut r x (i + 1)).node.fg.blocks A.root = some A := hA1
  simp only at hr hWe
  rw [hr, hB1] at hA1'
  obtain rfl : B = A := Option.some.inj hA1'
  refine ⟨W, hrel, hs, ?_, o, ?_, hio⟩
  · rintro ⟨a, ha, -⟩
    rw [hWe] at ha
    cases ha
  · rw [hWe]
    exact Model.Obj.Contains.step ho (Model.Obj.Contains.refl o)

/-- **Step 1: publication** for an acceptance or own block. Open: an own block call that its own
store refuses (its release is the proposal object itself, recorded with an `.own` origin). -/
theorem block_publication {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnw : NewWrapperReleased r) {x : V} {i : Nat} {B : Beacon (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hB : AcceptAt r x i B ∨ OwnBlockAt r x i B) :
    ∃ O : (Model.protoOf (epbsFamily ep) r.1).Object, O ∈ r.2.releasesAt i ∧
      r.2.SendsAt x i (evtTime r i) ∧ ¬ (Model.protoOf (epbsFamily ep) r.1).isFGAtt O ∧
      ∃ o ∈ O.parts, CallLog.ItemOf (ep := ep) o B := by
  rcases hB with hA | ⟨hil, e, he, o, it, s, acc, -, -, -, hc⟩
  · exact acceptance_publication hv hnw hx hA
  · cases acc with
    | true => exact acceptance_publication hv hnw hx ⟨hil, e, he, hc⟩
    | false => sorry

/-- **Block row of NetService from Healthy**, given `NoEarlyCopy` and `NewWrapperReleased`. Open:
the assembly. Plan, with `D = max τ g + Δ` (`deadline_eq_of_healthy`) and `m` the first event
index at or after `D` (so `m ≤ j` and every event before `m` is before `D`): show `B` in `y`'s
tree at `m` by strong induction on the slot, over blocks `C` with an honest acceptance no later
than `τ` and above `y`'s finalized block at `m`; then `tree_first` and `new_block` give the
acceptance before `D`. For `C` with parent `P` (in `y`'s tree at `m` by induction, or genesis):
`acceptance_publication`; `held_of_healthy`; the receipt is `y`'s own release (then `y` is the
acceptor) or a delivery at `k₀ < m`, where the item is not future (`not_futureSlot_of_released`)
and so tracked (`tracked_of_deliver`); no restart of `y` in `(k₀, m)` (`Valid` orders restarts
first at a time, a restart is a wake, Healthy puts restarts at or before `g`, and Held excludes
wakes after the receipt up to `max τ' g + Δ − 1 ≥ g`), so it stays tracked (`tracked_persist`);
the parent's payload is ready at `m` (`reader_sample_before_msg`), so the item is seen
(`seen_of_tracked_ready`); the event that first saw it logged a block call on its beacon or found
it stored (`eventLog_itemLogged`), and the call accepts (`accepted_of_logged_call`). Remaining
gap: the acceptor's item digest is the run's hash (WrapLog's `ItemOf` keeps an existential
digest; the digest threading of `ItemLog` applies). -/
theorem netService_block {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {avail : PayloadId → Time → Prop}
    (hadm : Admissible ep r avail) {g : Time}
    (hh : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hne : NoEarlyCopy r) (hnw : NewWrapperReleased r) {z : Time} (hz : z ≤ r.2.horizon) :
    ∀ x i B, r.2.point.HonestAt x (evtTime r i) → (AcceptAt r x i B ∨ OwnBlockAt r x i B) →
    ∀ y j, r.2.point.HonestAt y (evtTime r j) → IsCall r y j → evtTime r j ≤ z →
      deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F B →
      ∃ k ≤ j, AcceptAt r y k B ∧ evtTime r k < deadline r y k (max (evtTime r i) g) r.1.ΔAC := by
  sorry

end Consensus.EpbsGoldilocks

end
