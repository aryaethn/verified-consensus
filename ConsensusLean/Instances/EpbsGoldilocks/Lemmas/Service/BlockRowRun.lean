module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockRelay
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Tracked
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.WrapLog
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

/-- **Step 1: publication.** An honest acceptance or own block releases, at the same event, a
non-attestation object whose parts hold, for every non-genesis ancestor `A` of `B` in the
acceptor's tree, the item object it accepted for `A`.

Done: every stored non-genesis block has a wrapper (`treeWrapped_atCut`), and every wrapper is a
signed `forward` wrapper of a stored block nesting its parent's (`wrapper_atCut`). Open: the
wrapper of `B` is released at event `i`. Its forward entry is queued with the wrapper's parts
when `B` is accepted. Acceptances inside a draining duty (`.receive`, `.retry`) are drained by
that duty. A record accepts a block only from its own object (an own proposal, recorded after
`.propose`, drained by the tick's `.receive`) or from a retried queued item; at a tick records
retry nothing, and at a delivery the queue is blocked before each record and the record unblocks
only stale items (an own envelope is of the clock's slot), which a reachable store refuses. The
drained candidate passes the engine's release guard: its parts are the parent wrapper, released
earlier, and the processed object, in the closure of the node's engine `seen`. -/
theorem block_publication {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {x : V} {i : Nat} {B : Beacon (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hB : AcceptAt r x i B ∨ OwnBlockAt r x i B) :
    ∃ O : (Model.protoOf (epbsFamily ep) r.1).Object, O ∈ r.2.releasesAt i ∧
      r.2.SendsAt x i (evtTime r i) ∧ ¬ (Model.protoOf (epbsFamily ep) r.1).isFGAtt O ∧
      ∀ A ∈ (Reads.atCut r x (i + 1)).node.fg.tree,
        Goldilocks.Anc (Reads.atCut r x (i + 1)).node.fg.tree A B → A.parent.isSome →
        ∃ o ∈ O.parts, ∃ it key s, o.msg = .item it ∧ o.auth = .signed key (.proposer s) ∧
          it.beacon ep.genesisRoot (r.2.hash it) key = A := by
  sorry

/-- **Block row of NetService from Healthy**, given `NoEarlyCopy`. Open:
the assembly of steps 1–4 above. -/
theorem netService_block {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {avail : PayloadId → Time → Prop}
    (hadm : Admissible ep r avail) {g : Time}
    (hh : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hne : NoEarlyCopy r) {z : Time} (hz : z ≤ r.2.horizon) :
    ∀ x i B, r.2.point.HonestAt x (evtTime r i) → (AcceptAt r x i B ∨ OwnBlockAt r x i B) →
    ∀ y j, r.2.point.HonestAt y (evtTime r j) → IsCall r y j → evtTime r j ≤ z →
      deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F B →
      ∃ k ≤ j, AcceptAt r y k B ∧ evtTime r k < deadline r y k (max (evtTime r i) g) r.1.ΔAC := by
  sorry

end Consensus.EpbsGoldilocks

end
