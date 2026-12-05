module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockRowRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TreeConsistent
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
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

end Consensus.EpbsGoldilocks

end
