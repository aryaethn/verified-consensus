module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordWriter
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain

/-! # The confirmed record across later cuts

A protected refined node `a` below a node's confirmed record stays covered at the node's later
honest cuts: below the record, or below the PENDING node of the finalized block. The invariant is
kept in the honest refined tree (`RunExtends`), since a store's frame prunes below its finalized
block and a later record need not extend an earlier one. Across an event the record is unchanged
or is a `RecordWrite` of the event's log (`lastWrite_atCut`), and the finalized block only moves
up (`F_anc_le`). At the reader's cut the run-level cover is read back into the cut's frame, given
`a` comparable with the finalized block's PENDING node and the record's block held in the store.

The premise on writes is directional: each record written after the covered cut extends `a`, or
the finalized block after the write's event covers `a`. -/

public section

namespace Consensus.EpbsGoldilocks

open Compat

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- An honest cut stays honest at every earlier cut. -/
theorem honestCut_of_le (hv : (epbsSystem ep V).Valid r) {y : V} {j k : Nat} (hkj : k ≤ j)
    (hy : HonestCut r y j) : HonestCut r y k :=
  ⟨hkj.trans hy.1, fun hf => hy.2 (r.2.point.faultyAt_mono (cutTime_le hv hkj hy.1) hf)⟩

/-- **The finalized block's PENDING node moves up** between honest cuts. -/
theorem finalized_pending_runExtends (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {y : V} {k m : Nat} (hkm : k ≤ m)
    (hm : HonestCut r y m) :
    RunExtends r ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩
      ⟨(Reads.atCut r y m).node.fg.F.root, .pending⟩ := by
  have hk := honestCut_of_le hv hkm hm
  have hRk := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1
  have hFk := (Goldilocks.Store.cache_invariants _ _ _ _ hRk).1
  exact runExtends_pending_of_anc (honestChildBinds hv hnc)
    (store_subset_honestBlocks hv hk.1 hk.2 hFk)
    ((Family.F_anc_le hv y hkm).mono fun _ h => store_subset_honestBlocks hv hm.1 hm.2 h) .pending

/-- **The run-level cover across later cuts.** From a cut `k₀` at which `a` is below `y`'s record
or below its finalized block's PENDING node, to an honest cut `j ≥ k₀` of `y`: if every record
written by `y` in an event `k` with `k₀ ≤ k < j` extends `a`, or the finalized block after that
event covers `a`, then `a` is below the record or below the finalized block's PENDING node at
`j`. -/
theorem recordCover_run (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {y : V} {a : Node} {k₀ j : Nat} (hk : k₀ ≤ j) (hy : HonestCut r y j)
    (h0 : RunExtends r a ⟨(Reads.atCut r y k₀).node.fg.F.root, .pending⟩ ∨
      RunExtends r a (Reads.atCut r y k₀).node.ac.latestConfirmed)
    (hW : ∀ k, k₀ ≤ k → k < j → ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y k)))
      (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y k)))) (x : Node),
      (eventLog r y k)[p]? = some e → e.cut = .ac ℓ → RecordWrite e ℓ (evtTime r k) x →
      RunExtends r a x ∨
        RunExtends r a ⟨(Reads.atCut r y (k + 1)).node.fg.F.root, .pending⟩) :
    RunExtends r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ ∨
      RunExtends r a (Reads.atCut r y j).node.ac.latestConfirmed := by
  induction j, hk using Nat.le_induction with
  | base => exact h0
  | succ m hm ih =>
    have hy' := honestCut_of_le hv (Nat.le_succ m) hy
    have hF := finalized_pending_runExtends hv hnc (Nat.le_succ m) hy
    rcases ih hy' (fun k h1 h2 => hW k h1 (by omega)) with h | h
    · exact Or.inl (runExtends_trans h hF)
    rcases lastWrite_atCut r hv y m with he | ⟨p, e, hep, ℓ, hℓ, hw⟩
    · exact Or.inr (he ▸ h)
    · exact (hW m hm (Nat.lt_succ_self m) p e ℓ _ hep hℓ hw).symm

/-- **Run ancestry into an honest cut's store**: a run path ending at a node whose block the store
holds is a path in the store's whole tree (the store holds every parent, and honest blocks of one
root are equal). -/
theorem extends_store_of_run_valid (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {y : V} {j : Nat} (hy : HonestCut r y j) {x b : Node}
    (h : RunExtends r x b) (hb : ∃ B ∈ (Reads.atCut r y j).node.fg.tree, B.root = b.root) :
    Extends ⟨(Reads.atCut r y j).node.fg.tree, (Reads.atCut r y j).node.fg.F, ∅⟩ x b := by
  let st := (Reads.atCut r y j).node.fg
  let Ψ : Frame (Fintype.card V) := ⟨st.tree, st.F, ∅⟩
  have hcoh := heldBlocks_coherent hv hnc
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  have hsub : st.tree ⊆ HonestBlocks r := fun _ h => store_subset_honestBlocks hv hy.1 hy.2 h
  have hacc := Goldilocks.Store.accepted_tree _ _ _ _
    ((AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).1)
  have parent {C : Beacon (Fintype.card V)} (hC : C ∈ st.tree) {pr : Nat}
      (hp : C.parent = some pr) : ∃ P ∈ st.tree, P.root = pr := by
    rcases (hacc.2.2.2 C hC).cases_tail with hg | ⟨P, _, hP⟩
    · subst hg
      simp [Goldilocks.Params.genesisBlock] at hp
    · exact ⟨P, hP.1, Option.some.inj (hP.2.2.symm.trans hp)⟩
  obtain ⟨G, _, h⟩ := h
  change Extends Ψ x b
  suffices ∀ {x'}, Extends ⟨HonestBlocks r, G, ∅⟩ x' b →
      Extends Ψ x' b ∧ ∃ B ∈ st.tree, B.root = x'.root from (this h).1
  intro x' h'
  induction h' using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨.refl, hb⟩
  | @head u v he _ ih =>
    obtain ⟨htail, D, hD, hDr⟩ := ih
    obtain ⟨B, hB, hBr, hs | ⟨hp, C, hC, hCr, hbind⟩⟩ := he
    · obtain rfl : D = B := hinj (hsub hD) hB (hDr.trans hs.2.1)
      exact ⟨Relation.ReflTransGen.head ⟨D, hD, hBr, Or.inl hs⟩ htail, D, hD, hBr⟩
    · obtain rfl : D = C := hinj (hsub hD) hC (hDr.trans hCr.symm)
      obtain ⟨P, hP, hPr⟩ := parent hD hbind.1
      obtain rfl : P = B := hinj (hsub hP) hB hPr
      exact ⟨Relation.ReflTransGen.head ⟨P, hP, hBr, Or.inr ⟨hp, D, hD, hCr, hbind⟩⟩ htail,
        P, hP, hBr⟩

/-- **The run-level cover read back into the cut's frame.** At an honest cut `j` of `y`, if `a` is
below the record, the record's block is held in the store, and `a` is comparable with the
finalized block's PENDING node, then `a` is below that node, or the frame holds the path from the
finalized block's PENDING node through `a` to the record. -/
theorem recordCover_frame (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {y : V} {j : Nat} (hy : HonestCut r y j) {a : Node}
    (hcov : RunExtends r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ ∨
      RunExtends r a (Reads.atCut r y j).node.ac.latestConfirmed)
    (hFj : NodesComparable r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩)
    (hHeld : ∃ B ∈ (Reads.atCut r y j).node.fg.tree,
      B.root = (Reads.atCut r y j).node.ac.latestConfirmed.root) :
    let Φ := Goldilocks.Node.frame (Reads.atCut r y j).node
    RunExtends r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ ∨
      (Extends Φ ⟨Φ.F.root, .pending⟩ a ∧
        Extends Φ a (Reads.atCut r y j).node.ac.latestConfirmed) := by
  intro Φ
  let st := (Reads.atCut r y j).node.fg
  let Ψ : Frame (Fintype.card V) := ⟨st.tree, st.F, ∅⟩
  rcases hcov with h | har
  · exact Or.inl h
  rcases nodesComparable_iff.mp hFj with h | hfa
  · exact Or.inl h
  right
  have hcoh := heldBlocks_coherent hv hnc
  have hR := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).1
  have hFm : st.F ∈ st.tree := (Goldilocks.Store.cache_invariants _ _ _ _ hR).1
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) st.tree :=
    (Goldilocks.Store.accepted_tree _ _ _ _ hR).2.1.1
  have hP2 : Extends Ψ a (Reads.atCut r y j).node.ac.latestConfirmed :=
    extends_store_of_run_valid hv hnc hy har hHeld
  have hP1 : Extends Ψ ⟨st.F.root, .pending⟩ a :=
    extends_store_of_run_valid hv hnc hy hfa (root_of_extends_left hHeld hP2)
  -- a block on a path from the finalized block's PENDING node descends from the finalized block
  have above : ∀ Z ∈ Ψ.tree, ∀ i, Extends Ψ ⟨st.F.root, .pending⟩ ⟨Z.root, i⟩ → Z ∈ Φ.tree := by
    intro Z hZ i hZp
    obtain ⟨C, hC, hCr, hFC⟩ := anc_of_extends (Φ := Ψ) hinj hFm hZp
    obtain rfl : C = Z := hinj hC hZ hCr
    exact ⟨hC, hFC⟩
  refine ⟨extends_transport_between (fun Z hZ i h1 _ => above Z hZ i h1) hP1,
    extends_transport_between (fun Z hZ i h1 _ => above Z hZ i (hP1.trans h1)) hP2⟩

/-- **The seed event.** At an awake, selected tick event `g` of `y` whose first entry `e` (the
tick call, at the cut's frame) leaves a record above `a` in its erased frame: if every record
written at a later position of the event's log extends `a`, or the finalized block after the
event covers `a`, then `a` is below the record or the finalized block's PENDING node at `g + 1`.
The rest of the tick after `e` is ordered by `tick_record_after_first`. -/
theorem recordCover_seed (hv : (epbsSystem ep V).Valid r) {y : V} {g : Nat} {t : Time}
    (he : r.2.events[g]? = some (.tick y t))
    (haw : r.1.awake y t = true) (hsel : r.2.ownKey y ∈ r.2.sel .localDuty)
    (hy : HonestCut r y (g + 1)) {e : LogEntry (Family.params (Reads.atCut r y g))}
    (he0 : (eventLog r y g)[0]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y g)))} (hℓ : e.cut = .ac ℓ)
    (hframe : ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y g).node) {a : Node}
    (hseed : Extends (eraseFrame ℓ.frame) a e.acPost.latestConfirmed)
    (hW0 : ∀ (p : Nat) (e' : LogEntry (Family.params (Reads.atCut r y g)))
      (ℓ' : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y g)))) (x : Node), 0 < p →
      (eventLog r y g)[p]? = some e' → e'.cut = .ac ℓ' → RecordWrite e' ℓ' (evtTime r g) x →
      RunExtends r a x ∨
        RunExtends r a ⟨(Reads.atCut r y (g + 1)).node.fg.F.root, .pending⟩) :
    RunExtends r a ⟨(Reads.atCut r y (g + 1)).node.fg.F.root, .pending⟩ ∨
      RunExtends r a (Reads.atCut r y (g + 1)).node.ac.latestConfirmed := by
  have hg := honestCut_of_le hv (Nat.le_succ g) hy
  obtain ⟨e₀, he₀, hcase⟩ := tick_record_after_first r y he haw hsel
  obtain rfl : e₀ = e := Option.some.inj (he₀.symm.trans he0)
  rcases hcase with h | ⟨p, hp, e', he', ℓ', hℓ', hw⟩
  · right
    rw [h]
    have hR := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y g)).1
    have hF := (Goldilocks.Store.cache_invariants _ _ _ _ hR).1
    have hsub : (Reads.atCut r y g).node.fg.tree ⊆ HonestBlocks r :=
      fun _ h => store_subset_honestBlocks hv hg.1 hg.2 h
    refine ⟨_, hsub hF, extends_of_sub_erase (T := (Reads.atCut r y g).node.fg.tree) ?_ hsub
      hseed⟩
    rw [hframe]
    rintro _ ⟨B, hB, rfl⟩
    exact ⟨B, hB.1, rfl⟩
  · exact (hW0 p e' ℓ' _ hp he' hℓ' hw).symm

/-- **The protected node at the reader's cut** (`recordCover_seed`, `recordCover_run`,
`recordCover_frame`). From the seed tick `g` of `y` to an honest cut `j > g` of `y`: with the
directional writes after the seed entry, `a` comparable with the finalized block's PENDING node
at `j`, and the record's block held at `j`, `a` is below that node, or the cut's frame holds the
path from it through `a` to the record. -/
theorem recordTransport (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {y : V} {g : Nat} {t : Time} (he : r.2.events[g]? = some (.tick y t))
    (haw : r.1.awake y t = true) (hsel : r.2.ownKey y ∈ r.2.sel .localDuty)
    {e : LogEntry (Family.params (Reads.atCut r y g))} (he0 : (eventLog r y g)[0]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y g)))} (hℓ : e.cut = .ac ℓ)
    (hframe : ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y g).node) {a : Node}
    (hseed : Extends (eraseFrame ℓ.frame) a e.acPost.latestConfirmed)
    {j : Nat} (hgj : g < j) (hy : HonestCut r y j)
    (hW0 : ∀ (p : Nat) (e' : LogEntry (Family.params (Reads.atCut r y g)))
      (ℓ' : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y g)))) (x : Node), 0 < p →
      (eventLog r y g)[p]? = some e' → e'.cut = .ac ℓ' → RecordWrite e' ℓ' (evtTime r g) x →
      RunExtends r a x ∨
        RunExtends r a ⟨(Reads.atCut r y (g + 1)).node.fg.F.root, .pending⟩)
    (hW : ∀ k, g < k → k < j → ∀ (p : Nat) (e' : LogEntry (Family.params (Reads.atCut r y k)))
      (ℓ' : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y k)))) (x : Node),
      (eventLog r y k)[p]? = some e' → e'.cut = .ac ℓ' → RecordWrite e' ℓ' (evtTime r k) x →
      RunExtends r a x ∨
        RunExtends r a ⟨(Reads.atCut r y (k + 1)).node.fg.F.root, .pending⟩)
    (hFj : NodesComparable r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩)
    (hHeld : ∃ B ∈ (Reads.atCut r y j).node.fg.tree,
      B.root = (Reads.atCut r y j).node.ac.latestConfirmed.root) :
    let Φ := Goldilocks.Node.frame (Reads.atCut r y j).node
    RunExtends r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ ∨
      (Extends Φ ⟨Φ.F.root, .pending⟩ a ∧
        Extends Φ a (Reads.atCut r y j).node.ac.latestConfirmed) :=
  recordCover_frame hv hnc hy (recordCover_run hv hnc hgj hy
    (recordCover_seed hv he haw hsel (honestCut_of_le hv hgj hy) he0 hℓ hframe hseed hW0)
    (fun k hk hkj => hW k hk hkj)) hFj hHeld

/-! ### Compatible writes

With the record's properties kept by every write that does not extend it (`recPres_atCut`), the
directional premise on writes weakens to comparability: a write comparable with `a` and strictly
below it would extend the record above `a`, whose block the write's store holds with all its
ancestors, so it is not written. -/

/-- An honest cut's store is keyed by root and holds every block's parent. -/
theorem storeOk_atCut (y : V) (i : Nat) : StoreOk (Reads.atCut r y i).node.fg := by
  have hR := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
  have hacc := Goldilocks.Store.accepted_tree _ _ _ _ hR
  refine storeOk_iff.mpr ⟨fun ρ X hX => Goldilocks.Store.Reachable.blocks_root hR hX,
    fun C hC pr hp => ?_⟩
  rcases (hacc.2.2.2 C hC).cases_tail with hg | ⟨P, _, hP⟩
  · subst hg
    simp [Goldilocks.Params.genesisBlock] at hp
  · exact ⟨P, hP.1, Option.some.inj (hP.2.2.symm.trans hp)⟩

/-- Erasing payment evidence keeps refined paths of a frame. -/
theorem extends_erase {n : Nat} {Φ : Frame n} {x y : Node} (h : Extends Φ x y) :
    Extends (eraseFrame Φ) x y := by
  induction h with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨B, hB, hBr, he⟩ := he
    refine ih.tail ⟨eraseBlock B, ⟨B, hB, rfl⟩, hBr, ?_⟩
    rcases he with he | ⟨hp, C, hC, hCr, hb⟩
    · exact Or.inl he
    · exact Or.inr ⟨hp, eraseBlock C, ⟨C, hC, rfl⟩, hCr, hb⟩

/-- **Run ancestry into a store**: a run path ending at a node whose block a root-keyed,
parent-closed store of honest blocks holds is a path in the store's tree. -/
theorem extends_of_run_in_store (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {y : V} {k : Nat} {st : Goldilocks.Store (Family.params (Reads.atCut r y k)).toParams
      (epbsAC (Family.params (Reads.atCut r y k))).Payload} (hok : StoreOk st)
    (hsub : st.tree ⊆ HonestBlocks r) {x b : Node}
    (h : RunExtends r x b) (hb : ∃ B ∈ st.tree, B.root = b.root) :
    Extends ⟨st.tree, st.F, ∅⟩ x b := by
  have hcoh := heldBlocks_coherent hv hnc
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  obtain ⟨G, _, h⟩ := h
  suffices ∀ {x'}, Extends ⟨HonestBlocks r, G, ∅⟩ x' b →
      Extends ⟨st.tree, st.F, ∅⟩ x' b ∧
        ∃ B ∈ st.tree, B.root = x'.root from (this h).1
  intro x' h'
  induction h' using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨.refl, hb⟩
  | @head u v he _ ih =>
    obtain ⟨htail, D, hD, hDr⟩ := ih
    obtain ⟨B, hB, hBr, hs | ⟨hp, C, hC, hCr, hbind⟩⟩ := he
    · obtain rfl : D = B := hinj (hsub hD) hB (hDr.trans hs.2.1)
      exact ⟨Relation.ReflTransGen.head ⟨D, hD, hBr, Or.inl hs⟩ htail, D, hD, hBr⟩
    · obtain rfl : D = C := hinj (hsub hD) hC (hDr.trans hCr.symm)
      obtain ⟨Q, hQ, hQr⟩ := (storeOk_iff.mp hok).2 D hD _ hbind.1
      obtain rfl : Q = B := hinj (hsub hQ) hB hQr
      exact ⟨Relation.ReflTransGen.head ⟨Q, hQ, hBr, Or.inr ⟨hp, D, hD, hCr, hbind⟩⟩ htail,
        Q, hQ, hBr⟩

private theorem deepest_prop {n : Nat} {Φ : Frame n} {p : Node → Prop} {x : Node}
    (h : Confirmation.deepest Φ p = some x) : p x := by
  classical
  simp only [Confirmation.deepest] at h
  split at h
  · rename_i hex
    cases h
    exact hex.choose_spec.1
  · contradiction

/-- A selection of an AC call is a candidate of the call's erased frame. -/
theorem acSelect_candidate {sp : Goldilocks.AC.ACParams} {A : State sp.n} {Ψ : Frame sp.n}
    {t : Time} {c : (epbsAC sp).Call} {es : List (AC.Em sp)} {A' : State sp.n} {x : Node}
    (h : ACSelect A Ψ t c es A' x) : ∃ s, Confirmation.Candidate (eraseFrame Ψ) s x := by
  rcases acSelect_iff.mp h with ⟨U, -, hs⟩ | ⟨q, -, -, hf, hg⟩
  · unfold Confirmation.optimisticSelect at hs
    dsimp only at hs
    split at hs
    · exact ⟨_, (deepest_prop hs).1⟩
    · cases hs
  · exact ⟨_, hf ▸ (deepest_prop hg).1⟩

/-- A selection of a logged AC entry is a confirmed event of the entry. -/
theorem confirmedEvent_of_acSelect {y : V} {k p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y k))} (he : (eventLog r y k)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y k)))} (hℓ : e.cut = .ac ℓ)
    {x : Node} (hx : ACSelect e.acPre ℓ.frame (evtTime r k) ℓ.call ℓ.emits e.acPost x) :
    ConfirmedEvent r y k p x := by
  refine ⟨e, he, ℓ, hℓ, ?_⟩
  rcases acSelect_iff.mp hx with ⟨U, hU, hs⟩ | ⟨q, hq, hk, -, hg⟩
  · exact Or.inr ⟨U, hU, hs⟩
  · exact Or.inl ⟨q, hq, hk, hg⟩

/-- The covered record: below it the protected node, its block held in the store. -/
def RecordCover (r : (epbsSystem ep V).Run) (a : Node) (S : Set (Beacon (Fintype.card V)))
    (c : Node) : Prop :=
  RunExtends r a c ∧ ∃ C ∈ S, C.root = c.root

theorem recordCover_iff {a : Node} {S : Set (Beacon (Fintype.card V))} {c : Node} :
    RecordCover r a S c ↔ RunExtends r a c ∧ ∃ C ∈ S, C.root = c.root := Iff.rfl

/-- **A comparable write keeps the covered record.** At a write of `x` into a record `cur`
covered above `a`, in a root-keyed, parent-closed store of honest blocks whose frame holds `x`
as a candidate: if `x` is comparable with `a` and does not extend `cur` in the erased frame, `x`
is covered above `a` too. -/
theorem recordCover_write (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {y : V} {k : Nat} {st : Goldilocks.Store (Family.params (Reads.atCut r y k)).toParams
      (epbsAC (Family.params (Reads.atCut r y k))).Payload} (hok : StoreOk st)
    (hsub : st.tree ⊆ HonestBlocks r) {a x cur : Node}
    (hcand : ∃ s, Confirmation.Candidate (eraseFrame st.toFrame) s x)
    (hcmp : NodesComparable r a x)
    (hcur : RecordCover r a st.tree cur)
    (hn : ¬ Extends (eraseFrame st.toFrame) x cur) :
    RecordCover r a st.tree x := by
  obtain ⟨s, B, hB, -, hBr, -⟩ := hcand
  obtain ⟨B', ⟨hB', hFB'⟩, rfl⟩ := hB
  have hBr' : B'.root = x.root := hBr
  refine ⟨?_, B', hB', hBr'⟩
  rcases nodesComparable_iff.mp hcmp with h | hxa
  · exact h
  exfalso
  apply hn
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root)
      st.tree := by
    intro X hX Y hY he
    have hX' : st.blocks X.root = some X := hX
    have hY' : st.blocks Y.root = some Y := hY
    change X.root = Y.root at he
    rw [he] at hX'
    exact Option.some.inj (hX'.symm.trans hY')
  have hpath := extends_of_run_in_store hv hnc hok hsub (runExtends_trans hxa hcur.1) hcur.2
  have hx' : x = ⟨B'.root, x.status⟩ := by rw [hBr']
  refine extends_erase (extends_transport_between (fun Z hZ i h1 _ => ?_) hpath)
  rw [hx'] at h1
  obtain ⟨C, hC, hCr, hBC⟩ := anc_of_extends (Φ := ⟨st.tree, st.F, ∅⟩) hinj hB' h1
  obtain rfl : C = Z := hinj hC hZ hCr
  exact ⟨hC, hFB'.trans hBC⟩

/-- **Across one event with comparable writes**: if `a` is covered at cut `k` (below the
finalized block's PENDING node, or below a record whose block the store holds), and every
confirmed event of `y` in event `k` is comparable with `a`, then `a` is covered at `k + 1`. -/
theorem recordCover_event (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {y : V} {a : Node} {k : Nat} (hy : HonestCut r y (k + 1))
    (hcmp : ∀ p x, ConfirmedEvent r y k p x → NodesComparable r a x)
    (h : RunExtends r a ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ ∨
      RecordCover r a (Reads.atCut r y k).node.fg.tree
        (Reads.atCut r y k).node.ac.latestConfirmed) :
    RunExtends r a ⟨(Reads.atCut r y (k + 1)).node.fg.F.root, .pending⟩ ∨
      RecordCover r a (Reads.atCut r y (k + 1)).node.fg.tree
        (Reads.atCut r y (k + 1)).node.ac.latestConfirmed := by
  rcases h with h | h
  · exact Or.inl (runExtends_trans h (finalized_pending_runExtends hv hnc (Nat.le_succ k) hy))
  right
  have hsub : (Reads.atCut r y (k + 1)).node.fg.tree ⊆ HonestBlocks r :=
    fun _ h => store_subset_honestBlocks hv hy.1 hy.2 h
  refine recPres_iff.mp (recPres_atCut r hv y k) (storeOk_atCut y k) (RecordCover r a)
    (fun S S' c hS ⟨h1, C, hC, hCr⟩ => ⟨h1, C, hS hC, hCr⟩)
    (fun e he ℓ hℓ st hf hst hok x hx cur hcur hn => ?_) h
  obtain ⟨p, hp⟩ := List.getElem?_of_mem he
  have hc := acSelect_candidate hx
  rw [hf] at hc hn
  exact recordCover_write hv hnc hok (hst.trans hsub) hc
    (hcmp p x (confirmedEvent_of_acSelect hp hℓ hx)) hcur hn

/-- **The seed event with comparable writes.** At an awake, selected tick event `g` of `y` whose
first entry `e` (the tick call, at the cut's frame) leaves a record above `a` in its erased
frame, with `a`'s block in that frame: if every confirmed event of `y` at a later position of
the event's log is comparable with `a`, the record at `g + 1` is covered above `a`. -/
theorem recordCover_seed_compat (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {y : V} {g : Nat} {t : Time}
    (he : r.2.events[g]? = some (.tick y t)) (haw : r.1.awake y t = true)
    (hsel : r.2.ownKey y ∈ r.2.sel .localDuty) (hy : HonestCut r y (g + 1))
    {e : LogEntry (Family.params (Reads.atCut r y g))} (he0 : (eventLog r y g)[0]? = some e)
    (hframe : ∀ ℓ, e.cut = .ac ℓ → ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y g).node)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y g)))} (hℓ : e.cut = .ac ℓ)
    {a : Node} (ha : ∃ B ∈ (eraseFrame ℓ.frame).tree, B.root = a.root)
    (hseed : Extends (eraseFrame ℓ.frame) a e.acPost.latestConfirmed)
    (hcmp0 : ∀ p, 0 < p → ∀ x, ConfirmedEvent r y g p x → NodesComparable r a x) :
    RecordCover r a (Reads.atCut r y (g + 1)).node.fg.tree
      (Reads.atCut r y (g + 1)).node.ac.latestConfirmed := by
  have hg := honestCut_of_le hv (Nat.le_succ g) hy
  have hsub : (Reads.atCut r y (g + 1)).node.fg.tree ⊆ HonestBlocks r :=
    fun _ h => store_subset_honestBlocks hv hy.1 hy.2 h
  obtain ⟨e₀, he₀, hpres⟩ := tick_recPres_after_first r y he haw hsel
  obtain rfl : e₀ = e := Option.some.inj (he₀.symm.trans he0)
  have hfr := hframe ℓ hℓ
  refine hpres (RecordCover r a) (fun S S' c hS ⟨h1, C, hC, hCr⟩ => ⟨h1, C, hS hC, hCr⟩)
    (fun p hp e' he' ℓ' hℓ' st hf hst hok x hx cur hcur hn => ?_) (storeOk_atCut y g) ?_
  · have hc := acSelect_candidate hx
    rw [hf] at hc hn
    exact recordCover_write hv hnc hok (hst.trans hsub) hc
      (hcmp0 p hp x (confirmedEvent_of_acSelect (Option.mem_def.mp he') hℓ' hx)) hcur hn
  · -- the seed record: above `a` in the honest tree, its block in the cut's store
    have hR := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y g)).1
    have hF := (Goldilocks.Store.cache_invariants _ _ _ _ hR).1
    have hsubg : (Reads.atCut r y g).node.fg.tree ⊆ HonestBlocks r :=
      fun _ h => store_subset_honestBlocks hv hg.1 hg.2 h
    have hT : (eraseFrame ℓ.frame).tree ⊆ eraseBlock '' (Reads.atCut r y g).node.fg.tree := by
      rw [hfr]
      rintro _ ⟨B, hB, rfl⟩
      exact ⟨B, hB.1, rfl⟩
    refine ⟨⟨_, hsubg hF, extends_of_sub_erase hT hsubg hseed⟩, ?_⟩
    obtain ⟨_, hB₀, hBr⟩ := root_of_extends ha hseed
    obtain ⟨B, hB, rfl⟩ := hT hB₀
    exact ⟨B, hB, hBr⟩

/-- **The cover across later cuts with comparable writes** (`recordCover_event` from `k₀` to
`j`). -/
theorem recordCover_run_compat (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {y : V} {a : Node} {k₀ j : Nat} (hk : k₀ ≤ j)
    (hy : HonestCut r y j)
    (h0 : RunExtends r a ⟨(Reads.atCut r y k₀).node.fg.F.root, .pending⟩ ∨
      RecordCover r a (Reads.atCut r y k₀).node.fg.tree
        (Reads.atCut r y k₀).node.ac.latestConfirmed)
    (hcmp : ∀ k, k₀ ≤ k → k < j → ∀ p x, ConfirmedEvent r y k p x → NodesComparable r a x) :
    RunExtends r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ ∨
      RecordCover r a (Reads.atCut r y j).node.fg.tree
        (Reads.atCut r y j).node.ac.latestConfirmed := by
  induction j, hk using Nat.le_induction with
  | base => exact h0
  | succ m hm ih =>
    exact recordCover_event hv hnc hy (hcmp m hm (Nat.lt_succ_self m))
      (ih (honestCut_of_le hv (Nat.le_succ m) hy) fun k h1 h2 => hcmp k h1 (by omega))

/-- **The protected node at the reader's cut, with comparable writes** (`recordCover_seed_compat`,
`recordCover_run_compat`, `recordCover_frame`). From the seed tick `g` of `y` to an honest cut
`j > g` of `y`: if every confirmed event of `y` after the seed entry and before `j` is comparable
with `a`, and `a` is comparable with the finalized block's PENDING node at `j`, then `a` is below
that node, or the cut's frame holds the path from it through `a` to the record. -/
theorem recordTransport_compat (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {y : V} {g : Nat} {t : Time}
    (he : r.2.events[g]? = some (.tick y t)) (haw : r.1.awake y t = true)
    (hsel : r.2.ownKey y ∈ r.2.sel .localDuty)
    {e : LogEntry (Family.params (Reads.atCut r y g))} (he0 : (eventLog r y g)[0]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y g)))} (hℓ : e.cut = .ac ℓ)
    (hframe : ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y g).node) {a : Node}
    (ha : ∃ B ∈ (eraseFrame ℓ.frame).tree, B.root = a.root)
    (hseed : Extends (eraseFrame ℓ.frame) a e.acPost.latestConfirmed)
    {j : Nat} (hgj : g < j) (hy : HonestCut r y j)
    (hcmp0 : ∀ p, 0 < p → ∀ x, ConfirmedEvent r y g p x → NodesComparable r a x)
    (hcmp : ∀ k, g < k → k < j → ∀ p x, ConfirmedEvent r y k p x → NodesComparable r a x)
    (hFj : NodesComparable r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩) :
    let Φ := Goldilocks.Node.frame (Reads.atCut r y j).node
    RunExtends r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ ∨
      (Extends Φ ⟨Φ.F.root, .pending⟩ a ∧
        Extends Φ a (Reads.atCut r y j).node.ac.latestConfirmed) := by
  have hseedC := recordCover_seed_compat hv hnc he haw hsel (honestCut_of_le hv hgj hy) he0
    (fun ℓ' hℓ' => by rw [hℓ] at hℓ'; cases hℓ'; exact hframe) hℓ ha hseed hcmp0
  rcases recordCover_run_compat hv hnc hgj hy (Or.inr hseedC) (fun k hk hkj => hcmp k hk hkj)
    with h | ⟨hrec, hHeld⟩
  · exact Or.inl h
  · exact recordCover_frame hv hnc hy (Or.inr hrec) hFj hHeld

end Consensus.EpbsGoldilocks

end
