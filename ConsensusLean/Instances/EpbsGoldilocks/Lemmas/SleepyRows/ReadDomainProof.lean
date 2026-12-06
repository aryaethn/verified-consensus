module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadDomainInput
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Safe
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReady
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordWriter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Lemmas.Model.Laws

/-! # The earlier read in the reader's walk domain

`tipChild_viable`: in a reachable store with fewer than an FG quorum of faulty row signers, a
block `X` above the finalized tip whose honest rows of positive height all name a block below `X`
or above a status-`s` child of `X` is itself viable, or has a status-`s` child with a viable
descendant. Each left entry of positive height has an honest row on its root
(`cast_left_entry_row`), so the cast-domain witness (`castWalkDomain`) applies with the witness
predicate "`X` itself, or above a status-`s` child of `X`". -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {sp : Goldilocks.AC.ACParams}

/-- **A non-viable tip has a viable child of the honest rows' status.** -/
theorem tipChild_viable {st : Store sp.toParams (Header sp.n)} {acp₀ : Header sp.n}
    (hr : st.Reachable acp₀) {Hs : Set (Fin sp.n)} (hq : Hsᶜ.ncard < sp.toParams.fg.q)
    {X : Beacon sp.n} (hX : X ∈ st.tree) (hFX : st.Anc st.F X) {s : Status}
    (hRow : ∀ Y ∈ st.tree, ∀ a ∈ Y.fgPayload, a.val ∈ Hs → 0 < a.h →
      ∀ E ∈ st.tree, E.root = a.T →
        st.Anc E X ∨ ∃ C ∈ st.tree, ChildBinds X C s ∧ st.Anc C E) :
    st.IsViable X ∨
      ∃ C ∈ st.tree, ChildBinds X C s ∧ ∃ W ∈ st.tree, st.Anc C W ∧ st.IsViable W := by
  have hXh : 0 + 1 ≤ (st.σ X.root).h := by
    have := ProtocolBlocks.hj_lt_h hr hX
    omega
  obtain ⟨W, hW, -, hg, -, hWv⟩ := castWalkDomain hr (S := Set.univ) hX hFX trivial hXh
    (good := fun W => W = X ∨ ∃ C ∈ st.tree, ChildBinds X C s ∧ st.Anc C W) (Or.inl rfl)
    (fun E hE C' hC' hET hEh hEC hlt => by
      obtain ⟨Y, hY, a, ha, haH, hah, haT⟩ :=
        cast_left_entry_row hr hq hC' hET (by omega) hEC hlt
      rcases hRow Y hY a ha haH (by omega) E hE haT.symm with h | ⟨C, hC, hb, hCE⟩
      · exact Or.inl h
      · exact Or.inr ⟨E, hE, trivial, Or.inr ⟨C, hC, hb, hCE⟩,
          (Relation.ReflTransGen.single ⟨hX, hC, hb.1⟩).trans hCE, .refl⟩)
  obtain ⟨W', ⟨hW', -, hv⟩, hWe⟩ := hWv
  obtain rfl : W' = W := (Store.accepted_tree _ _ _ _ hr).2.1.1 hW' hW (root_of_erase hWe)
  rcases hg with rfl | ⟨C, hC, hb, hCW⟩
  · exact Or.inl hv
  · exact Or.inr ⟨C, hC, hb, W', hW', hCW, hv⟩

section Run

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- Store ancestry inside a frame above the finalized tip is frame ancestry. -/
private theorem frameAnc_of_storeAnc {st : Store sp.toParams (Header sp.n)}
    {B C : Beacon sp.n} (hFB : st.Anc st.F B) (hBC : st.Anc B C) : st.toFrame.Anc B C := by
  induction hBC with
  | refl => exact .refl
  | @tail Y C hBY hYC ih =>
    exact ih.tail ⟨⟨hYC.1, hFB.trans hBY⟩, ⟨hYC.2.1, (hFB.trans hBY).tail hYC⟩, hYC.2.2⟩

/-- A block with a viable descendant, above the finalized tip, is in the frame's viable tree. -/
private theorem mem_viableTree_of_desc {st : Store sp.toParams (Header sp.n)}
    {B W : Beacon sp.n} (hB : B ∈ st.tree) (hFB : st.Anc st.F B) (hW : W ∈ st.tree)
    (hBW : st.Anc B W) (hv : st.IsViable W) : B ∈ st.toFrame.viableTree st.toFrame.tree :=
  ⟨⟨hB, hFB⟩, frameAnc_of_storeAnc .refl hFB, W, ⟨hW, hFB.trans hBW⟩, ⟨hW, hFB.trans hBW, hv⟩,
    frameAnc_of_storeAnc hFB hBW⟩

/-- Run ancestry between blocks of an honest cut store is store ancestry. -/
private theorem cutAnc_of_run (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {y : V} {k : Nat} (hk : HonestCut r y k)
    {E B : Beacon (Fintype.card V)} (hE : E ∈ (Reads.atCut r y k).node.fg.tree)
    (hB : B ∈ (Reads.atCut r y k).node.fg.tree) {s₁ s₂ : Status}
    (h : RunExtends r ⟨E.root, s₁⟩ ⟨B.root, s₂⟩) : (Reads.atCut r y k).node.fg.Anc E B := by
  have hR := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1
  have hinj := (Goldilocks.Store.accepted_tree _ _ _ _ hR).2.1.1
  obtain ⟨C, hC, hCr, hEC⟩ := anc_of_extends hinj hE
    (extends_store_of_run_valid hv hnc hk h ⟨B, hB, rfl⟩)
  obtain rfl : C = B := hinj hC hB hCr
  exact hEC

/-- A block run-above a refined node `⟨X, s⟩` of an honest cut store is above a status-`s` child
of `X`. -/
private theorem cutChild_of_run (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {y : V} {k : Nat} (hk : HonestCut r y k)
    {X E : Beacon (Fintype.card V)} (hX : X ∈ (Reads.atCut r y k).node.fg.tree)
    (hE : E ∈ (Reads.atCut r y k).node.fg.tree) {s : Status} (hs : s ≠ .pending)
    (h : RunExtends r ⟨X.root, s⟩ ⟨E.root, .pending⟩) :
    ∃ C ∈ (Reads.atCut r y k).node.fg.tree, ChildBinds X C s ∧
      (Reads.atCut r y k).node.fg.Anc C E := by
  have hR := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1
  have hinj := (Goldilocks.Store.accepted_tree _ _ _ _ hR).2.1.1
  have he := extends_store_of_run_valid hv hnc hk h ⟨E, hE, rfl⟩
  rcases Relation.ReflTransGen.cases_head he with heq | ⟨w, edge, hrest⟩
  · exact absurd (congrArg Node.status heq) hs
  obtain ⟨B', hB', hB'r, e1 | ⟨hw, C, hC, hCr, hbind⟩⟩ := edge
  · exact absurd e1.1 hs
  obtain rfl : B' = X := hinj hB' hX hB'r
  obtain ⟨wr, ws⟩ := w
  simp only at hw hCr
  subst hw
  rw [← hCr] at hrest
  obtain ⟨D, hD, hDr, hCD⟩ := anc_of_extends hinj hC hrest
  obtain rfl : D = E := hinj hD hE hDr
  exact ⟨C, hC, hbind, hCD⟩

/-- The exact read is the finalized floor or below the record (`confirmedReadAtCut_record_or_floor`
of Healthy/ReadProtection). -/
private theorem read_record_or_floor (y : V) (k : Nat) :
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    Extends Φ ⟨Φ.F.root, .pending⟩ (confirmedReadAtCut r y k) ∧
      (confirmedReadAtCut r y k = ⟨Φ.F.root, .pending⟩ ∨
        Extends Φ (confirmedReadAtCut r y k) L.node.ac.latestConfirmed) := by
  classical
  dsimp only [confirmedReadAtCut, AC.refinedTip, Confirmation.deepest]
  split
  · rename_i hgood
    exact ⟨hgood.choose_spec.1.1, Or.inr hgood.choose_spec.1.2.1⟩
  · exact ⟨.refl, Or.inl rfl⟩

/-- The record at an honest cut is genesis or an earlier honest confirmation. -/
private theorem record_event (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    (hy : HonestCut r y i) :
    (Reads.atCut r y i).node.ac.latestConfirmed = ⟨ep.genesisRoot, .pending⟩ ∨
      EventWithin r i (Reads.atCut r y i).node.ac.latestConfirmed := by
  rcases Compat.latestConfirmed_writer r hv y i with h | ⟨j, hj, p, e, he, ℓ, hℓ, hw⟩
  · exact Or.inl h
  · have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
    have ht : evtTime r j ≤ r.2.cutTime i := laws.cutTime_mono (j + 1) i hj hy.1
    refine Or.inr ⟨y, j, p, hj, fun hf => hy.2 (r.2.point.faultyAt_mono ht hf), e, he, ℓ, hℓ, ?_⟩
    rcases (Compat.recordWrite_iff.mp hw).2 with ⟨U, hU, hs, -⟩ | ⟨q, hq, hk, -, hs, -, -⟩
    · exact Or.inr ⟨U, hU, hs⟩
    · exact Or.inl ⟨q, hq, hk, hs⟩

/-- A frame path lifts to run ancestry at an honest cut. -/
private theorem runExtends_of_cutFrame (hv : (epbsSystem ep V).Valid r) {y : V} {k : Nat}
    (hk : HonestCut r y k) {a b : Node}
    (h : Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) a b) : RunExtends r a b := by
  have hR := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1
  have hF := (Goldilocks.Store.cache_invariants _ _ _ _ hR).1
  exact ⟨_, honestBlocks_of_cut hv hk hF, extends_mono (Ψ := ⟨HonestBlocks r, _, ∅⟩)
    (fun X (hX : X ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree) =>
      honestBlocks_of_cut hv hk hX.1) h⟩

/-- Fewer than an FG quorum of validators are faulty at the horizon of a Sleepy run. -/
private theorem sleepy_quorum (hrun : SleepyRun r) {y : V} {k : Nat} (hk : k ≤ r.2.events.length) :
    {x : Fin (Fintype.card V) | r.2.point.HonestAt (r.2.key x) r.2.horizon}ᶜ.ncard <
      (Family.params (Reads.atCut r y k)).toParams.fg.q := by
  have hv := hrun.1.1
  have he : {x : Fin (Fintype.card V) | r.2.point.HonestAt (r.2.key x) r.2.horizon}ᶜ =
      r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
    ext x
    simp [EnvPoint.HonestAt]
  have hc : {x : Fin (Fintype.card V) | r.2.point.HonestAt (r.2.key x) r.2.horizon}ᶜ.ncard =
      r.2.point.faultCount r.2.horizon := by
    rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective,
      Set.ncard_coe_finset]
    · rfl
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  have h0 : 0 ≤ r.2.horizon := by
    have hlaws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
    have h1 : r.2.cutTime 0 ≤ r.2.cutTime k := hlaws.cutTime_mono 0 k (by omega) hk
    have h2 : r.2.cutTime k ≤ r.2.horizon := hlaws.cutTime_le_horizon k hk
    exact (show (0 : Time) ≤ r.2.cutTime 0 from le_refl 0).trans (h1.trans h2)
  have hf2 := sleepy_faults_half hrun h0
  rw [hc]
  change r.2.point.faultCount r.2.horizon < (2 * Fintype.card V + 2) / 3
  omega

/-- **`ReadDomainAt` in a sleepy run.** The earlier read `x ⪯ c` (the record at `i`, an honest
event) has its beacon `X` above the finalized tip at `k` (the tip is anchored, and comparable with
`x` since `x` is not below it). Every honest row of the store at `k` names a block comparable with
`c` (`released_row_comparable`), and fewer than a quorum are faulty, so blocks on `c`'s line are in
the viable tree (`mem_viableTree_of_line`). A PENDING read needs only that; a refined read strictly
below `c` leaves by a child on `c`'s line, ready when FULL (`regular_full_line_ready`); a refined
read equal to `c` has `X` viable or a viable child of its status (`tipChild_viable`), and when FULL
its payload was ready at `i` (the head walk) and stays ready. -/
theorem readDomainAt_of_sleepy (hrun : SleepyRun r) (hfr : AnchoredFrames r)
    (hsafe : ∀ i x y, i ≤ r.2.events.length → EventWithin r i x → EventWithin r i y →
      CompatibleNodes r x y) : ReadDomainAt r := by
  have hv := hrun.1.1
  have hnc := hrun.1.2
  refine readDomainAt_iff.mpr ?_
  intro y i k hik hiR hkR x L Φ hnf
  have hi : HonestCut r y i := ⟨hiR.1, hiR.2.1⟩
  have hk : HonestCut r y k := ⟨hkR.1, hkR.2.1⟩
  have hRi := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
  have hRk := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1
  have hinji := (Goldilocks.Store.accepted_tree _ _ _ _ hRi).2.1.1
  have hinjΦ : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root)
      (Goldilocks.Node.frame (Reads.atCut r y i).node).tree := hinji.mono (fun _ h => h.1)
  have hcohk := (Goldilocks.Store.accepted_tree _ _ _ _ hRk).2.1
  have hFi := (Goldilocks.Store.cache_invariants _ _ _ _ hRi).1
  have hFk := (Goldilocks.Store.cache_invariants _ _ _ _ hRk).1
  have hFF := finalized_pending_runExtends hv hnc hik hk
  obtain ⟨hfloor, hrec⟩ := read_record_or_floor (r := r) y i
  change ¬ RunExtends r x ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ at hnf
  rcases hrec with hxF | hxc
  · exact absurd (by change RunExtends r (confirmedReadAtCut r y i) _; rw [hxF]; exact hFF) hnf
  set c := (Reads.atCut r y i).node.ac.latestConfirmed with hc
  have hxcR := runExtends_of_cutFrame hv hi hxc
  have hgF := genesis_le_store hv hi hFi
  have hgc : RunExtends r ⟨ep.genesisRoot, .pending⟩ c :=
    hgF.trans ((runExtends_of_cutFrame hv hi hfloor).trans hxcR)
  rcases record_event hv hi with hcg | hcE
  · exact absurd (hxcR.trans (by rw [hc, hcg]; exact genesis_le_store hv hk hFk)) hnf
  -- the beacons of `x` and `c`
  obtain ⟨X, hXi, hXr⟩ := root_of_extends (Φ := Goldilocks.Node.frame (Reads.atCut r y i).node)
    ⟨(Reads.atCut r y i).node.fg.F, (⟨hFi, .refl⟩ : (Reads.atCut r y i).node.fg.F ∈
      (Goldilocks.Node.frame (Reads.atCut r y i).node).tree), rfl⟩ hfloor
  obtain ⟨Xc, hXci, hXcr⟩ := root_of_extends ⟨X, hXi, hXr⟩ hxc
  have hx : x = ⟨X.root, x.status⟩ := by rw [hXr]
  have hcx : c = ⟨Xc.root, c.status⟩ := by rw [hXcr]
  have hXk := store_tree_mono_le hik hk.1 hXi.1
  have hXck := store_tree_mono_le hik hk.1 hXci.1
  set S := (Reads.atCut r y k).node.fg with hS
  have hXXc : S.Anc X Xc := cutAnc_of_run hv hnc hk hXk hXck (by rw [← hx, ← hcx]; exact hxcR)
  -- `i ≥ 1`, so `k = m + 1`
  have ⟨_, j₀, _, hj₀, _⟩ := hcE
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hcEk : EventWithin r (m + 1) c := by
    obtain ⟨y', j', p', hj', h'⟩ := hcE
    exact ⟨y', j', p', by omega, h'⟩
  have hP : ∀ z, EventWithin r (m + 1) z → CompatibleNodes r z c :=
    fun z hz => hsafe (m + 1) z c hk.1 hz hcEk
  -- the finalized tip at `k` is below `X`
  have hFX : S.Anc S.F X := by
    have hFx : RunExtends r ⟨S.F.root, .pending⟩ x := by
      rcases (hfr y (m + 1) hk).1 with hg | ⟨a, ha, hFa⟩
      · have hgx : RunExtends r ⟨ep.genesisRoot, .pending⟩ x :=
          hgF.trans (runExtends_of_cutFrame hv hi hfloor)
        rw [hg]; exact hgx
      · have hcmp : NodesComparable r ⟨S.F.root, .pending⟩ x := by
          rcases hsafe (m + 1) a c hk.1 ha hcEk with hac | hca
          · exact nodesComparable_of_common hv hnc (hFa.trans hac) hxcR
          · exact nodesComparable_of_common hv hnc hFa (hxcR.trans hca)
        rcases nodesComparable_iff.mp hcmp with h | h
        · exact h
        · exact absurd h hnf
    exact cutAnc_of_run hv hnc hk hFk hXk (by rw [← hx]; exact hFx)
  -- honest rows name blocks comparable with `c`
  have hq := sleepy_quorum hrun (y := y) hk.1
  have hrow : ∀ Y ∈ S.tree, ∀ a ∈ Y.fgPayload,
      a.val ∈ {x : Fin (Fintype.card V) | r.2.point.HonestAt (r.2.key x) r.2.horizon} →
      ∀ E ∈ S.tree, E.root = a.T → NodesComparable r ⟨E.root, .pending⟩ c := by
    intro Y hY a ha haH E _ hEr
    obtain ⟨j', hj', t, o, hs, ho, hom⟩ :=
      held_att_released_before hv (Fintype.card_pos_iff.mpr ⟨y⟩) hY ha haH
    exact released_row_comparable hrun hP hgc (attest_locks_anchored hv) hs ho hom
      (by omega) haH hEr
  have hline : ∀ Pb ∈ S.tree, S.Anc S.F Pb → S.Anc Pb Xc →
      Pb ∈ Φ.viableTree Φ.tree := by
    intro Pb hPb hFPb hPXc
    obtain ⟨-, -, W, hW, hWv, hPW⟩ := ProtocolBlocks.mem_viableTree_of_line hRk hq 0 (Pb := Pb)
      (fun Y hY a ha haH _ E hE hEr => by
        rcases nodesComparable_iff.mp (hrow Y hY a ha haH E hE hEr) with h | h
        · exact Anc.total hcohk (cutAnc_of_run hv hnc hk hE hXck (by rw [← hcx]; exact h))
            hPXc
        · exact Or.inr (hPXc.trans (cutAnc_of_run hv hnc hk hXck hE (by rw [← hcx]; exact h))))
      hPb hFPb .refl (by have := ProtocolBlocks.hj_lt_h hRk hPb; omega)
    exact mem_viableTree_of_desc hPb hFPb hW (Goldilocks.Anc.mono (fun _ h => h.1) hPW) hWv.2.2
  have hXv := hline X hXk hFX hXXc
  refine ⟨X, hXv, hXr, ?_⟩
  by_cases hpend : x.status = .pending
  · exact Or.inl hpend
  refine Or.inr ?_
  by_cases hxeq : x = c
  · -- the read is the record: a viable tip or a viable child of its status
    have hXXc' : X = Xc :=
      hinjΦ hXi hXci (hXr.trans ((congrArg Node.root hxeq).trans hXcr.symm))
    subst hXXc'
    have tip := tipChild_viable hRk hq hXk hFX (s := x.status)
      (fun Y hY a ha haH _ E hE hEr => by
        rcases nodesComparable_iff.mp (hrow Y hY a ha haH E hE hEr) with h | h
        · exact Or.inl (cutAnc_of_run hv hnc hk hE hXk (by rw [← hcx]; exact h))
        · rw [hcx, ← hxeq] at h
          exact Or.inr (cutChild_of_run hv hnc hk hXk hE hpend h))
    refine ⟨fun hfull => ?_, ?_⟩
    · -- FULL: ready at `i` (the head walk), kept to `k`
      have hready : ReadyPayload X (Reads.atCut r y i).node.ac.holds
          (Reads.atCut r y i).node.ac.sampled id := by
        rcases (confirmed_spec (r := r) y i).2 with hxF | hxH
        · exact absurd (by change RunExtends r (confirmedReadAtCut r y i) _; rw [hxF]; exact hFF)
            hnf
        by_cases hxH' : x = headReadAtCut r y i
        · have hH : x = AC.outputHead (Family.params (Reads.atCut r y i))
              (Reads.atCut r y i).node.ac (Goldilocks.Node.frame (Reads.atCut r y i).node)
              (Reads.atCut r y i).time := hxH'
          obtain ⟨B, hBv, hBr, hcase⟩ := outputHead_full_in_domain _ _ _ _ (hH ▸ hfull)
          obtain rfl : B = X := hinjΦ hBv.1 hXi (hBr.trans ((congrArg Node.root hH).symm.trans
            hXr.symm))
          rcases hcase with hp | ⟨hr, -⟩
          · exact absurd (hH ▸ hp) hpend
          · exact hr (hH ▸ hfull)
        · rcases Relation.ReflTransGen.cases_head hxH with heq | ⟨w, edge, -⟩
          · exact absurd heq hxH'
          obtain ⟨B', hB', hB'r, e1 | ⟨hw, C, hC, hCr, hbind⟩⟩ := edge
          · exact absurd e1.1 hpend
          obtain rfl : B' = X := hinjΦ hB' hXi (hB'r.trans hXr.symm)
          exact regular_full_line_ready hv hi.1 C B' hB' (Relation.ReflTransGen.single
            ⟨B', hB', rfl, Or.inr ⟨rfl, C, hC, rfl, hfull ▸ hbind⟩⟩)
      exact readyPayload_mono hready (fun e he => envelope_mono r.2 hv y hik hk.1 he)
        (fun o ho => samples_mono r.2 y hik ho)
    · rcases tip with hvX | ⟨C, hC, hb, W, hW, hCW, hvW⟩
      · exact Or.inl ⟨hXk, hFX, hvX⟩
      · have hFC : S.Anc S.F C := hFX.tail ⟨hXk, hC, hb.1⟩
        exact Or.inr ⟨C, mem_viableTree_of_desc hC hFC hW hCW hvW, hb⟩
  · -- the read is strictly below the record: it leaves by a child on the record's line
    rcases Relation.ReflTransGen.cases_head hxc with heq | ⟨w, edge, hrest⟩
    · exact absurd heq hxeq
    obtain ⟨B', hB', hB'r, e1 | ⟨hw, C, hC, hCr, hbind⟩⟩ := edge
    · exact absurd e1.1 hpend
    obtain rfl : X = B' := (hinjΦ hB' hXi (hB'r.trans hXr.symm)).symm
    obtain ⟨wr, ws⟩ := w
    simp only at hw hCr
    subst hw
    rw [← hCr] at hrest
    obtain ⟨D, hD, hDr, hCD⟩ := anc_of_extends hinjΦ hC hrest
    have hDXc : D = Xc := hinjΦ hD hXci (hDr.trans hXcr.symm)
    rw [hDXc] at hCD
    have hCk := store_tree_mono_le hik hk.1 hC.1
    have hCXc : S.Anc C Xc := Goldilocks.Anc.mono (fun _ h => store_tree_mono_le hik hk.1 h.1) hCD
    have hFC : S.Anc S.F C := hFX.tail ⟨hXk, hCk, hbind.1⟩
    refine ⟨fun hfull => ?_, Or.inr ⟨C, hline C hCk hFC hCXc, hbind⟩⟩
    exact regular_full_line_ready hv hk.1 C X ⟨hXk, hFX⟩ (Relation.ReflTransGen.single
      ⟨X, ⟨hXk, hFX⟩, rfl, Or.inr ⟨rfl, C, ⟨hCk, hFC⟩, rfl, hfull ▸ hbind⟩⟩)

end Run

end Consensus.EpbsGoldilocks

end
