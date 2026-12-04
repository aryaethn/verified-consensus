module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LedgerPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Retained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant

/-! # Confirmed ledgers of ready readers

Run ancestry between two confirmed tips at honest cuts gives a ledger prefix: both paths
are reconstructed from the same retained headers, and a terminal FULL tip has a binding
envelope because the read stops at or below the output head. Ready readers' confirmed tips
are comparable: each lies below genesis or below an honest confirmation event
(`OutputProvenance`, `AnchoredFrames`), and the events agree (`EventSafety`). This replaces
stock `sleepy_safety_reduction` (`Goldilocks/Lemmas/Generic/ClaimReductionEdges.lean`) without
a chain-shape simulation; the status-aware ledger and the FULL tip envelope are ePBS-only. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

private theorem getD_cases {o : Option Node} {d : Node} {P : Node → Prop} (hd : P d)
    (hs : ∀ x, o = some x → P x) : P (o.getD d) := by
  cases o with
  | none => exact hd
  | some x => exact hs x rfl

/-- The confirmed tip is at or above the frame's finalized PENDING node, and it is that node
or at or below the output head. -/
theorem confirmed_spec (v : V) (j : Nat) :
    let L := Reads.atCut r v j
    let Φ := Goldilocks.Node.frame L.node
    Extends Φ ⟨Φ.F.root, .pending⟩ (confirmedReadAtCut r v j) ∧
      (confirmedReadAtCut r v j = ⟨Φ.F.root, .pending⟩ ∨
        Extends Φ (confirmedReadAtCut r v j) (headReadAtCut r v j)) := by
  intro L Φ
  change Extends Φ _ (AC.refinedTip (Family.params L) L.node.ac Φ L.time) ∧
    (AC.refinedTip (Family.params L) L.node.ac Φ L.time = _ ∨
      Extends Φ (AC.refinedTip (Family.params L) L.node.ac Φ L.time)
        (AC.outputHead (Family.params L) L.node.ac Φ L.time))
  unfold AC.refinedTip
  dsimp only
  exact getD_cases (P := fun c => Extends Φ _ c ∧ (c = _ ∨ Extends Φ c _)) ⟨.refl, Or.inl rfl⟩
    fun x hd => ⟨(Confirmation.deepest_spec hd).1.1,
      Or.inr (Confirmation.deepest_spec hd).1.2.2⟩

/-- The confirmed tip is named by a block of the frame. -/
theorem confirmed_root (v : V) (j : Nat) :
    ∃ Y ∈ (Goldilocks.Node.frame (Reads.atCut r v j).node).tree,
      Y.root = (confirmedReadAtCut r v j).root := by
  obtain ⟨-, -, ⟨Z, hZ, hZe⟩, -, -⟩ := Family.frame_wellFormed_atCut r v j
  have hZr : Z.root = (Goldilocks.Node.frame (Reads.atCut r v j).node).F.root := by
    have h := congrArg Goldilocks.Block.root hZe
    exact h
  exact root_of_extends ⟨Z, hZ, hZr⟩ (confirmed_spec v j).1

private theorem retained_of_frame {v : V} {j : Nat} {X : Beacon (Fintype.card V)}
    (hX : X ∈ (Goldilocks.Node.frame (Reads.atCut r v j).node).tree) :
    X ∈ (Reads.atCut r v j).node.ac.blocks.map Prod.fst :=
  (Family.store_header_retained r v j X).mp hX.1

/-- **A FULL confirmed tip has a binding envelope at the reader.** -/
theorem confirmed_full_envelope (v : V) (j : Nat) {B : Beacon (Fintype.card V)}
    (hB : B ∈ (Reads.atCut r v j).node.ac.blocks.map Prod.fst)
    (ht : confirmedReadAtCut r v j = ⟨B.root, .full⟩) :
    ∃ e, (Reads.atCut r v j).node.ac.holds e ∧ e.Binds B id := by
  let L := Reads.atCut r v j
  let Φ := Goldilocks.Node.frame L.node
  have hu := (Family.retained_headers r v j).2
  have same {X : Beacon (Fintype.card V)} (hX : X ∈ Φ.tree) (hr : X.root = B.root) : X = B :=
    hu X (retained_of_frame hX) B hB hr
  rcases (confirmed_spec v j).2 with hF | hH
  · rw [ht] at hF
    cases congrArg Node.status hF
  rw [ht] at hH
  rcases Relation.ReflTransGen.cases_head hH with he | ⟨y, edge, -⟩
  · -- the tip is the output head, which is FULL only inside the domain
    have hs : (AC.outputHead (Family.params L) L.node.ac Φ L.time).status = .full := by
      have h := congrArg Node.status he
      exact h.symm
    obtain ⟨X, hX, hXr, hst⟩ := outputHead_full_in_domain (Family.params L) L.node.ac Φ L.time hs
    rcases hst with hp | ⟨hfull, -⟩
    · rw [hs] at hp; cases hp
    obtain ⟨P, hP, hb, -⟩ := hfull hs
    have hXB : X = B := same hX.1 (hXr.trans (congrArg Node.root he).symm)
    exact ⟨P, hP, hXB ▸ hb⟩
  · obtain ⟨X, hX, hXr, hp | ⟨-, C, hC, -, hbind⟩⟩ := edge
    · cases hp.1
    · obtain rfl := same hX hXr
      exact full_parent_envelope_atCut r v j hX.1 hC.1 hbind

/-- The confirmed ledger is the canonical ledger of the confirmed path. -/
theorem out_confirmed_eq (v : V) (j : Nat) :
    Family.out (Reads.atCut r v j) .confirmed =
      ((Family.chain (Reads.atCut r v j) .confirmed).flatMap canonicalTxs).eraseDups :=
  out_eq_canonical r v j .confirmed (confirmedReadAtCut r v j) rfl
    fun _ hB ht => confirmed_full_envelope v j hB ht

/-- A block in an honest node's store is honest and equals its erasure. -/
private theorem store_honest_erased (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    (hj : HonestCut r v j) {Q : Beacon (Fintype.card V)}
    (hQ : Q ∈ (Reads.atCut r v j).node.fg.tree) :
    eraseBlock Q ∈ HonestBlocks r ∧ eraseBlock Q = Q := by
  have hh := honestBlocks_of_cut hv hj hQ
  obtain ⟨e, he, hee⟩ := List.mem_map.mp ((Family.store_header_retained r v j Q).mp hQ)
  have h := ((Family.headers_iff _).mp (Family.headers_atCut r v j) e he).2.1
  have hQe : eraseBlock Q = Q := by
    subst hee
    obtain ⟨⟨_, _, _, _, _, _, ⟨_, _, _, ev⟩⟩, _⟩ := e
    change ev = [] at h
    subst h
    rfl
  exact ⟨hQe ▸ hh, hQe⟩

/-- **Run ancestry of confirmed tips is a ledger prefix**, between honest cuts. -/
theorem confirmed_prefix_of_runExtends (hclean : CleanRun r) {v w : V} {i k : Nat}
    (hi : HonestCut r v i) (hk : HonestCut r w k)
    (h : RunExtends r (confirmedReadAtCut r v i) (confirmedReadAtCut r w k)) :
    Family.out (Reads.atCut r v i) .confirmed <+: Family.out (Reads.atCut r w k) .confirmed := by
  have hv := hclean.1
  have hinj := honestBlocks_root_inj hclean
  let Ψ : Frame (Fintype.card V) := ⟨eraseBlock '' (Reads.atCut r w k).node.fg.tree,
    eraseBlock (Reads.atCut r w k).node.fg.F, ∅⟩
  have hΨ : ∀ X ∈ Ψ.tree, X ∈ HonestBlocks r := by
    rintro _ ⟨Q, hQ, rfl⟩
    exact (store_honest_erased hv hk hQ).1
  have hSame : ∀ X ∈ HonestBlocks r, ∀ Y ∈ Ψ.tree, X.root = Y.root → X = Y :=
    fun X hX Y hY he => hinj hX (hΨ Y hY) he
  have hParent : ∀ Y ∈ Ψ.tree, ∀ X ∈ HonestBlocks r, Y.parent = some X.root → X ∈ Ψ.tree := by
    rintro _ ⟨Q, hQ, rfl⟩ X hX hp
    obtain ⟨C, hC, hCr, -⟩ := retained_parent r w k (eraseBlock_mem_retained r w k hQ) hp
    have hC' := store_honest_erased hv hk hC
    have hXC : X = eraseBlock C := hinj hX hC'.1 (show X.root = (eraseBlock C).root from hCr.symm)
    exact ⟨C, hC, hXC.symm⟩
  have htip : ∃ Y ∈ Ψ.tree, Y.root = (confirmedReadAtCut r w k).root := by
    obtain ⟨Y, hY, hYr⟩ := confirmed_root (r := r) w k
    exact ⟨eraseBlock Y, ⟨Y, hY.1, rfl⟩, hYr⟩
  obtain ⟨C, hC, hext⟩ := h
  obtain ⟨he, X, hX, hXr⟩ := extends_pullback (Φ := ⟨HonestBlocks r, C, ∅⟩) hSame hParent htip hext
  -- the shared header of the earlier tip
  obtain ⟨A, hA, hAr⟩ := confirmed_root (r := r) v i
  have hA' := store_honest_erased hv hi hA.1
  have hXA : X = A := hinj (hΨ X hX) (hA'.2 ▸ hA'.1) (hXr.trans hAr.symm)
  subst hXA
  have hxv := retained_of_frame hA
  obtain ⟨Q, hQ, hQe⟩ := hX
  have hxw : X ∈ (Reads.atCut r w k).node.ac.blocks.map Prod.fst :=
    hQe ▸ eraseBlock_mem_retained r w k hQ
  have common : ∀ B ∈ (Reads.atCut r v i).node.ac.blocks.map Prod.fst,
      B ∈ (Reads.atCut r w k).node.ac.blocks.map Prod.fst → ∀ p, B.parent = some p →
      ∃ C ∈ (Reads.atCut r v i).node.ac.blocks.map Prod.fst,
        C ∈ (Reads.atCut r w k).node.ac.blocks.map Prod.fst ∧ C.root = p ∧ C.slot < B.slot := by
    intro B hBv hBw p hp
    obtain ⟨P, hP, hPr, hPlt⟩ := retained_parent r v i hBv hp
    obtain ⟨R, hR, hRr, -⟩ := retained_parent r w k hBw hp
    have hP' := store_honest_erased hv hi hP
    have hR' := store_honest_erased hv hk hR
    have hPR : P = R := by
      have := hinj hP'.1 hR'.1
        (show (eraseBlock P).root = (eraseBlock R).root from hPr.trans hRr.symm)
      rwa [hP'.2, hR'.2] at this
    subst hPR
    exact ⟨eraseBlock P, eraseBlock_mem_retained r v i hP, eraseBlock_mem_retained r w k hR,
      (show (eraseBlock P).root = p from hPr), (show (eraseBlock P).slot < B.slot from hPlt)⟩
  rw [out_confirmed_eq, out_confirmed_eq]
  exact compare_retained_ledgers r v w i k hxv hxw hXr common he

/-- Genesis is below every block an honest node holds, in the run. -/
private theorem genesis_le_store (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    (hj : HonestCut r v j) {B : Beacon (Fintype.card V)}
    (hB : B ∈ (Reads.atCut r v j).node.fg.tree) :
    RunExtends r ⟨ep.genesisRoot, .pending⟩ ⟨B.root, .pending⟩ := by
  let S := (Reads.atCut r v j).node.fg
  obtain ⟨hr, hb, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r v j)
  have hacc := Goldilocks.Store.accepted_tree _ _ _ _ hr
  have hmem : ∀ X ∈ S.tree, X ∈ HonestBlocks r := fun X hX => honestBlocks_of_cut hv hj hX
  have hg := hacc.2.2.1
  refine ⟨_, hmem _ hg, ?_⟩
  have h := hacc.2.2.2 B hB
  clear hB
  induction h with
  | refl => exact .refl
  | tail _ edge ih =>
    obtain ⟨hP, hC, hpar⟩ := edge
    obtain ⟨s, hs⟩ := boundTree_iff.mp hb _ hC _ hP hpar
    have hn : s ≠ .pending := by rintro rfl; exact hs.2.2
    have e₁ : RefinedEdge ⟨HonestBlocks r, S.F, ∅⟩ ⟨_, .pending⟩ ⟨_, s⟩ :=
      ⟨_, hmem _ hP, rfl, Or.inl ⟨rfl, rfl, hn⟩⟩
    have e₂ : RefinedEdge ⟨HonestBlocks r, S.F, ∅⟩ ⟨_, s⟩ ⟨_, .pending⟩ :=
      ⟨_, hmem _ hP, rfl, Or.inr ⟨rfl, _, hmem _ hC, rfl, hs⟩⟩
    exact (ih.tail e₁).tail e₂

/-- **Genesis is below every confirmed read at an honest cut.** -/
theorem genesis_le_confirmed (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    (hj : HonestCut r v j) :
    RunExtends r ⟨ep.genesisRoot, .pending⟩ (confirmedReadAtCut r v j) := by
  let Φ := Goldilocks.Node.frame (Reads.atCut r v j).node
  have hF : (Reads.atCut r v j).node.fg.F ∈ (Reads.atCut r v j).node.fg.tree := by
    obtain ⟨hr, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r v j)
    exact (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  obtain ⟨G, hG, hg⟩ := genesis_le_store hv hj hF
  refine ⟨G, hG, hg.trans (extends_mono (Ψ := ⟨HonestBlocks r, G, ∅⟩) ?_
    (confirmed_spec (r := r) v j).1)⟩
  intro X (hX : X ∈ Φ.tree)
  exact honestBlocks_of_cut hv hj hX.1

/-- Every confirmed read at an honest cut is below genesis, or below an honest confirmation
event before the cut. -/
private theorem confirmed_below (h : SleepyRowInputs ep V) (hrun : SleepyRun r)
    (hfr : AnchoredFrames r) {v : V} {i : Nat} (hi : HonestCut r v i) :
    RunExtends r (confirmedReadAtCut r v i) ⟨ep.genesisRoot, .pending⟩ ∨
      ∃ x, EventWithin r i x ∧ RunExtends r (confirmedReadAtCut r v i) x := by
  have hv := hrun.1.1
  have hgen := genesis_le_confirmed hv hi
  obtain ⟨-, hprov⟩ := h.OutputProvenance r hrun.1 v i hi
  have anch {c : Node} (ha : Anchored r i c) (hc : RunExtends r (confirmedReadAtCut r v i) c) :
      RunExtends r (confirmedReadAtCut r v i) ⟨ep.genesisRoot, .pending⟩ ∨
        ∃ x, EventWithin r i x ∧ RunExtends r (confirmedReadAtCut r v i) x := by
    rcases ha with rfl | ⟨x, hx, hcx⟩
    · exact Or.inl hc
    · exact Or.inr ⟨x, hx, RunExtends.trans hc hcx⟩
  rcases hprov with ha | hF
  · rcases ha with he | ⟨x, hx, hcx⟩
    · rw [he] at hgen ⊢
      exact Or.inl hgen
    · exact Or.inr ⟨x, hx, hcx⟩
  · exact anch (hfr v i hi).1 hF

/-- **Confirmed reads at ready cuts are comparable.** -/
theorem ready_confirmed_compatible (h : SleepyRowInputs ep V) (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r) {v w : V} {i k : Nat}
    (hi : HonestCut r v i) (hk : HonestCut r w k) :
    CompatibleNodes r (confirmedReadAtCut r v i) (confirmedReadAtCut r w k) := by
  have hv := hrun.1.1
  let N := max i k
  have hN : N ≤ r.2.events.length := max_le hi.1 hk.1
  have lift {n : Nat} {x : Node} (hn : n ≤ N) (hx : EventWithin r n x) : EventWithin r N x := by
    obtain ⟨y, j, p, hj, hy, hc⟩ := hx
    exact ⟨y, j, p, hj.trans_le hn, hy, hc⟩
  rcases confirmed_below h hrun hfr hi with hg | ⟨x, hx, hcx⟩
  · exact Or.inl (RunExtends.trans hg (genesis_le_confirmed hv hk))
  rcases confirmed_below h hrun hfr hk with hg | ⟨z, hz, hcz⟩
  · exact Or.inr (RunExtends.trans hg (genesis_le_confirmed hv hi))
  rcases h.EventSafety r hrun hsvc hfr N x z hN (lift (le_max_left _ _) hx)
      (lift (le_max_right _ _) hz) with hxz | hzx
  · exact run_extends_total hrun.1 (RunExtends.trans hcx hxz) hcz
  · exact run_extends_total hrun.1 hcx (RunExtends.trans hcz hzx)

end Consensus.EpbsGoldilocks

end
