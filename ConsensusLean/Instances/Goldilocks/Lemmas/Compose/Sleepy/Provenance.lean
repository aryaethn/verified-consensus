module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.ConfirmationLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.WriteMode
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Client
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Chain
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Locks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Restart
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Run
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.StepBits
import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.CacheProvenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.RecordLocks
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks under `Sleepy`: where records, locks, sources, attestations and caches come from

The provenance part of S1, which needs no
comparability: it holds of every Goldilocks run, by the handlers alone.

* The record `latest_confirmed` is written only by `update_latest_confirmed`, with the result of a
  non-vetoed update or an optimistic selection; restarts keep it. So it names genesis or an
  origin, a block of the node's tree (`record_origin`).
* Every stored lock sits below an origin of its own slot from an earlier cut (`lock_origin`): the
  update of slot `s` locks blocks on its result's path, an optimistic check locks its selection,
  and the lock functions only move locks back (`AC.locks_move_back`). `AC.lock_provenanceU` does
  not tie an update's locks to its result, so both facts come from one induction over the cuts
  of the node (`good_state`), which follows each AC handler (`Good`, `Down`).
* Every FG source at a cut within `b` is at or below a live lock block or the reporter's
  finalized block. A cut-indexed induction traces the finalized case through its cache quorum
  and strictly earlier signed rows to origins within `b` (`source_on_chain_upTo`); every honest
  attestation signed at a cut within `b` names the entry of its source's state, an ancestor of
  the source (`row_on_chain_upTo`). Every `Σ.F` and `Σ.J` is genesis or an entry with a target
  quorum (`cache_quorum`); this provenance requires an honest member in each quorum. -/

namespace Consensus.Goldilocks.Compose

open AC (ACParams Vote Payload)
open RecordLocks

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}

/-! ### The AC functions write the record and the locks only from selections

`Good R G A`: the record of `A` satisfies `R` and each stored lock `G`. When `G` is closed under
moving a lock back in the frame (`Down`), every AC function keeps `Good`, given `R` and `G` of the
blocks it newly selects: an optimistic selection (a fast lock of the current slot) and the result
of a non-vetoed update (locks of its slot on ancestors of the result). -/

/-! ### The record and the locks at the cuts of an honest node -/

/-- The AC projection of a Goldilocks run is an AC trace with the contract. -/
private theorem ac_run {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) :
    ACLocalRun (goldilocksNode sp) H (tr.HonestBlocks H) tr.projAC ini :=
  ac_projection sp.toParams (goldilocksNode sp) dg H
    (fun v : AC.Vote sp.n => v.val) tr proposer (ini := ini)
    (fun y _ => payloadFrom_initial (s₀ := ini y) (requirements_from sp (hrun.vstart y)) y)
    hrun.toLocalRun hnc

/-- An FG cut of an honest node leaves its AC state. -/
private theorem ac_of_fg {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ℓ : FGLabel sp.toParams (Payload sp.n)} (hc : tr.CallAt y i (.fg ℓ)) :
    (tr.post i).ac = (tr.state y i).ac := RecordLocks.ac_of_fg hrun hy hc

/-- A changed record is an actual selection at this cut, not merely an
origin somewhere in the run. Restarts and FG calls retain the record. -/
theorem record_step_origin {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n} (hy : y ∈ H) (i : Nat) :
    (tr.state y (i + 1)).ac.latestConfirmed = (tr.state y i).ac.latestConfirmed ∨
      ∃ C ∈ (tr.state y i).fg.tree, C.root = (tr.state y (i + 1)).ac.latestConfirmed ∧
        ∃ s CV, AC.ResultAt tr.projAC y i s C CV ∨
          AC.OptimisticLockAt tr.projAC y i s C CV := by
  let R := fun r => r = (tr.state y i).ac.latestConfirmed ∨
    ∃ C ∈ (tr.state y i).fg.tree, C.root = r ∧
      ∃ s CV, AC.ResultAt tr.projAC y i s C CV ∨ AC.OptimisticLockAt tr.projAC y i s C CV
  by_cases hc : ∃ c, tr.CallAt y i c
  · obtain ⟨c, hc⟩ := hc
    rw [tr.state_succ_of_call hc]
    cases c with
    | fg ℓ => exact Or.inl (congrArg AC.ACState.latestConfirmed (ac_of_fg hrun hy hc))
    | ac ℓ =>
      obtain ⟨hfr, hstep, _, _⟩ := hrun.cutLaw y hy i _ hc
      have hΦ : FrameOK ℓ.frame :=
        hfr ▸ Store.frame_realization _ _ _ _ (fg_reachable hrun.toLocalRun hy i)
      have hΦT : ℓ.frame.tree ⊆ (tr.state y i).fg.tree := by
        rw [hfr]; exact fun _ h => h.1
      have hpc : tr.projAC.CallAt y i ℓ := projAC_callAt.2 hc
      have hps := projAC_state hrun.toLocalRun hy i
      have h : Good R (fun _ => True) (tr.state y i).ac :=
        good_iff.2 ⟨Or.inl rfl, fun _ _ => trivial⟩
      have hD : Down ℓ.frame (fun _ => True) :=
        down_iff.2 fun _ _ _ _ _ _ _ _ _ _ _ => trivial
      have opt : ∀ A₀, AC.OptimisticPoint tr.projAC y i ℓ A₀ → ∀ B,
          AC.optimisticSelect sp A₀ ℓ.frame (tr.time i) = some B →
          R B.root ∧ ∀ _ : Nat, True := by
        intro A₀ hpt B hsel
        have hB : B ∈ ℓ.frame.tree := by
          exact AC.optimisticSelect_mem_tree hsel
        exact ⟨Or.inr ⟨B, hΦT hB, rfl, _, _, Or.inr ⟨ℓ, A₀, hpt, rfl, hsel, rfl⟩⟩, fun _ => trivial⟩
      have emit : ∀ e ∈ ℓ.emits, ∀ B, AC.optimisticSelect sp
          (AC.admitVote sp e.readPoint (tr.time i) e.msg) ℓ.frame (tr.time i) = some B →
          R B.root ∧ ∀ _ : Nat, True := fun e he => opt _ ⟨hpc, Or.inr (Or.inr ⟨e, he, rfl⟩)⟩
      have hpost := congrArg Prod.fst hstep
      have hem := congrArg Prod.snd hstep
      dsimp only at hpost hem
      change R (tr.post i).ac.latestConfirmed
      rw [← hpost]
      cases hcall : ℓ.call with
      | tick =>
        rw [hcall] at hem
        apply (good_iff.1 (good_onTick hΦ hD y h (fun e he => emit e (hem ▸ he)) ?_)).1
        intro ht hs0 hj C hC
        have hu : AC.UpdateAt tr.projAC y i (sp.slot (tr.time i) - 1) ℓ := by
          refine ⟨hpc, hcall, ?_, hps ▸ hj⟩
          change tr.time i = _
          conv_lhs => rw [ht]
          simp only [ACParams.ts]
          push_cast [Nat.cast_sub hs0]
          ring
        exact ⟨Or.inr ⟨C, hΦT (AC.deepest_mem hC).1.1, rfl, _, _,
          Or.inl ⟨ℓ, hu, hps ▸ hC, rfl⟩⟩, fun _ _ _ _ _ => trivial⟩
      | proposal => exact (good_iff.1 (good_proposal h _)).1
      | toFG => exact (good_iff.1 (good_toFG h _)).1
      | message m =>
        rw [hcall] at hem
        exact (good_iff.1 (good_tryVote hΦ hD y (good_optimistic hΦ hD (good_admitVote h _ _)
          (opt _ ⟨hpc, Or.inl ⟨m, hcall, by rw [hps]; rfl⟩⟩))
          (fun e he => emit e (hem ▸ he)))).1
      | block B =>
        rw [hcall] at hem
        exact (good_iff.1 (good_tryVote hΦ hD y (good_optimistic hΦ hD (good_blockReceipt h _ _)
          (opt _ ⟨hpc, Or.inr (Or.inl ⟨B, hcall, by rw [hps]; rfl⟩)⟩))
          (fun e he => emit e (hem ▸ he)))).1
      | restart =>
        change R (AC.acRestart sp y (tr.state y i).ac ℓ.frame (tr.time i)).1.latestConfirmed
        rw [(AC.restart_state sp _ y _ ℓ.frame (tr.time i) hΦ (hrun.time_nonneg i)).2.2.1]
        exact Or.inl rfl
  · rw [tr.state_succ_of_not fun c hc' => hc ⟨c, hc'⟩]
    exact Or.inl rfl

/-- `Good` at every cut of an honest node: its record names a block of its tree that is genesis
or an origin, and each stored lock a block of its tree below an origin of its slot from an
earlier cut. -/
private theorem good_state {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {y : Fin sp.n}
    (hy : y ∈ H) (i : Nat) :
    Good (RecOK tr H (tr.state y i).fg.tree i) (LockOK tr H (tr.state y i).fg.tree i)
      (tr.state y i).ac :=
  RecordLocks.good_state hrun (honest_coherent hrun hnc)
    (fun _ hz k _ => Store.frame_realization _ _ _ _ (fg_reachable hrun.toLocalRun hz k))
    (fun _ hz => (Store.accepted_tree _ _ _ _ (fg_reachable hrun.toLocalRun hz 0)).2.2.1)
    hy (le_refl i)

/-- With deep sources off, `ac_to_fg` returns one of its fast-lock candidates. -/
theorem toFG_candidate (hD : sp.deepDepth = none) {A : AC.ACState sp.n}
    {Φ : AC.Frm sp.n (List (FG.Att sp.n))} {t : Time} {C : AC.Blk sp.n (List (FG.Att sp.n))}
    (hΦ : FrameOK Φ) (h : (AC.acToFG sp A Φ t).2 = some C) :
    C ∈ AC.toFGCandidates sp A Φ t :=
  AC.toFG_candidate hΦ hD h

/-! ### The justified and finalized blocks of a chain have a quorum of attestations -/

/-- In an honest store, `Σ.J` and `Σ.F` are genesis or named by a quorum of attestations that
blocks of the tree carry. -/
theorem cache_quorum {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) :
    ∀ X ∈ ({st.J, st.F} : Set (NodeBlock P ACP)), X.root = P.genesisRoot ∨
      ∃ Q : Finset (Fin P.n), P.fg.q ≤ Q.card ∧ ∀ v ∈ Q,
        ∃ Z ∈ st.tree, ∃ a ∈ Z.fgPayload, a.val = v ∧ a.T = X.root :=
  Store.CacheProvenance.cache_quorum hr

/-- The record names a held genesis or an actual origin strictly before this cut. -/
theorem record_origin_before {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {y : Fin sp.n} (hy : y ∈ H) (i : Nat) :
    ∃ C ∈ (tr.state y i).fg.tree, C.root = (tr.state y i).ac.latestConfirmed ∧
      (C.root = sp.genesisRoot ∨ ∃ s, OriginBefore tr H C s i) :=
  recOK_iff.1 (good_iff.1 (good_state hrun hnc hy i)).1

/-- **The record names genesis or an origin**, a block of the node's tree. -/
theorem record_origin {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    {y : Fin sp.n} (hy : y ∈ H) (i : Nat) :
    ∃ C ∈ (tr.state y i).fg.tree, C.root = (tr.state y i).ac.latestConfirmed ∧
      (C.root = sp.genesisRoot ∨ ∃ s, Origin tr H C s) :=
  have ⟨C, hC, hCr, h⟩ := recOK_iff.1 (good_iff.1 (good_state hrun hnc hy i)).1
  ⟨C, hC, hCr, h.imp_right fun ⟨s, hs⟩ => ⟨s, hs.origin⟩⟩

/-- **Every stored lock sits below an origin of its slot** whose event precedes the cut, and names
a block of the node's tree. -/
theorem lock_origin {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    {y : Fin sp.n} (hy : y ∈ H) (i : Nat) :
    ∀ l ∈ (tr.state y i).ac.locks, ∃ L ∈ (tr.state y i).fg.tree, L.root = l.block ∧
      ∃ C, OriginBefore tr H C l.slot i ∧ Anc (tr.HonestBlocks H) L C :=
  fun l hl => lockOK_iff.1 ((good_iff.1 (good_state hrun hnc hy i)).2 l hl)

/-- An ancestor of an actual AC origin strictly before the cut, or genesis. -/
private def Before (i : Nat) (B : AC.Blk sp.n (List (FG.Att sp.n))) : Prop :=
  B.root = sp.genesisRoot ∨ ∃ C s, OriginBefore tr H C s i ∧ Anc (tr.HonestBlocks H) B C

private theorem before_mono {i j : Nat} {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hij : i ≤ j) (h : Before (tr := tr) (H := H) i B) : Before (tr := tr) (H := H) j B := by
  rcases h with hg | ⟨C, s, hC, hBC⟩
  · exact Or.inl hg
  · obtain ⟨x, hx, k, hk, CV, ho⟩ := originBefore_iff.1 hC
    exact Or.inr ⟨C, s, originBefore_iff.2 ⟨x, hx, k, lt_of_lt_of_le hk hij, CV, ho⟩, hBC⟩

private theorem before_anc {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {i : Nat} {A B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hA : A ∈ tr.HonestBlocks H) (hAB : Anc (tr.HonestBlocks H) A B)
    (hB : Before (tr := tr) (H := H) i B) : Before (tr := tr) (H := H) i A :=
  chain_of_anc (honest_coherent hrun hnc) (honest_genesis_anc hrun hA).1 hA hAB hB

/-- Cache quorums refer to earlier signed rows; sources use the cache at their cut, and rows
use the source at the preceding cut. This order also covers finalized fallback sources. -/
private theorem provenance_at {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) (hf : 2 * Hᶜ.ncard < sp.n) (i : Nat) :
    (∀ y ∈ H, Before (tr := tr) (H := H) i (tr.state y i).fg.F ∧
      Before (tr := tr) (H := H) i (tr.state y i).fg.J) ∧
    (∀ y ∈ H, ∀ ℓ C, AC.ToFGAt tr.projAC y i ℓ C → Before (tr := tr) (H := H) i C) ∧
    (∀ x ∈ H, ∀ a, tr.SignAt x i a →
      ∃ E ∈ tr.HonestBlocks H, E.root = a.T ∧ Before (tr := tr) (H := H) i E) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hcaches : ∀ y ∈ H, Before (tr := tr) (H := H) i (tr.state y i).fg.F ∧
        Before (tr := tr) (H := H) i (tr.state y i).fg.J := by
      intro y hy
      have hfg := fg_projection_from
        (fun y _ => requirements_from sp (hrun.vstart y)) hrun.genesis_root_ok hrun.toLocalRun hnc
      have hst : tr.projFG.store y i = (tr.state y i).fg := by
        simp only [FGTrace.store, projFG_state hrun.toLocalRun hy i]
      have hsub : (tr.state y i).fg.tree ⊆ tr.HonestBlocks H := fun X hX => ⟨y, hy, i, hX⟩
      have hX : ∀ X ∈ ({(tr.state y i).fg.J, (tr.state y i).fg.F} :
          Set (AC.Blk sp.n (List (FG.Att sp.n)))), X ∈ (tr.state y i).fg.tree →
          Before (tr := tr) (H := H) i X := by
        intro X hXJF hXt
        rcases cache_quorum (fg_reachable hrun.toLocalRun hy i) X hXJF with hg | ⟨Q, hQ, hQv⟩
        · exact Or.inl hg
        have hv : ∃ v ∈ Q, v ∈ H := by
          by_contra hno
          simp only [not_exists, not_and] at hno
          have hHc : (Q : Set (Fin sp.n)).ncard ≤ Hᶜ.ncard :=
            Set.ncard_le_ncard (fun v hv => hno v hv) (Set.toFinite _)
          rw [Set.ncard_coe_finset] at hHc
          have hq : sp.toParams.fg.q = (2 * sp.n + 2) / 3 := rfl
          omega
        obtain ⟨v, hvQ, hvH⟩ := hv
        obtain ⟨Z, hZ, a, ha, rfl, haT⟩ := hQv v hvQ
        rcases Store.tree_accepted hfg hy (hst ▸ hZ) with rfl | ⟨k, hki, hk⟩
        · simp [Params.genesisBlock] at ha
        obtain ⟨j, hjk, hsign⟩ := hrun.att_unforgeable y hy k a
          (Or.inr ⟨Z, ⟨true, projFG_callAt.1 hk⟩, ha⟩) hvH
        obtain ⟨E, hE, hEr, hEc⟩ := (ih j (by omega)).2.2 a.val hvH a hsign
        obtain rfl : X = E := (honest_coherent hrun hnc).1 (hsub hXt) hE
          (haT.symm.trans hEr.symm)
        exact before_mono (by omega) hEc
      obtain ⟨hFt, hJt, -⟩ := Store.cache_invariants _ _ _ _ (fg_reachable hrun.toLocalRun hy i)
      exact ⟨hX _ (Or.inr rfl) hFt, hX _ (Or.inl rfl) hJt⟩
    refine ⟨hcaches, ?_, ?_⟩
    · intro y hy ℓ C h
      obtain ⟨hpc, -, hC⟩ := h
      obtain ⟨hΦ, hΦU⟩ := AC.frameIn_of_callAt (ac_run hrun hnc) hy hpc
      rw [projAC_state hrun.toLocalRun hy i] at hC
      obtain ⟨hCv, hs⟩ := AC.toFG_source_below_lock_or_finalized hΦ hC
      rcases hs with ⟨a, ha, hCa⟩ | ⟨-, D, -, hdeep⟩
      · obtain ⟨l₀, hl₀, B, hB, hBr, -, rfl⟩ := AC.mem_liveLockBlocks hΦ ha
        have hva := (AC.viableAncestor_anc hΦ hB).2
        obtain ⟨L, hL, hLr, C', hC', hLC'⟩ := lock_origin hrun hnc hy i l₀ hl₀
        obtain rfl : B = L := (honest_coherent hrun hnc).1 (hΦU hB) ⟨y, hy, i, hL⟩
          (hBr.trans hLr.symm)
        exact Or.inr ⟨C', _, hC', ((hCa.mono hΦU).trans (hva.mono hΦU)).trans hLC'⟩
      · obtain rfl : C = ℓ.frame.F := Anc.antisymm hΦ.coherent hdeep.2.1 hCv.2.1
        rw [(hrun.cutLaw y hy i _ (projAC_callAt.mp hpc)).1]
        exact (hcaches y hy).1
    · intro x hx a h
      obtain ⟨src, hc⟩ := h
      obtain ⟨j, rfl, ℓ, hcj, hcall, -, hsrc, hfg⟩ := attest_source hrun.toLocalRun hx hc
      have hpc : tr.projAC.CallAt x j ℓ := projAC_callAt.2 hcj
      have hch := (ih j (by omega)).2.1 x hx ℓ src
        ⟨hpc, hcall, by rw [projAC_state hrun.toLocalRun hx j]; exact hsrc⟩
      have hsrcT : src ∈ (tr.state x (j + 1)).fg.tree := by
        have hΦ := (AC.frameIn_of_callAt (ac_run hrun hnc) hx hpc).1
        have h' := (AC.toFG_source hΦ hsrc).1.1
        rw [(hrun.cutLaw x hx j _ hcj).1] at h'
        rw [hfg]
        exact h'.1
      obtain ⟨⟨E, hE, hEr, hEsrc, -, hETh⟩, -, -⟩ :=
        Store.entry_state_of_source _ _ _ _ (fg_reachable hrun.toLocalRun hx (j + 1)) src hsrcT
      have haT : a.T = E.root := by
        rw [createAtt_T (hrun.cutLaw x hx (j + 1) _ hc).1, ← hEr, hETh, hEr]
      have hsub : (tr.state x (j + 1)).fg.tree ⊆ tr.HonestBlocks H := fun X hX => ⟨x, hx, j + 1, hX⟩
      exact ⟨E, hsub hE, haT.symm,
        before_mono (Nat.le_succ j) (before_anc hrun hnc (hsub hE) (hEsrc.mono hsub) hch)⟩

private theorem before_within {i : Nat} {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (h : Before (tr := tr) (H := H) i B) {b : Time} (hi : ∀ k < i, tr.time k ≤ b) :
    OnOriginChainWithin tr H B b := by
  rcases h with hg | ⟨C, s, hC, hBC⟩
  · exact onOriginChainWithin_iff.2 (Or.inl hg)
  · exact onOriginChainWithin_iff.2 (Or.inr ⟨C, s, hC.within hi, hBC⟩)

/-- An FG source lies below an AC origin at an earlier cut. Genesis can be returned only
through a live lock, which supplies its origin directly. -/
theorem source_origin_before {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) (hf : 2 * Hᶜ.ncard < sp.n)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {C : AC.Blk sp.n (List (FG.Att sp.n))} (h : AC.ToFGAt tr.projAC y i ℓ C) :
    ∃ B s, OriginBefore tr H B s i ∧ Anc (tr.HonestBlocks H) C B := by
  rcases (provenance_at hrun hnc hf i).2.1 y hy ℓ C h with hg | ho
  · obtain ⟨hΦ, hΦU⟩ := AC.frameIn_of_callAt (ac_run hrun hnc) hy h.1
    have hret := h.2.2
    rw [projAC_state hrun.toLocalRun hy i] at hret
    rcases (AC.toFG_source hΦ hret).2 with ⟨-, l, hl, hlr, -⟩ | ⟨D, -, -, hd⟩
    · obtain ⟨l₀, hl₀, B, hB, hBr, -, rfl⟩ := hl
      obtain ⟨L, hL, hLr, E, hE, hLE⟩ := lock_origin hrun hnc hy i l₀ hl₀
      have hCB : ℓ.frame.Anc C B := by
        have he : C = ℓ.frame.viableAncestor B := hΦ.coherent.1
          (AC.toFG_source hΦ hret).1.1 (AC.viableAncestor_anc hΦ hB).1 hlr.symm
        rw [he]
        exact (AC.viableAncestor_anc hΦ hB).2
      obtain rfl : B = L := (honest_coherent hrun hnc).1 (hΦU hB) ⟨y, hy, i, hL⟩
        (hBr.trans hLr.symm)
      exact ⟨E, _, hE, (hCB.mono hΦU).trans hLE⟩
    · exact (hd.2.2.1 hg).elim
  · exact ho

/-- **Every FG source is on the chain of the origins within `b`**, with an honest member
in every FG quorum. A finalized fallback is traced through an earlier signed row. -/
theorem source_on_chain_upTo {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) (hf : 2 * Hᶜ.ncard < sp.n)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {b : Time} (hi : ∀ k < i, tr.time k ≤ b)
    {ℓ : ACLabel (goldilocksNode sp)} {C : AC.Blk sp.n (List (FG.Att sp.n))}
    (h : AC.ToFGAt tr.projAC y i ℓ C) : OnOriginChainWithin tr H C b :=
  before_within ((provenance_at hrun hnc hf i).2.1 y hy ℓ C h) hi

/-- **Every honest attestation signed at a cut within `b` names a block on the chain of the origins
within `b`**: an honest attestation's height pair names the entry of its source's state, an
ancestor of the source. -/
theorem row_on_chain_upTo {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) (hf : 2 * Hᶜ.ncard < sp.n)
    {x : Fin sp.n} (hx : x ∈ H) {k : Nat} {a : FG.Att sp.n} (h : tr.SignAt x k a) {b : Time}
    (hk : ∀ k' < k, tr.time k' ≤ b) :
    ∃ E ∈ tr.HonestBlocks H, E.root = a.T ∧ OnOriginChainWithin tr H E b := by
  obtain ⟨E, hE, hEr, hEc⟩ := (provenance_at hrun hnc hf k).2.2 x hx a h
  exact ⟨E, hE, hEr, before_within hEc hk⟩

/-- **Both FG caches are on the chain of the origins within `b`**, by quorum provenance. -/
theorem caches_on_chain_of_two {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) (hf : 2 * Hᶜ.ncard < sp.n)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {b : Time} (hi : ∀ k < i, tr.time k ≤ b) :
    OnOriginChainWithin tr H (tr.state y i).fg.F b ∧
      OnOriginChainWithin tr H (tr.state y i).fg.J b := by
  have h := (provenance_at hrun hnc hf i).1 y hy
  exact ⟨before_within h.1 hi, before_within h.2 hi⟩

end Consensus.Goldilocks.Compose

end
