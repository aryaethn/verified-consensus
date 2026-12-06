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

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}

/-! ### The AC functions write the record and the locks only from selections

`Good R G A`: the record of `A` satisfies `R` and each stored lock `G`. When `G` is closed under
moving a lock back in the frame (`Down`), every AC function keeps `Good`, given `R` and `G` of the
blocks it newly selects: an optimistic selection (a fast lock of the current slot) and the result
of a non-vetoed update (locks of its slot on ancestors of the result). -/

section Handlers

variable {FGP : Type}

/-- The record satisfies `R` and every stored lock `G`. -/
private def Good (R : Nat → Prop) (G : AC.Lock → Prop) (A : AC.ACState sp.n) : Prop :=
  R A.latestConfirmed ∧ ∀ l ∈ A.locks, G l

/-- `G` is closed under moving a lock back to an ancestor (of the frame), keeping its slot. -/
private def Down (Φ : AC.Frm sp.n FGP) (G : AC.Lock → Prop) : Prop :=
  ∀ l l' : AC.Lock, l'.slot = l.slot → ∀ B ∈ Φ.tree, B.root = l.block → ∀ B' ∈ Φ.tree,
    B'.root = l'.block → Φ.Anc B' B → G l → G l'

variable {R : Nat → Prop} {G : AC.Lock → Prop} {Φ : AC.Frm sp.n FGP}

private theorem good_movesBack (hD : Down Φ G) {L L' : Set AC.Lock} (hm : AC.MovesBack sp Φ L L')
    (h : ∀ l ∈ L, G l) : ∀ l ∈ L', G l := by
  intro l' hl'
  obtain ⟨l, hl, hs, -, -, B, hB, hBr, B', hB', hB'r, hA⟩ := hm l' hl'
  exact hD l l' hs B hB hBr B' hB' hB'r hA (h l hl)

private theorem good_addLocks (hΦ : FrameOK Φ) (hD : Down Φ G) {L : Set AC.Lock} {t : Time}
    {s : Nat} {N : Set (Nat × Bool × Nat)} (h : ∀ l ∈ L, G l) (hN : ∀ p
        ∈ N, G ⟨p.1, s, p.2.1, p.2.2⟩) :
    ∀ l ∈ AC.addLocks sp L Φ t s N, G l :=
  good_movesBack hD ((AC.locks_move_back sp FGP Φ L t hΦ).2.1 s N) (by
    rintro l (hl | ⟨p, hp, rfl⟩)
    exacts [h l hl, hN p hp])

private theorem good_admitVote {A : AC.ACState sp.n} (h : Good R G A) (t : Time) (v : Vote sp.n) :
    Good R G (AC.admitVote sp A t v) := by
  refine ⟨?_, by rw [AC.admitVote_locks_eq]; exact h.2⟩
  have : (AC.admitVote sp A t v).latestConfirmed = A.latestConfirmed := by
    rw [AC.admitVote_state]
  rw [this]
  exact h.1

private theorem good_blockReceipt {A : AC.ACState sp.n} (h : Good R G A) (t : Time)
    (B : AC.Blk sp.n FGP) : Good R G (AC.blockReceipt sp A t B) :=
  h

private theorem good_optimistic (hΦ : FrameOK Φ) (hD : Down Φ G) {A : AC.ACState sp.n}
    (h : Good R G A) {t : Time}
    (hnew : ∀ B, AC.optimisticSelect sp A Φ t = some B → R B.root ∧
      ∀ e, G ⟨B.root, sp.slot t, true, e⟩) :
    Good R G (AC.optimisticConfirmation sp A Φ t) := by
  rcases hsel : AC.optimisticSelect sp A Φ t with _ | B
  · exact ⟨by rw [AC.optimisticConfirmation_latestConfirmed_of_none hsel]; exact h.1, by
      rw [AC.optimisticConfirmation_locks_of_none hsel]; exact h.2⟩
  have hl := good_addLocks (t := t) (s := sp.slot t)
    (N := {(B.root, true, AC.fastExpiry sp A.locks Φ t (sp.slot t))}) hΦ hD h.2
    (by rintro p rfl; exact (hnew B hsel).2 _)
  refine ⟨?_, by rwa [AC.optimisticConfirmation_locks_of_some hsel]⟩
  rw [AC.optimisticConfirmation_latestConfirmed_of_some hsel]
  rcases AC.updateLatestConfirmed_mem (sp := sp) A Φ B with hr | hr
  · rw [hr]; exact h.1
  · rw [hr]; exact (hnew B hsel).1

private theorem good_tryVote (hΦ : FrameOK Φ) (hD : Down Φ G) (x : Fin sp.n)
    {A : AC.ACState sp.n} (h : Good R G A) {t : Time}
    (hnew : ∀ e ∈ (AC.tryVote sp x A Φ t).2, ∀ B,
      AC.optimisticSelect sp (AC.admitVote sp e.readPoint t e.msg) Φ t = some B →
        R B.root ∧ ∀ e, G ⟨B.root, sp.slot t, true, e⟩) :
    Good R G (AC.tryVote sp x A Φ t).1 := by
  revert hnew
  unfold AC.tryVote
  lift_lets
  extract_lets s V A₁ dom H A₂ vote A₃
  have hA₁ : Good R G A₁ := by
    simp only [A₁]
    split
    · exact ⟨h.1, good_movesBack hD ((AC.locks_move_back sp FGP Φ A.locks t hΦ).2.2 _ _) h.2⟩
    · exact h
  have hA₂ : Good R G A₂ := hA₁
  split_ifs with h₁ h₂ h₃ <;> intro hnew
  · exact h
  · exact h
  · simp only [List.mem_singleton, forall_eq] at hnew
    simp only [A₃, h₃, ↓reduceIte]
    exact good_optimistic hΦ hD (good_admitVote hA₂ _ _) hnew
  · simpa only [A₃, h₃, Bool.false_eq_true, ↓reduceIte] using hA₂

private theorem good_updateConfirmation (hΦ : FrameOK Φ) (hD : Down Φ G) {A : AC.ACState sp.n}
    (h : Good R G A) {t : Time} {s : Nat}
    (hnew : ∀ C, AC.getConfirmation sp A Φ s = some C →
      R C.root ∧ ∀ D ∈ Φ.tree, Φ.Anc D C → ∀ f e, G ⟨D.root, s, f, e⟩) :
    Good R G (AC.updateConfirmation sp A Φ t s) := by
  rcases hC : AC.getConfirmation sp A Φ s with _ | C
  · exact ⟨by rw [AC.updateConfirmation_latestConfirmed_of_none hC]; exact h.1, by
      rw [AC.updateConfirmation_locks_of_none hC]; exact h.2⟩
  obtain ⟨hR, hG⟩ := hnew C hC
  refine ⟨?_, ?_⟩
  · by_cases hv : AC.conflictsWithLock sp A.locks Φ t C
    · rw [AC.updateConfirmation_latestConfirmed_of_veto hC hv]; exact h.1
    · rw [AC.updateConfirmation_latestConfirmed_of_some hC hv]
      rcases AC.updateLatestConfirmed_mem (sp := sp) A Φ C with hr | hr
      · rw [hr]; exact h.1
      · rw [hr]; exact hR
  · rw [AC.updateConfirmation_locks_of_some hC]
    refine good_addLocks hΦ hD h.2 ?_
    intro p hp
    rcases AC.mem_newLocksM.1 hp with ⟨-, D, hd, rfl⟩ | ⟨D, hd, rfl⟩ <;>
      exact hG D (AC.deepest_mem hd).1.1.1.1 (AC.deepest_mem hd).1.1.1.2.2 _ _

private theorem good_onTick (hΦ : FrameOK Φ) (hD : Down Φ G) (x : Fin sp.n) {A : AC.ACState sp.n}
    (h : Good R G A) {t : Time}
    (hopt : ∀ e ∈ (AC.acOnTick sp x A Φ t).2, ∀ B,
      AC.optimisticSelect sp (AC.admitVote sp e.readPoint t e.msg) Φ t = some B →
        R B.root ∧ ∀ e, G ⟨B.root, sp.slot t, true, e⟩)
    (hupd : t = sp.ts (sp.slot t) + 2 * sp.Δ → 0 < sp.slot t → AC.joined sp A t → ∀ C,
      AC.getConfirmation sp A Φ (sp.slot t - 1) = some C →
        R C.root ∧ ∀ D ∈ Φ.tree, Φ.Anc D C → ∀ f e, G ⟨D.root, sp.slot t - 1, f, e⟩) :
    Good R G (AC.acOnTick sp x A Φ t).1 := by
  unfold AC.acOnTick at hopt ⊢
  dsimp only at hopt ⊢
  split_ifs at hopt ⊢ with hj ht hu hu
  · exfalso
    have := sp.toParams.hΔ
    linarith [ht.1.symm.trans hu]
  · exact good_updateConfirmation hΦ hD h (hupd ht.1 ht.2 hj)
  · exact good_tryVote hΦ hD x h hopt
  · exact h
  · exact h

private theorem good_proposal {A : AC.ACState sp.n}
    (h : Good R G A) (t : Time) : Good R G (AC.acProposal sp A Φ t).1 := by
  simpa only [AC.acProposal_state] using h

private theorem good_toFG {A : AC.ACState sp.n} (h : Good R G A) (t : Time) :
    Good R G (AC.acToFG sp A Φ t).1 := by
  simpa only [AC.acToFG_state] using h

end Handlers

/-! ### The record and the locks at the cuts of an honest node -/

/-- The block `r` names in `T` is genesis or an origin from a cut before `i`. -/
private def RecOK (tr : GoldilocksTrace sp) (H : Set (Fin sp.n))
    (T : Set (AC.Blk sp.n (List (FG.Att sp.n)))) (i : Nat) (r : Nat) : Prop :=
  ∃ C ∈ T, C.root = r ∧ (C.root = sp.genesisRoot ∨ ∃ s, OriginBefore tr H C s i)

/-- The lock `l` names a block of `T` below an origin of its slot from a cut before `i`. -/
private def LockOK (tr : GoldilocksTrace sp) (H : Set (Fin sp.n))
    (T : Set (AC.Blk sp.n (List (FG.Att sp.n)))) (i : Nat) (l : AC.Lock) : Prop :=
  ∃ L ∈ T, L.root = l.block ∧ ∃ C, OriginBefore tr H C l.slot i ∧ Anc (tr.HonestBlocks H) L C

private theorem good_mono {T T' : Set (AC.Blk sp.n (List (FG.Att sp.n)))} {i i' : Nat}
    {A : AC.ACState sp.n} (h : Good (RecOK tr H T i) (LockOK tr H T i) A) (hT : T ⊆ T')
    (hi : i ≤ i') : Good (RecOK tr H T' i') (LockOK tr H T' i') A := by
  obtain ⟨⟨C, hC, h1, h2⟩, hl⟩ := h
  have hmono : ∀ {C s}, OriginBefore tr H C s i → OriginBefore tr H C s i' := fun hs => by
    obtain ⟨x, hx, k, hk, CV, hO⟩ := originBefore_iff.1 hs
    exact originBefore_iff.2 ⟨x, hx, k, hk.trans_le hi, CV, hO⟩
  refine ⟨⟨C, hT hC, h1, h2.imp_right fun ⟨s, hs⟩ => ⟨s, hmono hs⟩⟩, fun l hl' => ?_⟩
  obtain ⟨L, hL, hLr, C, hC, hLC⟩ := hl l hl'
  exact ⟨L, hT hL, hLr, C, hmono hC, hLC⟩

/-- The AC projection of a Goldilocks run is an AC trace with the contract. -/
private theorem ac_run {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) :
    ACLocalRun (goldilocksNode sp) H (tr.HonestBlocks H) tr.projAC ini :=
  ac_projection sp.toParams (goldilocksNode sp) dg H
    (fun v : AC.Vote sp.n => v.val) tr proposer (ini := ini)
    (fun y _ => payloadFrom_initial (s₀ := ini y) (requirements_from sp (hrun.vstart y)) y)
    hrun.toLocalRun hnc

private theorem down_lockOK {T : Set (AC.Blk sp.n (List (FG.Att sp.n)))}
    {Φ : AC.Frm sp.n (List (FG.Att sp.n))} (hU : Coherent (tr.HonestBlocks H))
    (hTU : T ⊆ tr.HonestBlocks H) (hΦT : Φ.tree ⊆ T) (i : Nat) : Down Φ (LockOK tr H T i) := by
  rintro l l' hs B hB hBr B' hB' hB'r hA ⟨L, hL, hLr, C, hC, hLC⟩
  obtain rfl : B = L := hU.1 (hTU (hΦT hB)) (hTU hL) (hBr.trans hLr.symm)
  exact ⟨B', hΦT hB', hB'r, C, hs ▸ hC, (hA.mono (hΦT.trans hTU)).trans hLC⟩

/-- At an AC call of an honest node, `Good` passes from the state before to the state after,
with the origins of the call's own selections. -/
private theorem good_acCall {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {y : Fin sp.n}
    (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksNode sp)} (hc : tr.CallAt y i (.ac ℓ))
    (h : Good (RecOK tr H (tr.state y i).fg.tree (i + 1))
      (LockOK tr H (tr.state y i).fg.tree (i + 1)) (tr.state y i).ac) :
    Good (RecOK tr H (tr.state y i).fg.tree (i + 1))
      (LockOK tr H (tr.state y i).fg.tree (i + 1)) (tr.post i).ac := by
  obtain ⟨hfr, hstep, -, -⟩ := hrun.cutLaw y hy i _ hc
  have hΦ : FrameOK ℓ.frame :=
    hfr ▸ Store.frame_realization _ _ _ _ (fg_reachable hrun.toLocalRun hy i)
  have hΦT : ℓ.frame.tree ⊆ (tr.state y i).fg.tree := by
    rw [hfr]
    exact fun X hX => hX.1
  have hTU : (tr.state y i).fg.tree ⊆ tr.HonestBlocks H := fun X hX => ⟨y, hy, i, hX⟩
  have hD := down_lockOK (honest_coherent hrun hnc) hTU hΦT (i + 1)
  have hpc : tr.projAC.CallAt y i ℓ := projAC_callAt.2 hc
  have hps : tr.projAC.state y i = (tr.state y i).ac := projAC_state hrun.toLocalRun hy i
  -- the optimistic selections of the call
  have opt : ∀ A₀, AC.OptimisticPoint tr.projAC y i ℓ A₀ → ∀ B,
      AC.optimisticSelect sp A₀ ℓ.frame (tr.time i) = some B →
      RecOK tr H (tr.state y i).fg.tree (i + 1) B.root ∧
        ∀ e, LockOK tr H (tr.state y i).fg.tree (i + 1) ⟨B.root, sp.slot (tr.time i), true, e⟩ := by
    intro A₀ hpt B hsel
    have hB : B ∈ ℓ.frame.tree := by
      exact AC.optimisticSelect_mem_tree hsel
    have hO : AC.OptimisticLockAt tr.projAC y i (sp.slot (tr.time i)) B _ :=
      ⟨ℓ, A₀, hpt, rfl, hsel, rfl⟩
    have hOb : OriginBefore tr H B (sp.slot (tr.time i)) (i + 1) :=
      originBefore_iff.2 ⟨y, hy, i, Nat.lt_succ_self i, _, Or.inr hO⟩
    exact ⟨⟨B, hΦT hB, rfl, Or.inr ⟨_, hOb⟩⟩,
      fun _ => ⟨B, hΦT hB, rfl, B, hOb, Relation.ReflTransGen.refl⟩⟩
  have emit : ∀ e ∈ ℓ.emits, ∀ B, AC.optimisticSelect sp
      (AC.admitVote sp e.readPoint (tr.time i) e.msg) ℓ.frame (tr.time i) = some B →
      RecOK tr H (tr.state y i).fg.tree (i + 1) B.root ∧
        ∀ e, LockOK tr H (tr.state y i).fg.tree (i + 1) ⟨B.root, sp.slot (tr.time i), true, e⟩ :=
    fun e he => opt _ ⟨hpc, Or.inr (Or.inr ⟨e, he, rfl⟩)⟩
  have hpost := congrArg Prod.fst hstep
  have hem := congrArg Prod.snd hstep
  dsimp only at hpost hem
  rw [← hpost]
  generalize hA : (tr.state y i).ac = A at h hpost hem hps
  cases hcall : ℓ.call with
  | tick =>
    rw [hcall] at hem
    refine good_onTick hΦ hD y h (fun e he => emit e (hem ▸ he)) ?_
    intro ht hs0 hj C hC
    have hu : AC.UpdateAt tr.projAC y i (sp.slot (tr.time i) - 1) ℓ := by
      refine ⟨hpc, hcall, ?_, hps ▸ hj⟩
      change tr.time i = _
      conv_lhs => rw [ht]
      simp only [ACParams.ts]
      push_cast [Nat.cast_sub hs0]
      ring
    have hr : AC.ResultAt tr.projAC y i (sp.slot (tr.time i) - 1) C _ :=
      ⟨ℓ, hu, hps ▸ hC, rfl⟩
    have hCt : C ∈ ℓ.frame.tree := (AC.deepest_mem hC).1.1
    have hOb : OriginBefore tr H C (sp.slot (tr.time i) - 1) (i + 1) :=
      originBefore_iff.2 ⟨y, hy, i, Nat.lt_succ_self i, _, Or.inl hr⟩
    exact ⟨⟨C, hΦT hCt, rfl, Or.inr ⟨_, hOb⟩⟩, fun D hD hDC f e =>
      ⟨D, hΦT hD, rfl, C, hOb, hDC.mono (hΦT.trans hTU)⟩⟩
  | proposal => exact good_proposal h _
  | toFG => exact good_toFG h _
  | message m =>
    rw [hcall] at hem
    exact good_tryVote hΦ hD y (good_optimistic hΦ hD (good_admitVote h _ _)
      (opt _ ⟨hpc, Or.inl ⟨m, hcall, by rw [hps]; rfl⟩⟩))
      fun e he => emit e (hem ▸ he)
  | block B =>
    rw [hcall] at hem
    exact good_tryVote hΦ hD y (good_optimistic hΦ hD (good_blockReceipt h _ _)
      (opt _ ⟨hpc, Or.inr (Or.inl ⟨B, hcall, by rw [hps]; rfl⟩)⟩))
      fun e he => emit e (hem ▸ he)
  | restart =>
    obtain ⟨-, hl, hr, -⟩ := AC.restart_state sp _ y A ℓ.frame (tr.time i) hΦ
      (hrun.time_nonneg i)
    refine ⟨?_, ?_⟩
    · change RecOK _ _ _ _ (AC.acRestart sp y A ℓ.frame (tr.time i)).1.latestConfirmed
      rw [hr]
      exact h.1
    · change ∀ l ∈ (AC.acRestart sp y A ℓ.frame (tr.time i)).1.locks, _
      rw [hl]
      exact h.2

/-- An FG cut of an honest node leaves its AC state. -/
private theorem ac_of_fg {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ℓ : FGLabel sp.toParams (Payload sp.n)} (hc : tr.CallAt y i (.fg ℓ)) :
    (tr.post i).ac = (tr.state y i).ac := by
  have hlaw := hrun.cutLaw y hy i _ hc
  cases ℓ with
  | block B acc =>
    cases acc
    · rw [hlaw.2]
    · exact hlaw.2.2.1
  | attestation a => exact hlaw.2.1
  | attest C s =>
    cases s
    · rw [hlaw.2]
    · exact hlaw.2.2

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
      have h : Good R (fun _ => True) (tr.state y i).ac := ⟨Or.inl rfl, fun _ _ => trivial⟩
      have hD : Down ℓ.frame (fun _ => True) := fun _ _ _ _ _ _ _ _ _ _ _ => trivial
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
        apply (good_onTick hΦ hD y h (fun e he => emit e (hem ▸ he)) ?_).1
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
      | proposal => exact (good_proposal h _).1
      | toFG => exact (good_toFG h _).1
      | message m =>
        rw [hcall] at hem
        exact (good_tryVote hΦ hD y (good_optimistic hΦ hD (good_admitVote h _ _)
          (opt _ ⟨hpc, Or.inl ⟨m, hcall, by rw [hps]; rfl⟩⟩))
          (fun e he => emit e (hem ▸ he))).1
      | block B =>
        rw [hcall] at hem
        exact (good_tryVote hΦ hD y (good_optimistic hΦ hD (good_blockReceipt h _ _)
          (opt _ ⟨hpc, Or.inr (Or.inl ⟨B, hcall, by rw [hps]; rfl⟩)⟩))
          (fun e he => emit e (hem ▸ he))).1
      | restart =>
        change R (AC.acRestart sp y (tr.state y i).ac ℓ.frame (tr.time i)).1.latestConfirmed
        rw [(AC.restart_state sp _ y _ ℓ.frame (tr.time i) hΦ (hrun.time_nonneg i)).2.2.1]
        exact Or.inl rfl
  · rw [tr.state_succ_of_not fun c hc' => hc ⟨c, hc'⟩]
    exact Or.inl rfl

/-- The tree of an honest node only grows across a cut. -/
private theorem tree_succ {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n} (hy : y ∈ H) (i : Nat) :
    (tr.state y i).fg.tree ⊆ (tr.state y (i + 1)).fg.tree := by
  by_cases hc : ∃ c, tr.CallAt y i c
  · obtain ⟨c, hc⟩ := hc
    have hR := fg_reachable hrun.toLocalRun hy i
    have hlaw := hrun.cutLaw y hy i c hc
    rw [tr.state_succ_of_call hc]
    cases c with
    | ac ℓ => rw [hlaw.2.2.1]
    | fg ℓ =>
      cases ℓ with
      | block B acc =>
        cases acc
        · rw [hlaw.2]
        · rw [(Store.tree_grows _ _ _ _ hR).1 B _ hlaw.2.1]
          exact Set.subset_insert _ _
      | attestation a => rw [hlaw.1, (Store.tree_grows _ _ _ _ hR).2 a]
      | attest C s =>
        cases s
        · rw [hlaw.2]
        · rw [hlaw.2.1]
  · rw [tr.state_succ_of_not fun c hc' => hc ⟨c, hc'⟩]

/-- `Good` at every cut of an honest node: its record names a block of its tree that is genesis
or an origin, and each stored lock a block of its tree below an origin of its slot from an
earlier cut. -/
private theorem good_state {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {y : Fin sp.n}
    (hy : y ∈ H) (i : Nat) :
    Good (RecOK tr H (tr.state y i).fg.tree i) (LockOK tr H (tr.state y i).fg.tree i)
      (tr.state y i).ac := by
  induction i with
  | zero =>
    have h0 : tr.state y 0 = Node.initWith _ (ini y) := hrun.init y hy
    obtain ⟨m, hm⟩ := AC.voteStart_iff.1 (hrun.vstart y)
    obtain ⟨-, -, hg, -⟩ := Store.accepted_tree _ _ _ _ (fg_reachable hrun.toLocalRun hy 0)
    refine ⟨⟨_, hg, ?_, Or.inl rfl⟩, ?_⟩
    · rw [h0, hm]
      rfl
    · rw [h0, hm]
      exact fun l hl => absurd hl (Set.notMem_empty l)
  | succ i ih =>
    have ih' := good_mono ih (tree_succ hrun hy i) (Nat.le_succ i)
    by_cases hc : ∃ c, tr.CallAt y i c
    · obtain ⟨c, hc⟩ := hc
      rw [tr.state_succ_of_call hc] at ih' ⊢
      cases c with
      | ac ℓ =>
        have hfg := (hrun.cutLaw y hy i _ hc).2.2.1
        rw [hfg] at ih' ⊢
        exact good_acCall hrun hnc hy hc ih'
      | fg ℓ =>
        rw [ac_of_fg hrun hy hc]
        exact ih'
    · rw [tr.state_succ_of_not fun c hc' => hc ⟨c, hc'⟩] at ih' ⊢
      exact ih'

/-- With deep sources off, `ac_to_fg` returns one of its fast-lock candidates. -/
theorem toFG_candidate (hD : sp.deepDepth = none) {A : AC.ACState sp.n}
    {Φ : AC.Frm sp.n (List (FG.Att sp.n))} {t : Time} {C : AC.Blk sp.n (List (FG.Att sp.n))}
    (hΦ : FrameOK Φ) (h : (AC.acToFG sp A Φ t).2 = some C) :
    C ∈ AC.toFGCandidates sp A Φ t :=
  AC.toFG_candidate hΦ hD h

/-! ### The justified and finalized blocks of a chain have a quorum of attestations -/

/-- Some `q` validators each have an attestation on the chain naming `T`. -/
private def Quorum (gp : FG.FGParams) (c : List (FG.FGBlock gp.n)) (T : Nat) : Prop :=
  ∃ Q : Finset (Fin gp.n), gp.q ≤ Q.card ∧ ∀ v ∈ Q, ∃ a ∈ gp.chainAtts c, a.val = v ∧ a.T = T

/-- The justified and finalized roots of a chain state and its pending pairs are genesis or named
by a quorum of attestations on the chain; its progress bits by attestations on its entry. -/
private structure Named (gp : FG.FGParams) (c : List (FG.FGBlock gp.n))
    (σ : FG.ChainState gp.n) : Prop where
  prog : ∀ v ∈ σ.prog, ∃ a ∈ gp.chainAtts c, a.val = v ∧ a.T = σ.Th
  pending : ∀ p ∈ σ.pending, Quorum gp c p.2
  J : σ.J = gp.genesis ∨ Quorum gp c σ.J
  F : σ.F = gp.genesis ∨ Quorum gp c σ.F

private theorem named_step (gp : FG.FGParams) {c : List (FG.FGBlock gp.n)}
    {σ σ' : FG.ChainState gp.n} {B : FG.FGBlock gp.n} (hc : gp.chainState c = some σ)
    (hN : Named gp c σ) (h : gp.stateTransition σ B = some σ') : Named gp (c ++ [B]) σ' := by
  have hatts : gp.chainAtts (c ++ [B]) = gp.chainAtts c ++ B.atts := by
    simp [FG.FGParams.chainAtts]
  have liftA : ∀ {a}, a ∈ gp.chainAtts c → a ∈ gp.chainAtts (c ++ [B]) := fun h => by
    rw [hatts]; exact List.mem_append_left _ h
  have liftQ : ∀ {T}, Quorum gp c T → Quorum gp (c ++ [B]) T := fun ⟨Q, hQ, hv⟩ =>
    ⟨Q, hQ, fun v hv' => let ⟨a, ha, h1⟩ := hv v hv'; ⟨a, liftA ha, h1⟩⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, hts⟩ := FG.chain_invariants gp c σ hc
  obtain ⟨-, rfl⟩ := gp.stateTransition_eq_some.1 h
  have hsub := FG.ChainState.foldl_processAtt_target_subset { σ with s := B.slot } B.atts hts
  have hP := fun v => @Store.mem_foldl_prog _ { σ with s := B.slot } B.atts v
  obtain ⟨f, p, t, he⟩ := FG.ChainState.foldl_processAtt_eq { σ with s := B.slot } B.atts
  rw [he] at hsub hP ⊢
  dsimp only at hsub hP ⊢
  have hprog : ∀ v ∈ p, ∃ a ∈ gp.chainAtts (c ++ [B]), a.val = v ∧ a.T = σ.Th := by
    intro v hv
    rcases hP v hv with hv | ⟨a, ha, h1, h2⟩
    · obtain ⟨a, ha, h'⟩ := hN.prog v hv
      exact ⟨a, liftA ha, h'⟩
    · exact ⟨a, by rw [hatts]; exact List.mem_append_right _ ha, h1, h2⟩
  obtain ⟨F, hF, σ₁, rfl, hFc, hcase⟩ := gp.heightEvents_cases
    { σ with s := B.slot, L := B.root, fin := f, prog := p, target := t }
  have hpend : ∀ r ∈ σ.pending.filter (fun p => hF < p.1), Quorum gp (c ++ [B]) r.2 :=
    fun r hr => liftQ (hN.pending r (List.mem_of_mem_filter hr))
  have hF₁ : F = gp.genesis ∨ Quorum gp (c ++ [B]) F := by
    rcases hFc with ⟨rfl, -⟩ | ⟨hm, -⟩
    · exact hN.F.imp_right liftQ
    · exact Or.inr (liftQ (hN.pending _ hm))
  rcases hcase with ⟨hj, he'⟩ | ⟨-, -, he'⟩ | ⟨-, -, he'⟩ <;> rw [he']
  · have hQ : Quorum gp (c ++ [B]) σ.Th := ⟨t, hj.1, fun v hv => hprog v (hsub hv)⟩
    refine ⟨by simp [FG.ChainState.advance], fun r hr => ?_, Or.inr hQ, hF₁⟩
    simp only [FG.ChainState.advance] at hr
    rcases List.mem_append.1 (List.mem_of_mem_drop hr) with hr | hr
    · exact hpend r hr
    · rw [List.mem_singleton] at hr
      subst hr
      exact hQ
  · exact ⟨by simp [FG.ChainState.advance], hpend, hN.J.imp_right liftQ, hF₁⟩
  · exact ⟨hprog, hpend, hN.J.imp_right liftQ, hF₁⟩

private theorem named (gp : FG.FGParams) {c : List (FG.FGBlock gp.n)} {σ : FG.ChainState gp.n}
    (h : gp.chainState c = some σ) : Named gp c σ :=
  gp.chainState_induction (P := fun c σ => Named gp c σ)
    ⟨by simp [FG.ChainState.init], by simp [FG.ChainState.init], Or.inl rfl, Or.inl rfl⟩
    (fun _ _ _ _ hc hN hB => named_step gp hc hN hB) h

/-- In an honest store, `Σ.J` and `Σ.F` are genesis or named by a quorum of attestations that
blocks of the tree carry. -/
theorem cache_quorum {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) :
    ∀ X ∈ ({st.J, st.F} : Set (NodeBlock P ACP)), X.root = P.genesisRoot ∨
      ∃ Q : Finset (Fin P.n), P.fg.q ≤ Q.card ∧ ∀ v ∈ Q,
        ∃ Z ∈ st.tree, ∃ a ∈ Z.fgPayload, a.val = v ∧ a.T = X.root := by
  obtain ⟨-, -, -, ⟨BJ, hBJ, hJ, -⟩, -, -, BF, hBF, hF⟩ := Store.cache_invariants _ _ _ _ hr
  have key : ∀ B ∈ st.tree, ∀ T, ((st.σ B.root).J = T ∨ (st.σ B.root).F = T) →
      T = P.genesisRoot ∨ ∃ Q : Finset (Fin P.n), P.fg.q ≤ Q.card ∧ ∀ v ∈ Q,
        ∃ Z ∈ st.tree, ∃ a ∈ Z.fgPayload, a.val = v ∧ a.T = T := by
    intro B hB T hT
    obtain ⟨c, hc, -, -, hcs⟩ := Store.chain_state_of_chain _ _ _ _ hr B hB
    have hN := named P.fg hcs
    have lift : Quorum P.fg (c.map Block.fgView) T → ∃ Q : Finset (Fin P.n), P.fg.q ≤ Q.card ∧
        ∀ v ∈ Q, ∃ Z ∈ st.tree, ∃ a ∈ Z.fgPayload, a.val = v ∧ a.T = T := by
      rintro ⟨Q, hQ, hv⟩
      refine ⟨Q, hQ, fun v hv' => ?_⟩
      obtain ⟨a, ha, h1, h2⟩ := hv v hv'
      simp only [FG.FGParams.chainAtts, List.mem_flatMap] at ha
      obtain ⟨Z', hZ', ha⟩ := ha
      obtain ⟨Z, hZ, rfl⟩ := List.mem_map.1 hZ'
      exact ⟨Z, hc Z hZ, a, ha, h1, h2⟩
    rcases hT with rfl | rfl
    · exact hN.J.imp_right lift
    · exact hN.F.imp_right lift
  rintro X (rfl | rfl)
  · exact key BJ hBJ _ (Or.inl hJ)
  · exact key BF hBF _ (Or.inr hF)

/-- The record names a held genesis or an actual origin strictly before this cut. -/
theorem record_origin_before {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {y : Fin sp.n} (hy : y ∈ H) (i : Nat) :
    ∃ C ∈ (tr.state y i).fg.tree, C.root = (tr.state y i).ac.latestConfirmed ∧
      (C.root = sp.genesisRoot ∨ ∃ s, OriginBefore tr H C s i) :=
  (good_state hrun hnc hy i).1

/-- **The record names genesis or an origin**, a block of the node's tree. -/
theorem record_origin {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    {y : Fin sp.n} (hy : y ∈ H) (i : Nat) :
    ∃ C ∈ (tr.state y i).fg.tree, C.root = (tr.state y i).ac.latestConfirmed ∧
      (C.root = sp.genesisRoot ∨ ∃ s, Origin tr H C s) :=
  have ⟨C, hC, hCr, h⟩ := (good_state hrun hnc hy i).1
  ⟨C, hC, hCr, h.imp_right fun ⟨s, hs⟩ => ⟨s, hs.origin⟩⟩

/-- **Every stored lock sits below an origin of its slot** whose event precedes the cut, and names
a block of the node's tree. -/
theorem lock_origin {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    {y : Fin sp.n} (hy : y ∈ H) (i : Nat) :
    ∀ l ∈ (tr.state y i).ac.locks, ∃ L ∈ (tr.state y i).fg.tree, L.root = l.block ∧
      ∃ C, OriginBefore tr H C l.slot i ∧ Anc (tr.HonestBlocks H) L C :=
  (good_state hrun hnc hy i).2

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
