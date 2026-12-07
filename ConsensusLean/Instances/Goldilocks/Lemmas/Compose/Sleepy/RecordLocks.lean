module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Defs
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Goldilocks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.ConfirmationLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.WriteMode
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Locks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Restart
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Components
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Joint provenance of the AC record and locks

The cut induction uses the selected execution law and explicit frame geometry.
It needs no cache budget, sleepy invariant or arming conclusion.
-/

namespace Consensus.Goldilocks.Compose.RecordLocks

open AC (ACParams Vote Payload)

variable {sp : ACParams}

/-- The record satisfies `R` and every stored lock `G`. -/
def Good (R : Nat → Prop) (G : AC.Lock → Prop) (A : AC.ACState sp.n) : Prop :=
  R A.latestConfirmed ∧ ∀ l ∈ A.locks, G l

theorem good_iff {R : Nat → Prop} {G : AC.Lock → Prop} {A : AC.ACState sp.n} :
    Good R G A ↔ R A.latestConfirmed ∧ ∀ l ∈ A.locks, G l := by rfl

/-- `G` is closed under moving a lock back in the frame, keeping its slot. -/
def Down {FGP : Type} (Φ : AC.Frm sp.n FGP) (G : AC.Lock → Prop) : Prop :=
  ∀ l l' : AC.Lock, l'.slot = l.slot → ∀ B ∈ Φ.tree, B.root = l.block → ∀ B' ∈ Φ.tree,
    B'.root = l'.block → Φ.Anc B' B → G l → G l'

theorem down_iff {FGP : Type} {Φ : AC.Frm sp.n FGP} {G : AC.Lock → Prop} :
    Down Φ G ↔ ∀ l l' : AC.Lock, l'.slot = l.slot →
      ∀ B ∈ Φ.tree, B.root = l.block → ∀ B' ∈ Φ.tree,
        B'.root = l'.block → Φ.Anc B' B → G l → G l' := by rfl

section Handlers

variable {FGP : Type} {R : Nat → Prop} {G : AC.Lock → Prop} {Φ : AC.Frm sp.n FGP}

private theorem good_movesBack (hD : Down Φ G) {L L' : Set AC.Lock} (hm : AC.MovesBack sp Φ L L')
    (h : ∀ l ∈ L, G l) : ∀ l ∈ L', G l := by
  intro l' hl'
  obtain ⟨l, hl, hs, -, -, B, hB, hBr, B', hB', hB'r, hA⟩ := hm l' hl'
  exact down_iff.1 hD l l' hs B hB hBr B' hB' hB'r hA (h l hl)

private theorem good_addLocks (hΦ : FrameOK Φ) (hD : Down Φ G) {L : Set AC.Lock} {t : Time}
    {s : Nat} {N : Set (Nat × Bool × Nat)} (h : ∀ l ∈ L, G l)
    (hN : ∀ p ∈ N, G ⟨p.1, s, p.2.1, p.2.2⟩) :
    ∀ l ∈ AC.addLocks sp L Φ t s N, G l :=
  good_movesBack hD ((AC.locks_move_back sp FGP Φ L t hΦ).2.1 s N) (by
    rintro l (hl | ⟨p, hp, rfl⟩)
    exacts [h l hl, hN p hp])

theorem good_admitVote {A : AC.ACState sp.n} (h : Good R G A) (t : Time) (v : Vote sp.n) :
    Good R G (AC.admitVote sp A t v) := by
  rw [good_iff] at h ⊢
  refine ⟨?_, by rw [AC.admitVote_locks_eq]; exact h.2⟩
  have : (AC.admitVote sp A t v).latestConfirmed = A.latestConfirmed := by
    rw [AC.admitVote_state]
  rw [this]
  exact h.1

theorem good_blockReceipt {A : AC.ACState sp.n} (h : Good R G A) (t : Time)
    (B : AC.Blk sp.n FGP) : Good R G (AC.blockReceipt sp A t B) := h

theorem good_optimistic (hΦ : FrameOK Φ) (hD : Down Φ G) {A : AC.ACState sp.n}
    (h : Good R G A) {t : Time}
    (hnew : ∀ B, AC.optimisticSelect sp A Φ t = some B → R B.root ∧
      ∀ e, G ⟨B.root, sp.slot t, true, e⟩) :
    Good R G (AC.optimisticConfirmation sp A Φ t) := by
  rw [good_iff] at h ⊢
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

theorem good_tryVote (hΦ : FrameOK Φ) (hD : Down Φ G) (x : Fin sp.n)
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
    · exact good_iff.2 ⟨(good_iff.1 h).1,
        good_movesBack hD ((AC.locks_move_back sp FGP Φ A.locks t hΦ).2.2 _ _)
          (good_iff.1 h).2⟩
    · exact h
  have hA₂ : Good R G A₂ := hA₁
  split_ifs with h₁ h₂ h₃ <;> intro hnew
  · exact h
  · exact h
  · simp only [List.mem_singleton, forall_eq] at hnew
    simp only [A₃, h₃, ↓reduceIte]
    exact good_optimistic hΦ hD (good_admitVote hA₂ _ _) hnew
  · simpa only [A₃, h₃, Bool.false_eq_true, ↓reduceIte] using hA₂

private theorem good_updateConfirmation (hΦ : FrameOK Φ) (hD : Down Φ G)
    {A : AC.ACState sp.n} (h : Good R G A) {t : Time} {s : Nat}
    (hnew : ∀ C, AC.getConfirmation sp A Φ s = some C →
      R C.root ∧ ∀ D ∈ Φ.tree, Φ.Anc D C → ∀ f e, G ⟨D.root, s, f, e⟩) :
    Good R G (AC.updateConfirmation sp A Φ t s) := by
  rw [good_iff] at h ⊢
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

theorem good_onTick (hΦ : FrameOK Φ) (hD : Down Φ G) (x : Fin sp.n)
    {A : AC.ACState sp.n} (h : Good R G A) {t : Time}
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

theorem good_proposal {A : AC.ACState sp.n}
    (h : Good R G A) (t : Time) : Good R G (AC.acProposal sp A Φ t).1 := by
  simpa only [AC.acProposal_state] using h

theorem good_toFG {A : AC.ACState sp.n} (h : Good R G A) (t : Time) :
    Good R G (AC.acToFG sp A Φ t).1 := by
  simpa only [AC.acToFG_state] using h

end Handlers

variable {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}

/-- The record names genesis or an origin strictly before the current cut. -/
def RecOK (tr : GoldilocksTrace sp) (H : Set (Fin sp.n))
    (T : Set (AC.Blk sp.n (List (FG.Att sp.n)))) (i : Nat) (r : Nat) : Prop :=
  ∃ C ∈ T, C.root = r ∧ (C.root = sp.genesisRoot ∨ ∃ s, OriginBefore tr H C s i)

theorem recOK_iff {T : Set (AC.Blk sp.n (List (FG.Att sp.n)))} {i r : Nat} :
    RecOK tr H T i r ↔
      ∃ C ∈ T, C.root = r ∧ (C.root = sp.genesisRoot ∨ ∃ s, OriginBefore tr H C s i) := by rfl

/-- Each stored lock is below an origin of its slot strictly before the current cut. -/
def LockOK (tr : GoldilocksTrace sp) (H : Set (Fin sp.n))
    (T : Set (AC.Blk sp.n (List (FG.Att sp.n)))) (i : Nat) (l : AC.Lock) : Prop :=
  ∃ L ∈ T, L.root = l.block ∧ ∃ C, OriginBefore tr H C l.slot i ∧ Anc (tr.HonestBlocks H) L C

theorem lockOK_iff {T : Set (AC.Blk sp.n (List (FG.Att sp.n)))} {i : Nat} {l : AC.Lock} :
    LockOK tr H T i l ↔ ∃ L ∈ T, L.root = l.block ∧
      ∃ C, OriginBefore tr H C l.slot i ∧ Anc (tr.HonestBlocks H) L C := by rfl

private theorem good_mono {T T' : Set (AC.Blk sp.n (List (FG.Att sp.n)))} {i i' : Nat}
    {A : AC.ACState sp.n} (h : Good (RecOK tr H T i) (LockOK tr H T i) A) (hT : T ⊆ T')
    (hi : i ≤ i') : Good (RecOK tr H T' i') (LockOK tr H T' i') A := by
  rw [good_iff, recOK_iff] at h
  obtain ⟨⟨C, hC, h1, h2⟩, hl⟩ := h
  have hmono : ∀ {C s}, OriginBefore tr H C s i → OriginBefore tr H C s i' := fun hs => by
    obtain ⟨x, hx, k, hk, CV, hO⟩ := originBefore_iff.1 hs
    exact originBefore_iff.2 ⟨x, hx, k, hk.trans_le hi, CV, hO⟩
  refine good_iff.2 ⟨recOK_iff.2
    ⟨C, hT hC, h1, h2.imp_right fun ⟨s, hs⟩ => ⟨s, hmono hs⟩⟩, fun l hl' => ?_⟩
  obtain ⟨L, hL, hLr, C, hC, hLC⟩ := lockOK_iff.1 (hl l hl')
  exact lockOK_iff.2 ⟨L, hT hL, hLr, C, hmono hC, hLC⟩

private theorem down_lockOK {T : Set (AC.Blk sp.n (List (FG.Att sp.n)))}
    {Φ : AC.Frm sp.n (List (FG.Att sp.n))} (hU : Coherent (tr.HonestBlocks H))
    (hTU : T ⊆ tr.HonestBlocks H) (hΦT : Φ.tree ⊆ T) (i : Nat) : Down Φ (LockOK tr H T i) := by
  rw [down_iff]
  intro l l' hs B hB hBr B' hB' hB'r hA hl
  obtain ⟨L, hL, hLr, C, hC, hLC⟩ := lockOK_iff.1 hl
  obtain rfl : B = L := hU.1 (hTU (hΦT hB)) (hTU hL) (hBr.trans hLr.symm)
  exact lockOK_iff.2 ⟨B', hΦT hB', hB'r, C, hs ▸ hC, (hA.mono (hΦT.trans hTU)).trans hLC⟩

variable {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  {ownOrigin : Fin sp.n → Nat → (goldilocksNode sp).Blk → Prop}

private theorem good_acCall
    (hrun : GoldilocksRunWith law labels proposer dg H tr ini ownOrigin)
    (hU : Coherent (tr.HonestBlocks H)) {y : Fin sp.n} (hy : y ∈ H)
    {i : Nat} {ℓ : ACLabel (goldilocksNode sp)} (hc : tr.CallAt y i (.ac ℓ))
    (hΦ : FrameOK ℓ.frame)
    (h : Good (RecOK tr H (tr.state y i).fg.tree (i + 1))
      (LockOK tr H (tr.state y i).fg.tree (i + 1)) (tr.state y i).ac) :
    Good (RecOK tr H (tr.state y i).fg.tree (i + 1))
      (LockOK tr H (tr.state y i).fg.tree (i + 1)) (tr.post i).ac := by
  obtain ⟨hfr, hstep, -, -⟩ := hrun.cutLaw y hy i _ hc
  have hΦT : ℓ.frame.tree ⊆ (tr.state y i).fg.tree := by
    rw [hfr]
    exact fun X hX => hX.1
  have hTU : (tr.state y i).fg.tree ⊆ tr.HonestBlocks H := fun X hX => ⟨y, hy, i, hX⟩
  have hD := down_lockOK hU hTU hΦT (i + 1)
  have hpc : tr.projAC.CallAt y i ℓ := projAC_callAt.2 hc
  have hps : tr.projAC.state y i = (tr.state y i).ac :=
    projAC_stateWith hrun.toLocalRun hy i
  have opt : ∀ A₀, AC.OptimisticPoint tr.projAC y i ℓ A₀ → ∀ B,
      AC.optimisticSelect sp A₀ ℓ.frame (tr.time i) = some B →
      RecOK tr H (tr.state y i).fg.tree (i + 1) B.root ∧
        ∀ e, LockOK tr H (tr.state y i).fg.tree (i + 1) ⟨B.root, sp.slot (tr.time i), true, e⟩ := by
    intro A₀ hpt B hsel
    have hB : B ∈ ℓ.frame.tree := AC.optimisticSelect_mem_tree hsel
    have hO : AC.OptimisticLockAt tr.projAC y i (sp.slot (tr.time i)) B _ :=
      ⟨ℓ, A₀, hpt, rfl, hsel, rfl⟩
    have hOb : OriginBefore tr H B (sp.slot (tr.time i)) (i + 1) :=
      originBefore_iff.2 ⟨y, hy, i, Nat.lt_succ_self i, _, Or.inr hO⟩
    exact ⟨recOK_iff.2 ⟨B, hΦT hB, rfl, Or.inr ⟨_, hOb⟩⟩,
      fun _ => lockOK_iff.2 ⟨B, hΦT hB, rfl, B, hOb, Relation.ReflTransGen.refl⟩⟩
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
    exact ⟨recOK_iff.2 ⟨C, hΦT hCt, rfl, Or.inr ⟨_, hOb⟩⟩,
      fun D hD hDC f e => lockOK_iff.2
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
    rw [good_iff] at h ⊢
    refine ⟨?_, ?_⟩
    · change RecOK _ _ _ _ (AC.acRestart sp y A ℓ.frame (tr.time i)).1.latestConfirmed
      rw [hr]
      exact h.1
    · change ∀ l ∈ (AC.acRestart sp y A ℓ.frame (tr.time i)).1.locks, _
      rw [hl]
      exact h.2

/-- FG calls preserve the AC component for every selected block handler. -/
theorem ac_of_fg (hrun : GoldilocksRunWith law labels proposer dg H tr ini ownOrigin)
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

/-- One shared cut induction produces the record and lock provenance together.
Only frames before `bound` and genesis at initialization are required. -/
theorem good_state (hrun : GoldilocksRunWith law labels proposer dg H tr ini ownOrigin)
    (hU : Coherent (tr.HonestBlocks H)) {bound : Nat}
    (hframe : ∀ y ∈ H, ∀ k < bound, FrameOK (Node.frame (tr.state y k)))
    (hgen : ∀ y ∈ H,
      sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload ∈ (tr.state y 0).fg.tree)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat} (hi : i ≤ bound) :
    Good (RecOK tr H (tr.state y i).fg.tree i) (LockOK tr H (tr.state y i).fg.tree i)
      (tr.state y i).ac := by
  induction i with
  | zero =>
    have h0 : tr.state y 0 = Node.initWith _ (ini y) := hrun.init y hy
    obtain ⟨m, hm⟩ := AC.voteStart_iff.1 (hrun.vstart y)
    refine good_iff.2 ⟨recOK_iff.2 ⟨_, hgen y hy, ?_, Or.inl rfl⟩, ?_⟩
    · rw [h0, hm]
      rfl
    · rw [h0, hm]
      exact fun l hl => absurd hl (Set.notMem_empty l)
  | succ i ih =>
    have ih' := good_mono (ih (by omega))
      (tree_monoWith hrun.toLocalRun hy (Nat.le_succ i)) (Nat.le_succ i)
    by_cases hc : ∃ c, tr.CallAt y i c
    · obtain ⟨c, hc⟩ := hc
      rw [tr.state_succ_of_call hc] at ih' ⊢
      cases c with
      | ac ℓ =>
        have hfg := (hrun.cutLaw y hy i _ hc).2.2.1
        rw [hfg] at ih' ⊢
        exact good_acCall hrun hU hy hc
          ((hrun.cutLaw y hy i _ hc).1 ▸ hframe y hy i (by omega)) ih'
      | fg ℓ =>
        rw [ac_of_fg hrun hy hc]
        exact ih'
    · rw [tr.state_succ_of_not fun c hc' => hc ⟨c, hc'⟩] at ih' ⊢
      exact ih'

end Consensus.Goldilocks.Compose.RecordLocks
end
