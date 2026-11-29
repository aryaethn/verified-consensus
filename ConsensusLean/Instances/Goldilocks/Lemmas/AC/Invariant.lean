module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Views
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Locks
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Restart
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.RelTrace
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.ToFG.Stable
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation.Stable
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Vote.Specific
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Vote.Stable

public section

/-! # Goldilocks AC: the reachable-state invariant (A0.1: pools and block stamps)

By induction over `ReachableAt`: the pools hold votes of their slot, at most two per validator
(`pool_cap`), and block stamps do not decrease along parent edges of the tree (`stamp_parent`);
and how each call writes the block stamps (`step_blockStamp_eq`). The other reachable-state
statements are in `PoolFacts`, `Resolution` and `LockStore`. -/

namespace Consensus.Goldilocks.AC

variable {wm : AC.WriteMode}

variable (sp : ACParams)

/-! ### Pools and block stamps

Only `admitVote` changes a pool and only the receipt of a block changes a block stamp; a restart
empties the pools and stamps every block of the tree other than genesis with its time. -/

section Fields

variable {sp} {FGP : Type}

private theorem updateLatestConfirmed_fields (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (C : Blk sp.n FGP) : (updateLatestConfirmed sp A Φ C).pool = A.pool ∧
      (updateLatestConfirmed sp A Φ C).blockStamp = A.blockStamp := by
  rw [updateLatestConfirmed_state]
  exact ⟨rfl, rfl⟩

private theorem optimistic_fields (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    (optimisticConfirmation sp A Φ t).pool = A.pool ∧
      (optimisticConfirmation sp A Φ t).blockStamp = A.blockStamp := by
  unfold optimisticConfirmation
  split
  · exact ⟨rfl, rfl⟩
  · exact updateLatestConfirmed_fields _ _ _

private theorem updateConfirmation_fields (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time)
    (s : Nat) : (updateConfirmationM sp wm A Φ t s).pool = A.pool ∧
      (updateConfirmationM sp wm A Φ t s).blockStamp = A.blockStamp := by
  rw [updateConfirmationM_field ACState.pool (fun _ _ => rfl),
    updateConfirmationM_field ACState.blockStamp (fun _ _ => rfl), updateConfirmation_state]
  exact ⟨rfl, rfl⟩

theorem admitVote_blockStamp (A : ACState sp.n) (t : Time) (v : Vote sp.n) :
    (admitVote sp A t v).blockStamp = A.blockStamp := by
  rw [admitVote_state]

/-- The pool invariant of A0.1: the slot-`σ` pool holds slot-`σ` votes, at most two distinct
ones per validator. -/
private def PoolOK (p : Nat → List (Vote sp.n)) : Prop :=
  ∀ σ, (∀ x ∈ p σ, x.slot = σ) ∧
    ∀ i : Fin sp.n, ((p σ).filter (fun x => x.val = i)).dedup.length ≤ 2

private theorem admitVote_poolOK {A : ACState sp.n} (h : PoolOK A.pool) (t : Time)
    (v : Vote sp.n) : PoolOK (admitVote sp A t v).pool := by
  rw [admitVote_eq]
  split_ifs with h₁ h₂
  · exact h
  · exact h
  · intro σ
    simp only [Function.update_apply]
    split_ifs with hσ
    · subst hσ
      refine ⟨fun x hx => ?_, fun i => ?_⟩
      · rcases List.mem_append.mp hx with hx | hx
        · exact (h _).1 x hx
        · rw [List.mem_singleton.mp hx]
      · rw [← List.card_toFinset, List.filter_append, List.toFinset_append]
        by_cases hi : v.val = i
        · have h₃ := Nat.lt_of_not_le h₂
          rw [← List.card_toFinset] at h₃
          simp only [List.filter_singleton, hi, decide_true, Bool.cond_true, List.toFinset_cons,
            List.toFinset_nil, insert_empty_eq]
          refine (Finset.card_union_le _ _).trans ?_
          subst hi
          simp only [Finset.card_singleton]
          omega
        · simp only [List.filter_singleton, hi, decide_false, Bool.cond_false, List.toFinset_nil,
            Finset.union_empty, List.card_toFinset]
          exact (h _).2 i
    · exact h σ


private theorem tryVote_fields (self : Fin sp.n) (L : Set Lock) (A : ACState sp.n)
    (Φ : Frm sp.n FGP) (t : Time) :
    (PoolOK A.pool → PoolOK (tryVoteWithM sp wm self L A Φ t).1.pool) ∧
      (tryVoteWithM sp wm self L A Φ t).1.blockStamp = A.blockStamp := by
  unfold tryVoteWithM tryVoteWith
  dsimp only
  split_ifs
  · exact ⟨id, rfl⟩
  · exact ⟨id, rfl⟩
  all_goals try exact ⟨id, rfl⟩
  all_goals
    rw [(optimistic_fields _ _ _).1, (optimistic_fields _ _ _).2]
    rw [admitVote_blockStamp]
    exact ⟨fun h => admitVote_poolOK (by exact h) _ _, rfl⟩

private theorem blockReceipt_fields (A : ACState sp.n) (t : Time) (B : Blk sp.n FGP) :
    (PoolOK A.pool → PoolOK (blockReceipt sp A t B).pool) ∧
      (blockReceipt sp A t B).blockStamp = Function.update A.blockStamp B.root (ETime.of t) :=
  ⟨id, rfl⟩

private theorem acOnBlockWith_fields (self : Fin sp.n) (L : Set Lock) (A : ACState sp.n)
    (Φ : Frm sp.n FGP) (t : Time) (B : Blk sp.n FGP) :
    (PoolOK A.pool → PoolOK (acOnBlockWithM sp wm self L A Φ t B).1.pool) ∧
      (acOnBlockWithM sp wm self L A Φ t B).1.blockStamp =
        Function.update A.blockStamp B.root (ETime.of t) := by
  unfold acOnBlockWithM acOnBlockWith
  have hv := tryVote_fields (wm := wm) self L
    (optimisticConfirmation sp (blockReceipt sp A t B) Φ t) Φ t
  rw [hv.2, (optimistic_fields _ _ _).2, (blockReceipt_fields _ _ _).2]
  refine ⟨fun h => hv.1 ?_, rfl⟩
  rw [(optimistic_fields _ _ _).1]
  exact (blockReceipt_fields _ _ _).1 h

private theorem acOnTick_fields (self : Fin sp.n) (L : Set Lock) (A : ACState sp.n)
    (Φ : Frm sp.n FGP) (t : Time) :
    (PoolOK A.pool → PoolOK (acOnTickWithM sp wm self L A Φ t).1.pool) ∧
      (acOnTickWithM sp wm self L A Φ t).1.blockStamp = A.blockStamp := by
  unfold acOnTickWithM
  dsimp only
  split_ifs
  all_goals
    try rw [(updateConfirmation_fields _ _ _ _).1, (updateConfirmation_fields _ _ _ _).2]
  all_goals first | exact ⟨id, rfl⟩ | exact tryVote_fields (wm := wm) _ _ _ _ _


private theorem acToFG_fields (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    (PoolOK A.pool → PoolOK (acToFG sp A Φ t).1.pool) ∧
      (acToFG sp A Φ t).1.blockStamp = A.blockStamp := by
  rw [acToFG_state]
  exact ⟨id, rfl⟩

private theorem acOnMessage_fields (self : Fin sp.n) (L : Set Lock) (A : ACState sp.n)
    (Φ : Frm sp.n FGP) (t : Time) (v : Vote sp.n) :
    (PoolOK A.pool → PoolOK (acOnMessageWithM sp wm self L A Φ t v).1.pool) ∧
      (acOnMessageWithM sp wm self L A Φ t v).1.blockStamp = A.blockStamp := by
  unfold acOnMessageWithM acOnMessageWith
  have hv := tryVote_fields (wm := wm) self L
    (optimisticConfirmation sp (admitVote sp A t v) Φ t) Φ t
  rw [hv.2, (optimistic_fields _ _ _).2, admitVote_blockStamp]
  refine ⟨fun h => hv.1 ?_, rfl⟩
  rw [(optimistic_fields _ _ _).1]
  exact admitVote_poolOK h _ _

/-- Message and block receipt preserve the slot of every pooled vote. -/
theorem receipt_pool_slot (A : ACState sp.n) (t : Time)
    (h : ∀ σ, (∀ m ∈ A.pool σ, m.slot = σ) ∧
      ∀ x : Fin sp.n, ((A.pool σ).filter (fun m => m.val = x)).dedup.length ≤ 2) :
    (∀ v σ m, m ∈ (admitVote sp A t v).pool σ → m.slot = σ) ∧
      (∀ (B : Blk sp.n FGP) σ m, m ∈ (blockReceipt sp A t B).pool σ → m.slot = σ) := by
  exact ⟨fun v σ => (admitVote_poolOK h t v σ).1,
    fun B σ => ((blockReceipt_fields A t B).1 h σ).1⟩

/-- A restart establishes the pool invariant with empty pools. -/
private theorem acRestart_poolOK (self : Fin sp.n) (A : ACState sp.n)
    (Φ : Frm sp.n FGP) (t : Time) : PoolOK (acRestart sp self A Φ t).1.pool := by
  exact fun σ => ⟨fun _ hx => False.elim (List.not_mem_nil hx),
    fun _ => by simp [acRestart, ACState.initial]⟩

/-- `step_pool_cap` with the locks after the unlock given. -/
theorem stepWith_pool_cap (self : Fin sp.n) (L : Set Lock)
    (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) (c : (goldilocksAC sp FGP).Call)
    (h : ∀ σ, (∀ m ∈ A.pool σ, m.slot = σ) ∧
      ∀ x : Fin sp.n, ((A.pool σ).filter (fun m => m.val = x)).dedup.length ≤ 2) :
    ∀ σ, (∀ m ∈ (stepWithM sp wm self L A Φ t c).1.pool σ, m.slot = σ) ∧
      ∀ x : Fin sp.n, (((stepWithM sp wm self L A Φ t c).1.pool σ).filter
        (fun m => m.val = x)).dedup.length ≤ 2 := by
  cases c with
  | tick => exact (acOnTick_fields self L A Φ t).1 h
  | proposal => exact h
  | toFG => exact (acToFG_fields A Φ t).1 h
  | message m => exact (acOnMessage_fields (wm := wm) self L A Φ t m).1 h
  | block B => exact (acOnBlockWith_fields (wm := wm) self L A Φ t B).1 h
  | restart => exact acRestart_poolOK self A Φ t

/-- Pool form and capacity are preserved locally, independently of frame coherence.
A restart establishes them from its empty pools. -/
theorem step_pool_cap (self : Fin sp.n) (A : ACState sp.n)
    (Φ : Frm sp.n FGP) (t : Time) (c : (goldilocksAC sp FGP).Call)
    (h : ∀ σ, (∀ m ∈ A.pool σ, m.slot = σ) ∧
      ∀ x : Fin sp.n, ((A.pool σ).filter (fun m => m.val = x)).dedup.length ≤ 2) :
    ∀ σ, (∀ m ∈ ((goldilocksAC sp FGP).step self A Φ t c).1.pool σ, m.slot = σ) ∧
      ∀ x : Fin sp.n, ((((goldilocksAC sp FGP).step self A Φ t c).1.pool σ).filter
        (fun m => m.val = x)).dedup.length ≤ 2 := by
  rw [step_eq_stepWith, ← stepWithM_parent]
  exact stepWith_pool_cap self _ A Φ t c h

/-- At restart, only genesis receives the bottom stamp among the blocks of the tree. -/
private theorem acRestart_blockStamp_of_mem (self : Fin sp.n)
    (A : ACState sp.n) {Φ : Frm sp.n FGP} {t : Time} (hΦ : FrameOK Φ) (ht : 0 ≤ t)
    {X : Blk sp.n FGP} (hX : X ∈ Φ.tree) :
    (acRestart sp self A Φ t).1.blockStamp X.root =
      if X.root = sp.genesisRoot then ⊥ else ETime.of t := by
  simp only [acRestart_eq_stamp sp self A Φ t hΦ ht, restartStamp_eq,
    show InTree Φ X.root from ⟨X, hX, rfl⟩, ite_true]

/-- `step_blockStamp_eq` with the locks after the unlock given. -/
theorem stepWith_blockStamp_eq (self : Fin sp.n) (L : Set Lock)
    (A : ACState sp.n)
    {Φ : Frm sp.n FGP} {t : Time} (hΦ : FrameOK Φ) (ht : 0 ≤ t)
    (c : (goldilocksAC sp FGP).Call) :
    (∀ B, c = .block B → (stepWithM sp wm self L A Φ t c).1.blockStamp =
        Function.update A.blockStamp B.root (ETime.of t)) ∧
      (c = .restart → ∀ X ∈ Φ.tree, (stepWithM sp wm self L A Φ t c).1.blockStamp
        X.root = if X.root = sp.genesisRoot then ⊥ else ETime.of t) ∧
      ((∀ B, c ≠ .block B) → c ≠ .restart →
        (stepWithM sp wm self L A Φ t c).1.blockStamp = A.blockStamp) := by
  cases c with
  | block B =>
    refine ⟨fun B' hB => ?_, fun h => absurd h (by simp), fun h => absurd rfl (h B)⟩
    cases hB
    exact (acOnBlockWith_fields (wm := wm) _ _ _ _ _ _).2
  | restart =>
    exact ⟨fun B h => absurd h (by simp), fun _ _ hX => acRestart_blockStamp_of_mem self A hΦ ht hX,
      fun _ h => absurd rfl h⟩
  | tick => exact ⟨fun B h => absurd h (by simp), fun h => absurd h (by simp),
      fun _ _ => (acOnTick_fields _ _ _ _ _).2⟩
  | proposal => exact ⟨fun B h => absurd h (by simp), fun h => absurd h (by simp),
      fun _ _ => rfl⟩
  | toFG => exact ⟨fun B h => absurd h (by simp), fun h => absurd h (by simp),
      fun _ _ => (acToFG_fields _ _ _).2⟩
  | message m => exact ⟨fun B h => absurd h (by simp), fun h => absurd h (by simp),
      fun _ _ => (acOnMessage_fields (wm := wm) _ _ _ _ _ _).2⟩

/-- **How one lawful call writes the block stamps.** `ac_on_block(B)` at `t` stamps `B.root`
with `t`; a restart at `t ≥ 0` with a well-formed frame stamps every block of the tree with `t`,
genesis with `−∞`; every other call keeps the stamps. -/
theorem step_blockStamp_eq (self : Fin sp.n) (A : ACState sp.n)
    {Φ : Frm sp.n FGP} {t : Time} (hΦ : FrameOK Φ) (ht : 0 ≤ t)
    (c : (goldilocksAC sp FGP).Call) :
    (∀ B, c = .block B → ((goldilocksAC sp FGP).step self A Φ t c).1.blockStamp =
        Function.update A.blockStamp B.root (ETime.of t)) ∧
      (c = .restart → ∀ X ∈ Φ.tree, ((goldilocksAC sp FGP).step self A Φ t c).1.blockStamp
        X.root = if X.root = sp.genesisRoot then ⊥ else ETime.of t) ∧
      ((∀ B, c ≠ .block B) → c ≠ .restart →
        ((goldilocksAC sp FGP).step self A Φ t c).1.blockStamp = A.blockStamp) := by
  rw [step_eq_stepWith, ← stepWithM_parent]
  exact stepWith_blockStamp_eq self _ A hΦ ht c

end Fields

private theorem ETime.of_le_of {t t' : Time} (h : t ≤ t') : ETime.of t ≤ ETime.of t' :=
  WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr h)

/-- The invariant of a reachable state `A` with frame `Φ` and last time `t₀` inside `U`: the
frame is in `U`, `U` holds genesis, `t₀ ≥ 0`, the pools are well formed, and the stamps of the
tree are at most `t₀` and do not decrease along parent edges. -/
private structure Inv {FGP : Type} (U : Set (Blk sp.n FGP))
    (A : ACState sp.n) (Φ : Frm sp.n FGP) (t₀ : Time) : Prop where
  frame : (goldilocksAC sp FGP).FrameIn U Φ
  genesis : ∃ G ∈ U, G.root = sp.genesisRoot ∧ G.parent = none
  time : 0 ≤ t₀
  pool : PoolOK A.pool
  stamp_le : ∀ X ∈ Φ.tree, A.blockStamp X.root ≤ ETime.of t₀
  stamp_parent : ∀ B ∈ Φ.tree, ∀ Pa ∈ Φ.tree, B.parent = some Pa.root →
    A.blockStamp Pa.root ≤ A.blockStamp B.root

/-- A call other than `ac_on_block` and the restart keeps the stamps and the frame. -/
private theorem Inv.of_stamps {FGP : Type} {U : Set (Blk sp.n FGP)}
    {A A' : ACState sp.n} {Φ : Frm sp.n FGP} {t₀ t : Time} (h : Inv sp U A Φ t₀)
    (ht : t₀ ≤ t) (hp : PoolOK A'.pool) (hs : A'.blockStamp = A.blockStamp) :
    Inv sp U A' Φ t :=
  ⟨h.frame, h.genesis, h.time.trans ht, hp,
    fun X hX => hs ▸ (h.stamp_le X hX).trans (ETime.of_le_of ht), hs ▸ h.stamp_parent⟩

private theorem Inv.block {FGP : Type} {U : Set (Blk sp.n FGP)}
    (hU : Coherent U) {self : Fin sp.n} {A : ACState sp.n} {Φ Φ' : Frm sp.n FGP} {t₀ t : Time}
    {B : Blk sp.n FGP} (h : Inv sp U A Φ t₀) (ht : t₀ ≤ t)
    (hc : (goldilocksAC sp FGP).CallOK U Φ t (.block B) Φ') (L : Set Lock) :
    Inv sp U (acOnBlockWithM sp wm self L A Φ' t B).1 Φ' t := by
  obtain ⟨⟨hΦ', hΦ'U⟩, hst, -, -⟩ := hc
  obtain ⟨hp, hs⟩ := acOnBlockWith_fields (wm := wm) self L A Φ' t B
  have hB : B ∈ Φ'.tree := by
    rw [hst.tree_eq]
    exact ⟨Set.mem_insert _ _, hst.F'_anc_B⟩
  have hold : ∀ X ∈ Φ'.tree, X ≠ B → X ∈ Φ.tree ∧
      (acOnBlockWithM sp wm self L A Φ' t B).1.blockStamp X.root = A.blockStamp X.root := by
    intro X hX hXB
    have hX' := hX
    rw [hst.tree_eq] at hX'
    refine ⟨(Set.mem_insert_iff.mp hX'.1).resolve_left hXB, ?_⟩
    rw [hs, Function.update_of_ne fun hr => hXB (hΦ'.coherent.1 hX hB hr)]
  have hBt : (acOnBlockWithM sp wm self L A Φ' t B).1.blockStamp B.root = ETime.of t := by
    rw [hs, Function.update_self]
  refine ⟨⟨hΦ', hΦ'U⟩, h.genesis, h.time.trans ht, hp h.pool, fun X hX => ?_,
    fun C hC Pa hPa hCPa => ?_⟩
  · by_cases hXB : X = B
    · rw [hXB, hBt]
    · rw [(hold X hX hXB).2]
      exact (h.stamp_le X (hold X hX hXB).1).trans (ETime.of_le_of ht)
  by_cases hCB : C = B
  · subst hCB
    by_cases hPaB : Pa = C
    · rw [hPaB]
    · rw [hBt, (hold Pa hPa hPaB).2]
      exact (h.stamp_le Pa (hold Pa hPa hPaB).1).trans (ETime.of_le_of ht)
  by_cases hPaB : Pa = B
  · -- `C` is a block of the old tree whose parent `B` is new: impossible.
    subst hPaB
    exfalso
    have hC' := (hold C hC hCB).1
    obtain ⟨hΦ, hΦU⟩ := h.frame
    have hins : insert Pa Φ.tree ⊆ U := Set.insert_subset (hΦ'U hB) hΦU
    rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 (hΦ.rooted.2 C hC') with
      hCF | ⟨p, -, hp⟩
    · subst hCF
      have h₁ : Goldilocks.Anc (insert Pa Φ.tree) Pa Φ.F :=
        Relation.ReflTransGen.single ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _ hC', hCPa⟩
      have h₂ := Anc.antisymm hU (Goldilocks.Anc.mono hins h₁)
        (Goldilocks.Anc.mono hins (hst.F_anc_F'.trans hst.F'_anc_B))
      exact hst.new (h₂ ▸ hC')
    · have : p = Pa := hU.1 (hΦU hp.1) (hΦ'U hB) (Option.some.inj (hp.2.2.symm.trans hCPa))
      exact hst.new (this ▸ hp.1)
  rw [(hold C hC hCB).2, (hold Pa hPa hPaB).2]
  exact h.stamp_parent C (hold C hC hCB).1 Pa (hold Pa hPa hPaB).1 hCPa

private theorem Inv.restart {FGP : Type} {U : Set (Blk sp.n FGP)}
    (hU : Coherent U) {self : Fin sp.n} {A : ACState sp.n} {Φ Φ' : Frm sp.n FGP} {t₀ t : Time}
    (h : Inv sp U A Φ t₀) (ht : t₀ ≤ t)
    (hc : (goldilocksAC sp FGP).CallOK U Φ t .restart Φ') :
    Inv sp U (acRestart sp self A Φ' t).1 Φ' t := by
  obtain ⟨⟨hΦ', hΦ'U⟩, rfl⟩ := hc
  have ht' := h.time.trans ht
  have hle : ∀ X ∈ Φ'.tree, (acRestart sp self A Φ' t).1.blockStamp X.root ≤ ETime.of t := by
    intro X hX
    rw [acRestart_blockStamp_of_mem self A hΦ' ht' hX]
    split <;> first | exact bot_le | exact le_rfl
  refine ⟨⟨hΦ', hΦ'U⟩, h.genesis, ht', acRestart_poolOK self A Φ' t, hle,
    fun C hC Pa hPa hCPa => ?_⟩
  obtain ⟨G, hG, hGr, hGp⟩ := h.genesis
  have hg : C.root ≠ sp.genesisRoot := by
    intro hCg
    have : C = G := hU.1 (hΦ'U hC) hG (hCg.trans hGr.symm)
    rw [this, hGp] at hCPa
    cases hCPa
  simpa only [acRestart_blockStamp_of_mem self A hΦ' ht' hC, hg, ite_false] using hle Pa hPa

/-- Every state reachable with the unlock given from a start up to the vote permission satisfies
the invariant. -/
private theorem inv_of_reachableU {FGP : Type} {self : Fin sp.n}
    {U : Set (Blk sp.n FGP)} (hU : Coherent U) {s₀ A : ACState sp.n} {Φ : Frm sp.n FGP}
    {t₀ : Time} (h₀ : VoteStart sp.genesisRoot s₀)
    (h : ReachableAtUFrom wm s₀ self U A Φ t₀) :
    Inv sp U A Φ t₀ := by
  induction h with
  | init Φ hi hf =>
    obtain ⟨m, rfl⟩ := voteStart_iff.1 h₀
    obtain ⟨htree, hroot, -, hpar, -⟩ := hi
    have hF : ∀ X ∈ Φ.tree, X = Φ.F := fun X hX => by rw [htree] at hX; exact hX
    refine ⟨hf, ⟨Φ.F, hf.2 (htree ▸ rfl), hroot, hpar⟩, le_rfl,
      fun σ => ⟨fun x hx => by simp [ACState.initial] at hx, fun i => by simp [ACState.initial]⟩,
      fun X hX => ?_, fun C hC Pa hPa _ => by rw [hF C hC, hF Pa hPa]⟩
    simp only [ACState.initial, hF X hX, hroot, ite_true]
    exact bot_le
  | step c L _ ht hc _ ih =>
    cases c with
    | tick =>
      obtain ⟨-, rfl⟩ := hc
      exact ih.of_stamps sp ht ((acOnTick_fields _ L _ _ _).1 ih.pool)
        (acOnTick_fields _ L _ _ _).2
    | proposal =>
      obtain ⟨-, rfl⟩ := hc
      exact ih.of_stamps sp ht ih.pool rfl
    | toFG =>
      obtain ⟨-, rfl⟩ := hc
      exact ih.of_stamps sp ht ((acToFG_fields _ _ _).1 ih.pool) (acToFG_fields _ _ _).2
    | message m =>
      obtain ⟨-, rfl, -⟩ := hc
      exact ih.of_stamps sp ht ((acOnMessage_fields (wm := wm) _ L _ _ _ _).1 ih.pool)
        (acOnMessage_fields (wm := wm) _ L _ _ _ _).2
    | block B => exact ih.block (wm := wm) sp hU ht hc L
    | restart => exact ih.restart sp hU ht hc

/-- **A0.1, pool capacity.** -/
theorem pool_cap : PoolCap sp :=
  fun _ _ _ hU _ _ _ h => (inv_of_reachableU sp hU (voteStart_initial _) h.toU).pool

/-- **A0.1, pool capacity**, at the states reachable with the unlock given from a start up to
the vote permission. -/
theorem pool_capU (FGP : Type) (self : Fin sp.n)
    (U : Set (Blk sp.n FGP)) (hU : Coherent U) {s₀ : ACState sp.n}
    (h₀ : VoteStart sp.genesisRoot s₀) (A : ACState sp.n) (Φ : Frm sp.n FGP) (t₀ : Time)
    (h : ReachableAtUFrom wm s₀ self U A Φ t₀) :
    ∀ σ, (∀ x ∈ A.pool σ, x.slot = σ) ∧
      ∀ i : Fin sp.n, ((A.pool σ).filter (fun x => x.val = i)).dedup.length ≤ 2 :=
  (inv_of_reachableU sp hU h₀ h).pool

/-- At a reachable state, every block of the frame tree has a stamp at or before the time of the
last call (finite, or `−∞` for genesis). -/
theorem tree_blockStamp_le {FGP : Type} {self : Fin sp.n}
    {U : Set (Blk sp.n FGP)} (hU : Coherent U) {A : ACState sp.n} {Φ : Frm sp.n FGP} {t₀ : Time}
    (h : (goldilocksAC sp FGP).ReachableAt self U A Φ t₀) :
    ∀ X ∈ Φ.tree, A.blockStamp X.root ≤ ETime.of t₀ :=
  (inv_of_reachableU sp hU (voteStart_initial _) h.toU).stamp_le

/-- **A0.1, stamps along parent edges.** -/
theorem stamp_parent : StampParent sp :=
  fun _ _ _ hU _ _ _ h => (inv_of_reachableU sp hU (voteStart_initial _) h.toU).stamp_parent

/-- **A0.1, stamps along parent edges**, at the states reachable with the unlock given from a
start up to the vote permission. -/
theorem stamp_parentU (FGP : Type) (self : Fin sp.n)
    (U : Set (Blk sp.n FGP)) (hU : Coherent U) {s₀ : ACState sp.n}
    (h₀ : VoteStart sp.genesisRoot s₀) (A : ACState sp.n) (Φ : Frm sp.n FGP) (t₀ : Time)
    (h : ReachableAtUFrom wm s₀ self U A Φ t₀) :
    ∀ B ∈ Φ.tree, ∀ Pa ∈ Φ.tree, B.parent = some Pa.root →
      A.blockStamp Pa.root ≤ A.blockStamp B.root :=
  (inv_of_reachableU sp hU h₀ h).stamp_parent

end Consensus.Goldilocks.AC

end
