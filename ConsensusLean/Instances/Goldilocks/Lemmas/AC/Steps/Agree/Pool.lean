module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation.Stable
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Vote.Specific
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Emission
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.AC.Family.Service
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.ToFG.Stable
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolFacts
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVotes

public section

/-! # Goldilocks AC: where the votes of an honest node's pools come from

Between restarts an honest node's pools only grow, and a vote's stamp is written once, when the
node admits it (`SendOrAdmit`), with the time of the admission, of a slot at most the slot of that
time. A vote that a restart put in the pools is a vote of a block of the restart's frame. A1.1
reads this to forward a voter's early votes to the proposer under `Sync`. -/

namespace Consensus.Goldilocks.AC

variable {wm : AC.WriteMode}

variable {FGP : Type} {sp : ACParams}
  {ini : Fin sp.n → ACState sp.n}

/-! ## The pools across one AC function -/

/-- From `A` to `A'` at `t`, the pools grow, a held vote keeps its stamp, and a new vote is
stamped `t` and is of a slot at most `slot(t)`. -/
private def Grow (t : Time) (A A' : ACState sp.n) : Prop :=
  (∀ σ, A.pool σ ⊆ A'.pool σ) ∧ ∀ x : Vote sp.n,
    (x ∈ A.pool x.slot → A'.voteStamp x = A.voteStamp x) ∧
    (x ∈ A'.pool x.slot → x ∉ A.pool x.slot → A'.voteStamp x = ETime.of t ∧ x.slot ≤ sp.slot t)

private theorem Grow.of_eq {t : Time} {A A' : ACState sp.n} (hp : A'.pool = A.pool)
    (hs : A'.voteStamp = A.voteStamp) : Grow t A A' :=
  ⟨fun _ => hp ▸ List.Subset.refl _, fun _ => ⟨fun _ => hs ▸ rfl, fun h h' => absurd (hp ▸ h) h'⟩⟩

private theorem Grow.trans {t : Time} {A₁ A₂ A₃ : ACState sp.n} (h₁ : Grow t A₁ A₂)
    (h₂ : Grow t A₂ A₃) : Grow t A₁ A₃ := by
  refine ⟨fun σ _ h => h₂.1 σ (h₁.1 σ h), fun x => ⟨fun hx => ?_, fun hx hx' => ?_⟩⟩
  · rw [(h₂.2 x).1 (h₁.1 _ hx), (h₁.2 x).1 hx]
  · by_cases h : x ∈ A₂.pool x.slot
    · rw [(h₂.2 x).1 h]
      exact (h₁.2 x).2 h hx'
    · exact (h₂.2 x).2 hx h

private theorem grow_admitVote (A : ACState sp.n) (t : Time) (v : Vote sp.n) :
    Grow t A (admitVote sp A t v) := by
  rw [admitVote_eq]
  split_ifs with h₁ h₂
  · exact Grow.of_eq rfl rfl
  · exact Grow.of_eq rfl rfl
  · refine ⟨fun σ x hx => ?_, fun x => ⟨fun hx => ?_, fun hx hx' => ?_⟩⟩
    · simp only [Function.update_apply]
      split_ifs with hσ
      · exact List.mem_append_left _ (hσ ▸ hx)
      · exact hx
    · simp only [Function.update_apply]
      split_ifs with hxv
      · subst hxv; exact absurd hx (fun h => h₁ (Or.inr (Or.inr h)))
      · rfl
    · by_cases hxv : x = v
      · subst hxv
        exact ⟨Function.update_self .., Nat.le_of_not_lt fun h => h₁ (Or.inr (Or.inl h))⟩
      · refine absurd ?_ hx'
        simp only [Function.update_apply] at hx
        split_ifs at hx with hσ
        · rcases List.mem_append.1 hx with h | h
          · exact hσ ▸ h
          · exact absurd (List.mem_singleton.1 h) hxv
        · exact hx

private theorem grow_blockReceipt (A : ACState sp.n) (t : Time) (B : Blk sp.n FGP) :
    Grow t A (blockReceipt sp A t B) :=
  Grow.of_eq rfl rfl

private theorem grow_optimistic (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    Grow t A (optimisticConfirmation sp A Φ t) := by
  unfold optimisticConfirmation
  split
  · exact Grow.of_eq rfl rfl
  · rw [updateLatestConfirmed_state]
    exact Grow.of_eq rfl rfl

private theorem grow_updateConfirmation (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time)
    (s : Nat) : Grow t A (updateConfirmationM sp wm A Φ t s) := by
  rw [updateConfirmationM_eq]
  change Grow t A (updateConfirmation sp A Φ t s)
  rw [updateConfirmation_state]
  exact Grow.of_eq rfl rfl

private theorem grow_tryVote
    {L : Set Lock} (x : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    Grow t A (tryVoteWithM sp wm x L A Φ t).1 := by
  unfold tryVoteWithM tryVoteWith
  dsimp only
  split_ifs
  · exact Grow.of_eq rfl rfl
  · exact Grow.of_eq rfl rfl
  all_goals try exact Grow.of_eq rfl rfl
  all_goals
    refine Grow.trans ?_ (grow_optimistic _ _ _)
    refine Grow.trans ?_ (grow_admitVote _ _ _)
    exact Grow.of_eq rfl rfl

/-- A call other than a restart grows the pools (`Grow`). -/
private theorem grow_step
    {L : Set Lock} (self : Fin sp.n) (A : ACState sp.n)
    (Φ : Frm sp.n FGP) (t : Time) (c : (goldilocksAC sp FGP).Call)
    (hc : c ≠ .restart) : Grow t A (stepWithM sp wm self L A Φ t c).1 := by
  cases c with
  | tick =>
    change Grow t A (acOnTickWithM sp wm self L A Φ t).1
    unfold acOnTickWithM
    dsimp only
    split_ifs
    · exact (grow_tryVote (wm := wm) _ _ _ _).trans (grow_updateConfirmation _ _ _ _)
    · exact grow_updateConfirmation _ _ _ _
    · exact grow_tryVote (wm := wm) _ _ _ _
    · exact Grow.of_eq rfl rfl
    · exact Grow.of_eq rfl rfl
  | proposal => exact Grow.of_eq rfl rfl
  | toFG =>
    change Grow t A (acToFG sp A Φ t).1
    rw [acToFG_state]
    exact Grow.of_eq rfl rfl
  | message m =>
    exact ((grow_admitVote _ _ _).trans (grow_optimistic _ _ _)).trans
      (grow_tryVote (wm := wm) _ _ _ _)
  | block B =>
    exact ((grow_blockReceipt _ _ _).trans (grow_optimistic _ _ _)).trans
      (grow_tryVote (wm := wm) _ _ _ _)
  | restart => exact absurd rfl hc

/-- A single non-restart call preserves every stored vote, without reachability or a
coherent-universe premise. -/
theorem step_pool_subset (self : Fin sp.n) (A : ACState sp.n)
    (Φ : Frm sp.n FGP) (t : Time) (c : (goldilocksAC sp FGP).Call)
    (hc : c ≠ .restart) (σ : Nat) :
    A.pool σ ⊆ ((goldilocksAC sp FGP).step self A Φ t c).1.pool σ := by
  rw [step_eq_stepWith, ← stepWithM_parent]
  exact (grow_step self A Φ t c hc).1 σ

/-- After a vote's receipt (an `on_message` call) or its emission, at a time of its slot or the
next, the node holds it, or two other votes of its validator. -/
private theorem held_after (A A' : ACState sp.n) {t : Time} {v : Vote sp.n}
    (h₁ : (sp.slot t : Int) - 1 ≤ v.slot) (h₂ : v.slot ≤ sp.slot t)
    (h : Grow t (admitVote sp A t v) A') :
    v ∈ A'.pool v.slot ∨ v.val ∈ equivocators {w | w ∈ A'.pool v.slot} := by
  exact backed_mono (P := {w | w ∈ (admitVote sp A t v).pool v.slot})
    (Q := {w | w ∈ A'.pool v.slot}) (fun _ hw => h.1 _ hw) (admitVote_held A _ _ h₁ h₂)

/-! ## Over an AC trace -/

variable {H : Set (Fin sp.n)} {U : Set (Blk sp.n FGP)}
  {tr : GTrace sp FGP} {ini : Fin sp.n → ACState sp.n}

private theorem frameOK_of_callU
    {u : Nat → Set Lock} (hr : ACLocalRunU wm u H U tr ini) {x : Fin sp.n}
    (hx : x ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} (hc : tr.CallAt x i ℓ) :
    FrameOK ℓ.frame := by
  rcases hr.frameLaw x hx i ℓ hc with ⟨-, Φ₀, -, -, h⟩ | ⟨j, ℓ', -, -, -, h⟩ <;> exact h.1.1

theorem state_succ_of_call {y : Fin sp.n} {k : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)}
    (hc : tr.CallAt y k ℓ) : tr.state y (k + 1) = tr.post k := by
  rw [Trace.state]
  split_ifs with h
  · rfl
  · exact absurd ⟨hc.1, by simp [hc.2]⟩ h

private theorem state_succ_of_not {y : Fin sp.n} {k : Nat}
    (hn : ¬ (tr.node k = y ∧ tr.label k ≠ none)) : tr.state y (k + 1) = tr.state y k := by
  rw [Trace.state]
  split_ifs
  rfl

/-- A call other than a restart grows the pools. -/
private theorem grow_callU
    {u : Nat → Set Lock} (hr : ACLocalRunU wm u H U tr ini) {y : Fin sp.n}
    (hy : y ∈ H) {k : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} (hc : tr.CallAt y k ℓ)
    (hnr : ℓ.call ≠ .restart) : Grow (tr.time k) (tr.state y k) (tr.post k) := by
  have he := hr.exec k ℓ hc.2 (hc.1 ▸ hy)
  rw [hc.1] at he
  have h := grow_step (wm := wm) (L := u k) y (tr.state y k) ℓ.frame (tr.time k)
    ℓ.call hnr
  rwa [he] at h

/-- **Where a held vote comes from.** A vote that an honest node holds before cut `c` (in the pool
of its slot) was sent or admitted by it at an earlier cut, at a time of slot at least the vote's,
which is its stamp (a restart empties the pools and its replay admits nothing). From starts up to
the vote permission. With the unlock given. -/
theorem pool_origin_sentU
    {u : Nat → Set Lock} (hr : ACLocalRunU wm u H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y)) {y : Fin sp.n}
    (hy : y ∈ H) (c : Nat) (x : Vote sp.n) (hx : x ∈ (tr.state y c).pool x.slot) :
    ∃ k < c, tr.SendOrAdmit y k x ∧ (tr.state y c).voteStamp x = ETime.of (tr.time k) ∧
      x.slot ≤ sp.slot (tr.time k) := by
  induction c with
  | zero =>
    change x ∈ (tr.init y).pool x.slot at hx
    rw [hr.init y hy, (hini y).pool] at hx
    simp at hx
  | succ c ih =>
    by_cases hn : tr.node c = y ∧ tr.label c ≠ none
    · obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.1 hn.2
      have hc : tr.CallAt y c ℓ := ⟨hn.1, hℓ⟩
      rw [state_succ_of_call hc] at hx ⊢
      by_cases hrs : ℓ.call = .restart
      · have he := hr.exec c ℓ hℓ (hn.1 ▸ hy)
        rw [hn.1, hrs] at he
        have hR := (restart_state sp) FGP y (tr.state y c) ℓ.frame (tr.time c)
          (frameOK_of_callU hr hy hc) (hr.time_nonneg c)
        change (acRestart sp y (tr.state y c) ℓ.frame (tr.time c)) = _ at he
        rw [he] at hR
        rw [hR.2.2.2.2.2.2.2.1] at hx
        exact absurd hx List.not_mem_nil
      · have hg := grow_callU hr hy hc hrs
        by_cases hx' : x ∈ (tr.state y c).pool x.slot
        · rw [(hg.2 x).1 hx']
          obtain ⟨k, hk, h⟩ := ih hx'
          exact ⟨k, hk.trans (Nat.lt_succ_self c), h⟩
        · obtain ⟨hs, hsl⟩ := (hg.2 x).2 hx hx'
          exact ⟨c, Nat.lt_succ_self c, ⟨ℓ, hc, Or.inr ⟨hrs, hx', hx⟩⟩, hs, hsl⟩
    · rw [state_succ_of_not hn] at hx ⊢
      obtain ⟨k, hk, h⟩ := ih hx
      exact ⟨k, hk.trans (Nat.lt_succ_self c), h⟩

/-- `pool_origin` with the unlock given: `pool_origin_sentU` with the (empty) restart case. -/
theorem pool_originU
    {u : Nat → Set Lock} (hr : ACLocalRunU wm u H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y)) {y : Fin sp.n}
    (hy : y ∈ H) (c : Nat) (x : Vote sp.n) (hx : x ∈ (tr.state y c).pool x.slot) :
    (∃ k < c, tr.SendOrAdmit y k x ∧ (tr.state y c).voteStamp x = ETime.of (tr.time k) ∧
      x.slot ≤ sp.slot (tr.time k)) ∨
    ∃ k < c, ∃ ℓ, tr.CallAt y k ℓ ∧ ℓ.call = .restart ∧
      (tr.state y c).voteStamp x = ETime.of (tr.time k) ∧
        ∃ B ∈ ℓ.frame.tree, x ∈ declaredHeadVotes B :=
  Or.inl (pool_origin_sentU hr hini hy c x hx)

/-- `pool_origin_sentU` with a restart case, which never occurs (kept for its callers). -/
theorem pool_origin (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y)) {y : Fin sp.n}
    (hy : y ∈ H) (c : Nat) (x : Vote sp.n) (hx : x ∈ (tr.state y c).pool x.slot) :
    (∃ k < c, tr.SendOrAdmit y k x ∧ (tr.state y c).voteStamp x = ETime.of (tr.time k) ∧
      x.slot ≤ sp.slot (tr.time k)) ∨
    ∃ k < c, ∃ ℓ, tr.CallAt y k ℓ ∧ ℓ.call = .restart ∧
      (tr.state y c).voteStamp x = ETime.of (tr.time k) ∧
        ∃ B ∈ ℓ.frame.tree, x ∈ declaredHeadVotes B :=
  Or.inl (pool_origin_sentU hr.toU hini hy c x hx)

/-- `pool_mono` with the unlock given. -/
theorem pool_monoU
    {u : Nat → Set Lock} (hr : ACLocalRunU wm u H U tr ini) {y : Fin sp.n}
    (hy : y ∈ H) {a b : Nat} (hab : a ≤ b) (hnr : ∀ k, a ≤ k → k < b → ¬ tr.RestartAt y k)
    (σ : Nat) : (tr.state y a).pool σ ⊆ (tr.state y b).pool σ := by
  induction b, hab using Nat.le_induction with
  | base => exact List.Subset.refl _
  | succ b hab ih =>
    intro v hv
    have hv := ih (fun k hk hkb => hnr k hk (hkb.trans (Nat.lt_succ_self b))) hv
    by_cases hn : tr.node b = y ∧ tr.label b ≠ none
    · obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.1 hn.2
      have hc : tr.CallAt y b ℓ := ⟨hn.1, hℓ⟩
      rw [state_succ_of_call hc]
      exact (grow_callU hr hy hc fun h => hnr b hab (Nat.lt_succ_self b) ⟨ℓ, hc, h⟩).1 σ hv
    · rw [state_succ_of_not hn]
      exact hv

/-- Between restarts, an honest node's pools only grow. -/
theorem pool_mono (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n}
    (hy : y ∈ H) {a b : Nat} (hab : a ≤ b) (hnr : ∀ k, a ≤ k → k < b → ¬ tr.RestartAt y k)
    (σ : Nat) : (tr.state y a).pool σ ⊆ (tr.state y b).pool σ :=
  pool_monoU (hr := hr.toU) (y := y) (hy := hy) (a := a) (b := b) (hab := hab) (hnr := hnr) (σ := σ)

open FamilyFacts (PoolEvidenceBefore)

/-- Retained service carries actual pool evidence, not merely a network receipt.
Both witnesses of an equivocation retain the requested slot and validator. -/
theorem poolEvidenceBefore_iff (A : ACState sp.n) (v : Vote sp.n) (T : Time) :
    PoolEvidenceBefore A v T ↔ HeldBefore A v T ∨ ∃ a b : Vote sp.n, a ≠ b ∧
      a.val = v.val ∧ b.val = v.val ∧ a.slot = v.slot ∧ b.slot = v.slot ∧
      HeldBefore A a T ∧ HeldBefore A b T := by rfl

/-- Message service may reuse earlier admission, but must certify actual timestamped
pool evidence and exclude any intervening restart through the observation cut. -/
def RetainedBefore (tr : GTrace sp FGP) (y : Fin sp.n) (j : Nat)
    (v : Vote sp.n) (T : Time) : Prop :=
  ∃ q ≤ j, PoolEvidenceBefore (tr.state y q) v T ∧
    ∀ r, q ≤ r → r < j → ¬ tr.RestartAt y r

/-- Exact retained-service witnesses, including the restart-free interval. -/
theorem retainedBefore_iff (y : Fin sp.n) (j : Nat) (v : Vote sp.n) (T : Time) :
    RetainedBefore tr y j v T ↔ ∃ q ≤ j, PoolEvidenceBefore (tr.state y q) v T ∧
      ∀ r, q ≤ r → r < j → ¬ tr.RestartAt y r := by rfl

/-- Fresh processing keeps the original lower bound. Retention instead carries stamped
pool evidence; neither a raw receipt nor an unstamped membership satisfies that branch. -/
def MessageServedBefore (tr : GTrace sp FGP) (y : Fin sp.n) (j : Nat)
    (τ : Time) (v : Vote sp.n) : Prop :=
  (∃ k ≤ j, τ ≤ tr.time k ∧ tr.ProcessAt y k v ∧ tr.time k < tr.deadline y k τ) ∨
    RetainedBefore tr y j v (tr.deadline y j τ)

/-- The two independent service routes. -/
theorem messageServedBefore_iff (y : Fin sp.n) (j : Nat) (τ : Time) (v : Vote sp.n) :
    MessageServedBefore tr y j τ v ↔
      (∃ k ≤ j, τ ≤ tr.time k ∧ tr.ProcessAt y k v ∧ tr.time k < tr.deadline y k τ) ∨
        RetainedBefore tr y j v (tr.deadline y j τ) := by rfl

/-- Finite AC service allows retained vote evidence but still requires actual acceptance
relay. The source window and recipient cutoff remain independent. -/
structure ServiceWindowBefore (H : Set (Fin sp.n)) (U : Set (Blk sp.n FGP))
    (a b : Time) (tr : GTrace sp FGP) : Prop where
  message : ∀ x ∈ H, ∀ i v, tr.SendOrAdmit x i v → a ≤ tr.time i →
    ∀ y ∈ H, ∀ j ℓ, tr.CallAt y j ℓ → tr.deadline y j (tr.time i) ≤ b →
      tr.deadline y j (tr.time i) ≤ tr.time j → MessageServedBefore tr y j (tr.time i) v
  relay : ∀ x ∈ H, ∀ i B, tr.AcceptAt x i B → a ≤ tr.time i →
    ∀ y ∈ H, ∀ j ℓ, tr.CallAt y j ℓ → tr.deadline y j (tr.time i) ≤ b →
      tr.deadline y j (tr.time i) ≤ tr.time j → Anc U ℓ.frame.F B →
      ∃ k ≤ j, tr.AcceptAt y k B ∧ tr.time k < tr.deadline y k (tr.time i)

/-- The Sleepy service window starts at time zero. -/
abbrev ServiceBefore (H : Set (Fin sp.n)) (U : Set (Blk sp.n FGP))
    (b : Time) (tr : GTrace sp FGP) : Prop := ServiceWindowBefore H U 0 b tr

/-- Existing fresh-processing service remains a sufficient input. -/
theorem serviceWindowBefore_of_sync {a b : Time} (h : SyncACWindowBefore H U a b tr) :
    ServiceWindowBefore H U a b tr := by
  refine ⟨?_, h.relay⟩
  intro x hx i v hi hai y hy j ℓ hj hdb hdj
  exact (messageServedBefore_iff _ _ _ _).mpr
    (Or.inl (h.message x hx i v hi hai y hy j ℓ hj hdb hdj))

/-- A held vote keeps its admission stamp between restarts. With the unlock given. -/
theorem heldBefore_monoU
    {u : Nat → Set Lock} (hr : ACLocalRunU wm u H U tr ini) {y : Fin sp.n}
    (hy : y ∈ H) {a b : Nat} (hab : a ≤ b)
    (hnr : ∀ k, a ≤ k → k < b → ¬ tr.RestartAt y k) {v : Vote sp.n} {T : Time}
    (hv : HeldBefore (tr.state y a) v T) : HeldBefore (tr.state y b) v T := by
  induction b, hab using Nat.le_induction with
  | base => exact hv
  | succ b hab ih =>
    have hv' := ih (fun k hk hkb => hnr k hk (hkb.trans (Nat.lt_succ_self b)))
    by_cases hn : tr.node b = y ∧ tr.label b ≠ none
    · obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.1 hn.2
      have hc : tr.CallAt y b ℓ := ⟨hn.1, hℓ⟩
      have hg := grow_callU hr hy hc
        (fun h => hnr b hab (Nat.lt_succ_self b) ⟨ℓ, hc, h⟩)
      rw [state_succ_of_call hc]
      exact ⟨hg.1 _ hv'.1, ((hg.2 v).1 hv'.1) ▸ hv'.2⟩
    · rw [state_succ_of_not hn]
      exact hv'

/-- Actual retained evidence survives a restart-free interval with its original stamps, with the
unlock given. -/
theorem poolEvidenceBefore_monoU
    {u : Nat → Set Lock} (hr : ACLocalRunU wm u H U tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {a b : Nat} (hab : a ≤ b)
    (hnr : ∀ k, a ≤ k → k < b → ¬ tr.RestartAt y k) {v : Vote sp.n} {T : Time}
    (hv : PoolEvidenceBefore (tr.state y a) v T) :
    PoolEvidenceBefore (tr.state y b) v T := by
  apply (poolEvidenceBefore_iff _ _ _).mpr
  rcases (poolEvidenceBefore_iff _ _ _).mp hv with hv | ⟨u, w, huw, huv, hwv, hus, hws, hu, hw⟩
  · exact Or.inl (heldBefore_monoU hr hy hab hnr hv)
  · exact Or.inr ⟨u, w, huw, huv, hwv, hus, hws,
      heldBefore_monoU hr hy hab hnr hu, heldBefore_monoU hr hy hab hnr hw⟩

/-- An explicit deadline-to-freeze bound transports both witness timestamps. -/
theorem PoolEvidenceBefore.weaken {A : ACState sp.n} {v : Vote sp.n} {T F : Time}
    (h : PoolEvidenceBefore A v T) (hTF : T ≤ F) : PoolEvidenceBefore A v F := by
  have lift (u : Vote sp.n) (hu : HeldBefore A u T) : HeldBefore A u F :=
    ⟨hu.1, hu.2.trans_le (WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr hTF))⟩
  apply (poolEvidenceBefore_iff _ _ _).mpr
  rcases (poolEvidenceBefore_iff _ _ _).mp h with h | ⟨a, b, hab, hav, hbv, has, hbs, ha, hb⟩
  · exact Or.inl (lift v h)
  · exact Or.inr ⟨a, b, hab, hav, hbv, has, hbs, lift a ha, lift b hb⟩

/-- `RetainedBefore.evidence` with the unlock given. -/
theorem RetainedBefore.evidenceU
    {u : Nat → Set Lock} (hr : ACLocalRunU wm u H U tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {j : Nat} {v : Vote sp.n} {T : Time}
    (hv : RetainedBefore tr y j v T) : PoolEvidenceBefore (tr.state y j) v T := by
  obtain ⟨q, hq, hp, hnr⟩ := (retainedBefore_iff _ _ _ _).mp hv
  exact poolEvidenceBefore_monoU hr hy hq hnr hp

/-- The observation really holds the retained vote or both equivocation witnesses. -/
theorem RetainedBefore.evidence (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {j : Nat} {v : Vote sp.n} {T : Time}
    (hv : RetainedBefore tr y j v T) : PoolEvidenceBefore (tr.state y j) v T :=
  RetainedBefore.evidenceU (hr := hr.toU) (y := y) (hy := hy) (j := j) (v := v) (T := T) (hv := hv)

/-- Earlier admission is a valid service route: no new processing after the source time
is required when the evidence and its original stamp survive to the observation. -/
theorem messageServedBefore_of_retained (y : Fin sp.n) {q j : Nat} (hqj : q ≤ j)
    {τ : Time} {v : Vote sp.n} (hv : HeldBefore (tr.state y q) v (tr.deadline y j τ))
    (hnr : ∀ r, q ≤ r → r < j → ¬ tr.RestartAt y r) :
    MessageServedBefore tr y j τ v := by
  apply (messageServedBefore_iff _ _ _ _).mpr
  exact Or.inr ((retainedBefore_iff _ _ _ _).mpr
    ⟨q, hqj, (poolEvidenceBefore_iff _ _ _).mpr (Or.inl hv), hnr⟩)

/-- **An honest node holds a vote it processed.** When an honest node processes a vote (receives it,
or emits it) at a time of the vote's slot or the next, the node holds it after that cut, or two
other votes of its validator. With the unlock given. -/
theorem held_of_processAtU
    {u : Nat → Set Lock} (hr : ACLocalRunU wm u H U tr ini) {y : Fin sp.n}
    (hy : y ∈ H) {k : Nat} {v : Vote sp.n} (hp : tr.ProcessAt y k v)
    (h₁ : (sp.slot (tr.time k) : Int) - 1 ≤ v.slot) (h₂ : v.slot ≤ sp.slot (tr.time k)) :
    v ∈ (tr.state y (k + 1)).pool v.slot ∨
      v.val ∈ equivocators {w | w ∈ (tr.state y (k + 1)).pool v.slot} := by
  obtain ⟨ℓ, hc, hm | ⟨e, he, rfl⟩⟩ := hp
  · rw [state_succ_of_call hc]
    have he := hr.exec k ℓ hc.2 (hc.1 ▸ hy)
    rw [hc.1, hm] at he
    have h := (grow_optimistic (admitVote sp (tr.state y k) (tr.time k) v) ℓ.frame
      (tr.time k)).trans (grow_tryVote (wm := wm) (L := u k) y _ ℓ.frame (tr.time k))
    change Grow _ _ (acOnMessageWithM sp wm y (u k) (tr.state y k) ℓ.frame (tr.time k) v).1 at h
    change acOnMessageWithM sp wm y (u k) (tr.state y k) ℓ.frame (tr.time k) v = _ at he
    rw [he] at h
    exact held_after _ _ h₁ h₂ h
  · rw [state_succ_of_call hc, post_of_castAtU hr hy ⟨hc, he⟩]
    exact held_after _ _ h₁ h₂ (grow_optimistic _ _ _)

private theorem lastWake_eq_coe {y : Fin sp.n} {w : Time} :
    ∀ {c : Nat}, tr.lastWake y c = (w : WithBot Time) →
      ∃ k ≤ c, tr.RestartAt y k ∧ tr.time k = w
  | 0, h => by
    unfold ACTrace.lastWake at h
    split_ifs at h with hr
    · exact ⟨0, le_rfl, hr, WithBot.coe_injective h⟩
    · simp at h
  | c + 1, h => by
    unfold ACTrace.lastWake at h
    split_ifs at h with hr
    · exact ⟨c + 1, le_rfl, hr, WithBot.coe_injective h⟩
    · obtain ⟨k, hk, h'⟩ := lastWake_eq_coe h
      exact ⟨k, hk.trans (Nat.le_succ c), h'⟩

/-- With every restart up to cut `c` at or before `τ`, the deadline of `τ` is `τ + Δ`. -/
private theorem deadline_eq {y : Fin sp.n} {c : Nat} {τ : Time}
    (h : ∀ k ≤ c, tr.RestartAt y k → tr.time k ≤ τ) : tr.deadline y c τ = τ + sp.Δ := by
  unfold ACTrace.deadline
  rcases hw : tr.lastWake y c with _ | w
  · rfl
  · obtain ⟨k, hk, hrk, rfl⟩ := lastWake_eq_coe hw
    simp [Option.elim, max_eq_left (h k hk hrk)]

/-- Processing before the source deadline puts a recent vote in the pool, or exposes an
equivocation, when the receiver has not restarted since the source time. -/
private theorem held_of_deadline_processingU
    {u : Nat → Set Lock}
    (hr : ACLocalRunU wm u H U tr ini) {X : Fin sp.n}
    {k : Nat} {v : Vote sp.n} (hX : X ∈ H) {i : Nat}
    (hrs : ∀ k' ≤ i, tr.RestartAt X k' → tr.time k' ≤ tr.time k)
    (hdl : tr.time k + sp.Δ ≤ tr.time i)
    (hslot : ∀ t, tr.time k ≤ t → t < tr.time k + sp.Δ →
      (sp.slot t : Int) - 1 ≤ v.slot ∧ v.slot ≤ sp.slot t)
    (hp : ∃ k' ≤ i, tr.time k ≤ tr.time k' ∧ tr.ProcessAt X k' v ∧
      tr.time k' < tr.deadline X k' (tr.time k)) :
    v ∈ (tr.state X i).pool v.slot ∨
      v.val ∈ equivocators {w | w ∈ (tr.state X i).pool v.slot} := by
  obtain ⟨k', hk'i, hkk', hproc, hk'dl⟩ := hp
  have hd : tr.deadline X k' (tr.time k) = tr.time k + sp.Δ :=
    deadline_eq fun k'' hk'' hr' => hrs k'' (hk''.trans hk'i) hr'
  rw [hd] at hk'dl
  have hk'lt : k' < i := lt_of_le_of_ne hk'i (by rintro rfl; exact absurd hdl (not_le.2 hk'dl))
  obtain ⟨h₁, h₂⟩ := hslot _ hkk' hk'dl
  have hmono := pool_monoU hr hX (Nat.succ_le_of_lt hk'lt) (fun k'' hk'' hk''i hrk'' => by
    obtain ⟨ℓ'', hc'', hcall''⟩ := hrk''
    obtain ⟨u, -, hu, -, hprev⟩ := hr.sleep_of_restart X hX k'' ℓ'' hc'' hcall''
    obtain ⟨ℓ', hc', -⟩ := hproc
    have h₃ := hprev k' hk'' ℓ' hc'
    have h₄ := hrs k'' hk''i.le ⟨ℓ'', hc'', hcall''⟩
    exact lt_irrefl _ ((h₃.trans hu).trans_le (h₄.trans hkk'))) v.slot
  exact backed_mono (P := {w | w ∈ (tr.state X (k' + 1)).pool v.slot})
    (Q := {w | w ∈ (tr.state X i).pool v.slot}) (fun _ hw => hmono hw)
    (held_of_processAtU hr hX hproc h₁ h₂)

/-- Both processing and retained evidence establish the writer's pool comparison. The retained route
needs no artificial lower bound on the original admission time. With the unlock given. -/
theorem held_of_deadline_serviceU
    {u : Nat → Set Lock}
    (hr : ACLocalRunU wm u H U tr ini) {X : Fin sp.n}
    {k : Nat} {v : Vote sp.n} (hX : X ∈ H) {i : Nat}
    (hrs : ∀ k' ≤ i, tr.RestartAt X k' → tr.time k' ≤ tr.time k)
    (hdl : tr.time k + sp.Δ ≤ tr.time i)
    (hslot : ∀ t, tr.time k ≤ t → t < tr.time k + sp.Δ →
      (sp.slot t : Int) - 1 ≤ v.slot ∧ v.slot ≤ sp.slot t)
    (hp : MessageServedBefore tr X i (tr.time k) v) :
    v ∈ (tr.state X i).pool v.slot ∨
      v.val ∈ equivocators {w | w ∈ (tr.state X i).pool v.slot} := by
  rcases (messageServedBefore_iff _ _ _ _).mp hp with hp | hp
  · exact held_of_deadline_processingU hr hX hrs hdl hslot hp
  · rcases (poolEvidenceBefore_iff _ _ _).mp (hp.evidenceU hr hX) with hv |
      ⟨a, b, hab, hav, hbv, has, hbs, ha, hb⟩
    · exact Or.inl hv.1
    · exact Or.inr ⟨a, has ▸ ha.1, b, hbs ▸ hb.1, hab, hav, hbv⟩

/-- `sync_forward` with the unlock given. -/
theorem sync_forwardU
    {ini} {u : Nat → Set Lock} (hr : ACLocalRunU wm u H U tr ini) {a b : Time}
    (hsync : SyncAC (goldilocksAC sp FGP) H U a b tr) {y X : Fin sp.n} (hy : y ∈ H)
    {k : Nat} {v : Vote sp.n} (hsend : tr.SendOrAdmit y k v) (ha : a ≤ tr.time k)
    (hb : tr.time k ≤ b) (hX : X ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)}
    (hc : tr.CallAt X i ℓ) (hrs : ∀ k' ≤ i, tr.RestartAt X k' → tr.time k' ≤ tr.time k)
    (hdl : tr.time k + sp.Δ ≤ tr.time i)
    (hslot : ∀ t, tr.time k ≤ t → t < tr.time k + sp.Δ →
      (sp.slot t : Int) - 1 ≤ v.slot ∧ v.slot ≤ sp.slot t) :
    v ∈ (tr.state X i).pool v.slot ∨
      v.val ∈ equivocators {w | w ∈ (tr.state X i).pool v.slot} := by
  have hd : ∀ c ≤ i, tr.deadline X c (tr.time k) = tr.time k + sp.Δ := fun c hc =>
    deadline_eq fun k' hk' hr' => hrs k' (hk'.trans hc) hr'
  exact held_of_deadline_processingU hr hX hrs hdl hslot
    (hsync.1 y hy k v hsend ha hb X hX i ℓ hc (by rw [hd i le_rfl]; exact hdl))

/-- **Forwarding under `Sync`.** A vote that an honest `y` sends or admits at a cut `k` inside
the window of `Sync` is held, at a later call of an honest `X` at least `Δ` after it, by `X`, or
`X` holds two other votes of its validator; when every restart of `X` up to that call is at or
before the time of `k`, and the vote's slot is the slot, or the previous one, of every time in
`[t_k, t_k + Δ)`. -/
theorem sync_forward (hr : ACLocalRun (goldilocksAC sp FGP) H U tr) {a b : Time}
    (hsync : SyncAC (goldilocksAC sp FGP) H U a b tr) {y X : Fin sp.n} (hy : y ∈ H)
    {k : Nat} {v : Vote sp.n} (hsend : tr.SendOrAdmit y k v) (ha : a ≤ tr.time k)
    (hb : tr.time k ≤ b) (hX : X ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)}
    (hc : tr.CallAt X i ℓ) (hrs : ∀ k' ≤ i, tr.RestartAt X k' → tr.time k' ≤ tr.time k)
    (hdl : tr.time k + sp.Δ ≤ tr.time i)
    (hslot : ∀ t, tr.time k ≤ t → t < tr.time k + sp.Δ →
      (sp.slot t : Int) - 1 ≤ v.slot ∧ v.slot ≤ sp.slot t) :
    v ∈ (tr.state X i).pool v.slot ∨
      v.val ∈ equivocators {w | w ∈ (tr.state X i).pool v.slot} :=
  sync_forwardU (hr := hr.toU) (a := a) (b := b) (hsync := hsync) (y := y) (X := X) (hy := hy)
      (k := k) (v := v) (hsend := hsend) (ha := ha) (hb := hb) (hX := hX) (i := i) (ℓ := ℓ)
          (hc := hc) (hrs := hrs) (hdl := hdl) (hslot := hslot)

/-- `sync_window_before_forward` with the unlock given. -/
theorem sync_window_before_forwardU
    {u : Nat → Set Lock} (hr : ACLocalRunU wm u H U tr ini)
    {a b : Time} (hsync : ServiceWindowBefore H U a b tr) {y X : Fin sp.n} (hy : y ∈ H)
    {k : Nat} {v : Vote sp.n} (hsend : tr.SendOrAdmit y k v)
    (ha : a ≤ tr.time k)
    (hb : tr.time k + sp.Δ ≤ b) (hX : X ∈ H) {i : Nat}
    {ℓ : ACLabel (goldilocksAC sp FGP)} (hc : tr.CallAt X i ℓ)
    (hrs : ∀ k' ≤ i, tr.RestartAt X k' → tr.time k' ≤ tr.time k)
    (hdl : tr.time k + sp.Δ ≤ tr.time i)
    (hslot : ∀ t, tr.time k ≤ t → t < tr.time k + sp.Δ →
      (sp.slot t : Int) - 1 ≤ v.slot ∧ v.slot ≤ sp.slot t) :
    v ∈ (tr.state X i).pool v.slot ∨
      v.val ∈ equivocators {w | w ∈ (tr.state X i).pool v.slot} := by
  have hd : tr.deadline X i (tr.time k) = tr.time k + sp.Δ := deadline_eq hrs
  exact held_of_deadline_serviceU hr hX hrs hdl hslot
    (hsync.message y hy k v hsend ha X hX i ℓ hc
      (by rw [hd]; exact hb) (by rw [hd]; exact hdl))

/-- Forwarding under finite service uses only the source's recipient deadline, not a
whole-run synchrony premise. The source plus `Δ` must lie inside the horizon. -/
theorem sync_window_before_forward (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    {a b : Time} (hsync : ServiceWindowBefore H U a b tr) {y X : Fin sp.n} (hy : y ∈ H)
    {k : Nat} {v : Vote sp.n} (hsend : tr.SendOrAdmit y k v)
    (ha : a ≤ tr.time k)
    (hb : tr.time k + sp.Δ ≤ b) (hX : X ∈ H) {i : Nat}
    {ℓ : ACLabel (goldilocksAC sp FGP)} (hc : tr.CallAt X i ℓ)
    (hrs : ∀ k' ≤ i, tr.RestartAt X k' → tr.time k' ≤ tr.time k)
    (hdl : tr.time k + sp.Δ ≤ tr.time i)
    (hslot : ∀ t, tr.time k ≤ t → t < tr.time k + sp.Δ →
      (sp.slot t : Int) - 1 ≤ v.slot ∧ v.slot ≤ sp.slot t) :
    v ∈ (tr.state X i).pool v.slot ∨
      v.val ∈ equivocators {w | w ∈ (tr.state X i).pool v.slot} :=
  sync_window_before_forwardU (hr := hr.toU) (a := a) (b := b) (hsync := hsync) (y := y) (X := X)
      (hy := hy) (k := k) (v := v) (hsend := hsend) (ha := ha) (hb := hb) (hX := hX) (i := i)
          (ℓ := ℓ) (hc := hc) (hrs := hrs) (hdl := hdl) (hslot := hslot)

/-- The state a cast leaves holds the votes of the vote's read point, with their stamps. With the
unlock given. -/
theorem readPoint_poolU
    {u : Nat → Set Lock} (hr : ACLocalRunU wm u H U tr ini) {y : Fin sp.n}
    (hy : y ∈ H) {j : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hc : CastAt tr y j ℓ e) {x : Vote sp.n} {σ : Nat} (hx : x ∈ e.readPoint.pool σ) :
    x ∈ (tr.state y (j + 1)).pool σ ∧
      (x.slot = σ → (tr.state y (j + 1)).voteStamp x = e.readPoint.voteStamp x) := by
  rw [state_succ_of_call hc.1, post_of_castAtU hr hy hc]
  have hg := (grow_admitVote e.readPoint (tr.time j) e.msg).trans
    (grow_optimistic _ ℓ.frame (tr.time j))
  exact ⟨hg.1 _ hx, fun h => (hg.2 x).1 (h ▸ hx)⟩

/-- A cast leaves the restart time of its read point. With the unlock given. -/
theorem restartTime_of_castAtU
    {u : Nat → Set Lock} (hr : ACLocalRunU wm u H U tr ini) {y : Fin sp.n}
    (hy : y ∈ H) {j : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hc : CastAt tr y j ℓ e) : (tr.post j).restartTime = e.readPoint.restartTime := by
  have h₁ : ∀ (A : ACState sp.n) t v, (admitVote sp A t v).restartTime = A.restartTime := by
    intro A t v; unfold admitVote; split_ifs <;> rfl
  have h₂ : ∀ (A : ACState sp.n) (Φ : Frm sp.n FGP) t,
      (optimisticConfirmation sp A Φ t).restartTime = A.restartTime := by
    intro A Φ t; unfold optimisticConfirmation updateLatestConfirmed; split
    · rfl
    · split_ifs <;> rfl
  rw [post_of_castAtU hr hy hc, h₂, h₁]

/-- The pools at a state where an honest node runs the optimistic check are kept by the call. With
the unlock given. -/
theorem optimisticPoint_pool_postU
    {u : Nat → Set Lock} (hr : ACLocalRunU wm u H U tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {k : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)}
    {A : ACState sp.n} (hp : OptimisticPoint tr y k ℓ A) (σ : Nat) :
    A.pool σ ⊆ (tr.state y (k + 1)).pool σ := by
  obtain ⟨hc, ⟨m, hm, rfl⟩ | ⟨B, hB, rfl⟩ | ⟨e, he, rfl⟩⟩ := hp
  · rw [state_succ_of_call hc]
    have he := hr.exec k ℓ hc.2 (hc.1 ▸ hy)
    rw [hc.1, hm] at he
    have h := (grow_optimistic (admitVote sp (tr.state y k) (tr.time k) m) ℓ.frame
      (tr.time k)).trans (grow_tryVote (wm := wm) (L := u k) y _ ℓ.frame (tr.time k))
    change Grow _ _ (acOnMessageWithM sp wm y (u k) (tr.state y k) ℓ.frame (tr.time k) m).1 at h
    change acOnMessageWithM sp wm y (u k) (tr.state y k) ℓ.frame (tr.time k) m = _ at he
    rw [he] at h
    exact h.1 σ
  · rw [state_succ_of_call hc]
    have he := hr.exec k ℓ hc.2 (hc.1 ▸ hy)
    rw [hc.1, hB] at he
    have h := (grow_optimistic (blockReceipt sp (tr.state y k) (tr.time k) B) ℓ.frame
      (tr.time k)).trans (grow_tryVote (wm := wm) (L := u k) y _ ℓ.frame (tr.time k))
    change Grow _ _ (acOnBlockWithM sp wm y (u k) (tr.state y k) ℓ.frame (tr.time k) B).1 at h
    change acOnBlockWithM sp wm y (u k) (tr.state y k) ℓ.frame (tr.time k) B = _ at he
    rw [he] at h
    exact h.1 σ
  · rw [state_succ_of_call hc, post_of_castAtU hr hy ⟨hc, he⟩]
    exact (grow_optimistic _ ℓ.frame (tr.time k)).1 σ

end Consensus.Goldilocks.AC

end
