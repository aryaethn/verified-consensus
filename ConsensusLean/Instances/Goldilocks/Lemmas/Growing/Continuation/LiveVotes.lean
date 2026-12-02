module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Continuation.LiveReader
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Service.Held
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ReadPoint
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Origin
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Frame
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameLabels
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The honest votes of a slot after the split slot

The unanimity of slot `s ≥ σ + 1` after a hand-over, for a proposal at `t_s ∈ [t₁, b]` by a
proposer honest through `t_s + Δ`: every slot-`s` vote of a node honest at its vote is the proposal
(`seeded_votes_eq_proposal`), from the pivot over the old family (`pivot_of`, `SeededOld`) and the
suffix lemmas under the service from `ḡ` (`suffix_agree_from` and its siblings).

* `proposer_row_labels`, `voter_row_labels`: a high row held by the proposer (by a voter of slot
  `s`) is sourced below a member of a label below `s`: a result written by the read has label at
  most `s − 2`, and an optimistic origin of label `s` is excluded (`proposal_no_optimistic_of`,
  `no_optimistic_before_held_row_of`);
* `seeded_start_old`: the walk's start is below a member of the old family: `F`
  (`seeded_reader_old`), or a live lock block, below the proposer's lock write of a label in
  `[r, s)`;
* `seeded_vote_anchor`: a voter's anchor is below a block above the old family, or on `P`'s chain
  above it: `F` and the lock blocks of other slots are below members of the old family; a
  lock of slot `s` is below an optimistic selection with an honest earlier supporter, so below
  `P`. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}

variable {cm : Time → Finset (Fin sp.n)} {βK : ℚ} {K : AC.CommitteeDict sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
  {ini : Fin sp.n → (goldilocksNode sp).State} {g ΔF : Time}
  {T : Time} {r σ : Nat} {t₁ b : Time}

/-- A result of label `l` written at a time `≤ t_s + Δ` has `l ≤ s − 2`. -/
private theorem result_label_le {x : Fin sp.n} {c l s : Nat}
    {O : AC.Blk sp.n (List (FG.Att sp.n))} {OV : Set (Vote sp.n)}
    (hR : AC.ResultAt tr.projAC x c l O OV) (hc : tr.time c ≤ sp.ts s + sp.Δ) : l + 2 ≤ s := by
  obtain ⟨ℓ, hu, _⟩ := hR
  have ht : tr.time c = sp.ts l + 6 * sp.Δ := hu.2.2.1
  have hΔ := sp.toParams.hΔ
  have : sp.ts (l : Int) + 4 * sp.Δ < sp.ts (s : Int) := by linarith
  have h2 : sp.ts ((l + 1 : Nat) : Int) < sp.ts (s : Int) := by
    simp only [ACParams.ts] at this ⊢; push_cast; linarith
  have := (AC.ts_lt_iff sp).1 h2
  omega

/-- An optimistic origin of label `l` written at a time `≤ t` has `l ≤ slot t`. -/
private theorem optimistic_label_le (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    {x : Fin sp.n} {c l : Nat} {O : AC.Blk sp.n (List (FG.Att sp.n))} {OV : Set (Vote sp.n)}
    (hO : AC.OptimisticLockAt tr.projAC x c l O OV) {t : Time} (hc : tr.time c ≤ t) :
    l ≤ sp.slot t := by
  obtain ⟨ℓ, A, _, hs, _⟩ := hO
  change sp.slot (tr.time c) = l at hs
  rw [← hs]
  exact AC.slot_mono sp (hrun.time_nonneg c) hc

variable {p : Fin sp.n} {s i : Nat} {ℓp : ACLabel (goldilocksNode sp)}
  {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}

/-- **The high rows of the proposer of slot `s` are sourced below members of labels below `s`**
(the row classification of `seeded_reader_old` at the proposal cut). -/
theorem proposer_row_labels
    (hS : SeededRun tr H proposer dg g ΔF T r σ t₁ b K (cm := cm) (βK := βK) (ini := ini))
    (hp : p ∈ H (tr.time i)) (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hti : tr.time i = sp.ts s) (hb : tr.time i ≤ b) (hrs : r ≤ s) :
    ∀ m < i, ∀ X, tr.AcceptAt p m X → ∀ a ∈ X.fgPayload, a.val ∈ H (tr.time i) →
      ∀ k < m, tr.SignAt a.val k a → ∀ c < k, ∀ C l O OV,
        HealedOrigin tr H g r (r + sp.k - 1) C l (tr.time c) →
        ∀ z, z ∈ H (tr.time c) →
        (AC.ResultAt tr.projAC z c l O OV ∨ AC.OptimisticLockAt tr.projAC z c l O OV) →
        l + 1 ≤ s := by
  intro m hm X hX a ha hav k hkm hsg c hck C l O OV hC z hz hO
  have hΔ := sp.toParams.hΔ
  have hci : tr.time c ≤ tr.time i := hS.run.time_mono (by omega)
  rcases hO with hR | hOp
  · have := result_label_le hR (by linarith)
    omega
  have hl := optimistic_label_le hS.run hOp hci
  have hsi : sp.slot (tr.time i) = s := by
    rw [hti]; simpa using (AC.slot_arithmetic sp s).1 0 (by omega)
  rw [hsi] at hl
  rcases hl.lt_or_eq with hlt | rfl
  · omega
  exfalso
  have hd := hS.run.time_nonneg i
  have hts1 : sp.ts (l + 1 : Nat) = sp.ts l + 4 * sp.Δ := by
    simp only [ACParams.ts]; push_cast; ring
  have hfK : 2 * (K.committee l ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize := by
    rw [← hS.facts.hsize l]
    exact hS.committee.two_in_slot hrs hti.ge (by linarith) hb
  have hPK : AC.CommitteeP K (tr.upTo (tr.time i)).projAC (H (tr.time i)) := by
    rw [RunTrace.upTo_projAC]
    exact AC.CommitteePAt.upTo hS.run.time_mono hS.run.antitone hS.facts.hP _
  have hct : tr.time c = tr.time i := by
    obtain ⟨_, _, _, hsl, _⟩ := hOp
    have hts := (AC.ts_le_iff_le_slot sp (hS.run.time_nonneg c) (l : Int)).2
      (by exact_mod_cast hsl.ge)
    rw [hti]
    exact le_antisymm (hti ▸ hci) hts
  refine Compose.proposal_no_optimistic_of (hS.run.upTo hd) (hS.noColl.upTo _) hPK hfK hp
    (by rw [RunTrace.upTo_projAC]; exact (Trace.upTo_callAt_of_le _ le_rfl).mpr hc) hcall hti
    z (hct ▸ hz) c (by omega) O OV ?_
  rw [RunTrace.upTo_projAC]
  exact (AC.upTo_optimisticLockAt hS.run.time_mono).mpr ⟨hci, hOp⟩

/-- **The high rows of a voter of slot `s` are sourced below members of labels below `s`** (the
row classification of `seeded_reader_old` at the vote cut). -/
theorem voter_row_labels
    (hS : SeededRun tr H proposer dg g ΔF T r σ t₁ b K (cm := cm) (βK := βK) (ini := ini))
    {y : Fin sp.n}
    {j : Nat} (hy : y ∈ H (tr.time j)) {ℓy : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hcy : AC.CastAt tr.projAC y j ℓy e)
    (hes : e.msg.slot = s) (hs0 : 0 < s) (hjb : tr.time j ≤ b) (hrs : r ≤ s) :
    ∀ m < j, ∀ X, tr.AcceptAt y m X → ∀ a ∈ X.fgPayload, a.val ∈ H (tr.time j) →
      ∀ k < m, tr.SignAt a.val k a → ∀ c < k, ∀ C l O OV,
        HealedOrigin tr H g r (r + sp.k - 1) C l (tr.time c) →
        ∀ z, z ∈ H (tr.time c) →
        (AC.ResultAt tr.projAC z c l O OV ∨ AC.OptimisticLockAt tr.projAC z c l O OV) →
        l + 1 ≤ s := by
  intro m hmj X hX a ha hav k hkm hsg c hck C l O OV hC z hz hO
  have hΔ := sp.toParams.hΔ
  have hcj : tr.time c ≤ tr.time j := hS.run.time_mono (by omega)
  have hjt : tr.time j ≤ sp.ts s + sp.Δ := hes ▸ (cast_head_fcRoot_at hS.run hS.noColl hy hcy).2
  rcases hO with hR | hOp
  · have := result_label_le hR (by linarith)
    omega
  have hl := optimistic_label_le hS.run hOp hcj
  have hsj : sp.slot (tr.time j) = s :=
    ((castAt_spec_at hS.run hS.noColl hy hcy).2.1).symm.trans hes
  rw [hsj] at hl
  rcases hl.lt_or_eq with hlt | rfl
  · omega
  exfalso
  have hd := hS.run.time_nonneg j
  have hm := hS.run.time_mono
  obtain ⟨s', rfl⟩ : ∃ s', l = s' + 1 := ⟨l - 1, by omega⟩
  have hc0 := hS.run.time_nonneg c
  have hcs : sp.slot (tr.time c) = s' + 1 := by obtain ⟨-, -, -, h, -⟩ := id hOp; exact h
  refine no_optimistic_before_held_row_at hS.run hS.noColl hS.facts hy hcy hes hX hmj
    (hS.run.antitone (hm hmj.le) hav) hkm hsg hz hck hOp ?_
  rw [← hS.facts.hsize (s' + 1)]
  refine hS.committee.two_in_slot hrs
    ((AC.ts_le_iff_le_slot sp hc0 _).2 (by rw [hcs])) (lt_of_not_ge fun h => ?_)
    (hcj.trans hjb)
  have := (AC.ts_le_iff_le_slot sp hc0 _).1 h
  push_cast at this
  omega

/-- The label of a lock write by a time `≤ t_s + Δ` is at most `s`. -/
private theorem lockWithin_label_le (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {D : AC.Blk sp.n (List (FG.Att sp.n))} {l : Nat} {τ : Time}
    (hD : LockWithin tr H D l τ) (hτ : τ ≤ sp.ts s + sp.Δ) : l ≤ s := by
  obtain ⟨O, hO, -⟩ := hD.below_origin hrun hnc
  obtain ⟨x, k, CV, -, hkτ, hR | hOp⟩ := originWithin_iff.1 hO
  · have := result_label_le hR (hkτ.trans hτ)
    omega
  · have h := optimistic_label_le hrun hOp (hkτ.trans hτ)
    have hs : sp.slot (sp.ts s + sp.Δ) = s := by
      simpa using (AC.slot_arithmetic sp s).1 1 (by omega)
    rw [hs] at h
    exact h

/-- **The start of the proposal walk of slot `s ≥ σ + 1` is below a member of the old family**,
at a proposal at `t_s ∈ [t₁, b]`: `F` by `seeded_reader_old`; a live lock block is below the
proposer's lock write of the lock's slot, of a label in `[r, s)` (`SeededRun.live_label`,
`proposal_locks_slot_of`), so below a member of the old family (`old_cover`). -/
theorem seeded_start_old
    (hS : SeededRun tr H proposer dg g ΔF T r σ t₁ b K (cm := cm) (βK := βK) (ini := ini))
    (hs : σ + 1 ≤ s)
    (hp : p ∈ H (tr.time i)) (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (ht₁ : t₁ ≤ tr.time i) (hb : tr.time i ≤ b) :
    ∃ O, SeededOld tr H g r b s O ∧ Anc (tr.HonestBlocksAt H) d.start O := by
  have hΔ := sp.toParams.hΔ
  have hrun := hS.run
  have hnc := hS.noColl
  have h0 := hrun.time_nonneg i
  have hi : ∀ k < i, tr.time k ≤ tr.time i := fun _ h => hrun.time_mono h.le
  have hdt : sp.ts (r + sp.k : Nat) ≤ tr.time i := hS.drain.trans ht₁
  have hold := seeded_reader_old hS hs hdt hi (by linarith) hb hp (hS.called hp hdt le_rfl)
    (proposer_row_labels hS hp hc hcall hti hb (by have := hS.seed.timing.2.1; omega))
  obtain ⟨hΦ, hΦU⟩ := frameIn_at hrun hnc hp hc
  obtain ⟨A₁, hA₁, hst, -⟩ := acProposal_walk hd
  rw [hst]
  rcases anchor_mem ℓp.frame A₁ (tr.time i) with hL | hf
  · obtain ⟨l, hl, hlive, D', hD', hLD'⟩ :=
      proposal_live_lock_below_at hrun hnc hp hΦ hΦU hA₁ _ hL
    have hlr := hS.live_label hp hdt hl hlive
    have hls := Compose.proposal_locks_slot_of (hrun.upTo h0) (hnc.upTo _)
      hp
      (by rw [RunTrace.upTo_projAC]; exact (Trace.upTo_callAt_of_le _ le_rfl).mpr hc) hcall
      (by rw [RunTrace.upTo_projAC, projAC_upTo_state hrun le_rfl]; exact hd) hti
      (by rw [RunTrace.upTo_projAC]
          exact AC.CommitteePAt.upTo hrun.time_mono hrun.antitone hS.facts.hP _)
      (by
        rw [← hS.facts.hsize s]
        have hts1 : sp.ts (s + 1 : Nat) = sp.ts s + 4 * sp.Δ := by
          simp only [ACParams.ts]; push_cast; ring
        exact hS.committee.two_in_slot (by have := hS.seed.timing.2.1; omega) hti.ge
          (by linarith) hb) l
      (by rw [Trace.upTo_state tr p hi]; exact hl)
    obtain ⟨O, hO, hD'O⟩ := old_cover (s := s) (l := l.slot) (τ := tr.time i) hrun hnc
      (.of_lock hlr hD')
      (by omega) (by linarith) hb
    exact ⟨O, hO, hLD'.trans hD'O⟩
  · rw [Set.mem_singleton_iff.1 hf, frame_of_projAC_at hrun hp hc]
    exact hold.1

/-- **A voter's anchor is below a block above the old family, or on `P`'s chain above it**, at a
vote of slot `s ≥ σ + 1` at a time in `[t₁, b]` whose earlier slot-`s` votes by nodes honest at
them are `P`: `F` is below a member of the old family (`seeded_reader_old`); a lock block of
another slot is below the voter's lock write of a label in `[r, s)`, below a member of the old
family; a lock of slot `s` is below an optimistic selection, supported by an honest earlier voter
of slot `s`, whose vote is `P`. -/
theorem seeded_vote_anchor
    (hS : SeededRun tr H proposer dg g ΔF T r σ t₁ b K (cm := cm) (βK := βK) (ini := ini))
    (hs : σ + 1 ≤ s)
    {P D : AC.Blk sp.n (List (FG.Att sp.n))} (hPU : P ∈ tr.HonestBlocksAt H)
    (hDP : Anc (tr.HonestBlocksAt H) D P)
    (hDold : ∀ O, SeededOld tr H g r b s O → Anc (tr.HonestBlocksAt H) O D)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j)) {ℓy : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hcy : AC.CastAt tr.projAC y j ℓy e)
    (hes : e.msg.slot = s) (ht₁ : t₁ ≤ tr.time j) (hjb : tr.time j ≤ b)
    (hE : ∀ x j' e', j' < j → HVoteAt tr H x j' e' → e'.msg.slot = s → e'.msg.head = P.root) :
    Anc (tr.HonestBlocksAt H) (AC.getAnchor sp e.readPoint ℓy.frame (tr.time j)) D ∨
      (Anc (tr.HonestBlocksAt H) D (AC.getAnchor sp e.readPoint ℓy.frame (tr.time j)) ∧
        Anc (tr.HonestBlocksAt H) (AC.getAnchor sp e.readPoint ℓy.frame (tr.time j)) P ∧
        P ∈ tr.HonestBlocksAt H) := by
  have hΔ := sp.toParams.hΔ
  have hrun := hS.run
  have hnc := hS.noColl
  have hm := hrun.time_mono
  have hd := hrun.time_nonneg j
  have hi : ∀ k < j, tr.time k ≤ tr.time j := fun _ h => hm h.le
  have hdt : sp.ts (r + sp.k : Nat) ≤ tr.time j := hS.drain.trans ht₁
  have hjt : tr.time j ≤ sp.ts s + sp.Δ := hes ▸ (cast_head_fcRoot_at hrun hnc hy hcy).2
  have hs0 : 0 < s := by have := hS.seed.timing.2.1; omega
  have hU := honestBlocksAt_coherent hrun hnc
  have hold := seeded_reader_old hS hs hdt hi hjt hjb hy (hS.called hy hdt le_rfl)
    (voter_row_labels hS hy hcy hes hs0 hjb (by have := hS.seed.timing.2.1; omega))
  obtain ⟨hΦ, hΦU⟩ := frameIn_at hrun hnc hy hcy.1
  have hfr := frame_of_projAC_at hrun hy hcy.1
  have hat := anchor_tree hΦ e.readPoint (tr.time j)
  have haS := anchor_mem ℓy.frame e.readPoint (tr.time j)
  generalize AC.getAnchor sp e.readPoint ℓy.frame (tr.time j) = a at hat haS ⊢
  rcases haS with ⟨-, l', ⟨l, hl, B, hB, hBr, hlive, rfl⟩, hl'r⟩ | haf
  swap
  · left
    rw [Set.mem_singleton_iff.1 haf, hfr]
    obtain ⟨O, hO, hfO⟩ := hold.1
    exact hfO.trans (hDold O hO)
  obtain rfl : a = ℓy.frame.viableAncestor B :=
    hΦ.coherent.1 hat (AC.viableAncestor_anc hΦ hB).1 hl'r.symm
  have haB : Anc (tr.HonestBlocksAt H) (ℓy.frame.viableAncestor B) B :=
    Anc.mono hΦU (AC.anc_viableAncestor _ B)
  have hrun' := acRun_upTo hrun hnc hd
  have hr' := hrun'.localRun
  have hcy' : AC.CastAt (tr.projAC.upTo (tr.time j)) y j ℓy e := AC.upTo_castAt.mpr ⟨le_rfl, hcy⟩
  have hsub := upTo_subset hrun hd
  have hBP : B ∈ (tr.upTo (tr.time j)).HonestBlocks (H (tr.time j)) :=
    mem_upTo_of_frame hrun hy le_rfl hcy.1 hB
  by_cases hls : l.slot = s
  · -- a lock of slot `s`: below an optimistic selection with an honest earlier supporter
    obtain ⟨Φ', A', D', -, hΦ'U, -, h34, hpool, hsubA, L, hLU, hLr, hLD'⟩ :=
      AC.lock_origin_readPoint hrun' hy hcy' l hl (by rw [hes, hls]; omega)
    obtain rfl : L = B := hr'.coherent.1 hLU hBP (hLr.trans hBr.symm)
    obtain ⟨k₀, hk₀, hsubk⟩ := hsubA
    have hOK : AC.optimisticVoters sp A' Φ' l.slot D' ⊆ K.committee l.slot := by
      rintro x ⟨v, hv, rfl, -⟩
      have hv' := hsubk hv
      rw [Trace.upTo_state tr.projAC y (fun _ hk' => hm (by omega))] at hv'
      exact hS.facts.hP.1 _ y hy (k₀ + 1) (fun _ hk' => hm (by omega)) l.slot v hv'
    have hsj : sp.slot (tr.time j) = s := ((castAt_spec_at hrun hnc hy hcy).2.1).symm.trans hes
    have hf := hS.facts.hsize l.slot ▸ hS.committee.two_in_slot
      (m := l.slot) (d := tr.time j) (by have := hS.seed.timing.2.1; omega)
      ((AC.ts_le_iff_le_slot sp hd _).2 (by rw [hsj, hls]))
      (lt_of_not_ge fun h => by
        have := (AC.ts_le_iff_le_slot sp hd _).1 h
        push_cast at this
        omega) hjb
    obtain ⟨x, ⟨v, hv, rfl, R, hR, hRr, hDR⟩, hxH⟩ :=
      Set.exists_mem_notMem_of_ncard_lt_ncard (s := K.committee l.slot ∩ (H (tr.time j))ᶜ)
        (t := AC.optimisticVoters sp A' Φ' l.slot D') (by omega)
    have hvH : v.val ∈ H (tr.time j) := by
      by_contra hn
      exact hxH ⟨hOK ⟨v, hv, rfl, R, hR, hRr, hDR⟩, hn⟩
    obtain ⟨hvs, j', hj', e', hv', rfl⟩ := hpool v hv hvH
    obtain ⟨hj'd, hv'⟩ := AC.upTo_voteAt.mp hv'
    have hhead := hE _ j' e' hj' (hVoteAt_iff.2 ⟨hrun.antitone hj'd hvH, hv'⟩) (hvs.trans hls)
    obtain rfl : R = P := hU.1 (hsub (hΦ'U hR)) hPU (hRr.trans hhead)
    have haP := haB.trans (Anc.mono hsub (hLD'.trans (Anc.mono hΦ'U hDR)))
    rcases Anc.total hU haP hDP with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, haP, hPU⟩
  · -- a lock of another slot: below the voter's lock write of a label in `[r, s)`
    left
    have hsj : sp.slot (tr.time j) = s := ((castAt_spec_at hrun hnc hy hcy).2.1).symm.trans hes
    obtain ⟨l₁, hl₁, hs₁, B₁, hB₁, hB₁r, B', hB', hB'r, hB'B₁⟩ :=
      AC.readPoint_locks_below_stored hr' hy hcy'
        (by change 0 < sp.slot (tr.time j); rw [hsj]; exact hs0) l hl
        (by change l.slot ≠ sp.slot (tr.time j); rw [hsj]; exact hls)
    have hlr : r ≤ l₁.slot := by
      rw [← hs₁]
      exact handover_live_lock_label_at hS.seed.toHandoverCore hy hcy (by omega)
        ({ l with block := (ℓy.frame.viableAncestor B).root } : AC.Lock)
        ⟨l, hl, B, hB, hBr, hlive, rfl⟩
    obtain rfl : B' = B := hΦ.coherent.1 hB' hB (hB'r.trans hBr.symm)
    rw [projAC_upTo_state hrun le_rfl, projAC_state_at hrun hy] at hl₁
    obtain ⟨L₁, hL₁, hL₁r, D₁, hD₁, hL₁D₁⟩ := lock_write_at hrun hnc hd hi hy l₁ hl₁
    obtain rfl : L₁ = B₁ :=
      hU.1 (mem_honestBlocksAt hrun hy hL₁) (hΦU hB₁) (hL₁r.trans hB₁r.symm)
    have hle := lockWithin_label_le hrun hnc hD₁ hjt
    obtain ⟨O, hO, hD₁O⟩ := old_cover (s := s) (l := l₁.slot) (τ := tr.time j) hrun hnc
      (.of_lock hlr hD₁)
      (by omega) (by linarith) hjb
    exact (haB.trans (Anc.mono hΦU hB'B₁)).trans (hL₁D₁.trans (hD₁O.trans (hDold O hO)))

/-- The voter facts of the suffix lemmas at a vote of slot `s ≥ σ + 1` at a time in `[t₁, b]`,
when every member of the old family is below `Q`: the frame root is below `Q`, and every held
block above `Q` is viable (`seeded_reader_old`). -/
private theorem seeded_voter_facts
    (hS : SeededRun tr H proposer dg g ΔF T r σ t₁ b K (cm := cm) (βK := βK) (ini := ini))
    (hs : σ + 1 ≤ s) {Q : AC.Blk sp.n (List (FG.Att sp.n))}
    (hpass : ∀ O, SeededOld tr H g r b s O → Anc (tr.HonestBlocksAt H) O Q)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j)) {ℓy : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hcy : AC.CastAt tr.projAC y j ℓy e)
    (hes : e.msg.slot = s) (ht₁ : t₁ ≤ tr.time j) (hjb : tr.time j ≤ b) :
    Anc (tr.HonestBlocksAt H) ℓy.frame.F Q ∧
      ∀ B ∈ (tr.state y j).fg.tree, Anc (tr.HonestBlocksAt H) Q B →
        (tr.state y j).fg.IsViable B := by
  have hdt : sp.ts (r + sp.k : Nat) ≤ tr.time j := hS.drain.trans ht₁
  have hjt : tr.time j ≤ sp.ts s + sp.Δ := hes ▸ (cast_head_fcRoot_at hS.run hS.noColl hy hcy).2
  have hs0 : 0 < s := by have := hS.seed.timing.2.1; omega
  have hR := seeded_reader_old hS hs hdt (fun _ h => hS.run.time_mono h.le) hjt hjb hy
    (hS.called hy hdt le_rfl)
    (voter_row_labels hS hy hcy hes hs0 hjb (by have := hS.seed.timing.2.1; omega))
  refine ⟨?_, fun B hB hQB => hR.2 B hB fun O hO => (hpass O hO).trans hQB⟩
  rw [frame_of_projAC_at hS.run hy hcy.1]
  obtain ⟨O, hO, hfO⟩ := hR.1
  exact hfO.trans (hpass O hO)

/-- **The honest votes of a slot `s ≥ σ + 1` after a hand-over are the proposal**: for the
proposal `P` of slot `s` at `t_s ≥ t₁` by a proposer honest at `t_s + Δ ≤ b`, every slot-`s` vote
of a node honest at its vote is `P` (`honest_votes_eq_proposal_of`), with the pivot over the old
family (`pivot_of`), the viability from `seeded_reader_old`, and the suffix lemmas under the
service from `ḡ`. -/
theorem seeded_votes_eq_proposal
    (hS : SeededRun tr H proposer dg g ΔF T r σ t₁ b K (cm := cm) (βK := βK) (ini := ini))
    (hs : σ + 1 ≤ s) {k : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hp : p ∈ H (sp.ts s + sp.Δ)) (hP : tr.ProposesAt p k P) (hPs : P.slot = s)
    (ht₁ : t₁ ≤ sp.ts s) (hsb : sp.ts s + sp.Δ ≤ b) :
    ∀ x j e, HVoteAt tr H x j e → e.msg.slot = s → e.msg.head = P.root := by
  have hΔ := sp.toParams.hΔ
  have hrun := hS.run
  have hnc := hS.noColl
  have hU := honestBlocksAt_coherent hrun hnc
  have hkt : tr.time k = sp.ts s := by rw [hP.2.2, sp.slotTime_eq, hPs]; rfl
  have hpk : p ∈ H (tr.time k) := hrun.antitone (by rw [hkt]; linarith) hp
  obtain ⟨i, ℓp, d, pay, hc, hcall, hd, hti, hPQ, -⟩ := proposal_data_at hrun hpk hP hPs
  have hib : tr.time i ≤ b := by rw [hti]; linarith
  have hpi : p ∈ H (tr.time i) := hrun.antitone (by rw [hti]; linarith) hp
  have hti₁ : t₁ ≤ tr.time i := hti ▸ ht₁
  obtain ⟨hs0, hrs, hga, -⟩ := hS.slot_timing hs
  obtain ⟨hΦp, hΦpU⟩ := frameIn_at hrun hnc hpi hc
  obtain ⟨hstart, hsQ⟩ := acProposal_start_anc_head hΦp hd
  have hQt : d.head ∈ ℓp.frame.tree := mem_of_anc_left hsQ hstart
  have hPU := proposal_honest_at hrun hnc hpk hP
  have hQP : Anc (tr.HonestBlocksAt H) d.head P := .single ⟨hΦpU hQt, hPU, hPQ⟩
  have hpass := fun O (hO : SeededOld tr H g r b s O) =>
    seeded_walk_passes hS hs hpi hc hcall hd hti hti₁ hib hO
  have hextV : ∀ X, SeededOld tr H g r b s X → ∀ y j e, HVoteAt tr H y j e → tr.time j ≤ b →
      e.msg.slot = s → AC.VoteExtends (tr.HonestBlocksAt H) e.msg X := by
    intro X hX y j e hv hjb hes
    obtain ⟨l, hl, hXm⟩ := hX.member hrun (by linarith) hrs
    exact hS.inv.vote_extends X l hXm y j e hv hjb (by omega)
  have hvt₁ : ∀ y j ℓy e, y ∈ H (tr.time j) → AC.CastAt tr.projAC y j ℓy e → e.msg.slot = s →
      t₁ ≤ tr.time j := fun y j ℓy e hy hcy hes => by
    have h := (castAt_spec_at hrun hnc hy hcy).2.1
    rw [hes] at h
    exact ht₁.trans ((AC.ts_le_iff_le_slot sp (hrun.time_nonneg j) _).2 (by rw [← h]))
  have hrd := seeded_reader_old hS hs (hS.drain.trans hti₁) (fun _ h => hrun.time_mono h.le)
    (by linarith) hib hpi (hS.called hpi (hS.drain.trans hti₁) le_rfl)
    (proposer_row_labels hS hpi hc hcall hti hib (by have := hS.seed.timing.2.1; omega))
  obtain ⟨A₁, -, hst, -⟩ := acProposal_walk hd
  obtain ⟨D, hsD, hDQ, hviab, hvot⟩ := pivot_of hrun hnc hp hc hd hti hPQ
    (Old := SeededOld tr H g r b s) hpass
    (fun X hX y j e hv hjb hes => by
      rcases hX with rfl | hO
      · obtain ⟨O, hO, hsO⟩ := seeded_start_old hS hs hpi hc hcall hd hti hti₁ hib
        obtain ⟨Hd, hHd, hHdr, hOH⟩ := hextV O hO y j e hv hjb hes
        exact ⟨Hd, hHd, hHdr, hsO.trans hOH⟩
      · exact hextV X hO y j e hv hjb hes)
    (fun D hDt hsD hDold X hDX hXQ => by
      have hXt : X ∈ ℓp.frame.tree := mem_of_anc_left hDX hDt
      have hfX : ℓp.frame.Anc ℓp.frame.F X := by
        have h := AC.fcRoot_anc_getAnchor hΦp A₁ (tr.time i)
        rw [← hst] at h
        exact (h.trans hsD).trans hDX
      have hfl := hrd.2 X (by rw [frame_of_projAC_at hrun hpi hc] at hXt; exact hXt.1)
        fun O hO => (hDold O hO).trans (Anc.mono hΦpU hDX)
      rw [frame_of_projAC_at hrun hpi hc] at hXt hfX ⊢
      obtain ⟨hXs, hFX⟩ := hXt
      exact ⟨hXs, hFX, hfl⟩)
    (fun D hDt hDQ hDold y j ℓy e hy hcy hjb hes hE =>
      seeded_vote_anchor hS hs hPU ((Anc.mono hΦpU hDQ).trans hQP) hDold hy hcy hes
        (hvt₁ y j ℓy e hy hcy hes) hjb hE)
  intro x j e hv hes
  have hjb : tr.time j ≤ b := by
    obtain ⟨hx, ℓx, hcx⟩ := hVoteAt_iff.1 hv
    have h := (cast_head_fcRoot_at hrun hnc hx hcx).2
    rw [hes] at h
    linarith
  refine honest_votes_eq_proposal_of hrun hnc hp hP hPs hc hd hti hPQ hsD hDQ hvot
    (fun y j ℓy e hy hcy hes hjb hdeadline => ?_) (fun y j ℓy e hy hcy hes hjb => ?_)
    (fun y j ℓy e hy hcy hes hjb hdeadline => ?_) x j e hv hes hjb
  · obtain ⟨hfcQ, hflQ⟩ :=
      seeded_voter_facts hS hs hpass hy hcy hes (hvt₁ y j ℓy e hy hcy hes) hjb
    exact suffix_agree_from hrun hnc hS.sync hp hP hPs hc hcall hd hti hPQ hsD hDQ hviab hy hcy
      hes hdeadline hib hjb hga hfcQ hflQ
  · obtain ⟨hfcQ, hflQ⟩ :=
      seeded_voter_facts hS hs hpass hy hcy hes (hvt₁ y j ℓy e hy hcy hes) hjb
    exact proposal_at_voter_from hrun hnc hS.sync hp hP hPs hc hd hti hPQ hy hcy hes hjb hga
      hfcQ hflQ
  · obtain ⟨hfcQ, hflQ⟩ :=
      seeded_voter_facts hS hs hpass hy hcy hes (hvt₁ y j ℓy e hy hcy hes) hjb
    exact fun B => old_child_ineligible_from hrun hnc hS.sync hp hP hPs hc hcall hd hti hPQ hDQ
      hviab hy hcy hes hdeadline hib hjb hga hfcQ hflQ (B := B)

end Consensus.Goldilocks.Compose.Growing

end
