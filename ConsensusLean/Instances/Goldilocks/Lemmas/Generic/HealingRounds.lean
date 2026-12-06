module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.Healing
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingLeaves
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HeldStoreGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.StoreCache
import ConsensusLean.Instances.Goldilocks.Lemmas.Common.StatementsBundle
import ConsensusLean.Instances.Goldilocks.Lemmas.FGChain.QuorumMargin
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.Compose.Retention
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.FinalityPair
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Prefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Deadline
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Generic healing rounds

The healing leaves over any healing supplier: for any node AC `A`, run predicate
`runs : ACRun A sg` and supplier `O : ACHealing A sg runs`, each theorem's type is the generic leaf
Prop over `O` (Milestones/Statements/Generic/Healing.lean). The proofs read the node run through
`ACRun.run_local` and apply the run-level leaves of `HealingLeaves`.

Leaves 8 and 9 (`rounds_le_warm_proposal_at_of_healing`, `report_kind_of_warm_at_of_healing`)
are proved over any `ACHealing`: its `proposal_height` puts a warm honest proposal at or
above `h_max − 1` and above `h_j` of its proposer. At a constant merged key `v ≥ 2HZ` the
proposer's store has `HZ + 1 ≤ floor + r(v)` (`pred_add_riseRounds_of_key`); a report at
the proposal's height above it is at or above the reader's floor, so above `h_j`, or at it
with `J` below the report (`ACHealing.report_in_frame`).

Leaf 10 (`reset_of_high_proposal_at_of_healing`), over any `ACHealing`: the leaf's premises are
`Premises`, so `ACHealing.report_follow` gives a node honest at the horizon a report above a warm
high proposal by the next slot's report deadline. The reader is honest at `c_z` and at the report,
the report is at least as high as the proposal in its store, and leaf 6 gives the reset.

Leaf 11 (`round_of_warm_at_of_healing`), over any `ACHealing`: an honest proposal comes from the
proposal call just before its block cut, and its parent is that call's duty head
(`proposalHead_of_proposesAt`). `ACHealing.report_follow` puts a report above the warm proposal
and below that head for every node honest at the later proposal; leaf 4, with leaf 9 for the
report kind, makes each report a row of the warm proposal or strictly higher, and leaf 5 crosses
one height. The report-delivery spacing `t_{s+1} + 2Δ + ΔF ≤ t_{s+δt}` gives the row deadline and
`δt ≥ 2`, so the later proposal is at or after `c_z`.
-/

namespace Consensus.Goldilocks.Generic

private theorem selected_step_bits {gp : FG.FGParams} {ι : Type} {K : QuorumFamily ι gp.n}
    (E : FGExecution gp K) {c : List E.Block} {s t : E.State} {B : E.Block}
    (hr : E.replay c = some s) (ht : E.step s B = some t) :
    ((E.view t).h = (E.view s).h ∧ ∀ v ∈ (E.view t).prog ∪ (E.view t).target,
      v ∈ (E.view s).prog ∪ (E.view s).target ∨
        ∃ a ∈ (E.block B).atts, a.val = v ∧ a.h = (E.view s).h) ∨
    ((E.view t).h = (E.view s).h + 1 ∧ (E.view t).prog ∪ (E.view t).target = ∅ ∧
      ∃ Q, (K.model (E.index s)).Q Q ∧ ∀ v ∈ Q,
        v ∈ (E.view s).prog ∪ (E.view s).target ∨
          ∃ a ∈ (E.block B).atts, a.val = v ∧ a.h = (E.view s).h) := by
  classical
  have hbits := Healing.foldl_processAtt_bits
    { E.view s with s := (E.block B).slot } (E.block B).atts
  have hsub := FG.ChainState.foldl_processAtt_target_subset
    { E.view s with s := (E.block B).slot } (E.block B).atts (E.invariant hr).target_subset
  rw [(E.step_sound _ _ _ ht).2.2]
  obtain ⟨f, p, q, he⟩ := FG.ChainState.foldl_processAtt_eq
    { E.view s with s := (E.block B).slot } (E.block B).atts
  rw [he] at hbits hsub ⊢
  dsimp only at hbits hsub ⊢
  obtain ⟨F, hF, σ, rfl, -, hc⟩ := @FG.QuorumStep.heightEvents_cases gp.n
    (K.model (E.index s)).Q (Classical.decPred _) gp.δt
    { E.view s with s := (E.block B).slot, L := (E.block B).root, fin := f, prog := p, target := q }
  dsimp only at hc
  rcases hc with ⟨hj, he'⟩ | ⟨-, hp, he'⟩ | ⟨-, -, he'⟩ <;> rw [he']
  · exact Or.inr ⟨rfl, by simp [FG.ChainState.advance], _,
      ((FG.QuorumStep.justifies_iff _ _).1 hj).1,
      fun v hv => hbits.2 v (Finset.mem_union_right _ hv)⟩
  · exact Or.inr ⟨rfl, by simp [FG.ChainState.advance], _,
      ((FG.QuorumStep.timesOut_iff _ _ _).1 hp).1,
      fun v hv => hbits.2 v (Finset.mem_union_left _ hv)⟩
  · exact Or.inl ⟨rfl, hbits.2⟩

/-- Every height below a selected replay has an honest attestation on that
replay, provided each actual pre-step quorum has an honest signer. The full
execution state and its configuration are retained throughout induction. -/
theorem honest_row_below_replay_with {P : Params} {ι : Type} {K : QuorumFamily ι P.n}
    (E : FGExecution P.fg K) (V : Set (Fin P.n))
    {c : List E.Block} {s : E.State} (hr : E.replay c = some s)
    (hhonest : ∀ d B s, d ++ [B] <+: c → E.replay d = some s →
      ∀ Q, (K.model (E.index s)).Q Q → ∃ v ∈ Q, v ∈ V)
    {h : Nat} (h1 : 1 ≤ h) (hh : h < (E.view s).h) :
    ∃ B ∈ c, ∃ a ∈ (E.block B).atts, a.val ∈ V ∧ a.h = h := by
  suffices key :
      (∀ v ∈ (E.view s).prog ∪ (E.view s).target,
        ∃ B ∈ c, ∃ a ∈ (E.block B).atts, a.val = v ∧ a.h = (E.view s).h) ∧
      (∀ h, 1 ≤ h → h < (E.view s).h →
        ∃ B ∈ c, ∃ a ∈ (E.block B).atts, a.val ∈ V ∧ a.h = h) from key.2 h h1 hh
  apply E.replay_induction (P := fun c s =>
    (∀ d B s, d ++ [B] <+: c → E.replay d = some s →
      ∀ Q, (K.model (E.index s)).Q Q → ∃ v ∈ Q, v ∈ V) →
    (∀ v ∈ (E.view s).prog ∪ (E.view s).target,
      ∃ B ∈ c, ∃ a ∈ (E.block B).atts, a.val = v ∧ a.h = (E.view s).h) ∧
    (∀ h, 1 ≤ h → h < (E.view s).h →
      ∃ B ∈ c, ∃ a ∈ (E.block B).atts, a.val ∈ V ∧ a.h = h)) ?_ ?_ hr hhonest
  · intro _
    rw [E.initial_view]
    constructor
    · simp [FG.ChainState.init]
    · intro h h1 hh
      simp only [FG.ChainState.init] at hh
      omega
  intro c s B t hc ih ht hhonest
  have ih := ih (fun d X s hd hs => hhonest d X s
    (hd.trans (List.prefix_append c [B])) hs)
  have old : ∀ v, v ∈ (E.view s).prog ∪ (E.view s).target ∨
      (∃ a ∈ (E.block B).atts, a.val = v ∧ a.h = (E.view s).h) →
      ∃ W ∈ c ++ [B], ∃ a ∈ (E.block W).atts, a.val = v ∧ a.h = (E.view s).h := by
    rintro v (hv | ⟨a, ha, hav, hah⟩)
    · obtain ⟨W, hW, a, ha, hav, hah⟩ := ih.1 v hv
      exact ⟨W, List.mem_append_left _ hW, a, ha, hav, hah⟩
    · exact ⟨B, by simp, a, ha, hav, hah⟩
  rcases selected_step_bits E hc ht with ⟨he, hbits⟩ | ⟨he, hnil, Q, hQ, hbits⟩
  · refine ⟨fun v hv => he ▸ old v (hbits v hv), fun h h1 hh => ?_⟩
    obtain ⟨W, hW, a, ha, hav, hah⟩ := ih.2 h h1 (he ▸ hh)
    exact ⟨W, List.mem_append_left _ hW, a, ha, hav, hah⟩
  · refine ⟨fun v hv => absurd hv (Finset.eq_empty_iff_forall_notMem.1 hnil v),
      fun h h1 hh => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 (he ▸ hh) with hh | rfl
    · obtain ⟨W, hW, a, ha, hav, hah⟩ := ih.2 h h1 hh
      exact ⟨W, List.mem_append_left _ hW, a, ha, hav, hah⟩
    · obtain ⟨v, hv, hvV⟩ := hhonest c B s ⟨[], by simp⟩ hc Q hQ
      obtain ⟨W, hW, a, ha, hav, hah⟩ := old v (hbits v hv)
      exact ⟨W, hW, a, ha, hav ▸ hvV, hah⟩

private theorem fold_progress_rows {n : Nat} (σ : FG.ChainState n) (atts : List (FG.Att n)) :
    ∀ v ∈ (atts.foldl FG.ChainState.processAtt σ).prog,
      v ∈ σ.prog ∨ ∃ a ∈ atts, a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th := by
  induction atts generalizing σ with
  | nil => exact fun _ h => Or.inl h
  | cons a as ih =>
    obtain ⟨f, p, q, he⟩ := FG.ChainState.foldl_processAtt_eq σ [a]
    have hh : (σ.processAtt a).h = σ.h := by simpa using congrArg FG.ChainState.h he
    have hT : (σ.processAtt a).Th = σ.Th := by simpa using congrArg FG.ChainState.Th he
    intro v hv
    rcases ih (σ.processAtt a) v hv with hv | ⟨b, hb, hbv, hbh, hbT⟩
    · have hbit : v ∈ σ.prog ∨ (a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th) := by
        unfold FG.ChainState.processAtt at hv
        dsimp only at hv
        repeat' split at hv
        all_goals simp_all
        all_goals aesop
      exact hbit.imp_right fun h => ⟨a, List.mem_cons_self, h⟩
    · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hbv, hbh.trans hh, hbT.trans hT⟩

private theorem selected_progress_rows {gp : FG.FGParams} {ι : Type} {K : QuorumFamily ι gp.n}
    (E : FGExecution gp K) {c : List E.Block} {s : E.State}
    (hr : E.replay c = some s) :
    ∀ v ∈ (E.view s).prog, ∃ W ∈ c, ∃ a ∈ (E.block W).atts,
      a.val = v ∧ a.h = (E.view s).h ∧ a.T = (E.view s).Th := by
  apply E.replay_induction (P := fun c s =>
    ∀ v ∈ (E.view s).prog, ∃ W ∈ c, ∃ a ∈ (E.block W).atts,
      a.val = v ∧ a.h = (E.view s).h ∧ a.T = (E.view s).Th) ?_ ?_ hr
  · rw [E.initial_view]
    simp [FG.ChainState.init]
  intro c s B t hc ih ht v hv
  classical
  have hbits := fold_progress_rows
    { E.view s with s := (E.block B).slot } (E.block B).atts
  rw [(E.step_sound _ _ _ ht).2.2] at hv ⊢
  obtain ⟨f, p, q, he⟩ := FG.ChainState.foldl_processAtt_eq
    { E.view s with s := (E.block B).slot } (E.block B).atts
  rw [he] at hv ⊢
  dsimp only at hv ⊢
  obtain ⟨F, hF, σ, rfl, -, hcase⟩ := @FG.QuorumStep.heightEvents_cases gp.n
    (K.model (E.index s)).Q (Classical.decPred _) gp.δt
    { E.view s with s := (E.block B).slot, L := (E.block B).root, fin := f, prog := p, target := q }
  rcases hcase with ⟨_, he'⟩ | ⟨_, _, he'⟩ | ⟨_, _, he'⟩ <;> rw [he'] at hv ⊢
  · simp [FG.ChainState.advance] at hv
  · simp [FG.ChainState.advance] at hv
  have hvp : v ∈ ((E.block B).atts.foldl FG.ChainState.processAtt
      { E.view s with s := (E.block B).slot }).prog := by simpa [he] using hv
  rcases hbits v hvp with hv | ⟨a, ha, hav, hah, haT⟩
  · obtain ⟨W, hW, a, ha, hav, hah, haT⟩ := ih v hv
    exact ⟨W, List.mem_append_left _ hW, a, ha, hav, hah, haT⟩
  · exact ⟨B, by simp, a, ha, hav, hah, haT⟩

private theorem selected_cross_rows {gp : FG.FGParams} {ι : Type} {K : QuorumFamily ι gp.n}
    (E : FGExecution gp K) {c : List E.Block} {s t : E.State} {B : E.Block}
    (hr : E.replay c = some s) (ht : E.step s B = some t)
    (hh : (E.view s).h < (E.view t).h) :
    ∃ Q, (K.model (E.index s)).Q Q ∧ ∀ v ∈ Q,
      ∃ W ∈ c ++ [B], ∃ a ∈ (E.block W).atts,
        a.val = v ∧ a.h = (E.view s).h ∧ a.T = (E.view s).Th := by
  classical
  have hbits := fold_progress_rows
    { E.view s with s := (E.block B).slot } (E.block B).atts
  have hsub := FG.ChainState.foldl_processAtt_target_subset
    { E.view s with s := (E.block B).slot } (E.block B).atts (E.invariant hr).target_subset
  rw [(E.step_sound _ _ _ ht).2.2] at hh
  obtain ⟨f, p, q, he⟩ := FG.ChainState.foldl_processAtt_eq
    { E.view s with s := (E.block B).slot } (E.block B).atts
  rw [he] at hh hbits hsub
  dsimp only at hh hbits hsub
  have rows : ∀ v ∈ p, ∃ W ∈ c ++ [B], ∃ a ∈ (E.block W).atts,
      a.val = v ∧ a.h = (E.view s).h ∧ a.T = (E.view s).Th := by
    intro v hv
    rcases hbits v hv with hv | ⟨a, ha, hav, hah, haT⟩
    · obtain ⟨W, hW, a, ha, hav, hah, haT⟩ := selected_progress_rows E hr v hv
      exact ⟨W, List.mem_append_left _ hW, a, ha, hav, hah, haT⟩
    · exact ⟨B, by simp, a, ha, hav, hah, haT⟩
  obtain ⟨F, hF, σ, rfl, -, hc⟩ := @FG.QuorumStep.heightEvents_cases gp.n
    (K.model (E.index s)).Q (Classical.decPred _) gp.δt
    { E.view s with s := (E.block B).slot, L := (E.block B).root, fin := f, prog := p, target := q }
  rcases hc with ⟨hj, he'⟩ | ⟨_, hp, he'⟩ | ⟨_, _, he'⟩
  · exact ⟨q, ((FG.QuorumStep.justifies_iff _ _).1 hj).1, fun v hv => rows v (hsub hv)⟩
  · exact ⟨p, ((FG.QuorumStep.timesOut_iff _ _ _).1 hp).1, rows⟩
  · rw [he'] at hh
    exact (Nat.lt_irrefl _ hh).elim

/-- Crossing above a replayed entry height retains an honest row naming that entry's root.
Only quorums tested before actual accepted steps need an honest signer. -/
theorem honest_row_of_left_replay_with {P : Params} {ι : Type} {K : QuorumFamily ι P.n}
    (E : FGExecution P.fg K) (V : Set (Fin P.n))
    {c d : List E.Block} {s entry : E.State}
    (hr : E.replay c = some s) (hd : d <+: c) (he : E.replay d = some entry)
    (hhonest : ∀ p B pre, p ++ [B] <+: c → E.replay p = some pre →
      ∀ Q, (K.model (E.index pre)).Q Q → ∃ v ∈ Q, v ∈ V)
    (hlt : (E.view entry).h < (E.view s).h) :
    ∃ W ∈ c, ∃ att ∈ (E.block W).atts,
      att.val ∈ V ∧ att.h = (E.view entry).h ∧ att.T = (E.view entry).Th := by
  suffices key : (E.view entry).h ≤ (E.view s).h ∧
      ((E.view entry).h = (E.view s).h → (E.view entry).Th = (E.view s).Th) ∧
      ((E.view entry).h < (E.view s).h → ∃ W ∈ c, ∃ att ∈ (E.block W).atts,
        att.val ∈ V ∧ att.h = (E.view entry).h ∧ att.T = (E.view entry).Th) from key.2.2 hlt
  clear hlt
  induction c using List.reverseRecOn generalizing s with
  | nil =>
    have hd' := List.prefix_nil.mp hd
    subst d
    have hs : s = entry := Option.some.inj (hr.symm.trans he)
    subst s
    exact ⟨le_rfl, fun _ => rfl, fun h => (Nat.lt_irrefl _ h).elim⟩
  | append_singleton c B ih =>
    by_cases hdc : d.length ≤ c.length
    · have hdp : d <+: c := List.prefix_of_prefix_length_le hd (List.prefix_append c [B]) hdc
      rw [E.replay_append, Option.bind_eq_some_iff] at hr
      obtain ⟨pre, hp, ht⟩ := hr
      obtain ⟨hle, hTh, hrows⟩ := ih hp hdp
        (fun p X st hpre hs => hhonest p X st (hpre.trans (List.prefix_append c [B])) hs)
      rcases E.step_ThSlot ht with ⟨hh, _, hT⟩ | ⟨hh, _, _⟩
      · refine ⟨by omega, fun h => (hTh (by omega)).trans hT.symm, fun h => ?_⟩
        obtain ⟨W, hW, a, ha, hav, hah, haT⟩ := hrows (by omega)
        exact ⟨W, List.mem_append_left _ hW, a, ha, hav, hah, haT⟩
      · refine ⟨by omega, fun h => by omega, fun h => ?_⟩
        by_cases hbefore : (E.view entry).h < (E.view pre).h
        · obtain ⟨W, hW, a, ha, hav, hah, haT⟩ := hrows hbefore
          exact ⟨W, List.mem_append_left _ hW, a, ha, hav, hah, haT⟩
        · have heq : (E.view entry).h = (E.view pre).h := by omega
          obtain ⟨Q, hQ, hQrows⟩ := selected_cross_rows E hp ht (by omega)
          obtain ⟨v, hv, hvV⟩ := hhonest c B pre (List.prefix_refl _) hp Q hQ
          obtain ⟨W, hW, a, ha, hav, hah, haT⟩ := hQrows v hv
          exact ⟨W, hW, a, ha, hav ▸ hvV, hah.trans heq.symm, haT.trans (hTh heq).symm⟩
    · have hlen := hd.length_le
      have hdeq : d = c ++ [B] := hd.eq_of_length (by
        simp only [List.length_append, List.length_singleton] at hlen ⊢
        omega)
      subst d
      have hs : s = entry := Option.some.inj (hr.symm.trans he)
      subst s
      exact ⟨le_rfl, fun _ => rfl, fun h => (Nat.lt_irrefl _ h).elim⟩

/-- Extract the frontier row from an actual held chain replay. Only prefixes
feeding an actual step need honest quorums, not the terminal installed configuration. -/
theorem held_row_below_replay_with {P : Params} {ACP : Type} {ι : Type}
    {K : QuorumFamily ι P.n} (E : FGExecution P.fg K) (st : Store P ACP)
    (embed : NodeBlock P ACP → E.Block)
    (hblock : ∀ B, E.block (embed B) = B.fgView)
    {c : List (NodeBlock P ACP)} {s : E.State}
    (hr : E.replay (c.map embed) = some s)
    (hheld : ∀ B ∈ c, B ∈ st.tree) (V : Set (Fin P.n))
    (hhonest : ∀ d B s, d ++ [B] <+: c.map embed → E.replay d = some s →
      ∀ Q, (K.model (E.index s)).Q Q → ∃ v ∈ Q, v ∈ V)
    {h : Nat} (h1 : 1 ≤ h) (hh : h < (E.view s).h) :
    ∃ B ∈ st.tree, ∃ a ∈ B.fgPayload, a.val ∈ V ∧ a.h = h := by
  obtain ⟨W, hW, a, ha, hav, hah⟩ := honest_row_below_replay_with E V hr hhonest h1 hh
  obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hW
  rw [hblock] at ha
  exact ⟨B, hheld B hB, a, ha, hav, hah⟩

/-- A high report resets within its vote latency for a selected-law run.
The report-to-attest schedule and native entry/replay suppliers are separate
from the timed client argument. -/
theorem reset_of_high_report_within_with {P : Params} {A : NodeAC P}
    {law : OnBlockLaw P A.Payload} {labels : RunTrace.EventLabels A}
    {proposer : Nat → Fin P.n} {dg : Digest (List (FG.Att P.n)) A.Payload}
    {H : Time → Set (Fin P.n)} {sg : A.Msg → Fin P.n} {tr : RunTrace A}
    {ini : Fin P.n → A.State} {ownOrigin : Fin P.n → Nat → A.Blk → Prop}
    (hrun : Growing.LocalRunWith law labels proposer dg H sg tr ini ownOrigin)
    (hwf : ∀ y k att, y ∈ H (tr.time k) → tr.SignAt y k att → att.WellFormed)
    {g D : Time}
    (hrows : ∀ y k att, y ∈ H (max (Healing.cutZ P g) (tr.time k)) →
      tr.SignAt y k att → Healing.Growing.HZ tr H g + 1 < att.h →
      ∃ Y ∈ (tr.state y k).fg.tree, ∃ a ∈ Y.fgPayload,
        a.val ∈ H (max (Healing.cutZ P g) (tr.time k)) ∧
        a.h = Healing.Growing.HZ tr H g + 1)
    (hentry : ∀ y k C s, y ∈ H (tr.time k) → tr.CallAt y k (.fg (.attest C s)) →
      ((tr.state y k).fg.σ ((tr.state y k).fg.σ C.root).Th).h =
        ((tr.state y k).fg.σ C.root).h)
    (hlat : VoteLatencyAt tr H D)
    {y : Fin P.n} {i : Nat} {R : A.Blk}
    (hyz : y ∈ H (max (Healing.cutZ P g) (tr.time i + D)))
    (hR : ReportAt tr y i R)
    (hh : Healing.Growing.HZ tr H g + 1 ≤ ((tr.state y i).fg.σ R.root).h) :
    ∃ a, Healing.Growing.IsReset tr H g a ∧ a ≤ tr.time i + D := by
  obtain ⟨k, -, hk, C, s, hc, hCh, -, -⟩ :=
    hlat.attests y i R hR (hrun.antitone (le_max_right _ _) hyz)
  have hyk := hrun.antitone (max_le_max le_rfl hk) hyz
  obtain ⟨a, ha, hat⟩ := reset_of_high_source_at_with hrun hwf hrows hyk hc
    (hentry y k C s (hrun.antitone (le_max_right _ _) hyk) hc) (hh.trans hCh)
  exact ⟨a, ha, hat.trans hk⟩

/-- A selected proposal crosses the earlier round once historical rows have
been placed in the actual accepted step. A higher parent already crosses it;
otherwise honest supply pays the progress quorum. Replay and row delivery are
native suppliers, not stock transition or cardinality assumptions. -/
theorem round_cross_with {P : Params} {A : NodeAC P} {ι : Type}
    {K : QuorumFamily ι P.n} {tr : RunTrace A} {H : Time → Set (Fin P.n)}
    (facts : SelectedQuorumFacts K tr H) (E : FGExecution P.fg K)
    {s s' : E.State} {X : E.Block} (hstep : E.step s X = some s') {u : Time}
    (hbudget : facts.LiveBudget (E.index s) u) {h : Nat}
    (hparent : h ≤ (E.view s).h)
    (hrows : h = (E.view s).h → ∀ v ∈ H u,
      v ∈ ((E.block X).atts.foldl FG.ChainState.processAtt
        { E.view s with s := (E.block X).slot }).prog)
    (hage : h = (E.view s).h → (E.view s).ThSlot + P.fg.δt ≤ (E.block X).slot) :
    h + 1 ≤ (E.view s').h := by
  by_cases he : h = (E.view s).h
  · rw [selected_cross_of_progress facts E hstep hbudget (hrows he) (hage he), he]
  · rcases E.step_ThSlot hstep with hm | hm <;> omega

/-- Historical rows already on the accepted parent's entry or placed in the
proposal payload supply the selected round crossing. This is the native
store-to-execution adapter; it preserves the actual step's index. -/
theorem round_cross_at_with {P : Params} {A : NodeAC P} {ι : Type}
    {K : QuorumFamily ι P.n} {tr : RunTrace A} {H : Time → Set (Fin P.n)}
    (facts : SelectedQuorumFacts K tr H) (E : FGExecution P.fg K)
    {s s' : E.State} {X : E.Block} (hstep : E.step s X = some s') {u : Time}
    (hbudget : facts.LiveBudget (E.index s) u) {h : Nat}
    (hparent : h ≤ (E.view s).h)
    (hrows : h = (E.view s).h → ∀ v ∈ H u,
      v ∈ (E.view s).prog ∨ ∃ a ∈ (E.block X).atts,
        a.val = v ∧ a.h = (E.view s).h ∧ a.T = (E.view s).Th)
    (hage : h = (E.view s).h → (E.view s).ThSlot + P.fg.δt ≤ (E.block X).slot) :
    h + 1 ≤ (E.view s').h := by
  apply round_cross_with facts E hstep hbudget hparent ?_ hage
  intro he v hv
  exact Store.mem_foldl_prog_of (hrows he v hv)

/-- Signed-row service delivers historical rows before a later actual own
block cut under any selected law and event labels. No proposal-admission
argument or FG quorum is needed for this timing step. -/
theorem rows_delivered_service_at_with {P : Params} {A : NodeAC P}
    {law : OnBlockLaw P A.Payload} {labels : RunTrace.EventLabels A}
    {proposer : Nat → Fin P.n} {dg : Digest (List (FG.Att P.n)) A.Payload}
    {H : Time → Set (Fin P.n)} {sg : A.Msg → Fin P.n} {tr : RunTrace A}
    {ini : Fin P.n → A.State} {ownOrigin : Fin P.n → Nat → A.Blk → Prop}
    (hrun : Growing.LocalRunWith law labels proposer dg H sg tr ini ownOrigin)
    {g ΔF b v hold : Time}
    (hrows : ∀ x i att, x ∈ H (tr.time i) → tr.SignAt x i att →
      (∀ k ≤ i, tr.SignAt x k att → tr.time k = tr.time i → hold ≠ 0 →
        x ∈ H (max (tr.time i) g + hold)) →
      ∀ y j, y ∈ H (tr.time j) → tr.IsCall y j → tr.time j ≤ b →
        tr.deadline y j (max (tr.time i) g) ΔF ≤ tr.time j →
        ∃ k ≤ j, tr.ProcessAttAt y k att ∧
          tr.time k < tr.deadline y k (max (tr.time i) g) ΔF)
    (hhold : hold ≤ ΔF) (hnr : Healing.Growing.NoRestartAfter tr H (AC.gbar g))
    (hv : AC.gbar g ≤ v) {p : Fin P.n} {kX : Nat} (hp : p ∈ H (tr.time kX))
    (hcall : tr.IsCall p kX) (hvx : v + ΔF ≤ tr.time kX) (hkb : tr.time kX ≤ b)
    {y : Fin P.n} {k : Nat} (hy : y ∈ H (tr.time k)) {att : FG.Att P.n}
    (hsig : tr.SignAt y k att) (hk : tr.time k ≤ v) (hyX : y ∈ H (tr.time kX)) :
    ∃ k' < kX, tr.ProcessAttAt p k' att := by
  have hdl : ∀ j ≤ kX, tr.deadline p j (max (tr.time k) g) ΔF ≤ v + ΔF := by
    intro j hj
    have hd := Compose.deadline_le_of_restarts
      (fun k' hk' hr => hnr p k' (hrun.antitone (hrun.time_mono (hk'.trans hj)) hp) hr)
      (max (tr.time k) g) ΔF
    have hg : max (tr.time k) g ≤ v := max_le hk ((le_max_left g 0).trans hv)
    have := max_le hg hv
    linarith
  obtain ⟨k', hk', hproc, hlt⟩ := hrows y k att hy hsig
    (fun _ _ _ _ _ => hrun.antitone (by
      have hg : max (tr.time k) g ≤ v := max_le hk ((le_max_left g 0).trans hv)
      linarith) hyX) p kX hp hcall hkb
    (by linarith [hdl kX le_rfl])
  refine ⟨k', lt_of_le_of_ne hk' (fun he => ?_), hproc⟩
  subst he
  linarith only [hdl k' le_rfl, hlt, hvx]

/-! ## Leaves 8 and 9, warm proposals in a frame window -/

section WarmProposal

variable {P : Params} {A : NodeAC P} {sg : A.Msg → Fin P.n} {runs : ACRun A sg}

open Healing.Growing (HZ)

/-- An honest proposal below a block held at an honest reader is in the reader's tree, below that
block in the reader's store, with the proposer's replay state after its proposal. -/
private theorem proposal_below_held_at {cm proposer dg H tr}
    (hrun : runs.Run cm proposer dg H tr) (hnc : Compose.NoCollRun dg tr) {z : Fin P.n}
    {kB : Nat} {B : A.Blk} (hz : z ∈ H (tr.time kB)) (hB : tr.ProposesAt z kB B) {y : Fin P.n}
    {i : Nat} {R : A.Blk} (hy : y ∈ H (tr.time i)) (hBR : Anc (tr.HonestBlocksAt H) B R)
    (hR : R ∈ (tr.state y i).fg.tree) :
    B ∈ (tr.state y i).fg.tree ∧ (tr.state y i).fg.Anc B R ∧
      (tr.state z (kB + 1)).fg.σ B.root = (tr.state y i).fg.σ B.root := by
  have hrl := runs.run_local hrun
  have hle : ∀ q < i, tr.time q ≤ tr.time i := fun q hq => hrl.time_mono hq.le
  have hi0 := hrl.time_nonneg i
  have hBm := proposal_mem_at_from hrl (runs.run_requirements hrun) (runs.run_root hrun) hnc hz hB
  have hBy := mem_of_honest_anc_at_from hrl hnc hi0 hle hy hBR hR
  exact ⟨hBy, hrl.held_anc_at hnc hi0 hle hy hBR hR,
    σ_eq_honest_at_from hrl hnc (hrl.time_nonneg kB) (fun q hq => hrl.time_mono (by omega)) hz
      hi0 hle hy hBm hBy⟩

/-- Leaf 8: the four-key deficit bound and the supplier's proposal-height bound put a warm
proposal at most `r(v)` rounds below `HZ + 1`. -/
theorem rounds_le_warm_proposal_at_of_healing {hold : Time} (O : ACHealing A sg runs hold) :
    rounds_le_warm_proposal_at A sg O := by
  intro cm proposer dg H tr g af len u floor v kindJ J B z kB hrun hnc hwin hK hv hlo hhi hz
    hdes hB hBs hf
  have hfl := (O.proposal_height hrun hnc hwin hz hdes hB hBs hlo hhi hf).1
  have hrl := runs.run_local hrun
  have ht : tr.time kB = P.slotTime u := by rw [hB.2.2, hBs]
  have hzk : z ∈ H (tr.time kB) := ht ▸ hz
  have hkey := hK z kB hzk (ht ▸ hlo) (ht ▸ hhi)
  have h := pred_add_riseRounds_of_key
    (HZ := HZ tr H g) (M := (tr.state z kB).fg.hmax) (j := (tr.state z kB).fg.hj)
    (by rw [← hkey, frameKey_eq]) hv
  exact h.trans (Nat.add_le_add_right hfl _)

/-- Leaf 9: an equal-height report above a warm proposal is strictly above the reader's `h_j`.
The supplier's proposal bounds transfer through report membership (`report_in_frame`); constant
maximum height and top status compare the reader's justified height with the proposer's.
Neither the report's `fcRoot` ancestry nor the conditional window root is needed. -/
theorem report_kind_of_warm_at_of_healing {hold : Time} (O : ACHealing A sg runs hold) :
    report_kind_of_warm_at A sg O := by
  intro cm proposer dg H tr lo hi floor u kindJ J B R z kB y i hrun hnc hframe hz hdes hB hBs
    hlo hhi hf hy hR hBR hil hih heq
  have hrl := runs.run_local hrun
  obtain ⟨hfl, hstrict⟩ := O.proposal_height hrun hnc hframe hz hdes hB hBs hlo hhi hf
  have ht : tr.time kB = P.slotTime u := by rw [hB.2.2, hBs]
  have hzk : z ∈ H (tr.time kB) := ht ▸ hz
  have hzlo : lo ≤ tr.time kB := ht ▸ hlo
  have hzhi : tr.time kB ≤ hi := ht ▸ hhi
  have hzM := hframe.M_eq z kB hzk hzlo hzhi
  have hyM := hframe.M_eq y i hy hil hih
  have hztop := hframe.top_iff z kB hzk hzlo hzhi
  have hytop := hframe.top_iff y i hy hil hih
  have hRm := (O.report_in_frame hrun hy hR).1
  obtain ⟨-, -, hσ⟩ := proposal_below_held_at hrun hnc (ht ▸ hz) hB hy hBR hRm
  rw [hσ] at hfl hstrict
  have hzj := Healing.Store.hj_lt_hmax_of_reachable
    (hrl.reachable_at (hrl.time_nonneg kB) (fun q hq => hrl.time_mono hq.le) hzk)
  have hj := Healing.Store.hj_lt_hmax_of_reachable
    (hrl.reachable_at (hrl.time_nonneg i) (fun q hq => hrl.time_mono hq.le) hy)
  left
  by_cases htop : kindJ
  · have hzt := hztop.mpr htop
    have hyt := hytop.mpr htop
    omega
  · have hynt : (tr.state y i).fg.hmax ≠ (tr.state y i).fg.hj + 1 :=
      fun he => htop (hytop.mp he)
    omega

end WarmProposal

/-! ## Leaf 10 -/

section HighProposal

variable {P : Params} {A : NodeAC P} {sg : A.Msg → Fin P.n} {runs : ACRun A sg}

open AC (gbar)
open Healing (cutZ)
open Healing.Growing (HZ IsReset)

/-- The fault bound up to the horizon gives fewer than `q` faulty nodes there. -/
theorem faults_lt_q {H : Time → Set (Fin P.n)} {b : Time}
    (hf : ∀ t, 0 ≤ t → t ≤ b → 3 * (H t)ᶜ.ncard ≤ P.n - 1) {t : Time} (ht : 0 ≤ t)
    (htb : t ≤ b) : (H t)ᶜ.ncard < P.fg.q := by
  have h3 := hf t ht htb
  have hn := P.hn
  change _ < (2 * P.n + 2) / 3
  omega

/-- Arithmetic form of the report-time shift, including its zero case. -/
theorem shiftDelay_eq_add (P : Params) (d : Nat) (t : Time) :
    shiftDelay P d t = t + (d : Time) * P.Δ := by
  cases d with
  | zero => simp [shiftDelay]
  | succ d => rfl

/-- Shifting both deadline endpoints preserves their order. -/
theorem shiftDelay_le {P : Params} (d : Nat) {t t' : Time} (h : t ≤ t') :
    shiftDelay P d t ≤ shiftDelay P d t' := by
  simp only [shiftDelay_eq_add, add_le_add_iff_right, h]

/-- **Leaf 10 under vote latency `D`**: a warm high honest proposal forces a reset by `D` after
the next slot's report deadline. `ACHealing.report_follow` gives a report above the proposal by
an observer honest at the horizon, which is honest at `c_z` and `D` after the report, and the
report is at least as high as the proposal in the reader's store; leaf 6 under latency
(`reset_of_high_report_within_from`) gives the reset. -/
theorem reset_of_high_proposal_within_of_healing {hold : Time} (O : ACHealing A sg runs hold)
    {cm proposer dg H tr} {βK : ℚ} {g ΔF b D : Time} {s₀ u N M : Nat} {isTop : Prop}
    {J B : A.Blk} {z : Fin P.n} {kB : Nat}
    (hβ : βK ≤ 1 / 2) (hframe : SlotWindowWithin tr H O.reportDelay s₀ N M isTop J)
    (hrun : runs.Run cm proposer dg H tr) (hP : Premises tr H cm βK proposer dg sg g ΔF b hold)
    (hlat : VoteLatencyAt tr H D) (hD : 0 ≤ D)
    (hm : gbar g + 4 * P.Δ ≤ P.slotTime s₀) (hwarm : s₀ + O.warmup ≤ u) (hN : u + 1 ≤ N)
    (hmb : shiftDelay P O.reportDelay (P.slotTime N + 2 * P.Δ) ≤ b)
    (hDb : shiftDelay P O.reportDelay (P.slotTime (u + 1) + 2 * P.Δ) + D ≤ b)
    (hz : z ∈ H (P.slotTime u + P.Δ)) (hdes : z = proposer u) (hB : tr.ProposesAt z kB B)
    (hBs : B.slot = u) (hh : HZ tr H g + 1 ≤ ((tr.state z (kB + 1)).fg.σ B.root).h) :
    ∃ a, IsReset tr H g a ∧
      a ≤ shiftDelay P O.reportDelay (P.slotTime (u + 1) + 2 * P.Δ) + D := by
  have hrl := runs.run_local hrun
  have hΔ := P.hΔ
  obtain ⟨y, hy⟩ := hP.nonempty
  have hu1N : P.slotTime (u + 1) ≤ P.slotTime N := P.slotTime_strictMono.monotone hN
  have hdeadline := shiftDelay_le (P := P) O.reportDelay (add_le_add_left hu1N (2 * P.Δ))
  obtain ⟨i, R, hyi, hR, -, hti, hBR, -⟩ := O.report_follow hβ hrun hP hframe hm hwarm hN hmb
    ⟨hz, hdes, hB, hBs⟩ y (hrl.antitone (hdeadline.trans hmb) hy)
  have hzk : z ∈ H (tr.time kB) := hrl.antitone (by rw [hB.2.2, hBs]; linarith) hz
  obtain ⟨-, hBRs, hσ⟩ :=
    proposal_below_held_at hrun hP.noColl hzk hB hyi hBR (O.report_in_frame hrun hyi hR).1
  have hBR' := Healing.h_le_of_store_anc
    (hrl.reachable_at (hrl.time_nonneg i) (fun q hq => hrl.time_mono hq.le) hyi) hBRs
  rw [← hσ] at hBR'
  obtain ⟨k, hk, hkb⟩ := hP.snapshot
  have hmaxb : max (cutZ P g) (tr.time i + D) ≤ b :=
    max_le (hk.2.le.trans hkb) (by linarith)
  obtain ⟨a, ha, hat⟩ := reset_of_high_report_within_from hrl hlat (hrl.antitone hmaxb hy)
    (faults_lt_q hP.faults ((add_nonneg (hrl.time_nonneg i) hD).trans (le_max_right _ _)) hmaxb)
    hR (hh.trans hBR')
  exact ⟨a, ha, by linarith⟩

/-- Leaf 10 is the latency-`0` case of `reset_of_high_proposal_within_of_healing`: every node
run meets latency `0` (`voteLatency_zero_from`). -/
theorem reset_of_high_proposal_at_of_healing {hold : Time} (O : ACHealing A sg runs hold) :
    reset_of_high_proposal_at A sg O := by
  intro cm proposer dg H tr βK g ΔF b s₀ u N floor kindJ J B z kB hβ hcom hframe hrun hnc hsvc
    hawake hf hcatch hnr hsl htd hsnap hm hs₀ hwarm hN hmb hH hz hdes hB hBs hh
  have hu1N : P.slotTime (u + 1) ≤ P.slotTime N := P.slotTime_strictMono.monotone hN
  have hdeadline := shiftDelay_le (P := P) O.reportDelay (add_le_add_left hu1N (2 * P.Δ))
  simpa only [add_zero] using reset_of_high_proposal_within_of_healing O hβ hframe hrun
    ⟨hcom, hnc, hsvc, hawake, hf, hcatch, hnr, htd, hsl, hsnap, hH⟩
    (voteLatency_zero_from (runs.run_local hrun)) le_rfl hm hwarm hN hmb
    (by rw [add_zero]; exact hdeadline.trans hmb) hz hdes hB hBs hh

end HighProposal

/-! ## Leaf 11 -/

section WarmRound

open Node in
/-- An honest proposal comes from the proposal call just before its block cut, at the same time:
the block's parent is the head of the duty that call returned. For any node run from any starts
`ini`. -/
private theorem proposalHead_of_proposesAt {P : Params} {A : NodeAC P} {sg : A.Msg → Fin P.n}
    {proposer : Nat → Fin P.n} {dg : Digest (List (FG.Att P.n)) A.Payload} {H : Set (Fin P.n)}
    {tr : RunTrace A} {ini : Fin P.n → A.State} (h : Node.LocalRun proposer dg H sg tr ini)
    {p : Fin P.n} (hp : p ∈ H) {kX : Nat} {X : A.Blk} (hX : tr.ProposesAt p kX X) :
    ∃ c < kX, ∃ d, ProposalHeadAt tr p c d ∧ tr.time c = tr.time kX ∧
      X.parent = some d.head.root := by
  obtain ⟨⟨⟨acc, hc⟩, hpos⟩, -, -⟩ := hX
  rcases Compose.blockCall_cases h hp hc with hg |
    ⟨j, x, fgDue, rfl, hg, hpr, d, p', hdp, rfl, -, -, -, -⟩
  · exact absurd (by simpa using (hg.2.1 0 (List.length_pos_iff.2 hg.1)).2.2.2.1) hpos
  have hcs : (exec proposer dg p (tr.state p j) (tr.time (j + 2)) (.tick x fgDue)).2 =
      [(acCall p (tr.state p j) (tr.time (j + 2)) .tick).2] ++
        ((acProposal (tickStep proposer dg p (tr.state p j) (tr.time (j + 2)) x .acTick).1
          (tr.time (j + 2))).2.1 ::
          (proposeBlock dg p (acProposal (tickStep proposer dg p (tr.state p j)
            (tr.time (j + 2)) x .acTick).1 (tr.time (j + 2))).1 (tr.time (j + 2)) x d.head p').2) ++
        (if fgDue then (tickStep proposer dg p (proposeBlock dg p
          (acProposal (tickStep proposer dg p
          (tr.state p j) (tr.time (j + 2)) x .acTick).1 (tr.time (j + 2))).1 (tr.time (j + 2)) x
          d.head p').1 (tr.time (j + 2)) x .fgUpdate).2 else []) := by
    cases fgDue <;>
    simp only [exec, onTick, runSteps, tickSteps, List.foldl_cons, List.foldl_nil,
      Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil]
    all_goals
      have hdp' := hdp
      simp only [tickStep] at hdp'
      simp only [tickStep, ite_eq_left hpr, hdp']
  have hl1 : 1 < (exec proposer dg p (tr.state p j)
      (tr.time (j + 2)) (.tick x fgDue)).2.length := by
    rw [hcs]; simp
  obtain ⟨hn0, ht0, -, -, hl0⟩ := hg.2.1 0 (by omega)
  obtain ⟨hn1, ht1, -, -, hl1'⟩ := hg.2.1 1 hl1
  simp only [hcs, List.cons_append, List.getElem_cons_zero,
    List.getElem_cons_succ, Nat.add_zero] at hl0 hl1' hn0 ht0
  have hc0 : tr.CallAt p j (acCall p (tr.state p j) (tr.time (j + 2)) .tick).2 := ⟨hn0, hl0⟩
  have hs1 : tr.state p (j + 1) =
      (tickStep proposer dg p (tr.state p j) (tr.time (j + 2)) x .acTick).1 := by
    rw [tr.state_succ_of_call hc0]
    obtain ⟨hfr, hst, hfg, hrec⟩ := h.cutLaw p hp j _ hc0
    simp only at hfr hst
    rw [ht0] at hst
    simp only [tickStep, acCall]
    cases hpj : tr.post j
    rw [hpj] at hst hfg hrec
    simp only at hst hfg hrec
    rw [← hfg, ← hrec, hst]
  refine ⟨j + 1, by omega, d, ⟨⟨.proposal, frame (tickStep proposer dg p (tr.state p j)
    (tr.time (j + 2)) x .acTick).1, []⟩, p', ⟨hn1, hl1'⟩, rfl, ?_⟩, ht1, rfl⟩
  rw [hs1, ht1]
  simpa [acProposal] using hdp

variable {P : Params} {A : NodeAC P} {sg : A.Msg → Fin P.n} {runs : ACRun A sg}

open AC (gbar)
open Healing (cutZ)

/-- Leaf 11: a later honest proposal `δt` slots after a warm one, before any height advance, is
one height above it in its proposer's store. `ACHealing.report_follow` gives every node honest at
the later proposal a report above the earlier proposal and below the later proposal's parent
(`proposalHead_of_proposesAt`); leaf 4, with leaf 9 for the report kind, makes the report a row of
the earlier proposal or strictly higher, and leaf 5 crosses one height. The report-delivery
spacing `t_{s+1} + 2Δ + ΔF ≤ t_{s+δt}` gives the row deadline and `δt ≥ 2`, so the later proposal
is at or after `c_z`. -/
theorem round_of_warm_at_of_healing {hold : Time} (O : ACHealing A sg runs hold) :
    ∀ {cm proposer dg H} {tr : RunTrace A} {βK : ℚ} {g ΔF b T : Time} {s₀ u x N M : Nat}
      {isTop : Prop} {J B X : A.Blk} {z : Fin P.n} {kB : Nat} {p : Fin P.n} {kX : Nat},
    βK ≤ 1 / 2 → CommitteeFaultsUpTo βK cm H g b →
    SlotWindowWithin tr H O.reportDelay s₀ N M isTop J →
    runs.Run cm proposer dg H tr → Compose.NoCollRun dg tr →
    Service tr H g ΔF b hold → (∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t) →
    (∀ t, 0 ≤ t → t ≤ b → 3 * (H t)ᶜ.ncard ≤ P.n - 1) →
    Healing.Growing.CatchRun tr H g (2 * P.Δ) →
    Healing.Growing.NoRestartAfter tr H (gbar g) →
    (∀ s, P.slotTime s + 4 * P.Δ ≤ P.slotTime (s + 1)) →
    (∀ s, shiftDelay P O.reportDelay (P.slotTime (s + 1) + 2 * P.Δ) + ΔF ≤
      P.slotTime (s + P.δt)) →
    (∃ k, Healing.FirstCutAfter tr k (cutZ P g) ∧ tr.time k ≤ b) →
    gbar g + 4 * P.Δ ≤ P.slotTime s₀ → s₀ ≤ u → s₀ + O.warmup ≤ u → O.follow ≤ P.δt →
    (∀ s, P.slotTime s + 6 * P.Δ + ΔF ≤ P.slotTime (s + P.δt)) →
    u + P.δt ≤ x → x ≤ N → shiftDelay P O.reportDelay (P.slotTime N + 2 * P.Δ) ≤ b →
    (H b).Nonempty → T ≤ b →
    NoAdvance tr H g T → shiftDelay P O.reportDelay (P.slotTime (u + 1) + 2 * P.Δ) < T →
    z ∈ H (P.slotTime u + P.Δ) → z = proposer u → tr.ProposesAt z kB B → B.slot = u →
    p ∈ H (tr.time kX) → p = proposer x → tr.ProposesAt p kX X → X.slot = x →
    B ∈ (tr.state p (kX + 1)).fg.tree ∧ X ∈ (tr.state p (kX + 1)).fg.tree ∧
      ((tr.state p (kX + 1)).fg.σ B.root).h + 1 ≤ ((tr.state p (kX + 1)).fg.σ X.root).h := by
  intro cm proposer dg H tr βK g ΔF b T s₀ u x N floor kindJ J B X z kB p kX hβ hcom hframe
    hrun hnc hsvc hawake hf hcatch hnr hsl hrd hsnap hm hs₀u hwarm hfol htd hux hxN hmb hHb hTb hna
    hT hz hdes hB hBs hp hdx hX hXs
  have hrl := runs.run_local hrun
  have hΔ := P.hΔ
  have hdF := hsvc.deltaF
  have hmono := P.slotTime_strictMono.monotone
  have hbudget : 0 ≤ (O.reportDelay : Time) * P.Δ := by positivity
  have hδ2 : 2 ≤ P.δt := by
    by_contra h1
    have h := hrd 0
    have := hmono (show 0 + P.δt ≤ 0 + 1 by omega)
    rw [shiftDelay_eq_add] at h
    linarith
  have hu1N : u + 1 ≤ N := by omega
  have hvx := (hrd u).trans (hmono hux)
  have hdeadline := shiftDelay_le (P := P) O.reportDelay
    (add_le_add_left (hmono hu1N) (2 * P.Δ))
  have hbase : P.slotTime N + 2 * P.Δ ≤ b := by
    rw [shiftDelay_eq_add] at hmb
    linarith
  have hczx : cutZ P g ≤ P.slotTime x := by
    have hg := ((slotOfSpec_iff.mp slotOf_spec) P (gbar g) (le_max_right g 0)).1
    have hs₀ : P.slotOf (gbar g) + 1 ≤ s₀ := by
      by_contra h
      have := hmono (show s₀ ≤ P.slotOf (gbar g) by omega)
      linarith
    exact hmono (show P.slotOf (gbar g) + 3 ≤ x by omega)
  have hP : Premises tr H cm βK proposer dg sg g ΔF b hold :=
    ⟨hcom, hnc, hsvc, hawake, hf, hcatch, hnr, htd, hsl, hsnap, hHb⟩
  have htX : tr.time kX = P.slotTime x := by rw [hX.2.2, hXs]
  have htB : tr.time kB = P.slotTime u := by rw [hB.2.2, hBs]
  have hvle : shiftDelay P O.reportDelay (P.slotTime (u + 1) + 2 * P.Δ) ≤ tr.time kX := by
    rw [htX]; linarith
  have hxb : tr.time kX ≤ b := by rw [htX]; linarith [hmono hxN]
  have hfol' := fun y (hy : y ∈ H (tr.time kX)) =>
    O.report_follow hβ hrun hP hframe hm hwarm hu1N hmb ⟨hz, hdes, hB, hBs⟩ y
      (hrl.antitone hvle hy)
  -- The later proposal's parent is the head of its proposal call.
  have hX' : (tr.upTo (tr.time kX)).ProposesAt p kX X :=
    ⟨(RunTrace.upTo_ownBlockAt _).mpr ⟨le_rfl, hX.1⟩, hX.2.1, hX.2.2⟩
  obtain ⟨c, hckX, d, ⟨ℓ, pay, hcℓ, hcall, hd⟩, htc, hpar⟩ :=
    proposalHead_of_proposesAt (hrl.upTo (hrl.time_nonneg kX)) hp hX'
  have hcs := Trace.upTo_state tr p (i := c) (d := tr.time kX)
    (fun q hq => hrl.time_mono (by omega))
  have htc' : tr.time c = tr.time kX := htc
  have hhead : ProposalHeadAt tr p c d :=
    ⟨ℓ, pay, ((Trace.upTo_callAt tr).mp hcℓ).2, hcall, by rw [← hcs]; exact hd⟩
  have hhx := fun (R : A.Blk) (hRd : ∀ x', u + O.follow ≤ x' → x' ≤ N → ∀ w c d,
      w ∈ H (tr.time c) → ProposalHeadAt tr w c d → tr.time c = P.slotTime x' →
        Anc (tr.HonestBlocksAt H) R d.head) =>
    hRd x (by omega) hxN p c d (htc' ▸ hp) hhead (htc'.trans htX)
  obtain ⟨-, Rp, -, -, -, -, hBRp, hRpd⟩ := hfol' p hp
  -- The earlier proposal is held while its proposer is honest.
  have hzk : z ∈ H (tr.time kB) := hrl.antitone (by rw [htB]; linarith) hz
  have hBH : B ∈ tr.HonestBlocksAt H :=
    ⟨z, kB + 1, tr.time kB, hrl.time_nonneg kB, fun q hq => hrl.time_mono (by omega), hzk,
      proposal_mem_at_from hrl (runs.run_requirements hrun) (runs.run_root hrun) hnc hzk hB⟩
  refine round_cross_at_from hrl (runs.run_requirements hrun) (runs.run_root hrun) hnc
    hsvc.signedRow hsvc.hold_le hnr hBH (hBRp.trans (hhx Rp hRpd)) hpar hp hX
    (hf _ (hrl.time_nonneg kX) hxb)
    (v := shiftDelay P O.reportDelay (P.slotTime (u + 1) + 2 * P.Δ))
    (by rw [shiftDelay_eq_add]; linarith [hmono (show s₀ ≤ u + 1 by omega)])
    (by rw [htX]; exact hvx) hxb
    (by rw [hBs, hXs]; exact hux) ?_
  intro y hy
  obtain ⟨i, R, hyi, hR, htil, hti, hBR, hRd⟩ := hfol' y hy
  have hyz : y ∈ H (max (cutZ P g) (tr.time i)) :=
    hrl.antitone (max_le (htX ▸ hczx) (hti.trans hvle)) hy
  have hlo : P.slotTime s₀ ≤ P.slotTime u := hmono hs₀u
  have hhi : P.slotTime u ≤ shiftDelay P O.reportDelay (P.slotTime N + 2 * P.Δ) := by
    rw [shiftDelay_eq_add]; linarith [hmono (show u ≤ N by omega)]
  obtain ⟨hBy, hRy, hor⟩ := row_or_high_of_report_at_from hrl hnc
    (fun t ht htT => hf t ht (htT.le.trans hTb)) hna hyz hR (hti.trans_lt hT)
    (O.report_in_frame hrun hyi hR).1 hBR
    (fun heq => Or.inr
      (report_kind_of_warm_at_of_healing O hrun hnc hframe (hrl.antitone (by linarith) hz) hdes
        hB hBs hlo hhi
        (P.fg.faults_lt_quorum_margin
          (hf _ (by linarith [hmono (Nat.zero_le u), P.slotTime_zero]) (by linarith)))
        hyi hR hBR (hlo.trans htil) (hti.trans hdeadline) heq))
  rcases hor with ⟨k, att, hyk, hs, hk, hah, haT⟩ | hh
  · exact Or.inl ⟨y, i, hyi, hBy, k, att, hyk, hs, hk.trans hti, hah, haT⟩
  · exact Or.inr ⟨R, hhx R hRd, y, i, hyi, hBy, hRy, hh⟩

end WarmRound

section SelectedLocks

variable {P : Params} {A : NodeAC P} {horizon : Time} {tr : RunTrace A}
  {H : Time → Set (Fin P.n)}
  {law : OnBlockLaw P A.Payload} {labels : RunTrace.EventLabels A}
  {proposer : Nat → Fin P.n} {dg : Digest (List (FG.Att P.n)) A.Payload}
  {sg : A.Msg → Fin P.n} {ini : Fin P.n → A.State}
  {ownOrigin : Fin P.n → Nat → A.Blk → Prop}

/-- A selected finality pair retains a held justification witness. -/
theorem selected_finalityPair_justified
    (G : HeldStoreGeometry horizon tr H)
    {y : Fin P.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ horizon)
    (hle : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    {W : A.Blk} (hW : W ∈ (tr.state y i).fg.tree) {Λ : FG.Record} {p : Nat × Nat}
    (hp : Λ.finalityPair ((tr.state y i).fg.σ W.root) = some p) :
    ∃ B ∈ (tr.state y i).fg.tree,
      ((tr.state y i).fg.σ B.root).hj = p.1 ∧ ((tr.state y i).fg.σ B.root).J = p.2 := by
  unfold FG.Record.finalityPair at hp
  split_ifs at hp
  · cases hp
    exact ⟨W, hW, rfl, rfl⟩
  · rcases FG.Record.foldl_newest_mem_or_initial hp with h' | h'
    · cases h'
    · exact G.pending_justified y i t ht htb hle hy W hW p (List.mem_filter.1 h').1

/-- A successful selected signing justifies its finality pair in its own held tree. -/
theorem selected_signed_fin_justified
    (G : HeldStoreGeometry horizon tr H)
    (hrun : Growing.LocalRunWith law labels proposer dg H sg tr ini ownOrigin)
    {y : Fin P.n} {k : Nat} {C : A.Blk} {att : FG.Att P.n}
    (hy : y ∈ H (tr.time k)) (hkb : tr.time k ≤ horizon)
    (hc : tr.CallAt y k (.fg (.attest C (some att))))
    (hC : C ∈ (tr.state y k).fg.tree)
    {h r : Nat} (hfin : att.fin = some (h, r)) :
    ∃ B ∈ (tr.state y k).fg.tree,
      ((tr.state y k).fg.σ B.root).hj = h ∧ ((tr.state y k).fg.σ B.root).J = r := by
  have ht := hrun.time_nonneg k
  have hle : ∀ q < k, tr.time q ≤ tr.time k := fun _ hq => hrun.time_mono hq.le
  obtain ⟨⟨E, hE, hEr, _⟩, _⟩ := G.entry y k (tr.time k) ht hkb hle hy C hC
  have hcl := (hrun.cutLaw y k _ hc hy).1
  change (tr.state y k).record.createAtt y ((tr.state y k).fg.σ
    ((tr.state y k).fg.σ C.root).Th) = some (att, _) at hcl
  obtain ⟨_, _, _, _, hfp, _⟩ := FG.Record.createAtt_some hcl
  rw [← hEr] at hfp
  exact selected_finalityPair_justified G ht hkb hle hy hE (hfp.symm.trans hfin)

/-- A selected record lock comes from a strictly earlier held justification. -/
theorem selected_lock_justified_before
    (G : HeldStoreGeometry horizon tr H)
    (hrun : Growing.LocalRunWith law labels proposer dg H sg tr ini ownOrigin)
    (hsource : ∀ y k C att, y ∈ H (tr.time k) → tr.time k ≤ horizon →
      tr.CallAt y k (.fg (.attest C (some att))) → C ∈ (tr.state y k).fg.tree)
    {y : Fin P.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ horizon)
    (hle : ∀ q < i, tr.time q ≤ t) (hy : y ∈ H t)
    {h r : Nat} (hl : (tr.state y i).record.lock h = some r) :
    ∃ k < i, ∃ B ∈ (tr.state y k).fg.tree,
      ((tr.state y k).fg.σ B.root).hj = h ∧ ((tr.state y k).fg.σ B.root).J = r := by
  obtain ⟨k, hk, att, ⟨C, hc⟩, hfin⟩ :=
    (client_record_origin_with hrun ht hy h r i hle).2 hl
  have hyk := hrun.antitone (hle k hk) hy
  have hkb := (hle k hk).trans htb
  exact ⟨k, hk, selected_signed_fin_justified G hrun hyk hkb hc
    (hsource y k C att hyk hkb hc) hfin⟩

/-- Final-cache ancestry and maximality bound every selected client lock. -/
theorem selected_hj_ge_of_lock
    (G : HeldStoreGeometry horizon tr H)
    (hrun : Growing.LocalRunWith law labels proposer dg H sg tr ini ownOrigin)
    (hcoh : Coherent (tr.HonestBlocksAt H))
    (hsource : ∀ y k C att, y ∈ H (tr.time k) → tr.time k ≤ horizon →
      tr.CallAt y k (.fg (.attest C (some att))) → C ∈ (tr.state y k).fg.tree)
    {y : Fin P.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ horizon)
    (hle : ∀ q < i, tr.time q ≤ t) (hy : y ∈ H t)
    (hfinal : ∀ B ∈ (tr.state y i).fg.tree,
      (tr.state y i).fg.hj < ((tr.state y i).fg.σ B.root).h →
        (tr.state y i).fg.Anc (tr.state y i).fg.F B)
    {h r : Nat} (hl : (tr.state y i).record.lock h = some r) :
    h ≤ (tr.state y i).fg.hj := by
  obtain ⟨k, hk, B, hBk, hBh, _⟩ :=
    selected_lock_justified_before G hrun hsource ht htb hle hy hl
  have hB := G.tree_mono y i t ht htb hle hy k hk.le hBk
  have he := G.shared_state y k t y i t ht htb (fun q hq => hle q (hq.trans hk)) hy
    ht htb hle hy B hBk hB
  rw [he] at hBh
  by_contra hn
  have hchain := (G.chain y i t ht htb hle hy B hB).2.1
  have hFB := hfinal B hB (by omega)
  obtain ⟨X, hX, hXr, hXB, hcase⟩ := G.J_entry y i t ht htb hle hy B hB
  have hsub : (tr.state y i).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun W hW => ⟨y, i, t, ht, hle, hy, hW⟩
  have hstorecoh : Coherent (tr.state y i).fg.tree := Coherent.mono hsub hcoh
  rcases hcase with ⟨_, hzero⟩ | ⟨hXh, _⟩
  · omega
  rcases Anc.total hstorecoh hFB hXB with hFX | hXF
  · have := G.jmax y i t ht htb hle hy B hB X hX hXr hFX
    omega
  · obtain ⟨hF, _, hFJ, _⟩ := G.cache y i t ht htb hle hy
    have hgen := (G.genesis y i t ht htb hle hy).2.2.2.2
    have hFh := (G.height y i t ht htb hle hy _ _ hFJ).1
    rcases G.J_self_entry y i t ht htb hle hy with ⟨he, _⟩ | ⟨hh, _⟩
    · have hFg := Anc.antisymm hstorecoh (he ▸ hFJ) (hgen _ hF)
      have := G.jmax y i t ht htb hle hy B hB X hX hXr (hFg ▸ hgen X hX)
      omega
    · have hXFh := (G.height y i t ht htb hle hy _ _ hXF).1
      omega

/-- A lock at the selected cache's justified height names its justified root. -/
theorem selected_lock_root_eq_J
    (G : HeldStoreGeometry horizon tr H)
    (hrun : Growing.LocalRunWith law labels proposer dg H sg tr ini ownOrigin)
    (hsource : ∀ y k C att, y ∈ H (tr.time k) → tr.time k ≤ horizon →
      tr.CallAt y k (.fg (.attest C (some att))) → C ∈ (tr.state y k).fg.tree)
    {y : Fin P.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ horizon)
    (hle : ∀ q < i, tr.time q ≤ t) (hy : y ∈ H t)
    (hjust : ∀ B ∈ (tr.state y i).fg.tree, ∀ D ∈ (tr.state y i).fg.tree,
      ((tr.state y i).fg.σ B.root).hj = ((tr.state y i).fg.σ D.root).hj →
        ((tr.state y i).fg.σ B.root).J = ((tr.state y i).fg.σ D.root).J)
    {h r : Nat} (hl : (tr.state y i).record.lock h = some r)
    (hj : (tr.state y i).fg.hj = h) : r = (tr.state y i).fg.J.root := by
  obtain ⟨k, hk, B, hBk, hBh, hBr⟩ :=
    selected_lock_justified_before G hrun hsource ht htb hle hy hl
  have hB := G.tree_mono y i t ht htb hle hy k hk.le hBk
  have he := G.shared_state y k t y i t ht htb (fun q hq => hle q (hq.trans hk)) hy
    ht htb hle hy B hBk hB
  rw [he] at hBh hBr
  obtain ⟨_, _, _, ⟨D, hD, hDJ, hDh⟩, _⟩ := G.cache y i t ht htb hle hy
  exact hBr.symm.trans ((hjust B hB D hD (by omega)).trans hDJ)

/-- Kind F frees the selected source lock; kind J permits only its entry root. -/
theorem selected_lock_free_or_entry_of_frame
    (G : HeldStoreGeometry horizon tr H)
    (hrun : Growing.LocalRunWith law labels proposer dg H sg tr ini ownOrigin)
    (hcoh : Coherent (tr.HonestBlocksAt H))
    (hsource : ∀ y k C att, y ∈ H (tr.time k) → tr.time k ≤ horizon →
      tr.CallAt y k (.fg (.attest C (some att))) → C ∈ (tr.state y k).fg.tree)
    {y : Fin P.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ horizon)
    (hle : ∀ q < i, tr.time q ≤ t) (hy : y ∈ H t)
    (hfinal : ∀ B ∈ (tr.state y i).fg.tree,
      (tr.state y i).fg.hj < ((tr.state y i).fg.σ B.root).h →
        (tr.state y i).fg.Anc (tr.state y i).fg.F B)
    (hjust : ∀ B ∈ (tr.state y i).fg.tree, ∀ D ∈ (tr.state y i).fg.tree,
      ((tr.state y i).fg.σ B.root).hj = ((tr.state y i).fg.σ D.root).hj →
        ((tr.state y i).fg.σ B.root).J = ((tr.state y i).fg.σ D.root).J)
    {C E : A.Blk} {h : Nat} (hC : C ∈ (tr.state y i).fg.tree)
    (hCh : ((tr.state y i).fg.σ C.root).h = h)
    (hETh : ((tr.state y i).fg.σ E.root).Th = E.root)
    (hEh : ((tr.state y i).fg.σ E.root).h = h)
    (hEC : (tr.state y i).fg.Anc E C)
    (hkind : (tr.state y i).fg.hj < h ∨
      ((tr.state y i).fg.hj = h ∧ (tr.state y i).fg.Anc (tr.state y i).fg.J C)) :
    (tr.state y i).record.lock h = none ∨
      (tr.state y i).record.lock h = some E.root := by
  rcases hl : (tr.state y i).record.lock h with _ | r
  · exact Or.inl rfl
  right
  have hbound := selected_hj_ge_of_lock G hrun hcoh hsource ht htb hle hy hfinal hl
  rcases hkind with hlt | ⟨hj, hJC⟩
  · omega
  have hr := selected_lock_root_eq_J G hrun hsource ht htb hle hy hjust hl hj
  have hpos := (G.chain y i t ht htb hle hy C hC).1
  have hJh : ((tr.state y i).fg.σ (tr.state y i).fg.J.root).h = h ∧
      ((tr.state y i).fg.σ (tr.state y i).fg.J.root).Th = (tr.state y i).fg.J.root := by
    rcases G.J_self_entry y i t ht htb hle hy with ⟨_, hz⟩ | ⟨hh, hTh⟩
    · omega
    · exact ⟨hh.trans hj, hTh⟩
  have h1 := (G.height y i t ht htb hle hy _ _ hJC).2 (hCh.trans hJh.1.symm)
  have h2 := (G.height y i t ht htb hle hy _ _ hEC).2 (hCh.trans hEh.symm)
  rw [hJh.2] at h1
  rw [hETh] at h2
  exact congrArg some (hr.trans (h1.symm.trans h2))

/-- Actual ancestry, frame kind and no advance produce the call-specific entry premise. -/
theorem selected_entry_of_attest
    (G : HeldStoreGeometry horizon tr H)
    (hrun : Growing.LocalRunWith law labels proposer dg H sg tr ini ownOrigin)
    (hcoh : Coherent (tr.HonestBlocksAt H))
    (hsource : ∀ y k C att, y ∈ H (tr.time k) → tr.time k ≤ horizon →
      tr.CallAt y k (.fg (.attest C (some att))) → C ∈ (tr.state y k).fg.tree)
    (hwf : ∀ y k att, y ∈ H (tr.time k) → tr.SignAt y k att → att.WellFormed)
    {c T : Time} {hfront : Nat}
    (hna : ∀ v j att, v ∈ H (max c (tr.time j)) → tr.SignAt v j att →
      tr.time j < T → att.h ≤ hfront)
    {y : Fin P.n} {k : Nat} {C B : A.Blk}
    (hyc : y ∈ H (max c (tr.time k))) (hkb : tr.time k ≤ horizon)
    (hkT : tr.time k < T) (hCm : C ∈ (tr.state y k).fg.tree)
    (hBC : Anc (tr.HonestBlocksAt H) B C)
    (hfinal : ∀ W ∈ (tr.state y k).fg.tree,
      (tr.state y k).fg.hj < ((tr.state y k).fg.σ W.root).h →
        (tr.state y k).fg.Anc (tr.state y k).fg.F W)
    (hjust : ∀ W ∈ (tr.state y k).fg.tree, ∀ D ∈ (tr.state y k).fg.tree,
      ((tr.state y k).fg.σ W.root).hj = ((tr.state y k).fg.σ D.root).hj →
        ((tr.state y k).fg.σ W.root).J = ((tr.state y k).fg.σ D.root).J)
    (hkind : ((tr.state y k).fg.σ C.root).h = ((tr.state y k).fg.σ B.root).h →
      ((tr.state y k).fg.σ B.root).h = hfront ∨
      (tr.state y k).fg.hj < ((tr.state y k).fg.σ B.root).h ∨
      ((tr.state y k).fg.hj = ((tr.state y k).fg.σ B.root).h ∧
        (tr.state y k).fg.Anc (tr.state y k).fg.J C))
    (heq : ((tr.state y k).fg.σ B.root).h = ((tr.state y k).fg.σ C.root).h) :
    ∃ E : A.Blk,
      ((tr.state y k).fg.σ C.root).Th = E.root ∧
      ((tr.state y k).fg.σ E.root).h = ((tr.state y k).fg.σ B.root).h ∧
      ((tr.state y k).fg.σ E.root).Th = E.root ∧
      E.root = ((tr.state y k).fg.σ B.root).Th ∧
      ((tr.state y k).record.lock ((tr.state y k).fg.σ B.root).h = none ∨
        (tr.state y k).record.lock ((tr.state y k).fg.σ B.root).h = some E.root) := by
  have ht := hrun.time_nonneg k
  have hle : ∀ q < k, tr.time q ≤ tr.time k := fun q hq => hrun.time_mono hq.le
  have hy := hrun.antitone (le_max_right _ _) hyc
  have hBCs := G.lift_anc y k (tr.time k) ht hkb hle hy B C hBC hCm
  obtain ⟨⟨E, _, hEr, hEC, hEh, hETh⟩, _⟩ :=
    G.entry y k (tr.time k) ht hkb hle hy C hCm
  have hEself := hETh.trans hEr.symm
  refine ⟨E, hEr.symm, hEh.trans heq.symm, hEself,
    hEr.trans ((G.height y k (tr.time k) ht hkb hle hy B C hBCs).2 heq.symm), ?_⟩
  rcases hkind heq.symm with hHZ | hk
  · rw [hHZ]
    exact Or.inl (lock_none_of_noAdvance_at_with hrun hwf hna ht hle hyc hkT)
  · exact selected_lock_free_or_entry_of_frame G hrun hcoh hsource ht hkb hle hy
      hfinal hjust hCm heq.symm hEself (hEh.trans heq.symm) hEC hk

/-- The selected row-or-high consumer derives its entry and lock premise at the call. -/
theorem selected_row_or_high_of_attest
    (G : HeldStoreGeometry horizon tr H)
    (hrun : Growing.LocalRunWith law labels proposer dg H sg tr ini ownOrigin)
    (hcoh : Coherent (tr.HonestBlocksAt H))
    (hsource : ∀ y k C att, y ∈ H (tr.time k) → tr.time k ≤ horizon →
      tr.CallAt y k (.fg (.attest C (some att))) → C ∈ (tr.state y k).fg.tree)
    (hwf : ∀ y k att, y ∈ H (tr.time k) → tr.SignAt y k att → att.WellFormed)
    {c T : Time} {hfront : Nat}
    (hna : ∀ v j att, v ∈ H (max c (tr.time j)) → tr.SignAt v j att →
      tr.time j < T → att.h ≤ hfront)
    {y : Fin P.n} {k : Nat} {C B : A.Blk} {signed : Option (FG.Att P.n)}
    (hyc : y ∈ H (max c (tr.time k))) (hkb : tr.time k ≤ horizon)
    (hc : tr.CallAt y k (.fg (.attest C signed)))
    (hkT : tr.time k < T) (hCm : C ∈ (tr.state y k).fg.tree)
    (hBC : Anc (tr.HonestBlocksAt H) B C)
    (hfinal : ∀ W ∈ (tr.state y k).fg.tree,
      (tr.state y k).fg.hj < ((tr.state y k).fg.σ W.root).h →
        (tr.state y k).fg.Anc (tr.state y k).fg.F W)
    (hjust : ∀ W ∈ (tr.state y k).fg.tree, ∀ D ∈ (tr.state y k).fg.tree,
      ((tr.state y k).fg.σ W.root).hj = ((tr.state y k).fg.σ D.root).hj →
        ((tr.state y k).fg.σ W.root).J = ((tr.state y k).fg.σ D.root).J)
    (hkind : ((tr.state y k).fg.σ C.root).h = ((tr.state y k).fg.σ B.root).h →
      ((tr.state y k).fg.σ B.root).h = hfront ∨
      (tr.state y k).fg.hj < ((tr.state y k).fg.σ B.root).h ∨
      ((tr.state y k).fg.hj = ((tr.state y k).fg.σ B.root).h ∧
        (tr.state y k).fg.Anc (tr.state y k).fg.J C)) :
    B ∈ (tr.state y k).fg.tree ∧ C ∈ (tr.state y k).fg.tree ∧
      ((∃ j att, y ∈ H (tr.time j) ∧ tr.SignAt y j att ∧ tr.time j ≤ tr.time k ∧
        att.h = ((tr.state y k).fg.σ B.root).h ∧
        att.T = ((tr.state y k).fg.σ B.root).Th) ∨
        ((tr.state y k).fg.σ B.root).h < ((tr.state y k).fg.σ C.root).h) := by
  have ht := hrun.time_nonneg k
  have hle : ∀ q < k, tr.time q ≤ tr.time k := fun q hq => hrun.time_mono hq.le
  have hy := hrun.antitone (le_max_right _ _) hyc
  have hBCs := G.lift_anc y k (tr.time k) ht hkb hle hy B C hBC hCm
  have hBm : B ∈ (tr.state y k).fg.tree := by
    by_cases he : B = C
    · exact he ▸ hCm
    · exact (Anc.mem hBCs he).1
  exact row_or_high_of_attest_at_with hrun hy hc hBm hCm
    (G.height y k (tr.time k) ht hkb hle hy B C hBCs).1
    (selected_entry_of_attest G hrun hcoh hsource hwf hna hyc hkb hkT hCm hBC
      hfinal hjust hkind)

/-- Selected certificate crossing and historical signing safety supply both store comparisons
needed by the lock port. The budget time can be later than the observation. -/
theorem selected_lock_store_safety
    (G : HeldStoreGeometry horizon tr H)
    (hrun : Growing.LocalRunWith law labels proposer dg H sg tr ini ownOrigin)
    (hcoh : Coherent (tr.HonestBlocksAt H))
    (hinput : ∀ v j src a, v ∈ H (tr.time j) →
      tr.CallAt v j (.fg (.attest src (some a))) →
      let σ := (tr.state v j).fg.σ ((tr.state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    {ι : Type} {K : QuorumFamily ι P.n}
    (facts : SelectedQuorumFacts K tr H) (crossing : SelectedCrossingFacts facts)
    {y : Fin P.n} {i : Nat} {t d : Time}
    (ht : 0 ≤ t) (htb : t ≤ horizon)
    (hle : ∀ q < i, tr.time q ≤ t) (hy : y ∈ H t) (htd : t ≤ d)
    (hth : ∀ bound ∈ tr.observationHorizon, t ≤ bound)
    (hbudget : ∀ cfg Q root j, facts.Counted y i cfg Q root j → facts.LiveBudget cfg d) :
    (∀ W ∈ (tr.state y i).fg.tree,
      (tr.state y i).fg.hj < ((tr.state y i).fg.σ W.root).h →
        (tr.state y i).fg.Anc (tr.state y i).fg.F W) ∧
    (∀ W ∈ (tr.state y i).fg.tree, ∀ D ∈ (tr.state y i).fg.tree,
      ((tr.state y i).fg.σ W.root).hj = ((tr.state y i).fg.σ D.root).hj →
        ((tr.state y i).fg.σ W.root).J = ((tr.state y i).fg.σ D.root).J) := by
  have hsafe := held_atts_safe_at_fromWith hrun hinput ht hle hy ht hle hy htd htd
  obtain ⟨hF, _, _, _, _, _, hcarrier⟩ := G.cache y i t ht htb hle hy
  exact ⟨fun _ hW hlt => cache_F_anc_with facts crossing ht hle hy ht hle hy
      hth hth hbudget hbudget hsafe hcoh hF hcarrier hW hlt,
    fun _ hW _ hD he => justified_root_eq_with facts crossing ht hle hy ht hle hy
      hth hth hbudget hbudget hsafe hW hD he⟩

/-- The actual selected attest call gives a row or a higher source using selected certificate
budgets and historical safety, without assuming its lock or entry conclusion. -/
theorem selected_row_or_high_of_attest_safe
    (G : HeldStoreGeometry horizon tr H)
    (hrun : Growing.LocalRunWith law labels proposer dg H sg tr ini ownOrigin)
    (hcoh : Coherent (tr.HonestBlocksAt H))
    (hsource : ∀ y k C att, y ∈ H (tr.time k) → tr.time k ≤ horizon →
      tr.CallAt y k (.fg (.attest C (some att))) → C ∈ (tr.state y k).fg.tree)
    (hwf : ∀ y k att, y ∈ H (tr.time k) → tr.SignAt y k att → att.WellFormed)
    (hinput : ∀ v j src a, v ∈ H (tr.time j) →
      tr.CallAt v j (.fg (.attest src (some a))) →
      let σ := (tr.state v j).fg.σ ((tr.state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    {ι : Type} {K : QuorumFamily ι P.n}
    (facts : SelectedQuorumFacts K tr H) (crossing : SelectedCrossingFacts facts)
    {c T d : Time} {hfront : Nat}
    (hna : ∀ v j att, v ∈ H (max c (tr.time j)) → tr.SignAt v j att →
      tr.time j < T → att.h ≤ hfront)
    {y : Fin P.n} {k : Nat} {C B : A.Blk} {signed : Option (FG.Att P.n)}
    (hyc : y ∈ H (max c (tr.time k))) (hkb : tr.time k ≤ horizon)
    (hkd : tr.time k ≤ d)
    (hkh : ∀ bound ∈ tr.observationHorizon, tr.time k ≤ bound)
    (hbudget : ∀ cfg Q root j, facts.Counted y k cfg Q root j → facts.LiveBudget cfg d)
    (hc : tr.CallAt y k (.fg (.attest C signed)))
    (hkT : tr.time k < T) (hCm : C ∈ (tr.state y k).fg.tree)
    (hBC : Anc (tr.HonestBlocksAt H) B C)
    (hkind : ((tr.state y k).fg.σ C.root).h = ((tr.state y k).fg.σ B.root).h →
      ((tr.state y k).fg.σ B.root).h = hfront ∨
      (tr.state y k).fg.hj < ((tr.state y k).fg.σ B.root).h ∨
      ((tr.state y k).fg.hj = ((tr.state y k).fg.σ B.root).h ∧
        (tr.state y k).fg.Anc (tr.state y k).fg.J C)) :
    B ∈ (tr.state y k).fg.tree ∧ C ∈ (tr.state y k).fg.tree ∧
      ((∃ j att, y ∈ H (tr.time j) ∧ tr.SignAt y j att ∧ tr.time j ≤ tr.time k ∧
        att.h = ((tr.state y k).fg.σ B.root).h ∧
        att.T = ((tr.state y k).fg.σ B.root).Th) ∨
        ((tr.state y k).fg.σ B.root).h < ((tr.state y k).fg.σ C.root).h) := by
  have ht := hrun.time_nonneg k
  have hle : ∀ q < k, tr.time q ≤ tr.time k := fun q hq => hrun.time_mono hq.le
  have hy := hrun.antitone (le_max_right _ _) hyc
  obtain ⟨hfinal, hjust⟩ := selected_lock_store_safety G hrun hcoh hinput facts crossing
    ht hkb hle hy hkd hkh hbudget
  exact selected_row_or_high_of_attest G hrun hcoh hsource hwf hna hyc hkb hc hkT
    hCm hBC hfinal hjust hkind

end SelectedLocks

end Consensus.Goldilocks.Generic
