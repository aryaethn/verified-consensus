module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Accountability
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Accountability
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CountedCrossing
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SelectedQuorum
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Acceptance
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroAuthentication
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.Compose.UpTo
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.Execution
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.QuorumStep

public section
namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape
open ProtocolBlocks

/-- The accepted generic certificate retains precisely the native counting
event, including the finality choice and the complete height-advance guard. -/
theorem selectedCountedQuorum_countedAt (gp : FGParams)
    {chain : List (FGBlock gp.n)} {pair : Goldilocks.InstalledPair gp.n} {j root : Nat}
    {Q : Finset (Fin gp.n)}
    (cert : SelectedCountedQuorum (FGExecution.dynasty gp) chain pair j root Q) :
    ∃ cfg candidate, (cfg.previous, cfg.current) = pair ∧
      CountedAt gp chain j cfg Q candidate := by
  classical
  obtain ⟨pre, B, suf, s, t, hc, hs, ht, hi, arm⟩ :=
    ((FGExecution.dynasty gp).countedAtHeight_iff _ _ _ _ _).mp
      ((selectedCountedQuorum_iff _ _ _ _ _ _).mp cert)
  rw [FGExecution.dynasty_replay] at hs
  change stateTransition gp s B = some t at ht
  change (s.cfg.previous, s.cfg.current) = pair at hi
  subst pair
  rw [QuorumFamily.installed_quorum] at arm
  let : DecidablePred (dualQuorum s.cfg) := fun Q => Classical.propDecidable _
  have arm :
    ((j, root) ∈ (countingState s B).pending ∧ Q = (countingState s B).fin j ∧
      dualQuorum s.cfg Q ∧
      (FG.QuorumStep.heightEvents (dualQuorum s.cfg) gp.δt (countingState s B)).hF = j ∧
      (FG.QuorumStep.heightEvents (dualQuorum s.cfg) gp.δt (countingState s B)).F = root) ∨
    ((countingState s B).h = j ∧ (countingState s B).Th = root ∧
      ((Q = (countingState s B).target ∧ dualQuorum s.cfg Q ∧
        FG.QuorumStep.justifies (dualQuorum s.cfg)
          (FG.QuorumStep.finalizePrune (dualQuorum s.cfg) (countingState s B))) ∨
       (¬ FG.QuorumStep.justifies (dualQuorum s.cfg)
          (FG.QuorumStep.finalizePrune (dualQuorum s.cfg) (countingState s B)) ∧
        Q = (countingState s B).prog ∧ dualQuorum s.cfg Q ∧
        FG.QuorumStep.timesOut (dualQuorum s.cfg) gp.δt
          (FG.QuorumStep.finalizePrune (dualQuorum s.cfg) (countingState s B))))) := by
    simpa only [countingState] using arm
  rw [FG.Dynasty_finalizedCountingState_quorumStep] at arm
  have bits := finalizedCountingState_eq s.cfg (countingState s B)
  obtain ⟨F, hF, hf, _⟩ := bits
  have hheight : (heightEvents gp.toFGParams s.cfg (countingState s B)).h = t.h :=
    congrArg (fun u : ChainState gp.n gp.registry.App => u.h)
      ((stateTransition_eq_some gp).mp ht).2
  refine ⟨s.cfg, pre ++ [B], rfl, pre, B, suf, s, t, hc, rfl, hs, ht, rfl, ?_⟩
  rcases arm with ⟨pending, rfl, hQ, hj, hr⟩ | ⟨hj, _, branch⟩
  · refine ⟨hQ, Or.inl ⟨(j, root), ?_, rfl, rfl⟩⟩
    have final : t.hF = j ∧ t.F = root := by
      have he := ((stateTransition_eq_some gp).mp ht).2
      have hj' := congrArg (fun u : ChainState gp.n gp.registry.App => u.hF) he
      have hr' := congrArg (fun u : ChainState gp.n gp.registry.App => u.F) he
      rw [FG.Dynasty_heightEvents_quorumStep] at hj' hr'
      simp only [FG.QuorumStep.heightEvents_decidable _ _
        (fun Q => Classical.propDecidable (dualQuorum s.cfg Q))] at hj' hr'
      exact ⟨hj'.symm.trans hj, hr'.symm.trans hr⟩
    rcases stateTransition_finality gp ht with same | best
    · have hp := (replay_ordered gp hs).pending (j, root)
        (by simpa only [(countingState_fields s B).2.2.2.2] using pending)
      omega
    · simpa only [final.1, final.2] using best
  · have jh : j = s.h := hj.symm.trans (countingState_fields s B).1
    rcases branch with ⟨rfl, hQ, guard⟩ | ⟨guard, rfl, hQ, timeout⟩
    · have hg : JustificationGuard s.cfg (finalizedCountingState s.cfg (countingState s B)) :=
        (FG.QuorumStep.justifies_iff _ _).mp guard
      have step : s.h < t.h := by
        unfold heightEvents at hheight
        rw [ite_eq_left hg] at hheight
        simp only [FG.ChainState.advance, hf] at hheight
        rw [(countingState_fields s B).1] at hheight
        omega
      exact ⟨hQ, Or.inr ⟨jh, step, Or.inl ⟨hg, by rw [hf]⟩⟩⟩
    · have hg : ¬ JustificationGuard s.cfg (finalizedCountingState s.cfg (countingState s B)) :=
        fun h => guard ((FG.QuorumStep.justifies_iff _ _).mpr h)
      have hto := (FG.QuorumStep.timesOut_iff _ _ _).mp timeout
      have step : s.h < t.h := by
        unfold heightEvents at hheight
        rw [ite_eq_right hg, ite_eq_left hto] at hheight
        simp only [FG.ChainState.advance, hf] at hheight
        rw [(countingState_fields s B).1] at hheight
        omega
      exact ⟨hQ, Or.inr ⟨jh, step, Or.inr ⟨hg, hto.2, by rw [hf]⟩⟩⟩

/-- A selected certificate on an actual held chain. The index is the installed
pair at the accepted event, not the store's latest configuration. -/
def HeldCounted {P : Params} {ACP : Type} {R : Registry P.n}
    (encode : ACP → Nat) (st : Store P ACP R) (pair : Goldilocks.InstalledPair P.n)
    (Q : Finset (Fin P.n)) (root j : Nat) : Prop :=
  ∃ B ∈ st.tree,
    SelectedCountedQuorum (FGExecution.dynasty { P.fg with registry := R })
      ((st.chains B.root).map (Store.blockView encode)) pair j root Q

theorem heldCounted_iff {P : Params} {ACP : Type} {R : Registry P.n}
    (encode : ACP → Nat) (st : Store P ACP R) (pair : Goldilocks.InstalledPair P.n)
    (Q : Finset (Fin P.n)) (root j : Nat) :
    HeldCounted encode st pair Q root j ↔ ∃ B ∈ st.tree,
      SelectedCountedQuorum (FGExecution.dynasty { P.fg with registry := R })
        ((st.chains B.root).map (Store.blockView encode)) pair j root Q := by rfl

theorem heldCounted_countedAt {P : Params} {ACP : Type} {R : Registry P.n}
    {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R} {pair : Goldilocks.InstalledPair P.n}
    {Q : Finset (Fin P.n)} {root j : Nat}
    (hr : Store.Reachable encode acp₀ st)
    (hc : HeldCounted encode st pair Q root j) :
    ∃ chain cfg candidate,
      (∀ b ∈ chain, ∃ B ∈ st.tree, Store.blockView encode B = b) ∧
      (cfg.previous, cfg.current) = pair ∧
      CountedAt { P.fg with registry := R } chain j cfg Q candidate := by
  obtain ⟨B, hB, cert⟩ := hc
  obtain ⟨cfg, candidate, pair, counted⟩ := selectedCountedQuorum_countedAt _ cert
  refine ⟨_, cfg, candidate, ?_, pair, counted⟩
  intro b hb
  obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hb
  exact ⟨Z, Store.chains_mem hr B.root Z hZ, rfl⟩

theorem heldCounted_quorum {P : Params} {ACP : Type} {R : Registry P.n}
    {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R} {pair : Goldilocks.InstalledPair P.n}
    {Q : Finset (Fin P.n)} {root j : Nat}
    (hr : Store.Reachable encode acp₀ st) (hc : HeldCounted encode st pair Q root j) :
    ((QuorumFamily.installed P.n).model pair).Q Q := by
  obtain ⟨chain, cfg, candidate, held, he, counted⟩ := heldCounted_countedAt hr hc
  have hQ := (countedAt_snapshots _ counted).2.2.2.2
  have hQi := (congrFun (QuorumFamily.installed_quorum cfg) Q).mpr hQ
  exact he ▸ hQi

/-- Off-chain finality returns certificates on the two actual stored ancestries,
so each can be charged at its own reader and cut. -/
theorem heldCounted_finalized_crossing {P : Params} {ACP : Type} {R : Registry P.n}
    {encode : ACP → Nat} {acp₀ : ACP} {st₁ st₂ : Store P ACP R}
    (hr₁ : Store.Reachable encode acp₀ st₁) (hr₂ : Store.Reachable encode acp₀ st₂)
    {X F W : NodeBlock P ACP} (hX : X ∈ st₁.tree)
    (hFr : F.root = (st₁.σ X.root).F) (hW : W ∈ st₂.tree)
    (hlt : (st₁.σ X.root).hF < (st₂.σ W.root).h)
    (hoff : ∀ Y ∈ st₂.tree, st₂.toStore.Anc Y W → Y.root ≠ F.root) :
    ∃ root pair pair' Q Q',
      HeldCounted encode st₁ pair Q (st₁.σ X.root).F (st₁.σ X.root).hF ∧
      HeldCounted encode st₂ pair' Q' root (st₁.σ X.root).hF ∧
      ∀ v ∈ Q ∩ Q',
        ∃ a, (∃ Y ∈ st₁.tree, st₁.toStore.Anc Y X ∧ a ∈ Y.fgPayload) ∧
          ∃ b, (∃ Y ∈ st₂.tree, st₂.toStore.Anc Y W ∧ b ∈ Y.fgPayload) ∧
            a.val = v ∧ FG.slashable a b := by
  obtain ⟨root, pair, pair', Q, Q', hc, hc', votes⟩ :=
    (store_execution hr₁).finalized_counted_crossing (store_execution hr₂)
      (Store.tree_coherent hr₁).2.2 (Store.tree_coherent hr₂).2.2 hX hFr hW hlt hoff
  refine ⟨root, pair, pair', Q, Q', ⟨X, hX, ?_⟩, ⟨W, hW, ?_⟩, votes⟩
  · simpa only [store_execution_chains, store_execution_embed] using hc
  · simpa only [store_execution_chains, store_execution_embed] using hc'

/-- Conflicting equal-height justifications retain accepted target certificates
on the same two held ancestries as their slashable attestation witnesses. -/
theorem heldCounted_justified_crossing {P : Params} {ACP : Type} {R : Registry P.n}
    {encode : ACP → Nat} {acp₀ : ACP} {st₁ st₂ : Store P ACP R}
    (hr₁ : Store.Reachable encode acp₀ st₁) (hr₂ : Store.Reachable encode acp₀ st₂)
    {B B' : NodeBlock P ACP} (hB : B ∈ st₁.tree) (hB' : B' ∈ st₂.tree)
    (he : (st₁.σ B.root).hj = (st₂.σ B'.root).hj)
    (hne : (st₁.σ B.root).J ≠ (st₂.σ B'.root).J) :
    ∃ pair pair' Q Q',
      HeldCounted encode st₁ pair Q (st₁.σ B.root).J (st₁.σ B.root).hj ∧
      HeldCounted encode st₂ pair' Q' (st₂.σ B'.root).J (st₁.σ B.root).hj ∧
      ∀ v ∈ Q ∩ Q',
        ∃ a, (∃ Y ∈ st₁.tree, st₁.toStore.Anc Y B ∧ a ∈ Y.fgPayload) ∧
          ∃ b, (∃ Y ∈ st₂.tree, st₂.toStore.Anc Y B' ∧ b ∈ Y.fgPayload) ∧
            a.val = v ∧ FG.slashable a b := by
  obtain ⟨pair, pair', Q, Q', hc, hc', votes⟩ :=
    (store_execution hr₁).justified_counted_crossing (store_execution hr₂)
      (Store.tree_coherent hr₁).2.2 (Store.tree_coherent hr₂).2.2 hB hB' he hne
  refine ⟨pair, pair', Q, Q', ⟨B, hB, ?_⟩, ⟨B', hB', ?_⟩, votes⟩
  · simpa only [store_execution_chains, store_execution_embed] using hc.counted
  · simpa only [store_execution_chains, store_execution_embed] using hc'.counted

/-- Native cache extraction supplies the accepted naming test, with its semantic
height and installed pair, and transports every signer to the same held tree. -/
theorem heldCounted_cache_quorum {P : Params} {ACP : Type} {R : Registry P.n}
    {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hr : Store.Reachable encode acp₀ st) {B : NodeBlock P ACP} (hB : B ∈ st.tree)
    {root : Nat} (hroot : (st.σ B.root).J = root ∨ (st.σ B.root).F = root) :
    root = P.genesisRoot ∨ ∃ pair Q j, HeldCounted encode st pair Q root j ∧
      ∀ v ∈ Q, ∃ Z ∈ st.tree, ∃ a ∈ Z.fgPayload, a.val = v ∧ a.T = root := by
  classical
  let E := FGExecution.dynasty { P.fg with registry := R }
  let C := store_execution hr
  have named := replay_cache_quorum E (C.replay B hB)
  rw [C.view_stateAt] at named
  have hn : root = P.genesisRoot ∨ NamedQuorum E ((C.chains B.root).map C.embed) root := by
    rcases hroot with he | he
    · exact he ▸ named.1
    · exact he ▸ named.2
  rcases hn with hg | hn
  · exact Or.inl hg
  obtain ⟨pre, b, suf, s, t, Q, he, hs, ht, hQ, hTh, hj, heQ, votes⟩ :=
    (namedQuorum_iff _ _ _).mp hn
  have selected : SelectedJustificationQuorum E ((C.chains B.root).map C.embed)
      (E.index s) Q root (E.view s).h :=
    (selectedJustificationQuorum_iff _ _ _ _ _ _).mpr
      ⟨pre, b, suf, s, t, he, hs, ht, rfl, rfl, hTh, hj, hQ, heQ⟩
  have held : ∀ z ∈ (C.chains B.root).map C.embed,
      ∃ Z ∈ st.tree, Store.blockView encode Z = z := by
    intro z hz
    obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hz
    exact ⟨Z, C.held B hB Z hZ, congrFun (store_execution_embed hr).symm Z⟩
  refine Or.inr ⟨E.index s, Q, (E.view s).h,
    ⟨B, hB, ?_⟩, fun v hv => ?_⟩
  · simpa only [C, store_execution_chains, store_execution_embed] using selected.counted
  · obtain ⟨a, ha, hav, haT⟩ := votes v hv
    change a ∈ (((C.chains B.root).map C.embed).map E.block).flatMap FG.FGBlock.atts at ha
    obtain ⟨b, hb, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨eb, heb, rfl⟩ := List.mem_map.mp hb
    obtain ⟨Z, hZ, hz⟩ := held eb heb
    rw [← hz] at ha
    exact ⟨Z, hZ, a, ha, hav, haT⟩

/-- The two crossing suppliers use the native stores at the very observation
cuts of the selected facts. No engine-boundary replacement or independent
choice of held ancestry is made. -/
theorem selectedCrossingFacts {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (epochOf : Nat → Nat)
    (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
    (hn : 1 ≤ Fintype.card V) (H : Time → Set (Fin (Fintype.card V)))
    (facts : Generic.SelectedQuorumFacts (QuorumFamily.installed (Fintype.card V))
      (projectedTrace S epochOf rho hn) H)
    (counted : facts.Counted = fun y i pair Q root j =>
      HeldCounted AsChainShape.encodeAC
        ((Simulation.nativeTrace S epochOf rho hn).state y i).fg pair Q root j) :
    Generic.SelectedCrossingFacts facts := by
  have state (y : Fin (Fintype.card V)) (i : Nat) :
      Trace.state (projectedTrace S epochOf rho hn) y i =
        Simulation.project ((Simulation.nativeTrace S epochOf rho hn).state y i) :=
    projectedTrace_state S epochOf rho hn y i
  refine ⟨?_, ?_⟩
  · intro y i t z k u _ht _hi _hy _hu _hk _hz X F W hX hFr hW hlt hoff
    simp only [state, Simulation.project_eq] at hX hFr hW hlt hoff ⊢
    rw [counted]
    exact heldCounted_finalized_crossing
      (Simulation.nativeTrace_store_reachable S epochOf rho hn y i)
      (Simulation.nativeTrace_store_reachable S epochOf rho hn z k) hX hFr hW hlt hoff
  · intro y i t z k u _ht _hi _hy _hu _hk _hz B B' hB hB' he hne
    simp only [state, Simulation.project_eq] at hB hB' he hne ⊢
    rw [counted]
    exact heldCounted_justified_crossing
      (Simulation.nativeTrace_store_reachable S epochOf rho hn y i)
      (Simulation.nativeTrace_store_reachable S epochOf rho hn z k) hB hB' he hne

/-- Conflicting non-timeout target votes at one height are stock E2 evidence.
No finality vote or stronger timeout slashing rule is used. -/
theorem evidenceAt_of_target_target {n : Nat} {c d : List (FGBlock n)}
    {j x y : Nat} {v : Fin n} {a b : FG.Att n}
    (ha : a ∈ c.flatMap (·.atts)) (hb : b ∈ d.flatMap (·.atts))
    (hav : a.val = v) (hbv : b.val = v)
    (hah : a.h = j) (hbh : b.h = j)
    (hat : a.timeout = false) (hbt : b.timeout = false)
    (haT : a.T = x) (hbT : b.T = y) (hne : x ≠ y) : EvidenceAt c d j v := by
  have he : FG.e2 a b := ⟨hah.trans hbh.symm, hat, hbt, by simpa only [haT, hbT] using hne⟩
  exact ⟨a, ha, b, hb, hav, hbv,
    ⟨hav.trans hbv.symm, Or.inr (Or.inr he)⟩, Or.inr (Or.inr ⟨he, hah⟩)⟩

/-- At a shared captured snapshot, conflicting target certificates carry the
same integer accountability margin as finality-versus-crossing certificates. -/
theorem badAt_of_shared_snapshot_targets (gp : FGParams) {c d : List (FGBlock gp.n)}
    {j x y : Nat} {a b : Cfg gp.n gp.registry.App} {qa qb : Finset (Fin gp.n)}
    {cc cd : List (FGBlock gp.n)} {p : Snapshot (Fin gp.n)}
    (hc : CountedAt gp c j a qa cc) (hd : CountedAt gp d j b qb cd)
    (nc : ¬ cc.IsPrefix d) (nd : ¬ cd.IsPrefix c)
    (ua : Uses a p) (ub : Uses b p) (pc : Captured gp c p) (pd : Captured gp d p)
    (ne : x ≠ y)
    (sa : ∀ v ∈ qa, ∃ att ∈ c.flatMap (·.atts),
      att.val = v ∧ att.h = j ∧ att.timeout = false ∧ att.T = x)
    (sb : ∀ v ∈ qb, ∃ att ∈ d.flatMap (·.atts),
      att.val = v ∧ att.h = j ∧ att.timeout = false ∧ att.T = y) :
    BadAt gp c d j := by
  have hqa := dualQuorum_uses (countedAt_snapshots gp hc).2.2.2.2 ua
  have hqb := dualQuorum_uses (countedAt_snapshots gp hd).2.2.2.2 ub
  apply (badAt_iff gp c d j).mpr
  refine ⟨a, b, p, p, qa, qb, qa ∩ qb, cc, cd, hc, hd, nc, nd, ua, ub, pc, pd,
    rfl, hqa.1, Finset.Subset.refl _, ?_, quorum_intersection p qa qb hqa hqb⟩
  intro v hv
  obtain ⟨att, hat, hav, hah, hant, haT⟩ := sa v (Finset.mem_inter.mp hv).1
  obtain ⟨bt, hbt, hbv, hbh, hbnt, hbT⟩ := sb v (Finset.mem_inter.mp hv).2
  exact evidenceAt_of_target_target hat hbt hav hbv hah hbh hant hbnt haT hbT ne

/-- An accepted certificate lies strictly below the replay's final height. -/
theorem countedAt_lt_tip (gp : FGParams) {c : List (FGBlock gp.n)}
    {out : ChainState gp.n gp.registry.App} {j : Nat}
    {cfg : Cfg gp.n gp.registry.App} {Q : Finset (Fin gp.n)} {candidate}
    (hr : replay gp c = some out) (hc : CountedAt gp c j cfg Q candidate) :
    j < out.h := by
  obtain ⟨pre, B, suf, s, t, rfl, _, hs, ht, rfl, _, arm⟩ := hc
  have hp : replay gp (pre ++ [B]) = some t := by
    rw [replay_append, hs]; exact ht
  have hm : t.h ≤ out.h := (history_le_tip gp hr t (by
    simpa only [List.append_assoc, List.singleton_append] using
      (history_mono gp (pre ++ [B]) suf).mem (history_tip gp hp))).1
  rcases arm with ⟨p, hb, hj, _⟩ | ⟨hj, hstep, _⟩
  · have hmem := (bestFinal_mem s.cfg (countingState s B) hb).1
    rw [(countingState_fields s B).2.2.2.2] at hmem
    have ho := (replay_ordered gp hs).pending p hmem
    have hjh := (replay_ordered gp hs).hj_lt_h
    have hh := stateTransition_height gp ht
    rcases hh with hh | hh <;> omega
  · omega

/-- Actual counted certificates on bounded honest-held chains use a common
snapshot under the observation budget. Both tip bounds are retained because
the dynasty ordering determines which orientation of the accessor is used. -/
theorem compat_of_budget {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (epochOf : Nat → Nat)
    (run : (Shape.WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hn : 1 ≤ Fintype.card V) (u v : V) (i k : Nat)
    (hi : i ≤ run.2.events.length) (hk : k ≤ run.2.events.length)
    (hv : run.2.ExecutionValid)
    (hu : run.2.point.HonestAt u (run.2.cutTime i))
    (hb : Valset.FGObservationBudget _ (AsChainShape.interface S epochOf) run)
    : let gp : FGParams := { (S.params (Model.pubOf run.1) hn).toParams.fg with
        registry := canonicalRegistry _ epochOf }
    ∀ {c d : List (FGBlock gp.n)} {sc td : ChainState gp.n gp.registry.App}
    {j : Nat} {a b : Cfg gp.n gp.registry.App} {qa qb : Finset (Fin gp.n)} {cc cd}
    (_hc : replay gp c = some sc) (_hd : replay gp d = some td)
    (_ha : OuterAuthenticated gp c d)
    (_countC : CountedAt gp c j a qa cc) (_countD : CountedAt gp d j b qb cd)
    (_tipC : j < sc.h) (_tipD : j < td.h)
    (_heldC : ∀ block ∈ c, ∃ B ∈
      (Simulation.stateAt S epochOf run.2 hn u i).fg.tree,
      Store.blockView AsChainShape.encodeAC B = block)
    (_heldD : ∀ block ∈ d, ∃ B ∈
      (Simulation.stateAt S epochOf run.2 hn v k).fg.tree,
      Store.blockView AsChainShape.encodeAC B = block),
    ∃ p, Uses a p ∧ Uses b p := by
  intro gp c d sc td j a b qa qb cc cd hc hd ha countC countD tipC tipD heldC heldD
  have no : ∀ l, ¬ BadAt _ c d l := fun l =>
    held_badAt_excluded S epochOf run hn u v i k hi hk hv hu hb ha.1 heldC heldD
  by_cases order : b.dynasty ≤ a.dynasty
  · obtain ⟨p, ua, ub, _, _⟩ := common_snapshot_of_countedAt _ hc hd ha countC countD
      tipD (by rintro ⟨l, _, _, bad⟩; exact no l bad) order
    exact ⟨p, ua, ub⟩
  · obtain ⟨p, ub, ua, _, _⟩ := common_snapshot_of_countedAt _ hd hc
      (outerAuthenticated_symm _ ha) countD countC tipC
      (by rintro ⟨l, _, _, bad⟩; exact no l (badAt_symm _ bad)) (by omega)
    exact ⟨p, ua, ub⟩

/-- Every entry of a reachable store, including an unused key, is the view
of its successful native replay. No held-root or signing premise is needed. -/
theorem store_entry_replay {P : Params} {ACP : Type} {R : Registry P.n}
    {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hs : Store.Reachable encode acp₀ st) (r : Nat) :
    let exe := FGExecution.dynasty { P.fg with registry := R }
    ∃ c s, exe.replay c = some s ∧ st.σ r = exe.view s := by
  exact ⟨_, _, (FGExecution.dynasty_replay _ _).trans
    (Store.chains_replay hs r), rfl⟩

/-- The cached justification has an actual held replay witness above its
justified height, and that witness descends from the cached block. -/
theorem store_justification_witness {P : Params} {ACP : Type} {R : Registry P.n}
    {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hs : Store.Reachable encode acp₀ st) :
    st.J ∈ st.toStore.tree ∧ ∃ B ∈ st.toStore.tree,
      (st.σ B.root).J = st.J.root ∧ (st.σ B.root).hj = st.hj ∧
      st.hj < (st.σ B.root).h ∧ st.toStore.Anc st.J B := by
  have cache := Store.cache_invariants hs
  obtain ⟨B, hb, hj, hheight⟩ := cache.2.2.2.1
  obtain ⟨X, hx, hr, ha⟩ := (Store.checkpoint_anc hs hb).2.1
  have he : X = st.J := (Store.tree_coherent hs).2.1.1 hx cache.2.1
    (hr.trans hj)
  have ordered := replay_ordered _ (Store.chains_replay hs B.root)
  refine ⟨cache.2.1, B, hb, hj, hheight, ?_, he ▸ ha⟩
  exact hheight ▸ ordered.hj_lt_h

/-- All live native store entries admit replay, so in particular the target
entry read by any honest successful attest call does. -/
theorem native_store_entry_replay {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (epochOf : Nat → Nat)
    (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
    (hn : 1 ≤ Fintype.card V) (v : Fin (Fintype.card V)) (k r : Nat) :
    let exe := FGExecution.dynasty { (S.params (Model.pubOf E) hn).toParams.fg with
      registry := canonicalRegistry _ epochOf }
    ∃ c s, exe.replay c = some s ∧
      ((Simulation.nativeTrace S epochOf rho hn).state v k).fg.σ r = exe.view s := by
  exact store_entry_replay (Simulation.nativeTrace_store_reachable S epochOf rho hn v k) r

/-- Every key of the truncated projected FG table, including an unused key,
is the view of a successful native replay. Truncation selects an actual earlier
cut; it does not invent a stock transition. -/
theorem projectedFG_upTo_replay {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (epochOf : Nat → Nat)
    (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
    (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid)
    (d : Time) (v : Fin (Fintype.card V)) (k r : Nat) :
    let exe := FGExecution.dynasty { (S.params (Model.pubOf E) hn).toParams.fg with
      registry := canonicalRegistry _ epochOf }
    ∃ c s, exe.replay c = some s ∧
      (((projectedTrace S epochOf rho hn).upTo d).projFG.state v k).1.σ r = exe.view s := by
  intro exe
  rw [RunTrace.upTo_projFG, projectedTrace_projFG]
  obtain ⟨i, _, _, hs⟩ := Trace.upTo_state_exists (Simulation.nativeFGTrace S epochOf rho hn)
    (by simpa only [Simulation.nativeFGTrace_eq] using
      Simulation.nativeTrace_time_mono S epochOf rho hn hv) v k (d := d)
  rw [hs, Simulation.nativeFGTrace_state]
  exact native_store_entry_replay S epochOf rho hn v i r

/-- Shared blocks in two reachable stores have the same complete ancestry
when roots identify blocks across their union. The readers need not coincide. -/
theorem stores_shared_chain {P : Params} {ACP : Type} {R : Registry P.n}
    {encode : ACP → Nat} {acp₀ : ACP} {sx sz : Store P ACP R}
    (hx : Store.Reachable encode acp₀ sx) (hz : Store.Reachable encode acp₀ sz)
    (hinj : Set.InjOn Block.root (sx.toStore.tree ∪ sz.toStore.tree))
    {B : NodeBlock P ACP} (hBx : B ∈ sx.toStore.tree) (hBz : B ∈ sz.toStore.tree) :
    sx.chains B.root = sz.chains B.root := by
  have hg := Store.genesis_anc hx hBx
  induction hg with
  | refl => exact (Store.genesis_tables hx).1.trans (Store.genesis_tables hz).1.symm
  | @tail X Y _ edge ih =>
    obtain ⟨hXx, hYx, hp⟩ := edge
    have hXz : X ∈ sz.toStore.tree := by
      rcases Relation.ReflTransGen.cases_tail (Store.genesis_anc hz hBz) with he | ⟨Z, _, e⟩
      · rw [he] at hp
        cases hp
      · have heq : Z = X := hinj (Or.inr e.1) (Or.inl hXx)
          (Option.some.inj (e.2.2.symm.trans hp))
        exact heq ▸ e.1
    rcases Store.block_origin hx hYx with ⟨he, _⟩ | ⟨pr, hpar, _, hc, _⟩
    · rw [he] at hp
      cases hp
    rcases Store.block_origin hz hBz with ⟨he, _⟩ | ⟨qr, hpar', _, hd, _⟩
    · rw [he] at hp
      cases hp
    rw [hp, Option.some.injEq] at hpar hpar'
    rw [hc, hd, ← hpar, ← hpar', ih hXx hXz]

/-- Replay determinism gives equality of the complete stored chain state,
not just the height or the installed index. -/
theorem stores_shared_state {P : Params} {ACP : Type} {R : Registry P.n}
    {encode : ACP → Nat} {acp₀ : ACP} {sx sz : Store P ACP R}
    (hx : Store.Reachable encode acp₀ sx) (hz : Store.Reachable encode acp₀ sz)
    (hinj : Set.InjOn Block.root (sx.toStore.tree ∪ sz.toStore.tree))
    {B : NodeBlock P ACP} (hBx : B ∈ sx.toStore.tree) (hBz : B ∈ sz.toStore.tree) :
    sx.chainState B.root = sz.chainState B.root := by
  have h := Store.chains_replay hx B.root
  rw [stores_shared_chain hx hz hinj hBx hBz, Store.chains_replay hz B.root] at h
  exact (Option.some.inj h).symm

/-- Full FG state agreement on shared blocks at arbitrary honest readers and
native micro-cuts. No ordering or equality of the readers or cuts is assumed. -/
theorem native_stores_shared_sigma {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (epochOf : Nat → Nat)
    (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
    (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    (v w : Fin (Fintype.card V)) (i k : Nat)
    (hv' : rho.key v ∉ rho.faultyAt ((Simulation.nativeTrace S epochOf rho hn).time i))
    (hw : rho.key w ∉ rho.faultyAt ((Simulation.nativeTrace S epochOf rho hn).time k))
    {B : AsChainShape.Blk (S.params (Model.pubOf E) hn)}
    (hBv : B ∈ ((Simulation.nativeTrace S epochOf rho hn).state v i).fg.tree)
    (hBw : B ∈ ((Simulation.nativeTrace S epochOf rho hn).state w k).fg.tree) :
    ((Simulation.nativeTrace S epochOf rho hn).state v i).fg.σ B.root =
      ((Simulation.nativeTrace S epochOf rho hn).state w k).fg.σ B.root := by
  have inj := Simulation.projectedTrace_honest_blocks_root_injective S epochOf rho hn hv hcol
  have held (y : Fin (Fintype.card V)) (j : Nat)
      (hh : rho.key y ∉ rho.faultyAt ((Simulation.nativeTrace S epochOf rho hn).time j)) :
      ((Simulation.nativeTrace S epochOf rho hn).state y j).fg.tree ⊆
        (projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {x | rho.key x ∉ rho.faultyAt t}) := by
    intro X hx
    refine ⟨y, j, (Simulation.nativeTrace S epochOf rho hn).time j, ?_, ?_, hh, ?_⟩
    · exact Simulation.nativeTrace_time_nonneg S epochOf rho hn hv j
    · intro l hl
      simpa only [projectedTrace_time] using
        Simulation.nativeTrace_time_mono S epochOf rho hn hv hl.le
    · rw [projectedTrace_state, Simulation.project_eq]
      exact hx
  have state := stores_shared_state
    (Simulation.nativeTrace_store_reachable S epochOf rho hn v i)
    (Simulation.nativeTrace_store_reachable S epochOf rho hn w k)
    (inj.mono (Set.union_subset (held v i hv') (held w k hw))) hBv hBw
  exact congrArg ChainState.toChainState state

set_option backward.isDefEq.respectTransparency false in
/-- Held parent and child entries at every native micro-cut execute the
registry-aware transition, retaining the complete pre- and post-state. -/
theorem native_store_step {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (epochOf : Nat → Nat)
    (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
    (hn : 1 ≤ Fintype.card V) (v : Fin (Fintype.card V)) (i : Nat)
    {Y Z : AsChainShape.Blk (S.params (Model.pubOf E) hn)}
    (hY : Y ∈ ((Simulation.nativeTrace S epochOf rho hn).state v i).fg.tree)
    (hZ : Z ∈ ((Simulation.nativeTrace S epochOf rho hn).state v i).fg.tree)
    (hp : Z.parent = some Y.root) :
    (FGExecution.dynasty { (S.params (Model.pubOf E) hn).toParams.fg with
      registry := canonicalRegistry (Fintype.card V) epochOf }).step
      (((Simulation.nativeTrace S epochOf rho hn).state v i).fg.chainState Y.root)
      (Store.blockView AsChainShape.encodeAC Z) =
        some (((Simulation.nativeTrace S epochOf rho hn).state v i).fg.chainState Z.root) := by
  simpa only [store_execution_stateAt, store_execution_embed] using
    store_execution_step (Simulation.nativeTrace_store_reachable S epochOf rho hn v i) hY hZ hp

/-- A bounded micro-prefix is held at an engine cut no later than its bound.
Only containment is asserted; the intermediate and event-end states may differ. -/
theorem projectedTrace_tree_subset_engine_before {V : Type} [Fintype V] [DecidableEq V]
    {E : Env V} (S : Setup) (epochOf : Nat → Nat)
    (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
    (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid)
    (y : Fin (Fintype.card V)) (k : Nat) (t : Time) (ht : 0 ≤ t)
    (hk : ∀ q < k, (Simulation.nativeTrace S epochOf rho hn).time q ≤ t) :
    ∃ i, i ≤ rho.events.length ∧ rho.cutTime i ≤ t ∧
      ((projectedTrace S epochOf rho hn).state y k).fg.tree ⊆
        (Simulation.stateAt S epochOf rho hn (rho.key y) i).fg.tree := by
  classical
  induction k with
  | zero =>
    refine ⟨0, Nat.zero_le _, ht, ?_⟩
    rw [projectedTrace_state, Simulation.project_eq, Trace.state,
      Simulation.nativeTrace_init_eq]
    exact Set.Subset.refl _
  | succ k ih =>
    have old := ih (fun q hq => hk q (Nat.lt_succ_of_lt hq))
    rw [projectedTrace_state, Simulation.project_eq, Trace.state]
    split
    · rename_i h
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp h.2
      obtain ⟨i, j, e, he, hj, hki, hnode⟩ :=
        Simulation.nativeTrace_origin S epochOf rho hn hc
      have hkey : e.node = rho.key y :=
        (rho.key.apply_symm_apply e.node).symm.trans
          (congrArg rho.key (hnode.symm.trans h.1))
      have htime : (Simulation.nativeTrace S epochOf rho hn).time k = e.time := by
        have hat := Simulation.nativeTrace_at S epochOf rho hn he hj
        rw [hki, hat.2.1]
        exact Simulation.timedCutsAt_clock S epochOf rho hn hv he rfl
          (List.mem_of_getElem? hj)
      refine ⟨i + 1, Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp he).1, ?_, ?_⟩
      · simpa only [Model.Run.cutTime, he, ← htime] using hk k (Nat.lt_succ_self _)
      · have hend := Simulation.timedMicroState_tree_mono S epochOf rho hn e.node i
          (Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp hj).1)
        rw [Simulation.timedMicroState_end] at hend
        rw [Simulation.nativeTrace_post_eq]
        have ha := Simulation.nativeAddress_at S epochOf rho hn he
          (List.getElem?_eq_some_iff.mp hj).1
        rw [← hki] at ha
        simp only [ha, he]
        rw [hkey] at hend ⊢
        exact hend
    · obtain ⟨i, hi, hit, held⟩ := old
      rw [projectedTrace_state, Simulation.project_eq] at held
      exact ⟨i, hi, hit, held⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every actual step pre-index on a bounded honest-held chain has an honest
quorum member. The member stays honest through the run horizon. -/
theorem native_step_prefix_honest {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (epochOf : Nat → Nat)
    (run : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S epochOf) run)
    (y : Fin (Fintype.card V)) (k : Nat) (t : Time) (ht : 0 ≤ t)
    (hk : ∀ q < k, (Simulation.nativeTrace S epochOf run.2 hn).time q ≤ t)
    (hy : run.2.key y ∉ run.2.faultyAt t)
    {chain pre : List (FGBlock (Fintype.card V))} {b : FGBlock (Fintype.card V)}
    {s : ChainState (Fintype.card V) (canonicalRegistry _ epochOf).App}
    (hchain : (replay { (S.params (Model.pubOf run.1) hn).toParams.fg with
      registry := canonicalRegistry _ epochOf } chain).isSome)
    (hr : replay { (S.params (Model.pubOf run.1) hn).toParams.fg with
      registry := canonicalRegistry _ epochOf } pre = some s)
    (hp : pre ++ [b] <+: chain) (hl : ParentLinked S.genesisRoot chain)
    (held : ∀ b ∈ chain, ∃ B ∈
      ((projectedTrace S epochOf run.2 hn).state y k).fg.tree,
      Store.blockView AsChainShape.encodeAC B = b)
    (Q : Finset (Fin (Fintype.card V)))
    (hQ : ((QuorumFamily.installed (Fintype.card V)).model
      (s.cfg.previous, s.cfg.current)).Q Q) :
    ∃ v ∈ Q, run.2.key v ∉ run.2.faultyAt run.2.horizon := by
  classical
  obtain ⟨i, hi, hit, subset⟩ := projectedTrace_tree_subset_engine_before S
    epochOf run.2 hn hv y k t ht hk
  have honest : run.2.point.HonestAt (run.2.key y) (run.2.cutTime i) :=
    fun hf => hy (run.2.faultyAt_mono hit hf)
  have budget := Simulation.step_prefix_observation_budget S epochOf run hn (run.2.key y)
    i hi hv honest hb hchain hr hp hl (by
      intro b hm
      obtain ⟨B, hB, he⟩ := held b hm
      exact ⟨B, subset hB, he⟩)
  let F := (run.2.faultyAt run.2.horizon).map run.2.key.symm.toEmbedding
  let model := (QuorumFamily.installed (Fintype.card V)).model
    (s.cfg.previous, s.cfg.current)
  obtain ⟨v, hvm, hvF⟩ := model.share F Q (Finset.univ \ F) budget hQ
    (model.honest F budget)
  refine ⟨v, (Finset.mem_inter.mp hvm).1, ?_⟩
  intro hf
  exact hvF (Finset.mem_map.mpr ⟨run.2.key v, hf, by simp⟩)

/-- Native cache extraction at every projected cut retains the actual held
certificate, rather than substituting the store's latest installed pair. -/
theorem projected_cache_quorum {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (epochOf : Nat → Nat)
    (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
    (hn : 1 ≤ Fintype.card V) (y : Fin (Fintype.card V)) (i : Nat)
    {X : (goldilocksNode (S.params (Model.pubOf E) hn)).Blk}
    (hX : X ∈ ({((projectedTrace S epochOf rho hn).state y i).fg.J,
      ((projectedTrace S epochOf rho hn).state y i).fg.F} : Set _)) :
    X.root = S.genesisRoot ∨ ∃ pair Q j,
      HeldCounted AsChainShape.encodeAC
        ((Simulation.nativeTrace S epochOf rho hn).state y i).fg pair Q X.root j ∧
      ∀ v ∈ Q, ∃ Z ∈ ((projectedTrace S epochOf rho hn).state y i).fg.tree,
        ∃ a ∈ Z.fgPayload, a.val = v ∧ a.T = X.root := by
  rw [projectedTrace_state, Simulation.project_eq] at hX ⊢
  have hr := Simulation.nativeTrace_store_reachable S epochOf rho hn y i
  obtain ⟨_, _, _, ⟨BJ, hBJ, hJ, _⟩, _, _, BF, hBF, hF⟩ :=
    Store.cache_invariants hr
  rcases hX with rfl | rfl
  · exact heldCounted_cache_quorum hr hBJ (Or.inl hJ)
  · exact heldCounted_cache_quorum hr hBF (Or.inr hF)

/-- A certificate held at a bounded honest micro-observation is charged at
its consumed test, even when the observation is inside an engine event. -/
theorem native_heldCounted_budget {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (epochOf : Nat → Nat)
    (run : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S epochOf) run)
    (y : Fin (Fintype.card V)) (k : Nat) (t : Time) (ht : 0 ≤ t)
    (hk : ∀ q < k, (Simulation.nativeTrace S epochOf run.2 hn).time q ≤ t)
    (hy : run.2.key y ∉ run.2.faultyAt t)
    {pair : Goldilocks.InstalledPair (Fintype.card V)} {Q : Finset (Fin (Fintype.card V))} {root j :
        Nat}
    (hc : HeldCounted AsChainShape.encodeAC
      ((Simulation.nativeTrace S epochOf run.2 hn).state y k).fg
      pair Q root j) :
    ((QuorumFamily.installed (Fintype.card V)).model pair).Ok
      ((run.2.faultyAt run.2.horizon).map run.2.key.symm.toEmbedding) := by
  obtain ⟨i, hi, hit, subset⟩ := projectedTrace_tree_subset_engine_before S
    epochOf run.2 hn hv y k t ht hk
  have honest : run.2.point.HonestAt (run.2.key y) (run.2.cutTime i) :=
    fun hf => hy (run.2.faultyAt_mono hit hf)
  obtain ⟨B, hB, cert⟩ := hc
  have hr := Simulation.nativeTrace_store_reachable S epochOf run.2 hn y k
  have bounds := Simulation.countedQuorum_observation_budget S epochOf run hn (run.2.key y)
    i hi hv honest hb cert.forget
    (Store.parentLinked_of_linked _ (Store.chains_linked hr B.root)) (by
      intro b hm
      obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hm
      apply Exists.intro Z
      refine ⟨subset ?_, rfl⟩
      rw [projectedTrace_state, Simulation.project_eq]
      exact Store.chains_mem hr B.root Z hZ)
  rw [QuorumFamily.installed_budget]
  have transport (p : Snapshot (Fin (Fintype.card V)))
      (hp : Valset.Below (p.reindex run.2.key.symm).weights
        (run.2.faultyAt run.2.horizon) (1 / 3)) :
      Valset.Below p.weights
        ((run.2.faultyAt run.2.horizon).map run.2.key.symm.toEmbedding) (1 / 3) := by
    change Valset.Below (Valset.pull run.2.key p.weights) _ (1 / 3) at hp
    simpa only [Valset.Below, Valset.mass_pull, Valset.total_pull] using hp
  exact ⟨transport pair.1 bounds.1, transport pair.2 bounds.2⟩

/-- Native held certificates at honest completed cuts share a captured
snapshot. The budget is the run's observation budget, not compatibility
inserted into an installed pair's fault predicate. -/
theorem native_heldCounted_compatible {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (epochOf : Nat → Nat)
    (run : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.FGObservationBudget _ (AsChainShape.interface S epochOf) run)
    (y z : Fin (Fintype.card V)) (i k : Nat) (t u : Time)
    (ht : 0 ≤ t)
    (hi : ∀ q < i, (projectedTrace S epochOf run.2 hn).time q ≤ t)
    (hy : run.2.key y ∉ run.2.faultyAt t)
    (hu : 0 ≤ u)
    (hk : ∀ q < k, (projectedTrace S epochOf run.2 hn).time q ≤ u)
    (hz : run.2.key z ∉ run.2.faultyAt u)
    {pair pair' : Goldilocks.InstalledPair (Fintype.card V)} {Q Q' : Finset (Fin (Fintype.card V))}
    {r r' j : Nat}
    (hc : HeldCounted AsChainShape.encodeAC
      ((Simulation.nativeTrace S epochOf run.2 hn).state y i).fg pair Q r j)
    (hd : HeldCounted AsChainShape.encodeAC
      ((Simulation.nativeTrace S epochOf run.2 hn).state z k).fg
      pair' Q' r' j) :
    (QuorumFamily.installed (Fintype.card V)).Compat pair pair' := by
  classical
  let a := ((Simulation.nativeTrace S epochOf run.2 hn).state y i).fg
  let b := ((Simulation.nativeTrace S epochOf run.2 hn).state z k).fg
  let gp : FGParams := { (S.params (Model.pubOf run.1) hn).toParams.fg with
    registry := canonicalRegistry _ epochOf }
  have ha := Simulation.nativeTrace_store_reachable S epochOf run.2 hn y i
  have hb' := Simulation.nativeTrace_store_reachable S epochOf run.2 hn z k
  obtain ⟨B, hB, cert⟩ := hc
  obtain ⟨D, hD, cert'⟩ := hd
  obtain ⟨cfg, candidate, he, count⟩ := selectedCountedQuorum_countedAt gp cert
  obtain ⟨cfg', candidate', he', count'⟩ := selectedCountedQuorum_countedAt gp cert'
  obtain ⟨m, hm, hmt, subA⟩ := projectedTrace_tree_subset_engine_before S epochOf
    run.2 hn hv y i t ht (by simpa only [projectedTrace_time] using hi)
  obtain ⟨n, hn', hnu, subB⟩ := projectedTrace_tree_subset_engine_before S epochOf
    run.2 hn hv z k u hu (by simpa only [projectedTrace_time] using hk)
  rw [projectedTrace_state, Simulation.project_eq] at subA subB
  have hym : run.2.point.HonestAt (run.2.key y) (run.2.cutTime m) :=
    fun hf => hy (run.2.faultyAt_mono hmt hf)
  have hzn : run.2.point.HonestAt (run.2.key z) (run.2.cutTime n) :=
    fun hf => hz (run.2.faultyAt_mono hnu hf)
  have heldA : ∀ Z ∈ (a.chains B.root).map (Store.blockView AsChainShape.encodeAC),
      ∃ Y ∈ a.tree, Store.blockView AsChainShape.encodeAC Y = Z := by
    intro Z hZ
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hZ
    exact ⟨Y, Store.chains_mem ha B.root Y hY, rfl⟩
  have heldB : ∀ Z ∈ (b.chains D.root).map (Store.blockView AsChainShape.encodeAC),
      ∃ Y ∈ b.tree, Store.blockView AsChainShape.encodeAC Y = Z := by
    intro Z hZ
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hZ
    exact ⟨Y, Store.chains_mem hb' D.root Y hY, rfl⟩
  have inj := Simulation.projectedTrace_honest_blocks_root_injective S epochOf run.2 hn hv hcol
  have nativeHeldA : a.toStore.tree ⊆ (projectedTrace S epochOf run.2 hn).HonestBlocksAt
      (fun t => {x | run.2.key x ∉ run.2.faultyAt t}) := by
    intro X hX
    refine ⟨y, i, t, ht, hi, hy, ?_⟩
    rw [projectedTrace_state, Simulation.project_eq]
    exact hX
  have nativeHeldB : b.toStore.tree ⊆ (projectedTrace S epochOf run.2 hn).HonestBlocksAt
      (fun t => {x | run.2.key x ∉ run.2.faultyAt t}) := by
    intro X hX
    refine ⟨z, k, u, hu, hk, hz, ?_⟩
    rw [projectedTrace_state, Simulation.project_eq]
    exact hX
  have auth : OuterAuthenticated gp
      ((a.chains B.root).map (Store.blockView AsChainShape.encodeAC))
      ((b.chains D.root).map (Store.blockView AsChainShape.encodeAC)) := by
    have mem : ∀ Z ∈ (a.chains B.root).map (Store.blockView AsChainShape.encodeAC) ++
        (b.chains D.root).map (Store.blockView AsChainShape.encodeAC),
        ∃ Y ∈ (projectedTrace S epochOf run.2 hn).HonestBlocksAt
          (fun t => {x | run.2.key x ∉ run.2.faultyAt t}),
          Store.blockView AsChainShape.encodeAC Y = Z := by
      intro Z hZ
      rcases List.mem_append.mp hZ with hZ | hZ
      · obtain ⟨Y, hY, he⟩ := heldA Z hZ
        exact ⟨Y, nativeHeldA hY, he⟩
      · obtain ⟨Y, hY, he⟩ := heldB Z hZ
        exact ⟨Y, nativeHeldB hY, he⟩
    refine ⟨Store.parentLinked_of_linked _ (Store.chains_linked ha B.root),
      Store.parentLinked_of_linked _ (Store.chains_linked hb' D.root), ?_, ?_⟩
    · have positive {c : List (FGBlock gp.n)} {s : ChainState gp.n gp.registry.App}
          (hr : replay gp c = some s) : ∀ Z ∈ c, 0 < Z.slot := by
        apply replay_induction gp (P := fun c _ => ∀ Z ∈ c, 0 < Z.slot) ?_ ?_ hr
        · simp
        · intro pre s Z out hs ih hstep X hX
          rcases List.mem_append.mp hX with hX | hX
          · exact ih X hX
          · obtain rfl := List.mem_singleton.mp hX
            have hs0 := (Store.stateTransition_slot hstep).2.2
            omega
      intro Z hZ hg
      obtain ⟨Y, hY, he⟩ := mem Z hZ
      have hgen : Y = (S.params (Model.pubOf run.1) hn).toParams.genesisBlock
          (goldilocksNode (S.params (Model.pubOf run.1) hn)).genesisPayload :=
        inj hY (nativeHeldA (Store.tree_coherent ha).2.2)
          ((congrArg (·.root) he).trans hg)
      have hz0 : Z.slot = 0 := by rw [← he, hgen]; rfl
      rcases List.mem_append.mp hZ with hZ | hZ
      · have := positive (Store.chains_replay ha B.root) Z hZ; omega
      · have := positive (Store.chains_replay hb' D.root) Z hZ; omega
    · intro X hX Y hY he
      obtain ⟨A, hA, rfl⟩ := mem X hX
      obtain ⟨C, hC, rfl⟩ := mem Y hY
      exact congrArg (Store.blockView AsChainShape.encodeAC) (inj hA hC he)
  obtain ⟨p, hp, hp'⟩ := compat_of_budget S epochOf run hn (run.2.key y) (run.2.key z)
    m n hm hn' hv hym hb (Store.chains_replay ha B.root) (Store.chains_replay hb' D.root)
    auth count count' (countedAt_lt_tip gp (Store.chains_replay ha B.root) count)
    (countedAt_lt_tip gp (Store.chains_replay hb' D.root) count')
    (by intro Z hZ; obtain ⟨Y, hY, he⟩ := heldA Z hZ; exact ⟨Y, subA hY, he⟩)
    (by intro Z hZ; obtain ⟨Y, hY, he⟩ := heldB Z hZ; exact ⟨Y, subB hY, he⟩)
  apply (QuorumFamily.installed_compatible pair pair').mpr
  rw [← he, ← he']
  exact ⟨p, hp, hp'⟩

section SelectedFacts
variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

variable {S epochOf}

/-- The installed pair's ordinary one-third fault budget at the observation
time. It contains no compatibility or certificate-origin premise. -/
def selectedBudget (pair : Goldilocks.InstalledPair (Fintype.card V)) (t : Time) : Prop :=
  ((QuorumFamily.installed (Fintype.card V)).model pair).Ok
    ((rho.faultyAt t).map rho.key.symm.toEmbedding)

omit [DecidableEq V] in
theorem selectedBudget_iff (pair : Goldilocks.InstalledPair (Fintype.card V)) (t : Time) :
    selectedBudget rho pair t ↔
      ((QuorumFamily.installed (Fintype.card V)).model pair).Ok
        ((rho.faultyAt t).map rho.key.symm.toEmbedding) := by rfl

omit [DecidableEq V] in
theorem selectedBudget_mono {pair : Goldilocks.InstalledPair (Fintype.card V)} {t u : Time}
    (hb : selectedBudget rho pair t) (hut : u ≤ t) : selectedBudget rho pair u := by
  apply ((QuorumFamily.installed (Fintype.card V)).model pair).Ok_mono _ hb
  exact Finset.map_subset_map.mpr (rho.faultyAt_mono hut)

private theorem honest_filter (t : Time) :
    (Finset.univ.filter (fun v => rho.key v ∉ rho.faultyAt t)) =
      Finset.univ \ ((rho.faultyAt t).map rho.key.symm.toEmbedding) := by
  classical
  ext v
  simp

theorem selectedBudget_honest_supply {pair : Goldilocks.InstalledPair (Fintype.card V)} {t : Time}
    (hb : selectedBudget rho pair t) :
    ((QuorumFamily.installed (Fintype.card V)).model pair).Q
      (Finset.univ.filter (fun v => rho.key v ∉ rho.faultyAt t)) := by
  rw [honest_filter]
  exact ((QuorumFamily.installed (Fintype.card V)).model pair).honest _ hb

omit [DecidableEq V] in
theorem selectedBudget_share {pair pair' : Goldilocks.InstalledPair (Fintype.card V)} {t : Time}
    {Q Q' : Finset (Fin (Fintype.card V))}
    (hc : (QuorumFamily.installed (Fintype.card V)).Compat pair pair')
    (hb : selectedBudget rho pair t) (hb' : selectedBudget rho pair' t)
    (hq : ((QuorumFamily.installed (Fintype.card V)).model pair).Q Q)
    (hq' : ((QuorumFamily.installed (Fintype.card V)).model pair').Q Q') :
    ∃ v ∈ Q ∩ Q', rho.key v ∉ rho.faultyAt t := by
  obtain ⟨v, hv, hf⟩ := (QuorumFamily.installed (Fintype.card V)).shareAcross
    pair pair' _ Q Q' hc hb hb' hq hq'
  refine ⟨v, hv, fun h => hf ?_⟩
  exact Finset.mem_map.mpr ⟨rho.key v, h, by simp⟩

end SelectedFacts

/-- Native selected-quorum facts retain the actual held counting event and
derive compatibility from the run's observation budget. The per-pair budgets
remain ordinary fault bounds, independent of certificate provenance. -/
noncomputable def selectedQuorumFacts
    {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (epochOf : Nat → Nat)
    (run : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.FGObservationBudget _ (AsChainShape.interface S epochOf) run) :
    Generic.SelectedQuorumFacts (QuorumFamily.installed (Fintype.card V))
      (projectedTrace S epochOf run.2 hn)
      (fun t => {v | run.2.key v ∉ run.2.faultyAt t}) := by
  classical
  refine {
    H_antitone := fun t u h v hv hf => hv (run.2.faultyAt_mono h hf)
    Counted := fun y i => HeldCounted AsChainShape.encodeAC
      ((Simulation.nativeTrace S epochOf run.2 hn).state y i).fg
    CacheBudget := selectedBudget run.2
    LiveBudget := selectedBudget run.2
    cache_mono := fun _ _ _ hb ht => selectedBudget_mono run.2 hb ht
    live_mono := fun _ _ _ hb ht => selectedBudget_mono run.2 hb ht
    counted_quorum := fun y i _ _ _ _ hc => heldCounted_quorum
      (Simulation.nativeTrace_store_reachable S epochOf run.2 hn y i) hc
    cache_quorum := fun y i _ _ _ _ X hX => projected_cache_quorum S epochOf run.2 hn y i hX
    cache_honest := ?_
    honest_supply := fun _ _ hb => by
      simpa only [Set.mem_ofPred_eq] using selectedBudget_honest_supply run.2 hb
    compat := fun y i t z k u _ _ _ _ _ _ _ _ ht hi hy _ hu hk hz _ hc hd _ _ =>
      native_heldCounted_compatible S epochOf run hn hv hcol hb y z i k t u ht hi hy hu hk hz hc hd
    share := fun _ _ _ _ _ hc hb hb' hq hq' => selectedBudget_share run.2 hc hb hb' hq hq' }
  intro y i pair Q root j t hc hb
  have hq := heldCounted_quorum (Simulation.nativeTrace_store_reachable S epochOf run.2 hn y i) hc
  have hs := selectedBudget_honest_supply run.2 hb
  obtain ⟨v, hv, _⟩ := ((QuorumFamily.installed (Fintype.card V)).model pair).share
    _ Q _ hb hq hs
  refine ⟨v, (Finset.mem_inter.mp hv).1, ?_⟩
  exact (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2

theorem selectedQuorumFacts_counted_iff
    {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (epochOf : Nat → Nat)
    (run : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.FGObservationBudget _ (AsChainShape.interface S epochOf) run)
    (y : Fin (Fintype.card V)) (i : Nat) (pair : Goldilocks.InstalledPair (Fintype.card V))
    (Q : Finset (Fin (Fintype.card V))) (root j : Nat) :
    (selectedQuorumFacts S epochOf run hn hv hcol hb).Counted y i pair Q root j ↔
      HeldCounted AsChainShape.encodeAC
        ((Simulation.nativeTrace S epochOf run.2 hn).state y i).fg
        pair Q root j := by rfl

theorem selectedQuorumFacts_liveBudget_iff
    {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (epochOf : Nat → Nat)
    (run : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.FGObservationBudget _ (AsChainShape.interface S epochOf) run)
    (pair : Goldilocks.InstalledPair (Fintype.card V)) (t : Time) :
    (selectedQuorumFacts S epochOf run hn hv hcol hb).LiveBudget pair t ↔
      selectedBudget run.2 pair t := by rfl

theorem selectedQuorumFacts_cacheBudget_iff
    {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (epochOf : Nat → Nat)
    (run : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.FGObservationBudget _ (AsChainShape.interface S epochOf) run)
    (pair : Goldilocks.InstalledPair (Fintype.card V)) (t : Time) :
    (selectedQuorumFacts S epochOf run hn hv hcol hb).CacheBudget pair t ↔
      selectedBudget run.2 pair t := by rfl

end Consensus.Goldilocks.Dynasty
end
