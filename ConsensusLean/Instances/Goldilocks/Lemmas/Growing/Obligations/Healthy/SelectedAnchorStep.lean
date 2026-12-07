module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.FinalWindowDefs
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreExecution
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HeldStoreGeometry
import ConsensusLean.ProtocolBlocks.Lemmas.FinalWindow.WindowAnchorRoute

public section

/-! # Selected current-entry anchor steps at actual admission cuts -/

namespace Consensus.Goldilocks.Obligations.Growing

open AsChainShape Simulation

variable {sp : AC.ACParams} {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}

/-- Selected current-entry rows give an anchor step at the actual admission cuts.
Placement retains the whole row, including its non-timeout and finality fields;
progress membership alone would not justify the selected target test. -/
theorem anchorStep_of_or_crossed_atWith {ι : Type}
    {K : QuorumFamily ι sp.n} {E : FGExecution sp.toParams.fg K}
    {p : Fin sp.n} {kX : Nat} {A X Pr : AC.Blk sp.n (List (FG.Att sp.n))}
    (C : ProtocolBlocks.FGStoreExecution E (goldilocksNode sp).genesisPayload
      (tr.state p (kX + 1)).fg)
    (hstep : ∀ Y Z, Y ∈ (tr.state p (kX + 1)).fg.tree →
      Z ∈ (tr.state p (kX + 1)).fg.tree → Z.parent = some Y.root →
      E.step (C.stateAt Y.root) (C.embed Z) = some (C.stateAt Z.root))
    (hp : p ∈ H (tr.time kX)) (hp' : p ∈ H (tr.time (kX + 1)))
    (hA : A ∈ (tr.state p kX).fg.tree)
    (hPr : Pr ∈ (tr.state p (kX + 1)).fg.tree)
    (hX : X ∈ (tr.state p (kX + 1)).fg.tree) (hpar : X.parent = some Pr.root)
    (hAPr : (tr.state p (kX + 1)).fg.Anc A Pr)
    (hgenPr : (tr.state p (kX + 1)).fg.Anc
      (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload) Pr)
    (hAeq : (tr.state p kX).fg.σ A.root = (tr.state p (kX + 1)).fg.σ A.root)
    (hplaced : ∀ a, (∃ i < kX, tr.ProcessAttAt p i a) →
      a.h = ((tr.state p (kX + 1)).fg.σ Pr.root).h →
      a.T = ((tr.state p (kX + 1)).fg.σ Pr.root).Th →
      a ∈ X.fgPayload ∨ (tr.state p (kX + 1)).fg.OnChain Pr a)
    (hrows : ((tr.state p (kX + 1)).fg.σ Pr.root).h =
        ((tr.state p (kX + 1)).fg.σ A.root).h →
      ∃ S : Finset (Fin sp.n), (K.model (E.index (C.stateAt Pr.root))).Q S ∧
        ∀ v ∈ S, ∃ a : FG.Att sp.n, a.val = v ∧
          (∃ i < kX, tr.ProcessAttAt p i a) ∧
          a.h = ((tr.state p (kX + 1)).fg.σ Pr.root).h ∧
          a.T = ((tr.state p (kX + 1)).fg.σ Pr.root).Th ∧ a.timeout = false ∧
          (((tr.state p (kX + 1)).fg.σ Pr.root).previousHeightJustified →
            (((tr.state p (kX + 1)).fg.σ Pr.root).hj,
              ((tr.state p (kX + 1)).fg.σ Pr.root).J) ∈
                ((tr.state p (kX + 1)).fg.σ Pr.root).pending →
            a.fin = some (((tr.state p (kX + 1)).fg.σ Pr.root).hj,
              ((tr.state p (kX + 1)).fg.σ Pr.root).J))) :
    AnchorStepAt tr H A X := by
  apply anchorStepAt_iff.mpr
  refine ⟨p, kX, kX + 1, hp, hp', hA, hX, ?_⟩
  rw [hAeq]
  apply C.anchor_height_step_or_crossed hstep hPr hX hpar hAPr hgenPr
  intro hh
  obtain ⟨S, hS, hrow⟩ := hrows hh
  refine ⟨S, hS, ?_⟩
  intro v hv
  obtain ⟨a, hav, ha, hah, haT, hat, haf⟩ := hrow v hv
  exact ⟨a, hav, hah, haT, hat, haf, hplaced a ha hah haT⟩

/-- Three actual anchor steps retain their heights at a common bounded holder. -/
theorem anchor_window_advance_atWith {horizon : Time}
    (geo : Generic.HeldStoreGeometry horizon tr H)
    (htime : Monotone tr.time) (hzero : ∀ i, 0 ≤ tr.time i)
    (hbound : ∀ i, tr.time i ≤ horizon)
    {y : Fin sp.n} {k : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ horizon)
    (hle : ∀ q < k, tr.time q ≤ t) (hy : y ∈ H t)
    {P : Fin 4 → AC.Blk sp.n (List (FG.Att sp.n))}
    (hmem : ∀ i, P i ∈ (tr.state y k).fg.tree)
    (hstep : ∀ i : Fin 3, AnchorStepAt tr H (P i.castSucc) (P i.succ)) :
    ((tr.state y k).fg.σ (P 0).root).h + 3 ≤ ((tr.state y k).fg.σ (P 3).root).h := by
  have key : ∀ i : Fin 3, ((tr.state y k).fg.σ (P i.castSucc).root).h + 1 ≤
      ((tr.state y k).fg.σ (P i.succ).root).h := by
    intro i
    obtain ⟨z, j, j', hz, hz', hA, hX, hl⟩ := anchorStepAt_iff.mp (hstep i)
    rw [geo.shared_state y k t z j (tr.time j) ht htb hle hy (hzero j) (hbound j)
        (fun q hq => htime hq.le) hz _ (hmem _) hA,
      geo.shared_state y k t z j' (tr.time j') ht htb hle hy (hzero j') (hbound j')
        (fun q hq => htime hq.le) hz' _ (hmem _) hX]
    exact hl
  have h0 : ((tr.state y k).fg.σ (P 0).root).h + 1 ≤
      ((tr.state y k).fg.σ (P 1).root).h := key 0
  have h1 : ((tr.state y k).fg.σ (P 1).root).h + 1 ≤
      ((tr.state y k).fg.σ (P 2).root).h := key 1
  have h2 : ((tr.state y k).fg.σ (P 2).root).h + 1 ≤
      ((tr.state y k).fg.σ (P 3).root).h := key 2
  omega

/-- A selected held execution turns three transported anchor steps into coverage.
All observations used for replay-state agreement are bounded by the horizon. -/
theorem cacheCoverage_of_anchor_window_upTo_atWith {horizon : Time} {ι : Type}
    {K : QuorumFamily ι sp.n} {E : FGExecution sp.toParams.fg K}
    (geo : Generic.HeldStoreGeometry horizon tr H)
    (htime : Monotone tr.time) (hzero : ∀ i, 0 ≤ tr.time i)
    (hbound : ∀ i, tr.time i ≤ horizon)
    {y : Fin sp.n} {k : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ horizon)
    (hle : ∀ q < k, tr.time q ≤ t) (hy : y ∈ H t)
    (C : ProtocolBlocks.FGStoreExecution E (goldilocksNode sp).genesisPayload
      (tr.state y k).fg)
    (hstep : ∀ Y Z, Y ∈ (tr.state y k).fg.tree → Z ∈ (tr.state y k).fg.tree →
      Z.parent = some Y.root → E.step (C.stateAt Y.root) (C.embed Z) = some (C.stateAt Z.root))
    (hcoh : Coherent (tr.HonestBlocksAt H))
    {P : Fin 4 → AC.Blk sp.n (List (FG.Att sp.n))}
    (hch : ∀ i, Anc (tr.HonestBlocksAt H) (P i) (P 3))
    (hsteps : ∀ i : Fin 3, AnchorStepAt tr H (P i.castSucc) (P i.succ))
    (hsl : (P 3).slot ≤ (P 0).slot + sp.toParams.fg.δt)
    (hB : P 3 ∈ (tr.state y k).fg.tree) :
    ∃ F, (tr.state y k).fg.blocks ((tr.state y k).fg.σ (P 3).root).F = some F ∧
      Anc (tr.HonestBlocksAt H) (P 0) F := by
  have sub : (tr.state y k).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ h => ⟨y, k, t, ht, hle, hy, h⟩
  have hanc := fun i => geo.lift_anc y k t ht htb hle hy _ _ (hch i) hB
  have hmem : ∀ i, P i ∈ (tr.state y k).fg.tree := by
    intro i
    by_cases he : P i = P 3
    · exact he ▸ hB
    · exact (Anc.mem (hanc i) he).1
  obtain ⟨F, hF, ha⟩ := C.coverage_of_anchor_window hstep (hcoh.mono sub)
    (geo.genesis y k t ht htb hle hy).1 hB (hanc 0)
    (anchor_window_advance_atWith geo htime hzero hbound ht htb hle hy hmem hsteps) hsl
  exact ⟨F, hF, ha.mono sub⟩

/-- A selected compatible finalization reaches the reader cache after acceptance.
The admission supplier is local to the accepted block; cache growth is taken
from bounded held-store geometry rather than a stock handler run. -/
theorem reader_cache_covers_atWith {horizon : Time}
    (geo : Generic.HeldStoreGeometry horizon tr H)
    {A B X : AC.Blk sp.n (List (FG.Att sp.n))}
    (hAX : Anc (tr.HonestBlocksAt H) A X)
    (hXB : Anc (tr.HonestBlocksAt H) X B)
    {y : Fin sp.n} {j : Nat} {t : Time}
    (ht : 0 ≤ t) (htb : t ≤ horizon) (hle : ∀ q < j, tr.time q ≤ t) (hy : y ∈ H t)
    (hsafe : Anc (tr.HonestBlocksAt H) X (tr.state y j).fg.F ∨
      Anc (tr.HonestBlocksAt H) (tr.state y j).fg.F X)
    (hacc : Anc (tr.HonestBlocksAt H) (tr.state y j).fg.F B →
      ∃ k < j, tr.AcceptAt y k B)
    (hadopt : ∀ k < j, tr.AcceptAt y k B →
      Anc (tr.HonestBlocksAt H) (tr.state y k).fg.F X →
      Anc (tr.HonestBlocksAt H) X (tr.state y (k + 1)).fg.F) :
    Anc (tr.HonestBlocksAt H) A (tr.state y j).fg.F := by
  rcases hsafe with hXF | hFX
  · exact hAX.trans hXF
  obtain ⟨k, hkj, hk⟩ := hacc (hFX.trans hXB)
  have hgrow := geo.F_mono y j t ht htb hle hy
  have hcache := hadopt k hkj hk ((hgrow k hkj.le).trans hFX)
  exact hAX.trans (hcache.trans (hgrow (k + 1) (by omega)))

/-- Mature seed rows force the first height step. Unlike the later short-gap
anchors, seed rows may be timeout rows; maturity is retained explicitly. -/
theorem seed_height_of_rows_atWith {ι : Type}
    {K : QuorumFamily ι sp.n} {E : FGExecution sp.toParams.fg K}
    {p : Fin sp.n} {k : Nat} {Q X Pr : AC.Blk sp.n (List (FG.Att sp.n))}
    (C : ProtocolBlocks.FGStoreExecution E (goldilocksNode sp).genesisPayload
      (tr.state p (k + 1)).fg)
    (hstep : ∀ Y Z, Y ∈ (tr.state p (k + 1)).fg.tree →
      Z ∈ (tr.state p (k + 1)).fg.tree → Z.parent = some Y.root →
      E.step (C.stateAt Y.root) (C.embed Z) = some (C.stateAt Z.root))
    (hPr : Pr ∈ (tr.state p (k + 1)).fg.tree)
    (hX : X ∈ (tr.state p (k + 1)).fg.tree) (hpar : X.parent = some Pr.root)
    (hQPr : (tr.state p (k + 1)).fg.Anc Q Pr)
    (hgenPr : (tr.state p (k + 1)).fg.Anc
      (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload) Pr)
    (hrows : ((tr.state p (k + 1)).fg.σ Pr.root).h =
        ((tr.state p (k + 1)).fg.σ Q.root).h →
      ∃ S : Finset (Fin sp.n), (K.model (E.index (C.stateAt Pr.root))).Q S ∧
        (∀ v ∈ S, ∃ a : FG.Att sp.n, a.val = v ∧
          a.h = ((tr.state p (k + 1)).fg.σ Pr.root).h ∧
          a.T = ((tr.state p (k + 1)).fg.σ Pr.root).Th ∧
          (a ∈ X.fgPayload ∨ (tr.state p (k + 1)).fg.OnChain Pr a)) ∧
        ((tr.state p (k + 1)).fg.σ Pr.root).ThSlot + sp.toParams.fg.δt ≤ X.slot) :
    ((tr.state p (k + 1)).fg.σ Q.root).h + 1 ≤
      ((tr.state p (k + 1)).fg.σ X.root).h := by
  have ht := hstep Pr X hPr hX hpar
  have hle := (C.entry_eq_of_anc hstep hQPr).1
  by_cases hh : ((tr.state p (k + 1)).fg.σ Pr.root).h =
      ((tr.state p (k + 1)).fg.σ Q.root).h
  · obtain ⟨S, hS, hrow, hage⟩ := hrows hh
    have cross := C.cross_step ht S hS hrow
      (fun a ha hah haT => (C.onChain_credit hstep hgenPr ha hah haT).1) hage
    omega
  · have shape := E.step_ThSlot ht
    rw [C.view_stateAt, C.view_stateAt] at shape
    rcases shape with ⟨he, _, _⟩ | ⟨he, _, _⟩ <;> omega

/-- A report between a seed and an equal-height later parent names the same
entry at its own reader. Both observations are bounded independently; no
equality between their caches or micro-stores is used. -/
theorem report_entry_of_plateau_atWith {horizon : Time}
    (geo : Generic.HeldStoreGeometry horizon tr H)
    {x p : Fin sp.n} {i k : Nat} {t u : Time}
    (ht : 0 ≤ t) (hth : t ≤ horizon) (hi : ∀ q < i, tr.time q ≤ t) (hx : x ∈ H t)
    (hu : 0 ≤ u) (huh : u ≤ horizon) (hk : ∀ q < k, tr.time q ≤ u) (hp : p ∈ H u)
    {Q C Pr : AC.Blk sp.n (List (FG.Att sp.n))}
    (hC : C ∈ (tr.state x i).fg.tree) (hPr : Pr ∈ (tr.state p k).fg.tree)
    (hQC : Anc (tr.HonestBlocksAt H) Q C)
    (hCPr : Anc (tr.HonestBlocksAt H) C Pr)
    (heq : ((tr.state p k).fg.σ Pr.root).h = ((tr.state p k).fg.σ Q.root).h) :
    ((tr.state x i).fg.σ C.root).h = ((tr.state p k).fg.σ Q.root).h ∧
      ((tr.state x i).fg.σ C.root).Th = ((tr.state p k).fg.σ Q.root).Th := by
  have localQC := geo.lift_anc x i t ht hth hi hx Q C hQC hC
  have localCPr := geo.lift_anc p k u hu huh hk hp C Pr hCPr hPr
  have localQPr := geo.lift_anc p k u hu huh hk hp Q Pr (hQC.trans hCPr) hPr
  have memQ : Q ∈ (tr.state x i).fg.tree := by
    by_cases he : Q = C
    · exact he ▸ hC
    · exact (Anc.mem localQC he).1
  have memC : C ∈ (tr.state p k).fg.tree := by
    by_cases he : C = Pr
    · exact he ▸ hPr
    · exact (Anc.mem localCPr he).1
  have memQ' : Q ∈ (tr.state p k).fg.tree := by
    by_cases he : Q = Pr
    · exact he ▸ hPr
    · exact (Anc.mem localQPr he).1
  have shared := geo.shared_state x i t p k u ht hth hi hx hu huh hk hp Q memQ memQ'
  have lower := geo.height x i t ht hth hi hx Q C localQC
  have upper := (geo.height p k u hu huh hk hp C Pr localCPr).1
  have sharedC := geo.shared_state x i t p k u ht hth hi hx hu huh hk hp C hC memC
  have height : ((tr.state x i).fg.σ C.root).h = ((tr.state x i).fg.σ Q.root).h := by
    rw [← sharedC, heq, ← shared] at upper
    omega
  exact ⟨height.trans (congrArg (·.h) shared),
    (lower.2 height).trans (congrArg (·.Th) shared)⟩

end Consensus.Goldilocks.Obligations.Growing

end
