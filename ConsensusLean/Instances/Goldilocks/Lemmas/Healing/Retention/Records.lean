module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Chain
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Frame
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.High
public import ConsensusLean.Instances.Goldilocks.Lemmas.FGChain.Accountable
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.RecordsCore
import ConsensusLean.Instances.Goldilocks.Lemmas.FGChain.FinalityPair
import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.CutSteps

public section

/-! # Goldilocks Healing, HR.4: the high records (R4)

An honest client record changes only when the node signs
(`record_attestation`, the only writer; the record is durable over restarts): its target and
timeout entries at `h` name the height pair of an attestation it signed at `h`, its lock entry at
`h` the finality pair `(h, ·)` of one (`client_record_origin_of_run`). The finality pair names an
entry on the chain of the source's entry (`signed_fin_pair_entry_of_run`, `chain_pairs_entry`).
Two entries at one height below a single block are equal (`entry_root_eq`). -/

namespace Consensus.Goldilocks.Healing

open AC (ACParams Vote Payload gbar)

/-- Two self-entries at the same height below one held carrier are the same block. -/
theorem self_entries_eq {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) {X J Y : NodeBlock P ACP}
    (hX : X ∈ st.tree) (hJ : J ∈ st.tree) (hXY : st.Anc X Y) (hJY : st.Anc J Y)
    (hh : (st.σ X.root).h = (st.σ J.root).h)
    (hXT : (st.σ X.root).Th = X.root) (hJT : (st.σ J.root).Th = J.root) : X = J := by
  have hcoh := (Goldilocks.Store.accepted_tree P ACP acp₀ st hr).2.1
  apply hcoh.1 hX hJ
  rcases Anc.total hcoh hXY hJY with h | h
  · exact hXT.symm.trans ((Th_eq_of_anc hr h hh.symm).symm.trans hJT)
  · exact hXT.symm.trans ((Th_eq_of_anc hr h hh).trans hJT)

/-- One accepted block: its justification is the parent's, or the parent's entry at the parent's
height; its pending pairs are the parent's or the parent's `(h, T_h)`. -/
private theorem step_pending {gp : FG.FGParams} {σ σ' : FG.ChainState gp.n}
    {B : FG.FGBlock gp.n} (h : gp.stateTransition σ B = some σ') :
    ((σ'.J = σ.J ∧ σ'.hj = σ.hj) ∨ (σ'.J = σ.Th ∧ σ'.hj = σ.h)) ∧
      ∀ p ∈ σ'.pending, p ∈ σ.pending ∨ p = (σ.h, σ.Th) := by
  refine ⟨(Goldilocks.Store.step_fields h).2, ?_⟩
  obtain ⟨-, rfl⟩ := gp.stateTransition_eq_some.1 h
  obtain ⟨f, pr, t, he⟩ := FG.ChainState.foldl_processAtt_eq { σ with s := B.slot } B.atts
  rw [he]
  dsimp only
  obtain ⟨F, hF, σ₁, rfl, -, hcase⟩ := gp.heightEvents_cases
    { σ with s := B.slot, L := B.root, fin := f, prog := pr, target := t }
  rcases hcase with ⟨-, he'⟩ | ⟨-, -, he'⟩ | ⟨-, -, he'⟩ <;> rw [he'] <;> intro q hq
  · simp only [FG.ChainState.advance] at hq
    rcases List.mem_append.1 (List.mem_of_mem_drop hq) with hq | hq
    · exact Or.inl (List.mem_filter.1 hq).1
    · exact Or.inr (List.mem_singleton.1 hq)
  · simp only [FG.ChainState.advance] at hq
    exact Or.inl (List.mem_filter.1 hq).1
  · exact Or.inl (List.mem_filter.1 hq).1

/-- **The justification and the pending pairs of a held block name entries of its chain**
(G0.2 (h)): the justification at `h_j ≥ 1`, and each pending pair `(j, T)`, is the root of an
ancestor whose state has height `j` and itself as entry. -/
theorem chain_pairs_entry {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) {W : NodeBlock P ACP} (hW : W ∈ st.tree) :
    (1 ≤ (st.σ W.root).hj → ∃ Z ∈ st.tree, st.Anc Z W ∧ Z.root = (st.σ W.root).J ∧
      (st.σ Z.root).h = (st.σ W.root).hj ∧ (st.σ Z.root).Th = Z.root) ∧
    ∀ p ∈ (st.σ W.root).pending, ∃ Z ∈ st.tree, st.Anc Z W ∧ Z.root = p.2 ∧
      (st.σ Z.root).h = p.1 ∧ (st.σ Z.root).Th = Z.root := by
  have hA := (Store.accepted_tree _ _ _ _ hr).2.2.2 W hW
  clear hW
  induction hA with
  | refl =>
    rw [show (P.genesisBlock acp₀).root = P.genesisRoot from rfl, Store.σ_genesis hr]
    exact ⟨fun h => absurd h (by simp [FG.ChainState.init]),
      fun p hp => by simp [FG.ChainState.init] at hp⟩
  | tail _ hYW ih =>
    obtain ⟨-, -, -, ht⟩ := Store.step_σ hr hYW.2.1 hYW.2.2
    obtain ⟨⟨E, hE, hEr, hEY, hEh, hET⟩, -⟩ := Store.entry_state_of_source _ _ _ _ hr _ hYW.1
    have hET' := hET.trans hEr.symm
    obtain ⟨hJ, hpend⟩ := step_pending ht
    refine ⟨fun h1 => ?_, fun p hp => ?_⟩
    · rcases hJ with ⟨hJ, hj⟩ | ⟨hJ, hj⟩
      · obtain ⟨Z, hZ, hZY, hZr, hZh, hZT⟩ := ih.1 (by rw [← hj]; exact h1)
        exact ⟨Z, hZ, hZY.tail hYW, hZr.trans hJ.symm, hZh.trans hj.symm, hZT⟩
      · exact ⟨E, hE, hEY.tail hYW, hEr.trans hJ.symm, hEh.trans hj.symm, hET'⟩
    · rcases hpend p hp with hp | rfl
      · obtain ⟨Z, hZ, hZY, hZr, hZh, hZT⟩ := ih.2 p hp
        exact ⟨Z, hZ, hZY.tail hYW, hZr, hZh, hZT⟩
      · exact ⟨E, hE, hEY.tail hYW, hEr, hEh, hET'⟩

variable {sp : ACParams}
  {tr : GoldilocksTrace sp} {K : AC.CommitteeDict sp.n} {H : Set (Fin sp.n)}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {g ΔF a : Time}
  {proposer : Nat → Fin sp.n}

private theorem tree_subset_honest {y : Fin sp.n} (hy : y ∈ H) {k : Nat} :
    (tr.state y k).fg.tree ⊆ tr.HonestBlocks H := fun _ hX => ⟨y, hy, k, hX⟩

/-- **The origin of a record entry** (`record_attestation` is the only writer of the record,
which only an `fg_attest` that signs changes): a target or timeout entry `r` at `h` was the height
pair `(h, r)` of an attestation the node signed earlier, a lock entry `r` at `h` its finality
pair `(h, r)`. -/
theorem client_record_origin_of_run {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n} (hy : y ∈ H)
    (h r : Nat) : ∀ i,
    ((tr.state y i).record.target h = some r ∨ r ∈ (tr.state y i).record.timeout h →
      ∃ k < i, ∃ att, tr.SignAt y k att ∧ att.h = h ∧ att.T = r) ∧
    ((tr.state y i).record.lock h = some r →
      ∃ k < i, ∃ att, tr.SignAt y k att ∧ att.fin = some (h, r)) :=
  client_record_origin_from hrun.toLocalRun hy h r

/-- An honest record changes only when the node signs, by recording the signed attestation. -/
theorem record_step_of_run {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n} (hy : y ∈ H) (i : Nat) :
    (tr.state y (i + 1)).record = (tr.state y i).record ∨
      ∃ att, tr.SignAt y i att ∧
        (tr.state y (i + 1)).record = (tr.state y i).record.recordAtt att :=
  record_step_from hrun.toLocalRun hy i

/-- **The finality pair of an honest attestation names an entry of its source's chain** (G0.2
(h)): the finality pair `(h, r)` that `fg_attest` signs (the justification of the entry state at an
entry whose previous height is justified, or one of its pending pairs) names the entry at height `h`
of an ancestor-or-self `J` of the source's entry `E` (whose root is the signed `T`). -/
theorem signed_fin_pair_entry_of_run {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n} (hy : y ∈ H)
    {k : Nat} {att : FG.Att sp.n} (hs : tr.SignAt y k att) {h r : Nat}
    (hfin : att.fin = some (h, r)) :
    ∃ J ∈ (tr.state y k).fg.tree, ∃ E ∈ (tr.state y k).fg.tree, E.root = att.T ∧
      (tr.state y k).fg.Anc J E ∧ J.root = r ∧ ((tr.state y k).fg.σ J.root).h = h ∧
      ((tr.state y k).fg.σ J.root).Th = J.root := by
  obtain ⟨src, hc⟩ := hs
  have hcl := (hrun.cutLaw y hy k _ hc).1
  have hr := Compose.fg_reachable hrun.toLocalRun hy k
  change (tr.state y k).record.createAtt y ((tr.state y k).fg.σ
    ((tr.state y k).fg.σ src.root).Th) = some (att, _) at hcl
  obtain ⟨-, -, -, hT, hfp, -⟩ := FG.Record.createAtt_some hcl
  rw [hfin] at hfp
  rcases hs' : (tr.state y k).fg.blocks src.root with _ | X
  · have hg : ((tr.state y k).fg.σ src.root).Th = sp.genesisRoot := by
      rw [Store.σ_of_blocks_none hr hs']; rfl
    rw [hg, Store.σ_genesis hr] at hfp
    simp [FG.Record.finalityPair, FG.ChainState.previousHeightJustified, FG.ChainState.init] at hfp
  have hXr : X.root = src.root := Goldilocks.Store.Reachable.blocks_root hr hs'
  have hX : X ∈ (tr.state y k).fg.tree := by
    change (tr.state y k).fg.blocks X.root = some X; rw [hXr]; exact hs'
  obtain ⟨⟨E, hE, hEr, -, -, hET⟩, -⟩ := Store.entry_state_of_source _ _ _ _ hr X hX
  rw [← hXr, ← hEr] at hfp hT
  replace hET : ((tr.state y k).fg.σ E.root).Th = E.root := hET.trans hEr.symm
  obtain ⟨hJ, hpend⟩ := chain_pairs_entry hr hE
  unfold FG.Record.finalityPair at hfp
  split_ifs at hfp with hb
  · simp only [Option.some.injEq, Prod.mk.injEq] at hfp
    obtain ⟨rfl, rfl⟩ := hfp
    obtain ⟨Z, hZ, hZE, hZr, hZh, hZT⟩ := hJ hb.1
    exact ⟨Z, hZ, E, hE, hET.symm.trans hT.symm, hZE, hZr, hZh, hZT⟩
  · rcases FG.Record.foldl_newest_mem_or_initial hfp.symm with h' | h'
    · cases h'
    · obtain ⟨Z, hZ, hZE, hZr, hZh, hZT⟩ := hpend _ (List.mem_filter.1 h').1
      exact ⟨Z, hZ, E, hE, hET.symm.trans hT.symm, hZE, hZr, hZh, hZT⟩

/-- Finalizing a strict descendant is witnessed by an actual earlier honest report.
The height comparison is in the reporter's store at the report cut. -/
theorem ResetPremisesUpTo.finalized_descendant_report {b : Time}
    (hp : ResetPremisesUpTo tr H K proposer dg g ΔF a b)
    {y : Fin sp.n} (hy : y ∈ H) {k : Nat}
    {W X P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hW : W ∈ (tr.state y k).fg.tree) (hX : X ∈ (tr.state y k).fg.tree)
    (hXr : X.root = ((tr.state y k).fg.σ W.root).F)
    (hPX : Anc (tr.HonestBlocks H) P X) (hne : P ≠ X) :
    ∃ z ∈ H, ∃ r ℓ C, r < k ∧ AC.ToFGAt tr.projAC z r ℓ C ∧
      Anc (tr.HonestBlocks H) P C ∧
      ((tr.state z r).fg.σ P.root).h < ((tr.state z r).fg.σ C.root).h := by
  have hr := Compose.fg_reachable hp.run.toLocalRun hy k
  have hU := hp.honest_coherent
  have hsub : (tr.state y k).fg.tree ⊆ tr.HonestBlocks H := tree_subset_honest hy
  obtain ⟨c, hc, -, -, hcs⟩ := Store.chain_state_of_chain _ _ _ _ hr W hW
  have hpos : 1 ≤ ((tr.state y k).fg.σ W.root).hF := by
    by_contra hn
    have hg := (FG.chain_invariants _ _ _ hcs).2.2.2.2.1 (by omega)
    have he := Compose.honest_eq_genesis hp.run hU (hsub hX) (hXr.trans hg)
    rw [he] at hPX
    rcases Relation.ReflTransGen.cases_tail hPX with heq | ⟨Y, _, hY⟩
    · exact hne (heq.symm.trans he.symm)
    · exact absurd hY.2.2 (by simp [Params.genesisBlock])
  obtain ⟨Q, hQ, hrows⟩ := FG.FGParams.finalized_quorum _ hcs hpos
  change Finset (Fin sp.n) at Q
  have hex : ∃ v ∈ Q, v ∈ H := by
    by_contra hn
    have hqsub : (↑Q : Set (Fin sp.n)) ⊆ Hᶜ := fun v hv hvH => hn ⟨v, hv, hvH⟩
    have hh := Set.ncard_le_ncard hqsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at hh
    have hf := hp.faults
    have hn : 0 < sp.n := sp.toParams.hn
    change (2 * sp.n + 2) / 3 ≤ Q.card at hQ
    omega
  obtain ⟨v, hvQ, hv⟩ := hex
  obtain ⟨att, hatt, hav, hfin⟩ := hrows v hvQ
  simp only [FG.FGParams.chainAtts, List.mem_flatMap] at hatt
  obtain ⟨Z', hZ', hatt⟩ := hatt
  obtain ⟨Z, hZ, rfl⟩ := List.mem_map.1 hZ'
  have haH : att.val ∈ H := hav ▸ hv
  obtain ⟨m, hmk, _, s, hsm, hs⟩ :=
    Compose.honest_row_signed_before hp.run hp.noColl hy (hc Z hZ) hatt haH
  obtain ⟨J, hJ, E, hE, hEr, hJE, hJr, hJh, hJT⟩ :=
    signed_fin_pair_entry_of_run hp.run haH hs hfin
  have hsubs : (tr.state att.val s).fg.tree ⊆ tr.HonestBlocks H := tree_subset_honest haH
  obtain rfl : J = X := hU.1 (hsubs hJ) (hsub hX) (hJr.trans hXr.symm)
  obtain ⟨r, hsr, ht, ℓ, C, E', hto, hC, hE', hE'r, hEC, hTh, hET, hEh, _⟩ :=
    signAt_report_entry hp.run haH hs
  have hsubr : (tr.state att.val r).fg.tree ⊆ tr.HonestBlocks H := tree_subset_honest haH
  have he : E' = E := hU.1 (hsubr hE') (hsubs hE) (hE'r.trans hEr.symm)
  subst E'
  have hXE := hJE.mono hsubs
  have hPC := hPX.trans (hXE.trans (hEC.mono hsubr))
  have hXEr := hp.anc_tree_of_anc haH hXE hE'
  have hXr' := hp.mem_tree_of_anc haH hXE hE'
  have hPXr := hp.anc_tree_of_anc haH hPX hXr'
  have hrr := Compose.fg_reachable hp.run.toLocalRun haH r
  have hPE := hPXr.trans hXEr
  have hle := h_le_of_store_anc hrr hPE
  have hlt : ((tr.state att.val r).fg.σ P.root).h <
      ((tr.state att.val r).fg.σ E.root).h := by
    apply lt_of_le_of_ne hle
    intro heq
    have hentry := (Th_eq_of_anc hrr hPE heq.symm).symm.trans hET
    have hP := hp.mem_tree_of_anc haH hPC hC
    obtain ⟨⟨E₀, hE₀, hE₀r, hE₀P, _, _⟩, _⟩ :=
      Goldilocks.Store.entry_state_of_source _ _ _ _ hrr P hP
    obtain rfl : E₀ = E := hU.1 (hsubr hE₀) (hsubr hE') (hE₀r.trans hentry)
    exact hne (hPXr.antisymm (hU.mono hsubr) (hXEr.trans hE₀P))
  exact ⟨att.val, haH, r, ℓ, C, by omega, hto, hPC, hlt.trans_eq hEh⟩

/-- The remaining finality-loss obligation is compatibility: a comparable finality
cache either stays below `P` or already witnesses a strictly higher actual report. -/
theorem ResetPremisesUpTo.finality_below_or_higher_report {b : Time}
    (hp : ResetPremisesUpTo tr H K proposer dg g ΔF a b)
    {y : Fin sp.n} (hy : y ∈ H) {k : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hcompat : Compatible (tr.HonestBlocks H) (tr.state y k).fg.F P) :
    Anc (tr.HonestBlocks H) (tr.state y k).fg.F P ∨
      ∃ z ∈ H, ∃ r ℓ C, r < k ∧ AC.ToFGAt tr.projAC z r ℓ C ∧
        Anc (tr.HonestBlocks H) P C ∧
        ((tr.state z r).fg.σ P.root).h < ((tr.state z r).fg.σ C.root).h := by
  rcases hcompat with h | h
  · exact Or.inl h
  by_cases he : P = (tr.state y k).fg.F
  · exact Or.inl (he ▸ Relation.ReflTransGen.refl)
  have hr := Compose.fg_reachable hp.run.toLocalRun hy k
  obtain ⟨hF, -, -, -, -, -, W, hW, hWF⟩ :=
    Goldilocks.Store.cache_invariants _ _ _ _ hr
  exact Or.inr (hp.finalized_descendant_report hy hW hF hWF.symm h he)

/-- Whole-run specialization of the finite finality/report alternative. -/
theorem finality_below_or_higher_report (hp : ResetPremises tr H K proposer dg g ΔF a)
    {y : Fin sp.n} (hy : y ∈ H) {k : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hcompat : Compatible (tr.HonestBlocks H) (tr.state y k).fg.F P) :
    Anc (tr.HonestBlocks H) (tr.state y k).fg.F P ∨
      ∃ z ∈ H, ∃ r ℓ C, r < k ∧ AC.ToFGAt tr.projAC z r ℓ C ∧
        Anc (tr.HonestBlocks H) P C ∧
        ((tr.state z r).fg.σ P.root).h < ((tr.state z r).fg.σ C.root).h :=
  (ResetPremises.toUpTo tr H hp le_rfl).finality_below_or_higher_report hy hcompat

/-- **Two entries at one height below one held block are one block** (entry constancy). -/
theorem ResetPremisesUpTo.entry_root_eq {b : Time}
    (hp : ResetPremisesUpTo tr H K proposer dg g ΔF a b)
    {z : Fin sp.n} (hz : z ∈ H) {m : Nat}
    {C Z₁ Z₂ : AC.Blk sp.n (List (FG.Att sp.n))} (hC : C ∈ (tr.state z m).fg.tree)
    (h₁ : Anc (tr.HonestBlocks H) Z₁ C) (h₂ : Anc (tr.HonestBlocks H) Z₂ C)
    (hh : ((tr.state z m).fg.σ Z₁.root).h = ((tr.state z m).fg.σ Z₂.root).h)
    (hT₁ : ((tr.state z m).fg.σ Z₁.root).Th = Z₁.root)
    (hT₂ : ((tr.state z m).fg.σ Z₂.root).Th = Z₂.root) : Z₁.root = Z₂.root := by
  have hr := Compose.fg_reachable hp.run.toLocalRun hz m
  rcases AC.anc_total hp.honest_coherent h₁ h₂ with h | h
  · have := Th_eq_of_anc hr (hp.anc_tree_of_anc hz h (hp.mem_tree_of_anc hz h₂ hC)) hh.symm
    rw [← hT₁, ← hT₂, this]
  · have := Th_eq_of_anc hr (hp.anc_tree_of_anc hz h (hp.mem_tree_of_anc hz h₁ hC)) hh
    rw [← hT₁, ← hT₂, this]

/-- Whole-run specialization of entry constancy. -/
theorem entry_root_eq (hp : ResetPremises tr H K proposer dg g ΔF a)
    {z : Fin sp.n} (hz : z ∈ H) {m : Nat}
    {C Z₁ Z₂ : AC.Blk sp.n (List (FG.Att sp.n))} (hC : C ∈ (tr.state z m).fg.tree)
    (h₁ : Anc (tr.HonestBlocks H) Z₁ C) (h₂ : Anc (tr.HonestBlocks H) Z₂ C)
    (hh : ((tr.state z m).fg.σ Z₁.root).h = ((tr.state z m).fg.σ Z₂.root).h)
    (hT₁ : ((tr.state z m).fg.σ Z₁.root).Th = Z₁.root)
    (hT₂ : ((tr.state z m).fg.σ Z₂.root).Th = Z₂.root) : Z₁.root = Z₂.root :=
  (hp.toUpTo tr H (le_refl a)).entry_root_eq hz hC h₁ h₂ hh hT₁ hT₂

end Consensus.Goldilocks.Healing

end
