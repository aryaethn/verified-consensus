module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Quorum
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Invariants
public import ConsensusLean.ProtocolBlocks.Lemmas.Quorum.Execution

public section

/-! # Goldilocks FG: accountable safety, chain level (G1.3)

The quorum witnesses of a chain (G0.2 (f), (g), not transcribed in `M₁`): every height
`1 ≤ j < h` that the chain left has a quorum of attestations on the chain whose height pair
is `(j, E)` for a root `E` of the chain, and a finalized `h_F ≥ 1` has a quorum of
attestations on the chain whose finality pair is `(h_F, F)`. They follow from the bits
of the chain state (each progress bit and each finality bit of a pending pair has its
attestation on the chain) by induction over the chain.

Then G1.2 and G1.3: take the chain with the lower finalized height `j ≥ 1` (neither
finalized block is genesis, which is on both chains); the other chain left height `j`, with
a root that is not the finalized block; quorum intersection gives `2q − n` validators with a
finality pair `(j, F)` and a height pair `(j, E)`, `E ≠ F`: E1. -/

namespace Consensus.Goldilocks.FG

namespace ChainState

variable {n : Nat}

private theorem processAtt_fields (σ : ChainState n) (a : Att n) :
    (σ.processAtt a).h = σ.h ∧ (σ.processAtt a).Th = σ.Th ∧
      (σ.processAtt a).pending = σ.pending := by
  obtain ⟨f, p, t, he⟩ := foldl_processAtt_eq σ [a]
  simp only [List.foldl_cons, List.foldl_nil] at he
  simp [he]

/-- A progress bit after counting is old or set by a counted attestation on the entry. -/
private theorem mem_foldl_processAtt_prog {σ : ChainState n} {atts : List (Att n)} {v : Fin n}
    (h : v ∈ (atts.foldl processAtt σ).prog) :
    v ∈ σ.prog ∨ ∃ a ∈ atts, a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th := by
  induction atts generalizing σ with
  | nil => exact Or.inl h
  | cons a as ih =>
    obtain ⟨hh, hT, -⟩ := σ.processAtt_fields a
    rcases ih h with h | ⟨b, hb, hb'⟩
    · have : v ∈ σ.prog ∨ (a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th) := by
        clear ih hh hT
        unfold processAtt at h
        dsimp only at h
        repeat' split at h
        all_goals simp_all
        all_goals exact h.elim (fun h => Or.inr h.symm) Or.inl
      exact this.imp_right fun h => ⟨a, List.mem_cons_self, h⟩
    · rw [hh, hT] at hb'
      exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hb'⟩

/-- A finality bit after counting is old or set by a counted attestation whose finality pair
is pending at that height. -/
private theorem mem_foldl_processAtt_fin {σ : ChainState n} {atts : List (Att n)} {v : Fin n}
    {j : Nat} (h : v ∈ (atts.foldl processAtt σ).fin j) :
    v ∈ σ.fin j ∨ ∃ a ∈ atts, a.val = v ∧ ∃ p ∈ σ.pending, a.fin = some p ∧ p.1 = j := by
  induction atts generalizing σ with
  | nil => exact Or.inl h
  | cons a as ih =>
    obtain ⟨-, -, hp⟩ := σ.processAtt_fields a
    rcases ih h with h | ⟨b, hb, hb'⟩
    · have : v ∈ σ.fin j ∨ (a.val = v ∧ ∃ p ∈ σ.pending, a.fin = some p ∧ p.1 = j) := by
        clear ih hp
        unfold processAtt at h
        dsimp only at h
        repeat' split at h
        all_goals simp_all [Function.update_apply]
        all_goals split_ifs at h <;> aesop
      exact this.imp_right fun h => ⟨a, List.mem_cons_self, h⟩
    · rw [hp] at hb'
      exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hb'⟩

end ChainState

end Consensus.Goldilocks.FG

namespace Consensus.Goldilocks.FGExecution

open FG

variable {ι : Type} {gp : FGParams} {K : QuorumFamily ι gp.n} (E : FGExecution gp K)

/-- A successful evaluated test at an actual accepted pre-step index on this chain.
The exact signer set belongs to a pending finality, target, or guarded progress test. -/
def CountedQuorum (c : List E.Block) (i : ι) (Q : Finset (Fin gp.n)) : Prop :=
  ∃ pre B suf s t, c = pre ++ B :: suf ∧ E.replay pre = some s ∧
    E.step s B = some t ∧ E.index s = i ∧
    @QuorumStep.Tested gp.n (K.model i).Q (Classical.decPred _)
      { (E.block B).atts.foldl ChainState.processAtt
        { E.view s with s := (E.block B).slot } with L := (E.block B).root } Q ∧
    (K.model i).Q Q

theorem countedQuorum_iff (c : List E.Block) (i : ι) (Q : Finset (Fin gp.n)) :
    E.CountedQuorum c i Q ↔
      ∃ pre B suf s t, c = pre ++ B :: suf ∧ E.replay pre = some s ∧
        E.step s B = some t ∧ E.index s = i ∧
        @QuorumStep.Tested gp.n (K.model i).Q (Classical.decPred _)
          { (E.block B).atts.foldl ChainState.processAtt
            { E.view s with s := (E.block B).slot } with L := (E.block B).root } Q ∧
        (K.model i).Q Q := by rfl

/-- The quorum witnesses of a chain: each height left has a quorum of height pairs on a root
of the chain, and a finalized height `h_F ≥ 1` a quorum of finality pairs `(h_F, F)`. -/
private def Witnessed (c : List E.Block) (σ : ChainState gp.n) : Prop :=
  (∀ j, 1 ≤ j → j < σ.h → ∃ R ∈ gp.roots (c.map E.block), ∃ i Q,
    E.CountedQuorum c i Q ∧
    ∀ v ∈ Q, ∃ a ∈ gp.chainAtts (c.map E.block), a.val = v ∧ a.h = j ∧ a.T = R) ∧
  (1 ≤ σ.hF → ∃ i Q, E.CountedQuorum c i Q ∧
    ∀ v ∈ Q, ∃ a ∈ gp.chainAtts (c.map E.block), a.val = v ∧ a.fin = some (σ.hF, σ.F))

/-- The witnesses and the bits they come from: each progress bit and each finality bit of a
pending pair has its attestation on the chain, and the entry is a root of the chain. -/
private structure Evidence (c : List E.Block) (σ : ChainState gp.n) : Prop where
  witnessed : Witnessed E c σ
  Th_mem : σ.Th ∈ gp.roots (c.map E.block)
  prog : ∀ v ∈ σ.prog, ∃ a ∈ gp.chainAtts (c.map E.block), a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th
  fin : ∀ p ∈ σ.pending, ∀ v ∈ σ.fin p.1, ∃ a ∈ gp.chainAtts (c.map E.block),
    a.val = v ∧ a.fin = some p

private theorem evidence_step {c : List E.Block} {s s' : E.State}
    {b : E.Block} (hc : E.replay c = some s) (hE : Evidence E c (E.view s))
    (h : E.step s b = some s') : Evidence E (c ++ [b]) (E.view s') := by
  classical
  let σ := E.view s
  let B := E.block b
  have hI := E.invariant hc
  have hpw := hI.pairwise
  have hmem : ∀ r ∈ σ.pending, σ.hF < r.1 ∧ r.1 ≤ σ.hj := hI.mem_pending
  have hjh : σ.hj < σ.h := hI.hj_lt_h
  have hts := hI.target_subset
  have roots_append : gp.roots ((c ++ [b]).map E.block) =
      gp.roots (c.map E.block) ++ [B.root] := by simp [FGParams.roots, B]
  have atts_append : gp.chainAtts ((c ++ [b]).map E.block) =
      gp.chainAtts (c.map E.block) ++ B.atts := by
    simp [FGParams.chainAtts, B]
  have liftR : ∀ {R}, R ∈ gp.roots (c.map E.block) →
      R ∈ gp.roots ((c ++ [b]).map E.block) := fun h => by
    rw [roots_append]; exact List.mem_append_left _ h
  have liftA : ∀ {a}, a ∈ gp.chainAtts (c.map E.block) →
      a ∈ gp.chainAtts ((c ++ [b]).map E.block) := fun h => by
    rw [atts_append]; exact List.mem_append_left _ h
  have liftB : ∀ {a}, a ∈ B.atts → a ∈ gp.chainAtts ((c ++ [b]).map E.block) := fun h => by
    rw [atts_append]; exact List.mem_append_right _ h
  have liftQ : ∀ {i Q}, E.CountedQuorum c i Q → E.CountedQuorum (c ++ [b]) i Q := by
    rintro i Q ⟨pre, B, suf, s, t, he, hs, ht, hi, htest, hQ⟩
    exact ⟨pre, B, suf ++ [b], s, t, by simp [he], hs, ht, hi, htest, hQ⟩
  have counted : ∀ Q, QuorumStep.Tested (K.model (E.index s)).Q
      { B.atts.foldl ChainState.processAtt { σ with s := B.slot } with L := B.root } Q →
      (K.model (E.index s)).Q Q → E.CountedQuorum (c ++ [b]) (E.index s) Q :=
    fun Q htest hQ => ⟨c, b, [], s, s', by simp, hc, h, rfl, htest, hQ⟩
  obtain ⟨⟨hcross, hfinal⟩, hTh, hprog, hfin⟩ := hE
  rw [(E.step_sound s b s' h).2.2]
  have hsub := ChainState.foldl_processAtt_target_subset { σ with s := B.slot } B.atts hts
  have hP := fun v => @ChainState.mem_foldl_processAtt_prog _ { σ with s := B.slot } B.atts v
  have hF := fun v j => @ChainState.mem_foldl_processAtt_fin _ { σ with s := B.slot } B.atts v j
  obtain ⟨f, p, t, he⟩ := ChainState.foldl_processAtt_eq { σ with s := B.slot } B.atts
  rw [he] at hsub hP hF ⊢
  rw [he] at counted
  dsimp only at hsub hP hF
  have hprog₀ : ∀ v ∈ p, ∃ a ∈ gp.chainAtts ((c ++ [b]).map E.block),
      a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th := by
    intro v hv
    rcases hP v hv with hv | ⟨a, ha, h'⟩
    · obtain ⟨a, ha, h'⟩ := hprog v hv; exact ⟨a, liftA ha, h'⟩
    · exact ⟨a, liftB ha, h'⟩
  have hfin₀ : ∀ r ∈ σ.pending, ∀ v ∈ f r.1, ∃ a ∈ gp.chainAtts ((c ++ [b]).map E.block),
      a.val = v ∧ a.fin = some r := by
    intro r hr v hv
    rcases hF v r.1 hv with hv | ⟨a, ha, hav, r', hr', hfa, hre⟩
    · obtain ⟨a, ha, h'⟩ := hfin r hr v hv; exact ⟨a, liftA ha, h'⟩
    · exact ⟨a, liftB ha, hav, eq_of_pairwise_fst_lt hpw hr' hr hre ▸ hfa⟩
  obtain ⟨F, hF', σ₁, rfl, hcase₁, hcase⟩ := QuorumStep.heightEvents_cases
    (K.model (E.index s)).Q gp.δt
    { σ with s := B.slot, L := B.root, fin := f, prog := p, target := t }
  have hcross₁ : ∀ j, 1 ≤ j → j < σ.h → ∃ R ∈ gp.roots ((c ++ [b]).map E.block), ∃ i Q,
      E.CountedQuorum (c ++ [b]) i Q ∧ ∀ v ∈ Q,
        ∃ a ∈ gp.chainAtts ((c ++ [b]).map E.block), a.val = v ∧ a.h = j ∧ a.T = R := by
    intro j h1 h2
    obtain ⟨R, hR, i, Q, hQ, hv⟩ := hcross j h1 h2
    exact ⟨R, liftR hR, i, Q, liftQ hQ, fun v h => let ⟨a, ha, h'⟩ := hv v h; ⟨a, liftA ha, h'⟩⟩
  have hfinal₁ : 1 ≤ hF' → ∃ i Q, E.CountedQuorum (c ++ [b]) i Q ∧
      ∀ v ∈ Q, ∃ a ∈ gp.chainAtts ((c ++ [b]).map E.block), a.val = v ∧ a.fin = some (hF', F) := by
    intro h1
    rcases hcase₁ with ⟨rfl, rfl⟩ | ⟨hm, hq⟩
    · obtain ⟨i, Q, hQ, hv⟩ := hfinal h1
      exact ⟨i, Q, liftQ hQ, fun v h => let ⟨a, ha, h'⟩ := hv v h; ⟨a, liftA ha, h'⟩⟩
    · exact ⟨E.index s, f hF', counted _ ((QuorumStep.tested_iff _ _ _).2
        (Or.inl ⟨(hF', F), hm, rfl, hq⟩)) hq,
        hfin₀ (hF', F) hm⟩
  have hfin₁ : ∀ r ∈ σ.pending.filter (fun r => hF' < r.1), ∀ v ∈ f r.1,
      ∃ a ∈ gp.chainAtts ((c ++ [b]).map E.block), a.val = v ∧ a.fin = some r :=
    fun r hr => hfin₀ r (List.mem_of_mem_filter hr)
  -- the entry crossed by an advance: a progress quorum on `(σ.h, σ.Th)`
  have hcrossed : ∀ votes, QuorumStep.Tested (K.model (E.index s)).Q
      { σ with s := B.slot, L := B.root, fin := f, prog := p, target := t } votes →
      (K.model (E.index s)).Q votes → votes ⊆ p → ∀ j, 1 ≤ j → j < σ.h + 1 →
      ∃ R ∈ gp.roots ((c ++ [b]).map E.block),
      ∃ i Q, E.CountedQuorum (c ++ [b]) i Q ∧
        ∀ v ∈ Q, ∃ a ∈ gp.chainAtts ((c ++ [b]).map E.block), a.val = v ∧ a.h = j ∧ a.T = R := by
    intro votes htest hq hvp j h1 h2
    rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | rfl
    · exact hcross₁ j h1 h2
    · exact ⟨σ.Th, liftR hTh, E.index s, votes, counted _ htest hq,
        fun v hv => hprog₀ v (hvp hv)⟩
  have hBroot : B.root ∈ gp.roots ((c ++ [b]).map E.block) := by
    rw [roots_append]
    exact List.mem_append_right _ List.mem_cons_self
  have crossed : (QuorumStep.heightEvents (K.model (E.index s)).Q gp.δt
      { σ with s := B.slot, L := B.root, fin := f, prog := p, target := t }).h = σ.h + 1 →
      ∀ j, 1 ≤ j → j < σ.h + 1 → ∃ R ∈ gp.roots ((c ++ [b]).map E.block),
        ∃ i Q, E.CountedQuorum (c ++ [b]) i Q ∧ ∀ v ∈ Q,
          ∃ a ∈ gp.chainAtts ((c ++ [b]).map E.block),
            a.val = v ∧ a.h = j ∧ a.T = R := by
    intro hh
    obtain ⟨votes, htest, hsub'⟩ := QuorumStep.crossing_test (K.model (E.index s)).Q gp.δt
      { σ with s := B.slot, L := B.root, fin := f, prog := p, target := t } hsub hh
    exact hcrossed votes htest (htest.quorum _) hsub'
  rcases hcase with ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨-, -, he⟩ <;> rw [he]
  · refine ⟨⟨crossed (by rw [he]; rfl), hfinal₁⟩, hBroot,
    by simp [ChainState.advance], ?_⟩
    intro r hr v hv
    rcases List.mem_append.1 (List.mem_of_mem_drop hr) with hr | hr
    · have hne : r.1 ≠ σ.h := by
        have := hmem r (List.mem_of_mem_filter hr); omega
      simp only [ChainState.advance, Function.update_of_ne hne] at hv
      exact hfin₁ r hr v hv
    · simp only [List.mem_singleton] at hr
      subst hr
      simp [ChainState.advance] at hv
  · exact ⟨⟨crossed (by rw [he]; rfl), hfinal₁⟩, hBroot,
      by simp [ChainState.advance], hfin₁⟩
  · exact ⟨⟨hcross₁, hfinal₁⟩, liftR hTh, hprog₀, hfin₁⟩

private theorem evidence {c : List E.Block} {s : E.State}
    (h : E.replay c = some s) : Evidence E c (E.view s) := by
  refine E.replay_induction (P := fun c s => Evidence E c (E.view s)) ?_ ?_ h
  · rw [E.initial_view]
    exact ⟨⟨fun j h1 h2 => by simp [ChainState.init] at h2; omega,
      fun h => by simp [ChainState.init] at h⟩, by simp [ChainState.init, FGParams.roots],
      by simp [ChainState.init], by simp [ChainState.init]⟩
  · exact fun _ _ _ _ hc ih hB => evidence_step E hc ih hB

/-- Finality signers are a quorum at an accepted certificate index, not necessarily
the terminal configuration. -/
theorem finalized_quorum {c : List E.Block} {s : E.State}
    (h : E.replay c = some s) (hF : 1 ≤ (E.view s).hF) :
    ∃ i Q, E.CountedQuorum c i Q ∧ ∀ v ∈ Q,
      ∃ a ∈ gp.chainAtts (c.map E.block), a.val = v ∧ a.fin = some ((E.view s).hF, (E.view s).F) :=
  (evidence E h).witnessed.2 hF

/-- Crossing and finalization certificates expose their own accepted indices. -/
theorem finalization_meets_crossing {c₁ c₂ : List E.Block} {s₁ s₂ : E.State}
    (h₁ : E.replay c₁ = some s₁) (h₂ : E.replay c₂ = some s₂)
    (hF : 1 ≤ (E.view s₁).hF) (hlt : (E.view s₁).hF < (E.view s₂).h)
    (hnot : (E.view s₁).F ∉ gp.roots (c₂.map E.block)) :
    ∃ i j Q₁ Q₂, E.CountedQuorum c₁ i Q₁ ∧ E.CountedQuorum c₂ j Q₂ ∧
      ∀ v ∈ Q₁ ∩ Q₂, ∃ a ∈ gp.chainAtts (c₁.map E.block),
        ∃ b ∈ gp.chainAtts (c₂.map E.block), a.val = v ∧ slashable a b := by
  obtain ⟨i, Q₁, hQ₁, hv₁⟩ := E.finalized_quorum h₁ hF
  obtain ⟨R, hR, j, Q₂, hQ₂, hv₂⟩ := (evidence E h₂).witnessed.1 _ hF hlt
  refine ⟨i, j, Q₁, Q₂, hQ₁, hQ₂, fun v hv => ?_⟩
  obtain ⟨a, ha, rfl, hfa⟩ := hv₁ v (Finset.mem_inter.1 hv).1
  obtain ⟨b, hb, hvb, hbh, rfl⟩ := hv₂ a.val (Finset.mem_inter.1 hv).2
  refine ⟨a, ha, b, hb, rfl, hvb.symm,
    Or.inl ⟨((E.view s₁).hF, (E.view s₁).F), by simp [hfa], hbh, ?_⟩⟩
  intro he
  exact hnot (by simpa [he] using hR)

end Consensus.Goldilocks.FGExecution

namespace Consensus.Goldilocks.FG

namespace FGParams

variable (gp : FGParams)

/-- A positive finalized height has a quorum of signed finality pairs on its chain. -/
theorem finalized_quorum {c : List (FGBlock gp.n)} {σ : ChainState gp.n}
    (h : gp.chainState c = some σ) (hF : 1 ≤ σ.hF) :
    ∃ Q : Finset (Fin gp.n), gp.q ≤ Q.card ∧ ∀ v ∈ Q,
      ∃ a ∈ gp.chainAtts c, a.val = v ∧ a.fin = some (σ.hF, σ.F) := by
  obtain ⟨i, Q, hQ, hv⟩ := (FGExecution.stock gp).finalized_quorum
    ((FGExecution.stock_replay gp c).trans h) hF
  obtain ⟨pre, B, suf, s, t, he, hs, ht, hi, _, hq⟩ := hQ
  rw [QuorumFamily.stock_model, QuorumModel.stock_quorum] at hq
  exact ⟨Q, hq, by simpa using hv⟩

/-- **G1.2.** A finalization at `j ≥ 1` on one chain meets the crossing of `j` on a chain
without the finalized block in `2q − n` validators with an E1 pair. -/
theorem finalization_meets_crossing {c₁ c₂ : List (FGBlock gp.n)}
    {σ₁ σ₂ : ChainState gp.n} (h₁ : gp.chainState c₁ = some σ₁)
    (h₂ : gp.chainState c₂ = some σ₂) (hF : 1 ≤ σ₁.hF) (hlt : σ₁.hF < σ₂.h)
    (hnot : σ₁.F ∉ gp.roots c₂) :
    ∃ S : Finset (Fin gp.n), 2 * gp.q - gp.n ≤ S.card ∧
      ∀ v ∈ S, ∃ a ∈ gp.chainAtts c₁, ∃ b ∈ gp.chainAtts c₂, a.val = v ∧ slashable a b := by
  obtain ⟨i, j, Q₁, Q₂, hQ₁, hQ₂, hv⟩ :=
    (FGExecution.stock gp).finalization_meets_crossing
      ((FGExecution.stock_replay gp c₁).trans h₁)
      ((FGExecution.stock_replay gp c₂).trans h₂) hF hlt (by simpa using hnot)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hq₁⟩ := hQ₁
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hq₂⟩ := hQ₂
  rw [QuorumFamily.stock_model, QuorumModel.stock_quorum] at hq₁ hq₂
  exact ⟨Q₁ ∩ Q₂, (quorum_intersection gp Q₁ Q₂ hq₁ hq₂).1, by simpa using hv⟩

end FGParams

/-- **G1.3** (with G1.2 as its core). -/
theorem accountable_safety (gp : FGParams) : AccountableSafety gp := by
  intro c₁ c₂ σ₁ σ₂ h₁ h₂ hn₁ hn₂
  obtain ⟨-, -, -, -, hg₁, -⟩ := chain_invariants gp c₁ σ₁ h₁
  obtain ⟨-, hFj₂, hjh₂, -, hg₂, -⟩ := chain_invariants gp c₂ σ₂ h₂
  obtain ⟨-, hFj₁, hjh₁, -⟩ := chain_invariants gp c₁ σ₁ h₁
  have hgen : ∀ c, gp.genesis ∈ gp.roots c := fun c => List.mem_cons_self
  have hF₁ : 1 ≤ σ₁.hF := Nat.one_le_iff_ne_zero.2 fun h => hn₁ (hg₁ h ▸ hgen c₂)
  have hF₂ : 1 ≤ σ₂.hF := Nat.one_le_iff_ne_zero.2 fun h => hn₂ (hg₂ h ▸ hgen c₁)
  rcases le_total σ₁.hF σ₂.hF with hle | hle
  · obtain ⟨S, hS, hv⟩ := gp.finalization_meets_crossing h₁ h₂ hF₁ (by omega) hn₁
    exact ⟨S, hS, fun v h => let ⟨a, ha, b, hb, h⟩ := hv v h
      ⟨a, List.mem_append_left _ ha, b, List.mem_append_right _ hb, h⟩⟩
  · obtain ⟨S, hS, hv⟩ := gp.finalization_meets_crossing h₂ h₁ hF₂ (by omega) hn₂
    exact ⟨S, hS, fun v h => let ⟨a, ha, b, hb, h⟩ := hv v h
      ⟨a, List.mem_append_right _ ha, b, List.mem_append_left _ hb, h⟩⟩

end Consensus.Goldilocks.FG
end
