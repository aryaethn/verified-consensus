module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.Duties
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Window
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.StepBits
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.HeldChains
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Live
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Accountable.Results
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Transition
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Invariants
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # A proposal on a viable parent crosses the justified height

Store-level, for any reachable FG store (stock
`Goldilocks/Lemmas/Growing/Healing/Window/ProposalViable.lean`, section `Store`). A block whose
attestations include the store's `proposalAttestations` for a held parent `W` at the justified
height above `J` enters a height above the justified one: it counts `J`'s justification quorum
and, when the previous height is justified, the predecessor's finality quorum
(`proposal_crosses`). With a viable parent the child is above `hj` and at least `hmax - 1`
(`hj_lt_of_isViable`, `hmax_pred_le_of_isViable`). -/

namespace Consensus.EpbsGoldilocks.ProposalCross

open Goldilocks Goldilocks.FG

section Store

open Store

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Goldilocks.Store P ACP}

/-- Every attestation carried by a held block is in the pool. -/
theorem payload_mem_atts (hr : st.Reachable acp₀) :
    ∀ B ∈ st.tree, ∀ a ∈ B.fgPayload, a ∈ st.atts := by
  induction hr with
  | refl =>
    intro B hB a ha
    have hB : (if B.root = P.genesisRoot then some (P.genesisBlock acp₀) else none) =
        some B := hB
    split_ifs at hB
    cases hB
    cases ha
  | @tail s s' _ hs ih =>
    rcases hs with ⟨B', hB'⟩ | ⟨b, rfl⟩
    · obtain ⟨pr, σ', -, -, -, -, -, rfl⟩ := Goldilocks.Store.onBlock_eq_some hB'
      intro B hB a ha
      set st₁ : Store P ACP :=
        { s with blocks := Function.update s.blocks B'.root (some B'),
                 σ := Function.update s.σ B'.root σ' } with hst₁
      obtain ⟨hb, -, hat, -⟩ := Goldilocks.Store.updateFinality_spec st₁ σ'
      obtain ⟨hb2, -⟩ := Goldilocks.Store.addAtts_fields (Store.updateFinality st₁ σ') B'.fgPayload
      have hB2 : (Function.update s.blocks B'.root (some B')) B.root = some B := by
        have : ((Store.updateFinality st₁ σ').addAtts B'.fgPayload).blocks B.root = some B := hB
        rw [hb2, hb] at this
        exact this
      by_cases hroot : B.root = B'.root
      · rw [hroot, Function.update_self] at hB2
        cases hB2
        exact mem_addAtts (Or.inr ha)
      · rw [Function.update_of_ne hroot] at hB2
        refine mem_addAtts (Or.inl ?_)
        rw [hat]
        exact ih B hB2 a ha
    · intro B hB a ha
      change (s.onAttestation b).blocks B.root = some B at hB
      rw [(onAttestation_fields s b).1] at hB
      exact mem_onAttestation (Or.inl (ih B hB a ha))

variable (hr : st.Reachable acp₀)
include hr

/-- Along ancestry the justification is kept, or it is at least the ancestor's height. -/
private theorem hj_anc {A W : NodeBlock P ACP} (h : st.Anc A W) :
    ((st.σ W.root).hj = (st.σ A.root).hj ∧ (st.σ W.root).J = (st.σ A.root).J) ∨
      (st.σ A.root).h ≤ (st.σ W.root).hj := by
  induction h with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | @tail W' W hAW' hp ih =>
    obtain ⟨h1, h2, hpar⟩ := hp
    obtain ⟨-, -, -, hst⟩ := ProtocolBlocks.step_σ hr h2 hpar
    have hle := Healing.h_le_of_store_anc hr hAW'
    have hjh := ProtocolBlocks.hj_lt_h hr h1
    rcases (Store.step_fields hst).2 with ⟨e2, e1⟩ | ⟨-, e1⟩
    · rcases ih with ⟨f1, f2⟩ | f
      · exact Or.inl ⟨e1.trans f1, e2.trans f2⟩
      · exact Or.inr (by omega)
    · exact Or.inr (by omega)

/-- At equal height the justification is the ancestor's. -/
private theorem hj_eq_of_anc {A W : NodeBlock P ACP} (hW : W ∈ st.tree) (h : st.Anc A W)
    (hh : (st.σ W.root).h = (st.σ A.root).h) :
    (st.σ W.root).hj = (st.σ A.root).hj ∧ (st.σ W.root).J = (st.σ A.root).J := by
  have hjh := ProtocolBlocks.hj_lt_h hr hW
  rcases hj_anc hr h with h' | h'
  · exact h'
  · omega

/-- **The proposal on a height-`h_j` block above `J` crosses.** In a reachable store,
a block `B` on a held `W` with `σ[W].h = h_j` and `J ⪯ W` that carries every row of the store's
`proposal_attestations` for `W` enters a height above `h_j`: it counts `J`'s justification
quorum and, at an entry whose previous height is justified, the predecessor's finality
quorum, both on the chain of a held justification of `J`. -/
theorem proposal_crosses {W : NodeBlock P ACP} (hW : W ∈ st.tree)
    (hh : (st.σ W.root).h = st.hj) (hJW : st.Anc st.J W)
    {B : FGBlock P.n} (hB : ∀ a ∈ st.proposalAttestations W, a ∈ B.atts) {σ' : ChainState P.n}
    (hσ : P.fg.stateTransition (st.σ W.root) B = some σ') : st.hj < σ'.h := by
  classical
  have hcoh := (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.1
  have hroot : ∀ {X Y : NodeBlock P ACP}, X ∈ st.tree → Y ∈ st.tree → X.root = Y.root →
      X = Y := fun hX hY he => hcoh.1 hX hY he
  have hjh := ProtocolBlocks.hj_lt_h hr hW
  obtain ⟨-, hJm, -, ⟨X, hX, hXJ, hXj⟩, -⟩ := cache_invariants _ _ _ _ hr
  have hJ : (st.σ st.J.root).h = st.hj ∧ (st.σ st.J.root).Th = st.J.root := by
    rcases ProtocolBlocks.J_self_entry hr with ⟨-, h0⟩ | h
    · omega
    · exact h
  have hWT : (st.σ W.root).Th = st.J.root :=
    (Healing.Th_eq_of_anc hr hJW (by omega)).trans hJ.2
  have hpool := payload_mem_atts hr
  have hrowsW := hr.rows_at hW
  obtain ⟨cW, hcW, -, -⟩ := ProtocolBlocks.held_chain hr hW
  obtain ⟨bf, bt, brow⟩ := Store.foldl_bits { st.σ W.root with s := B.slot } B.atts
  -- every pool attestation on `W`'s entry is counted by `B`
  have hcount : ∀ a, a ∈ st.atts → a.h = st.hj → a.T = st.J.root →
      (a.timeout = false →
        a.val ∈ (B.atts.foldl ChainState.processAtt { st.σ W.root with s := B.slot }).target) ∧
      ∀ pr, a.fin = some pr → pr ∈ (st.σ W.root).pending →
        a.val ∈ (B.atts.foldl ChainState.processAtt { st.σ W.root with s := B.slot }).fin pr.1 := by
    intro a ha hah haT
    by_cases hon : st.OnChain W a
    · obtain ⟨Z, -, hZW, haZ⟩ := hon
      obtain ⟨-, hc⟩ := hrowsW Z hZW a haZ
      rcases hc with hlt | ⟨-, -, ht, hf⟩
      · omega
      · exact ⟨fun h' => bt (ht h'), fun pr hpr hm => bf _ (hf pr hpr hm)⟩
    · have haB : a ∈ B.atts := by
        refine hB a ?_
        unfold Store.proposalAttestations
        refine List.mem_filter.2 ⟨ha, ?_⟩
        simp only [decide_eq_true_eq]
        exact ⟨Or.inl ⟨by omega, haT.trans hWT.symm⟩, hon⟩
      exact brow a haB (by simp only; omega) (by simp only; rw [hWT]; exact haT)
  -- the target quorum of `J`'s justification
  obtain ⟨cX, hcX, -, hattX⟩ := ProtocolBlocks.held_chain hr hX
  obtain ⟨Qt, hQt, hvt⟩ := (ProtocolBlocks.justification_quorum P.fg hcX).2 (by omega)
  have htq : P.fg.q ≤
      (B.atts.foldl ChainState.processAtt { st.σ W.root with s := B.slot }).target.card := by
    refine hQt.trans (Finset.card_le_card fun v hv => ?_)
    obtain ⟨a, ha, rfl, hah, haT, hto⟩ := hvt v hv
    obtain ⟨Z, hZ, -, haZ⟩ := hattX a ha
    exact (hcount a (hpool Z hZ a haZ) (hah.trans hXj) (haT.trans hXJ)).1 hto
  -- the finality quorum of the predecessor
  have hfq : (st.σ W.root).previousHeightJustified →
      ((st.σ W.root).hj, (st.σ W.root).J) ∈ (st.σ W.root).pending →
      P.fg.q ≤ ((B.atts.foldl ChainState.processAtt
        { st.σ W.root with s := B.slot }).fin (st.σ W.root).hj).card := by
    intro hb hpend
    obtain ⟨hb0, hb1⟩ := hb
    have hXh := ProtocolBlocks.hj_lt_h hr hX
    obtain ⟨Y, hY, hYX, hYh, hYT⟩ :=
      Goldilocks.Store.entry_at_height _ _ hr hX (h := st.hj + 1) (by omega) (by omega)
    obtain ⟨pr, hpr⟩ : ∃ pr, Y.parent = some pr := by
      cases hp : Y.parent with
      | none =>
        have hg : Y = P.genesisBlock acp₀ := by
          rcases Relation.ReflTransGen.cases_tail
              ((Goldilocks.Store.accepted_tree _ _ _ _ hr).2.2.2 Y hY) with he | ⟨C, -, hCY⟩
          · exact he
          · exact (Option.some_ne_none _ (hCY.2.2.symm.trans hp)).elim
        subst hg
        have := ProtocolBlocks.σ_genesis hr
        rw [show (P.genesisBlock acp₀).root = P.genesisRoot from rfl, this] at hYh
        simp [ChainState.init] at hYh
        omega
      | some pr => exact ⟨pr, rfl⟩
    obtain ⟨Yp, hYp, rfl, hstY⟩ := ProtocolBlocks.step_σ hr hY hpr
    -- `J ⪯ Yp` and `Yp` is at `J`'s height
    obtain ⟨E, hE, hEr, hEX, -⟩ := Goldilocks.Store.J_entry_hj _ _ hr hX
    obtain rfl : E = st.J := hroot hE hJm (hEr.trans hXJ)
    have hJY : st.Anc st.J Y := by
      rcases Anc.total hcoh hEX hYX with h' | h'
      · exact h'
      · have := Healing.h_le_of_store_anc hr h'
        omega
    have hJYp : st.Anc st.J Yp := by
      rcases anc_parent hYp hpr hJY with h' | h'
      · rw [h'] at hJ
        omega
      · exact h'
    have hYph : (st.σ Yp.root).h = st.hj := by
      rcases (Store.step_fields hstY).1 with ⟨h1, h2⟩ | ⟨h', -⟩
      · exfalso
        obtain ⟨⟨E', hE', hE'r, hE'Yp, -⟩, -⟩ :=
          Goldilocks.Store.entry_state_of_source _ _ _ _ hr Yp hYp
        obtain rfl : E' = Y := hroot hE' hY (hE'r.trans (h2.symm.trans hYT))
        have := (hE'Yp.slot_le hcoh).1
        have := hcoh.2 Yp hYp E' hY hpr
        omega
      · omega
    have hYpT : (st.σ Yp.root).Th = st.J.root :=
      (Healing.Th_eq_of_anc hr hJYp (by omega)).trans hJ.2
    obtain ⟨hYpj, hYpJ⟩ := hj_eq_of_anc hr hYp hJYp (by omega)
    obtain ⟨hWj, hWJ⟩ := hj_eq_of_anc hr hW hJW (by omega)
    have hYj : (st.σ Y.root).hj = (st.σ Yp.root).h := by
      rcases hj_anc hr hYX with ⟨h1, -⟩ | h'
      · omega
      · omega
    have hbYp : (st.σ Yp.root).previousHeightJustified := ⟨by omega, by omega⟩
    obtain ⟨cYp, -, -, -, hcYp⟩ := Goldilocks.Store.chain_state_of_chain _ _ _ _ hr Yp hYp
    obtain ⟨hYF, hYhF⟩ := P.fg.previousHeightJustified_justify_finalizes_block hcYp hstY hbYp hYj
    obtain ⟨cY, hcY, -, hattY⟩ := ProtocolBlocks.held_chain hr hY
    obtain ⟨Qf, hQf, hvf⟩ := FGParams.finalized_quorum P.fg hcY (by omega)
    refine hQf.trans (Finset.card_le_card fun v hv => ?_)
    obtain ⟨a, ha, rfl, hfa⟩ := hvf v hv
    rw [hYhF, hYF, hYpj, hYpJ, ← hWj, ← hWJ] at hfa
    obtain ⟨Z, hZ, hZY, haZ⟩ := hattY a ha
    have hrow : a.WellFormed ∧ (a.h < (st.σ Yp.root).h ∨
        (a.h = (st.σ Yp.root).h ∧ a.T = (st.σ Yp.root).Th)) := by
      rcases anc_parent hYp hpr hZY with rfl | h'
      · have hv := (P.fg.stateTransition_eq_some.1 hstY).1.2 a haZ
        rcases hv.2 with hentry | ⟨_, -, -, -, hlt⟩
        · exact ⟨hv.1, Or.inr hentry⟩
        · exact ⟨hv.1, Or.inl hlt⟩
      · obtain ⟨hwf, hc⟩ := hr.rows_at hYp Z h' a haZ
        exact ⟨hwf, hc.imp_right fun h => ⟨h.1, h.2.1⟩⟩
    obtain ⟨⟨-, hwf⟩, hc⟩ := hrow
    have hlt : (st.σ W.root).hj < a.h := hwf ((st.σ W.root).hj, (st.σ W.root).J) (by simp [hfa])
    rcases hc with hc | ⟨hah, haT⟩
    · omega
    · exact (hcount a (hpool Z hZ a haZ) (by omega) (haT.trans hYpT)).2 _ hfa hpend
  obtain ⟨h1, -, -⟩ := FGParams.justify_of_target_chain P.fg hcW hσ htq hfq
  have hc' : P.fg.chainState (cW.map Block.fgView ++ [B]) = some σ' := by
    have e := FGParams.chainState_append P.fg (cW.map Block.fgView) B
    rw [hcW] at e
    exact e.trans hσ
  have := (chain_invariants P.fg _ _ hc').2.2.1
  omega

omit hr in
/-- An accepted block's state is the transition of its parent's state. -/
theorem onBlock_σ {st' : Store P ACP} {B : NodeBlock P ACP} (h : st.onBlock B = some st') :
    ∃ pr, B.parent = some pr ∧ P.fg.stateTransition (st.σ pr) B.fgView = some (st'.σ B.root) := by
  obtain ⟨pr, σ', -, -, hp, ht, -, hσ, -⟩ := Goldilocks.Store.onBlock_fields h
  refine ⟨pr, hp, ?_⟩
  simpa only [hσ, Function.update_self] using ht

omit hr in
/-- **The proposal floor at one store.** A block on a held viable `D` lies at height at least
`hmax - 1`. -/
theorem hmax_pred_le_of_isViable {D : NodeBlock P ACP} (hv : st.IsViable D)
    {B : FGBlock P.n} {σ' : ChainState P.n}
    (hσ : P.fg.stateTransition (st.σ D.root) B = some σ') : st.hmax - 1 ≤ σ'.h := by
  have hmono : (st.σ D.root).h ≤ σ'.h := by
    rcases (Store.step_fields hσ).1 with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  rcases (Store.isViable_iff st D).1 hv with h | ⟨h, -⟩ <;> omega

/-- A proposal on a viable parent crosses the store's justified height. -/
theorem hj_lt_of_isViable {D : NodeBlock P ACP} (hD : D ∈ st.tree) (hv : st.IsViable D)
    {B : FGBlock P.n} (hB : ∀ a ∈ st.proposalAttestations D, a ∈ B.atts) {σ' : ChainState P.n}
    (hσ : P.fg.stateTransition (st.σ D.root) B = some σ') : st.hj < σ'.h := by
  have hj := ProtocolBlocks.hj_lt_hmax_of_reachable hr
  have hmono : (st.σ D.root).h ≤ σ'.h := by
    rcases (Store.step_fields hσ).1 with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  rcases (Store.isViable_iff st D).1 hv with h | ⟨h, hgap | hJD⟩
  · omega
  · omega
  · by_cases hlt : st.hj < (st.σ D.root).h
    · omega
    · exact proposal_crosses hr hD (by omega) hJD hB hσ

end Store

end Consensus.EpbsGoldilocks.ProposalCross

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

open Goldilocks

/-- **A proposal accepted on a viable parent is at least `hmax - 1` and above `hj`** (the math
leaf of the proposal height, stock `hj_lt_of_isViable` and `hmax_pred_le_of_isViable`). At a
logged accepted block cut whose block `B` has a parent `D` held and viable in the store before
the cut, and carries every row of that store's `proposalAttestations` for `D`, the store after
the cut puts `B` at height at least `hmax - 1` and above `hj` of the store before. -/
theorem accepted_proposal_height {y : V} {i p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y i))} (he : (eventLog r y i)[p]? = some e)
    {B D : Beacon (Fintype.card V)} (hc : e.cut = .fg (.block B true))
    (hp : B.parent = some D.root) (hD : D ∈ (fgBeforeCall r y i p).tree)
    (hv : (fgBeforeCall r y i p).IsViable D)
    (hatts : ∀ a ∈ (fgBeforeCall r y i p).proposalAttestations D, a ∈ B.fgPayload) :
    let pre := fgBeforeCall r y i p
    let post := fgBeforeCall r y i (p + 1)
    pre.hmax - 1 ≤ (post.σ B.root).h ∧ pre.hj < (post.σ B.root).h := by
  intro pre post
  have hr := reachable_fgBeforeCall (r := r) y i p
  obtain ⟨pr, hpr, hσ⟩ := ProposalCross.onBlock_σ (fgBeforeCall_of_accepted_block he hc)
  obtain rfl : pr = D.root := Option.some.inj (hpr.symm.trans hp)
  exact ⟨ProposalCross.hmax_pred_le_of_isViable hv hσ,
    ProposalCross.hj_lt_of_isViable hr hD hv hatts hσ⟩

end Consensus.EpbsGoldilocks

end
