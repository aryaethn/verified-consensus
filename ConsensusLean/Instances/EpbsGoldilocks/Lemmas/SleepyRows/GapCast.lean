module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Carry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotWalk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusNoSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.VoterDomain
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # An honest HEAD cast over a gap stays above an early-stored viable block

`nextSlot_cast_above_status` with the previous-slot witness replaced by the block itself: a block
`T₀` stored by the caster before the freeze, of any slot below the cast's, whose frame copy is a
viable head, carries the cast's walk domain and readiness, so a majority above a node `x` on its
line puts the emitted HEAD above `x`. Used for the slots after a warm honest proposal `L` with
faulty or absent proposers (the frame window keeps `L` viable at every later cast). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Goldilocks.AC (ACParams) in
/-- `viable_voterDomainSet_of_witness` with the block itself as its viable witness. -/
private theorem viable_voterDomainSet_self {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n}
    {t : Time} {B : Beacon sp.n}
    (hstamp : ∀ B' ∈ Φ.tree, Φ.Anc B' B →
      A.targetStamp ⟨B'.root, .pending⟩ <
        Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot t)))
    (hB : B ∈ Φ.tree) (hBv : B ∈ Φ.viableHeads) :
    ∀ B' ∈ Φ.tree, Φ.Anc Φ.F B' → Φ.Anc B' B →
      B' ∈ Φ.viableTree (voterDomainSet sp A Φ t) := by
  intro B' hB' hFB' hB'B
  have hWS : B ∈ voterSet sp A Φ t := voterSet_iff.mpr ⟨hB, Or.inl (hstamp _ hB .refl)⟩
  have hv : B' ∈ Φ.viableTree (voterSet sp A Φ t) :=
    ⟨voterSet_iff.mpr ⟨hB', Or.inl (hstamp B' hB' hB'B)⟩, hFB', B, hWS, hBv, hB'B⟩
  rw [voterDomainSet_eq]
  split
  · rename_i h
    rw [h] at hv
    exact (Set.notMem_empty _ hv).elim
  · exact hv

private theorem gap_dq_line (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) {A : State (Fintype.card V)}
    (hWI : WalkInput (Family.params (Reads.atCut r v j)) q false A)
    (hKeep : ∀ e ∈ (Reads.atCut r v j).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks)
    (hEnv : ∀ e ∈ (Reads.atCut r v j).node.ac.envelopes, e ∈ A.envelopes)
    (hObs : ∀ e ∈ (Reads.atCut r v j).node.ac.observations, e ∈ A.observations)
    {aq : Node} {dq : Node → Prop} (hqd : q.walkDomain = some (aq, dq))
    (hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) q.frame.tree)
    {k : Nat} (hkj : k ≤ j) {B₀ : Beacon (Fintype.card V)}
    (hB₀k : B₀ ∈ (Reads.atCut r v k).node.fg.tree)
    (hkf : r.2.cutTime k < Goldilocks.AC.freeze (Family.params (Reads.atCut r v j))
      ((Family.params (Reads.atCut r v j)).slot q.time))
    {Bx : Beacon (Fintype.card V)} (hBx : Bx ∈ q.frame.tree) (hBxr : Bx.root = B₀.root)
    (hBs : Bx.slot + 1 ≤ a.slot) (hB₀s : B₀.slot < a.slot)
    (hWv : Bx ∈ q.frame.viableHeads) :
    ∀ y, Extends q.frame y ⟨B₀.root, .pending⟩ → dq y := by
  let sp := Family.params (Reads.atCut r v j)
  obtain ⟨hFrame, hAncSlot, hlineK⟩ := castFrame_line hv hq ha
  have hline := hlineK hkj hB₀k hBx hBxr
  have hFline : ∀ B' ∈ q.frame.tree, q.frame.Anc B' Bx → q.frame.Anc q.frame.F B' :=
    fun B' hB' _ => hFrame B' hB'
  have hjl := (head_cast_sends hv hq ha).1.2.1
  obtain ⟨hst, -, -⟩ := cast_times hv hq ha (by omega)
  have hchecks := cast_full_checks_of_early_cut hv hq ha (by omega) hkj hB₀k hB₀s hKeep hEnv
    hObs hkf hinj
  have hx : ∃ B ∈ q.frame.tree, B.root = (⟨B₀.root, .pending⟩ : Node).root := ⟨Bx, hBx, hBxr⟩
  -- the line below the block is in the viable tree of the restricted domain set
  have hViable : ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .pending⟩ ⟨B₀.root, .pending⟩ →
      B ∈ q.frame.viableTree (voterDomainSet sp A q.frame q.time) := by
    intro B hB hBp
    obtain ⟨D, hD, hDr, hBD⟩ := anc_of_extends hinj hB hBp
    obtain rfl : D = Bx := hinj hD hBx (hDr.trans hBxr.symm)
    refine viable_voterDomainSet_self (sp := sp) (A := A) (Φ := q.frame) (t := q.time)
      (fun B' hB' hB'B => ?_) hBx hWv B hB (hFline B hB hBD) hBD
    obtain ⟨E, hE, hEr⟩ := hline B' hB' hB'B
    rw [← hEr]
    exact cast_pending_stamp_of_early_cut hv hjl hkj hE hkf hKeep
  have hdq := dq_on_line hWI hqd hinj hx hViable (fun B hB hp => (hchecks B hB hp).1)
    (fun h => (h rfl).elim)
    (fun y hy hyf => by
      obtain ⟨B, hB, hBr⟩ := root_of_extends_left hx hy
      have hyB : y = ⟨B.root, .full⟩ := by rw [hBr, ← hyf]
      subst hyB
      exact Or.inr (Or.inl (hchecks B hB hy).2.1))
    (fun y hy => by
      by_cases hyf : y.status = .full
      · obtain ⟨B, hB, hBr⟩ := root_of_extends_left hx hy
        have hyB : y = ⟨B.root, .full⟩ := by rw [hBr, ← hyf]
        subst hyB
        exact (hchecks B hB hy).2.2
      · intro B _ _ hyB
        exact (hyf (by rw [hyB])).elim)
  exact hdq


private theorem gap_walkDomain (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) {A : State (Fintype.card V)}
    (hWI : WalkInput (Family.params (Reads.atCut r v j)) q false A)
    (hKeep : ∀ e ∈ (Reads.atCut r v j).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks)
    (hEnv : ∀ e ∈ (Reads.atCut r v j).node.ac.envelopes, e ∈ A.envelopes)
    (hObs : ∀ e ∈ (Reads.atCut r v j).node.ac.observations, e ∈ A.observations)
    {aq : Node} {dq : Node → Prop} (hqd : q.walkDomain = some (aq, dq))
    (hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) q.frame.tree)
    {k : Nat} (hkj : k ≤ j) {B₀ : Beacon (Fintype.card V)}
    (hB₀k : B₀ ∈ (Reads.atCut r v k).node.fg.tree)
    (hkf : r.2.cutTime k < Goldilocks.AC.freeze (Family.params (Reads.atCut r v j))
      ((Family.params (Reads.atCut r v j)).slot q.time))
    {Bx : Beacon (Fintype.card V)} (hBx : Bx ∈ q.frame.tree) (hBxr : Bx.root = B₀.root)
    (hBs : Bx.slot + 1 ≤ a.slot) (hB₀s : B₀.slot < a.slot)
    (hWv : Bx ∈ q.frame.viableHeads) :
    let sp := Family.params (Reads.atCut r v j)
    ∀ B C st, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C st →
      Extends q.frame aq ⟨B.root, st⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨B₀.root, .pending⟩ →
      dq ⟨C.root, .pending⟩ ∧ dq ⟨B.root, st⟩ ∧ B.slot + 2 ≤ sp.slot q.time := by
  intro sp
  obtain ⟨-, hAncSlot, -⟩ := castFrame_line hv hq ha
  obtain ⟨hst, -, -⟩ := cast_times hv hq ha (by omega)
  have hdq := gap_dq_line hv hq ha hWI hKeep hEnv hObs hqd hinj hkj hB₀k hkf hBx hBxr hBs
    hB₀s hWv
  intro B C st hB hC hbind _ hCx
  refine ⟨hdq _ hCx, hdq _ (Relation.ReflTransGen.head
    ⟨B, hB, rfl, Or.inr ⟨rfl, C, hC, rfl, hbind⟩⟩ hCx), ?_⟩
  obtain ⟨D, hD, hDr, hCD⟩ := anc_of_extends hinj hC hCx
  obtain rfl : D = Bx := hinj hD hBx (hDr.trans hBxr.symm)
  have hBC := hbind.2.1
  rw [hst]
  rcases hAncSlot C D hCD with rfl | h <;> omega


/-- **An honest HEAD cast is above a node below an early-stored viable block** (the gap form of
`nextSlot_cast_above_status`): the block `T₀`, stored by the caster at a cut before the freeze,
may be of any slot below the cast's, and its frame copy is the viable witness. -/
theorem gap_cast_above_status (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    {aq : Node} {dq : Node → Prop} (hqd : q.walkDomain = some (aq, dq))
    {k : Nat} (hkj : k ≤ j) {T₀ : Beacon (Fintype.card V)}
    (hT₀k : T₀ ∈ (Reads.atCut r v k).node.fg.tree)
    (hkf : r.2.cutTime k < Goldilocks.AC.freeze (Family.params (Reads.atCut r v j))
      ((Family.params (Reads.atCut r v j)).slot q.time))
    {Tx : Beacon (Fintype.card V)} (hTx : Tx ∈ q.frame.tree) (hTxr : Tx.root = T₀.root)
    (hTs : Tx.slot + 1 ≤ a.slot) (hT₀s : T₀.slot < a.slot)
    {x : Node} (hxT : Extends q.frame x ⟨T₀.root, .pending⟩)
    (hcmp : Extends q.frame aq x ∨ Extends q.frame x aq)
    (H K : Finset (Fin (Fintype.card V))) (hHK : H ⊆ K) (hPK : q.heads.participants ⊆ K)
    (hMaj : K.card < 2 * H.card)
    (hVotes : ∀ k ∈ H, ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧
      Extends q.frame x c.target ∧ ∀ c' ∈ q.heads.held, c'.signer = k → c' = c)
    (hWv : Tx ∈ q.frame.viableHeads) :
    Extends q.frame x a.target := by
  obtain ⟨A, ⟨-, hKeep, hEnv, hObs⟩, -, -, -, -, hinj, hWI, -, -, -, -, ⟨self, e, he, hem⟩, -⟩ :=
    walkInput_of_head_cast_lower r hv hq ha
  obtain ⟨st, hr, hbt, hf, -, -, -, -, -⟩ := Family.castStore_in_cut hq ha
  obtain ⟨-, hAncSlot, -⟩ := castFrame_line hv hq ha
  obtain ⟨hst, -, hdl⟩ := cast_times hv hq ha (by omega)
  have hTree : q.frame.tree.Finite := hf ▸ AC.erase_finite hr
  have hF : q.frame.F ∈ q.frame.tree := hf ▸ AC.erase_F_mem hr
  have hTroot : ∃ B ∈ q.frame.tree, B.root = (⟨T₀.root, .pending⟩ : Node).root := ⟨Tx, hTx, hTxr⟩
  obtain ⟨X, hX, hXr⟩ := root_of_extends_left hTroot hxT
  have hdq := gap_dq_line hv hq ha hWI hKeep hEnv hObs hqd hinj hkj hT₀k hkf hTx hTxr hTs
    hT₀s hWv
  have hDom := gap_walkDomain hv hq ha hWI hKeep hEnv hObs hqd hinj hkj hT₀k hkf hTx hTxr
    hTs hT₀s hWv
  have hHere : x.status ≠ .pending → dq x ∧
      X.slot + 2 ≤ (Family.params (Reads.atCut r v j)).slot q.time := by
    intro hxs
    refine ⟨hdq x hxT, ?_⟩
    have hxX : x = ⟨X.root, x.status⟩ := by rw [hXr]
    rw [hxX] at hxT
    obtain ⟨D, hD, hDr, hXD⟩ := anc_of_extends hinj hX hxT
    obtain rfl : D = Tx := hinj hD hTx (hDr.trans hTxr.symm)
    rw [hst]
    rcases hAncSlot X D hXD with rfl | h
    · rw [hTxr] at hxT
      exact (hxs (status_eq_of_extends_same hinj hX hxs (hTxr ▸ hxT))).elim
    · omega
  have hH := walk_extends_of_comparable hWI hqd hTree hinj hF hX hXr.symm hcmp H K hHK hPK
    hMaj hVotes (fun B C st' hB hC hbind haB hCx => hDom B C st' hB hC hbind haB (hCx.trans hxT))
    hHere
  have hFx : Extends q.frame ⟨q.frame.F.root, .pending⟩ x := by
    rw [hf]
    exact AC.erase_anchored hbt _ (hf ▸ ⟨X, hX, hXr⟩)
  -- every FULL ancestor of `x` is below `T₀`'s PENDING node, sampled before the deadline
  have hjl := (head_cast_sends hv hq ha).1.2.1
  have hReady : ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ x →
      ReadyPayload C A.holds (fun p => ∃ u < (Family.params (Reads.atCut r v j)).ts
        ((Family.params (Reads.atCut r v j)).slot q.time) + (Family.params (Reads.atCut r v j)).Δ,
        (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id := by
    intro C hC hp
    obtain ⟨-, -, P, u, τ, hP, hu, -, hτ, hτle⟩ :=
      full_line_observations hv hjl hkj hq hT₀k hEnv hObs hC (hp.trans hxT)
    exact ⟨P, ⟨u, hu⟩, hP, τ, hτle.trans_lt (hkf.trans hdl), hτ⟩
  refine AC.tryHead_target_of_walk_le hTree hinj hF hFx hH hReady ?_ self e he a hem
  intro hxs
  exact ⟨aq, dq, by rw [hWI]; exact hqd, (hHere (by rw [hxs]; simp)).1⟩


end Consensus.EpbsGoldilocks

end
