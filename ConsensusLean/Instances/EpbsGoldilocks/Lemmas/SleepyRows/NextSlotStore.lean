module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotWalk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # A line held honestly before a voting deadline is stored before the next freeze

The pre-stop service (`ACServiceBefore.relay`) analogue of `line_stored_before_freeze_call`: a
block in an honest store by the slot-`l` voting deadline `4Δl + Δ`, `l ≤ s`, reaches a node
honest at an AC call at or after `4Δs + 3Δ`, with no restart after `4Δs`, at a cut before
`4Δs + 3Δ` (`line_stored_before_freeze_svc`). At a next-slot HEAD cast, every FULL ancestor of
such a block was then sampled before the voting deadline, in the state the cast reads
(`cast_full_line_ready_svc`). The recorded cast walk's domain then covers the line, given a
viable head of the whole frame above the block (`nextSlot_walkDomain`, the `hDom` premise of
`walk_through_of_majority`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **A line held by an earlier voting deadline is stored before the freeze**, under the
pre-stop service. -/
theorem line_stored_before_freeze_svc (hv : (epbsSystem ep V).Valid r) {b₀ : Time}
    (hsvc : ACServiceBefore r b₀) {b : Beacon (Fintype.card V)}
    {v : V} {j q : Nat} (hvh : r.2.point.HonestAt v (evtTime r j))
    (hq : q < (eventLog r v j).length) {s : Nat}
    (hjlo : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ evtTime r j)
    (hrs : ∀ i ≤ j, RestartAt r v i → evtTime r i ≤ 4 * r.1.ΔAC * s)
    (hb₀ : 4 * r.1.ΔAC * s + 2 * r.1.ΔAC ≤ b₀) {l : Nat} (hl : l ≤ s)
    (hx : ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
      b ∈ (Reads.atCut r x i).node.fg.tree ∧ r.2.cutTime i ≤ 4 * r.1.ΔAC * l + r.1.ΔAC)
    (hFb : Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r v j q).F b) :
    ∃ k ≤ j, b ∈ (Reads.atCut r v k).node.fg.tree ∧
      r.2.cutTime k < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hlaws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  let T : Time := 4 * r.1.ΔAC * s
  have hT : 0 ≤ T := by dsimp [T]; positivity
  obtain ⟨x, i, hil, hxh, hbx, hit⟩ := hx
  rcases Family.tree_first x hbx with h0 | ⟨i', hi, hn, hD1⟩
  · refine ⟨0, Nat.zero_le _, h0, ?_⟩
    change (0 : Time) < T + 3 * r.1.ΔAC
    linarith
  obtain ⟨hAi, -⟩ := Family.new_block hv x hn hD1
  have hiTime : evtTime r i' ≤ r.2.cutTime i :=
    hlaws.cutTime_mono (i' + 1) i (Nat.succ_le_of_lt hi) hil
  have hi0 : 0 ≤ evtTime r i' := by
    have : r.2.cutTime 0 ≤ evtTime r i' :=
      hlaws.cutTime_mono 0 (i' + 1) (Nat.zero_le _) (hi.trans_le hil)
    exact this
  have hiHon : r.2.point.HonestAt x (evtTime r i') := fun hf =>
    hxh (r.2.point.faultyAt_mono hiTime hf)
  have hlT : (4 * r.1.ΔAC * l : Time) ≤ T := by dsimp [T]; gcongr
  have hd (k) (hk : k ≤ j) : deadline r v k (evtTime r i') r.1.ΔAC ≤ T + 2 * r.1.ΔAC := by
    have h := Family.deadline_le (r := r) (y := v) (k := k) (τ := evtTime r i')
      (δ := r.1.ΔAC) (fun l hl hR => hrs l (hl.trans hk) hR)
    have hmax : max (evtTime r i') T ≤ T + r.1.ΔAC := max_le (by linarith) (by linarith)
    linarith
  obtain ⟨k, p, e, hEarl, he, hcut, hkt⟩ := hsvc.relay x i' b hiHon hAi hi0 v j q hvh hq
    ((hd j le_rfl).trans hb₀) ((hd j le_rfl).trans (by linarith)) hFb
  have hkj : k ≤ j := by rcases hEarl with h | ⟨h, -⟩ <;> omega
  have ht := hkt.trans_le (hd k hkj)
  have hlt : k < j := lt_of_le_of_ne hkj (by rintro rfl; linarith)
  refine ⟨k + 1, hlt, Family.accept_tree hv ⟨?_, e, List.mem_of_getElem? he, hcut⟩, ?_⟩
  · by_contra hc
    simp [eventLog, List.getElem?_eq_none (Nat.le_of_not_lt hc)] at he
  · change evtTime r k < T + 3 * r.1.ΔAC
    linarith

/-- **FULL ancestors of an honestly held earlier block are ready at a later cast**, under the
pre-stop service: the block reaches the caster before freeze, and accepting its ancestry
supplied the samples, which the cast's input retains. -/
theorem cast_full_line_ready_svc (hv : (epbsSystem ep V).Valid r) {b₀ : Time}
    (hsvc : ACServiceBefore r b₀) {b : Beacon (Fintype.card V)}
    {v : V} {j : Nat} (hvh : r.2.point.HonestAt v (evtTime r j))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hb₀ : 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 2 * r.1.ΔAC ≤ b₀) {l : Nat} (hl : l < a.slot)
    (hx : ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
      b ∈ (Reads.atCut r x i).node.fg.tree ∧ r.2.cutTime i ≤ 4 * r.1.ΔAC * l + r.1.ΔAC)
    (hFb : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F b)
    {A : State (Fintype.card V)}
    (hEnv : ∀ x ∈ (Reads.atCut r v j).node.ac.envelopes, x ∈ A.envelopes)
    (hObs : ∀ x ∈ (Reads.atCut r v j).node.ac.observations, x ∈ A.observations) :
    let sp := Family.params (Reads.atCut r v j)
    ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ ⟨b.root, .pending⟩ →
      ReadyPayload B A.holds (fun P => ∃ τ < sp.ts (sp.slot q.time) + sp.Δ,
        (⟨P.slot, P.root, P.payload⟩, τ) ∈ A.observations) id := by
  intro sp B hB hpath
  have hΔ := r.1.ΔAC_pos
  obtain ⟨-, hfreeze, hdl⟩ := cast_times hv hq ha (by omega)
  obtain ⟨⟨-, hjl, e, he, -⟩, -, hjlo, -⟩ := head_cast_sends hv hq ha
  have hs : (a.slot - 1) + 1 = a.slot := by omega
  have hslot : (a.slot : Time) = ((a.slot - 1 : Nat) : Time) + 1 := by exact_mod_cast hs.symm
  rw [hslot, mul_add, mul_one] at hjlo
  obtain ⟨k, hkj, hb, hkt⟩ := line_stored_before_freeze_svc hv hsvc hvh
    (List.length_pos_of_mem he) (by linarith) (head_cast_restarts hv hq ha) hb₀ (by omega) hx hFb
  obtain ⟨-, -, P, u, τ, hP, hu, -, hτ, hτle⟩ :=
    full_line_observations hv hjl hkj hq hb hEnv hObs hB hpath
  exact ⟨P, ⟨u, hu⟩, hP, τ, hτle.trans_lt ((hkt.trans_eq hfreeze.symm).trans hdl), hτ⟩

/-- **The cast frame's routine facts** for `nextSlot_walkDomain`: every frame block is above the
frame root, frame ancestry raises slots, and a frame block below the copy of a block stored at an
earlier cut `k ≤ j` has a stored copy at `k`. -/
theorem castFrame_line (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) :
    (∀ B ∈ q.frame.tree, q.frame.Anc q.frame.F B) ∧
    (∀ X Y, q.frame.Anc X Y → X = Y ∨ X.slot < Y.slot) ∧
    ∀ {k : Nat}, k ≤ j → ∀ {B₀ Bx : Beacon (Fintype.card V)},
      B₀ ∈ (Reads.atCut r v k).node.fg.tree → Bx ∈ q.frame.tree → Bx.root = B₀.root →
      ∀ B' ∈ q.frame.tree, q.frame.Anc B' Bx →
        ∃ D ∈ (Reads.atCut r v k).node.fg.tree, D.root = B'.root := by
  obtain ⟨st, hr, hbt, hf, hlo, -, -, -, -⟩ := Family.castStore_in_cut hq ha
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) st.tree :=
    (Goldilocks.Store.accepted_tree _ _ _ st hr).2.1.1
  have hbound : BoundTree q.frame.tree := by
    rw [hf]
    exact boundTree_erase (boundTree_iff.mpr fun C hC P hP hp =>
      boundTree_iff.mp hbt C hC.1 P hP.1 hp)
  refine ⟨?_, ?_, ?_⟩
  · rw [hf]
    rintro _ ⟨X, ⟨-, hFX⟩, rfl⟩
    exact anc_erase (Φ := st.toFrame) (Goldilocks.Anc.restrict .refl hFX)
  · intro X Y h
    induction h with
    | refl => exact Or.inl rfl
    | tail _ he ih =>
      obtain ⟨st', hbind⟩ := boundTree_iff.mp hbound _ he.2.1 _ he.1 he.2.2
      rcases ih with rfl | h
      · exact Or.inr hbind.2.1
      · exact Or.inr (h.trans hbind.2.1)
  · intro k hkj B₀ Bx hB₀ hBx hBxr B' hB' hB'x
    have hRk := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v k)).1
    have hsub : (Reads.atCut r v k).node.fg.tree ⊆ st.tree :=
      fun D hD => hlo (Family.fg_blocks_mono hv v hkj hD)
    -- walk down the frame path from `Bx`, one stored parent at a time
    suffices key : ∀ {Y}, q.frame.Anc B' Y → (∃ D ∈ (Reads.atCut r v k).node.fg.tree,
        D.root = Y.root) → ∃ D ∈ (Reads.atCut r v k).node.fg.tree, D.root = B'.root from
      key hB'x ⟨B₀, hB₀, hBxr.symm⟩
    intro Y h
    induction h with
    | refl => exact id
    | @tail Z Y _ he ih =>
      rintro ⟨D, hD, hDr⟩
      obtain ⟨-, hY, hpar⟩ := he
      rw [hf] at hY
      obtain ⟨E, hE, rfl⟩ := hY
      obtain rfl : D = E := hinj (hsub hD) hE.1 hDr
      obtain ⟨Q, hQ, hQr⟩ := Store.parent_held hRk hD hpar
      exact ih ⟨Q, hQ, hQr⟩

/-- **The recorded cast walk's domain covers the line to an early-stored previous-slot block**
(the `hDom` premise of `walk_through_of_majority`). Let the block `B₀` be in the caster's store
at a cut `k ≤ j` before the freeze, with its frame copy `Bx` of the previous slot, and a viable
head `W` of the whole frame be above `Bx` (the one premise not discharged here). -/
theorem nextSlot_walkDomain (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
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
    (hBs : Bx.slot + 1 = a.slot) (hB₀s : B₀.slot < a.slot)
    {W : Beacon (Fintype.card V)} (hW : W ∈ q.frame.tree) (hWv : W ∈ q.frame.viableHeads)
    (hBW : q.frame.Anc Bx W) :
    let sp := Family.params (Reads.atCut r v j)
    ∀ B C st, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C st →
      Extends q.frame aq ⟨B.root, st⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨B₀.root, .pending⟩ →
      dq ⟨C.root, .pending⟩ ∧ dq ⟨B.root, st⟩ ∧ B.slot + 2 ≤ sp.slot q.time := by
  intro sp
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
    refine viable_voterDomainSet_of_witness hAncSlot
      (fun X hX => hst ▸ cast_frame_slot_le hv hq ha X hX) (by rw [hst]; exact hBs)
      (fun B' hB' hB'B => ?_) hW hWv hBW B hB (hFline B hB hBD) hBD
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
  intro B C st hB hC hbind _ hCx
  refine ⟨hdq _ hCx, hdq _ (Relation.ReflTransGen.head
    ⟨B, hB, rfl, Or.inr ⟨rfl, C, hC, rfl, hbind⟩⟩ hCx), ?_⟩
  obtain ⟨D, hD, hDr, hCD⟩ := anc_of_extends hinj hC hCx
  obtain rfl : D = Bx := hinj hD hBx (hDr.trans hBxr.symm)
  have hBC := hbind.2.1
  rw [hst]
  rcases hAncSlot C D hCD with rfl | h <;> omega

end Consensus.EpbsGoldilocks

end
