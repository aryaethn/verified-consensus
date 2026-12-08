module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusChoice
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Head
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Readiness of a counted source at a later honest cast -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Family FGProjection.RunCuts

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- A source with a frozen viable witness can be used by the recorded voter walk if the walk
can stop at the source or continue through a child binding its status. -/
theorem AC.walkDomain_of_status {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {B : Beacon sp.n} {status : Status}
    (hB : B ∈ Φ.viableTree {C ∈ Φ.tree |
      A.targetStamp ⟨C.root, .pending⟩ <
        Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
        ∃ D ∈ Φ.tree, D.slot = sp.slot t ∧ Φ.Anc C D})
    (hBind : B ∈ Φ.viableHeads ∨ ∃ C ∈ Φ.viableTree {C ∈ Φ.tree |
      A.targetStamp ⟨C.root, .pending⟩ <
        Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
        ∃ D ∈ Φ.tree, D.slot = sp.slot t ∧ Φ.Anc C D}, ChildBinds B C status)
    (hFull : status = .full → ReadyPayload B A.holds A.sampled id ∧
      A.targetStamp ⟨B.root, .full⟩ < Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot t)))
    (hFresh : freshFullReady sp A Φ (sp.slot t) ⟨B.root, status⟩) :
    ∀ a d, (walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
      d ⟨B.root, status⟩ := by
  classical
  intro a d hd
  unfold walk at hd
  simp only [List.head?_cons, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hd
  obtain ⟨-, rfl⟩ := hd
  refine ⟨Or.inl ⟨?_, ?_⟩, Or.inr (Or.inr (Or.inl hFresh))⟩
  · have hs : ∀ S, B ∈ Φ.viableTree S →
        (B ∈ Φ.viableHeads ∨ ∃ C ∈ Φ.viableTree S, ChildBinds B C status) →
        domain sp A Φ S ⟨B.root, status⟩ :=
      fun _ hV hBC => ⟨B, hV, rfl, Or.inr ⟨fun h => (hFull h).1, hBC⟩⟩
    split
    · have hsub := viableTree_mono (Φ := Φ) (T := Φ.tree)
        (S := {C ∈ Φ.tree |
          A.targetStamp ⟨C.root, .pending⟩ <
            Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
            ∃ D ∈ Φ.tree, D.slot = sp.slot t ∧ Φ.Anc C D}) (fun _ h => h.1)
      refine hs _ (hsub hB) (hBind.imp_right ?_)
      rintro ⟨C, hC, hBC⟩
      exact ⟨C, hsub hC, hBC⟩
    · exact hs _ hB hBind
  · by_cases hf : status = .full
    · subst status
      exact Or.inr (Or.inr (Or.inl (hFull rfl).2))
    · exact Or.inr (Or.inl hf)

private theorem stamp_lt_of_receipt {α : Type} {entries : List (α × Time)} {ok : α → Prop}
    {x : α} {u f : Time} (hx : (x, u) ∈ entries) (hok : ok x) (hu : u < f) :
    State.stamp entries ok < Goldilocks.AC.ETime.of f := by
  classical
  have ht : Goldilocks.AC.ETime.of u < Goldilocks.AC.ETime.of f :=
    WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr hu)
  unfold State.stamp
  suffices ∀ acc : Goldilocks.AC.ETime, entries.foldl
      (fun a e => if ok e.1 then min a (Goldilocks.AC.ETime.of e.2) else a) acc <
        Goldilocks.AC.ETime.of f from this ⊤
  intro acc
  induction entries generalizing acc with
  | nil => cases hx
  | cons e es ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with he | hx
    · subst e
      rw [ite_eq_left hok]
      exact List.foldlRecOn (motive := fun a => a < Goldilocks.AC.ETime.of f) es _
        ((min_le_right _ _).trans_lt ht) fun a ha e _ => by
          split
          · exact (min_le_left _ _).trans_lt ha
          · exact ha
    · exact ih hx _

private theorem source_held_at_cast (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {P : Beacon (Fintype.card V)}
    {a : HeadVote (Fintype.card V)} {i : Nat}
    (ha : EmittedAt r a i) {T : Beacon (Fintype.card V)} (hT : T ∈ HonestBlocks r)
    (hTr : T.root = a.target.root) (hPT : Goldilocks.Anc (HonestBlocks r) P T) :
    P ∈ (Reads.atCut r (r.2.key a.signer) (i + 1)).node.fg.tree := by
  obtain ⟨q, hq, he, -⟩ := emittedAt_iff.mp ha
  obtain ⟨U, hU, hUr⟩ := emitted_target_held hv hq he
  have hcoh := heldBlocks_coherent hv hnc
  obtain rfl : T = U := hcoh.1 (honestBlocks_subset_held hT)
    (mem_heldBlocks.mpr ⟨_, _, hU⟩) (hTr.trans hUr.symm)
  by_cases h : P = T
  · exact h ▸ hU
  · have hPU := store_anc_of_held_anc hcoh (hPT.mono honestBlocks_subset_held) hU
    exact (Goldilocks.Anc.mem hPU h).1

private theorem cast_honest (hv : (epbsSystem ep V).Valid r) {a : HeadVote (Fintype.card V)}
    {i : Nat} (ha : EmittedAt r a i) :
    r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (i + 1)) := by
  obtain ⟨q, hq, he, hh⟩ := emittedAt_iff.mp ha
  change r.2.point.HonestAt (r.2.key a.signer) (evtTime r i)
  rw [(head_cast_sends hv hq he).2.1]
  exact hh

private theorem source_stored_by_freeze (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time}
    (hHl : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hnet : NetService r g z) (hzH : z ≤ r.2.horizon) {Q : Lock → Nat → Prop}
    (hC : RefinedCountedBefore r Q)
    (hQg : ∀ L n, Q L n → g ≤ 4 * r.1.ΔAC * L.slot) :
    ∀ L n, Q L n → ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z →
      L.slot < c.slot → BallotAbove r L.target.root c →
      ∃ P : Beacon (Fintype.card V), P.root = L.target.root ∧
        ∃ k ≤ j, P ∈ (Reads.atCut r (r.2.key c.signer) k).node.fg.tree ∧
          r.2.cutTime k ≤ 4 * r.1.ΔAC * (c.slot - 1 : Nat) + 3 * r.1.ΔAC := by
  intro L n hL c j hc hjz hlt hab
  have hcoh := heldBlocks_coherent hv hnc
  have hinj := hcoh.1.mono (honestBlocks_subset_held (r := r))
  obtain ⟨P, hP, hPr, T, hT, hTr, hPT⟩ := ballotAbove_iff.mp hab
  obtain ⟨a, i, -, ha, has, hPab⟩ :=
    countedBefore_iff.mp (countedBefore_of_refined hv hnc hC) L n hL
  obtain ⟨P', hP', hPr', U, hU, hUr, hPU⟩ := ballotAbove_iff.mp hPab
  have hPP' : P' = P := hinj hP' hP (hPr'.trans hPr.symm)
  subst P'
  have hx : ∃ x k, k ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime k) ∧
      P ∈ (Reads.atCut r x k).node.fg.tree ∧ r.2.cutTime k ≤ 4 * r.1.ΔAC * L.slot + r.1.ΔAC :=
    ⟨r.2.key a.signer, i + 1, emittedAt_lt_length hv ha, cast_honest hv ha,
      source_held_at_cast hv hnc ha hU hUr hPU, has ▸ (emittedAt_time hv ha).2⟩
  obtain ⟨q, hq, hqe, hqh⟩ := emittedAt_iff.mp hc
  obtain ⟨⟨-, hjl, -, -, -⟩, -, hjlo, -⟩ := head_cast_sends hv hq hqe
  let v := r.2.key c.signer
  have hvh := cast_honest hv hc
  let s := c.slot - 1
  let f : Time := 4 * r.1.ΔAC * s + 3 * r.1.ΔAC
  have hΔ := r.1.ΔAC_pos
  have hs : s + 1 = c.slot := by dsimp [s]; omega
  have hslot : (c.slot : Time) = (s : Time) + 1 := by exact_mod_cast hs.symm
  rw [hslot, mul_add, mul_one] at hjlo
  have hfj : f < evtTime r j := by dsimp [f]; linarith
  have hhrs := head_cast_restarts hv hq hqe
  have hgh : g ≤ 4 * r.1.ΔAC * s := (hQg L n hL).trans (by dsimp [s]; gcongr; omega)
  have hf0 : 0 ≤ f := by dsimp [f]; positivity
  have hfH := hfj.le.trans (hjz.trans hzH)
  have hfh : r.2.point.HonestAt v f := fun hf => hvh (r.2.point.faultyAt_mono hfj.le hf)
  have hfawake := hHl.2.1.2 v f (max_le (by dsimp [f]; linarith) hf0) hfH hfh
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp (hv.tick_total v f hf0 hfH hfh hfawake)
  have hmt : evtTime r m = f := evtTime_of hm
  have hml := (List.getElem?_eq_some_iff.mp hm).1
  have hmj : m < j := by
    by_contra hn
    exact (hfj.not_ge ((evtTime_le_evtTime hv (by omega) hml).trans_eq hmt))
  have hpost := store_subset_honestBlocks hv (k := j + 1) hjl hvh
  obtain ⟨st, hframe, hsub, hpre, -, -, -, -⟩ := castFrame_facts hv hq hqe
  have hFst := (Goldilocks.Anc.mono (fun _ h => hpost (fg_blocks_mono hv v (Nat.le_succ j) h))
    (F_anc_le hv v hmj.le)).trans
    (Goldilocks.Anc.mono hpost hpre)
  have hFm := (Goldilocks.Store.cache_invariants _ _ _ _
    (AC.nodeChain_iff.mp (nodeChain_atCut r v m)).1).1
  have hFmh := hpost (fg_blocks_mono hv v (show m ≤ j + 1 by omega) hFm)
  obtain ⟨P', hP', hPr', T', hT', hTr', hFT'⟩ := ballotAbove_iff.mp
    (ballotAbove_of_le_castF hv hq hqe hqh hframe hsub hFmh hFst)
  have hFT : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v m).node.fg.F T := by
    rwa [hinj hP' hFmh hPr', hinj hT' hT (hTr'.trans hTr.symm)] at hFT'
  refine ⟨P, hPr, ?_⟩
  change ∃ k ≤ j, P ∈ (Reads.atCut r v k).node.fg.tree ∧ r.2.cutTime k ≤ f
  rcases anc_comparable_of_common hinj hFT hPT with hFP | hPF
  · have hmh : r.2.point.HonestAt v (evtTime r m) :=
      fun hf => hvh (r.2.point.faultyAt_mono (evtTime_le_evtTime hv hmj.le hjl) hf)
    obtain ⟨k, hkm, hPk, hkt⟩ := line_stored_before_freeze_call hv hnet hmh
      ((evtTime_le_evtTime hv hmj.le hjl).trans hjz) (tick_isCall hv hm) hgh hmt.ge
      (fun l hl => hhrs l (hl.trans hmj.le)) (show L.slot ≤ s by dsimp [s]; omega) hx hFP
    exact ⟨k, hkm.trans hmj.le, hPk, hkt.le⟩
  · have hPm := anc_stored hv v (show m ≤ m by omega) hFm
      (store_anc_of_held_anc hcoh (hPF.mono honestBlocks_subset_held) hFm)
    exact ⟨m, hmj.le, hPm, (cutTime_le hv (Nat.le_succ m) hml).trans_eq hmt⟩

/-- The counted ballot supplies an early holder. The actual cast frame puts its target above
the caster's finalized block at freeze. The source is already below that finalized block,
or the block row relays the source before the freeze tick. -/
theorem statusLineSampled_of_service (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time}
    (hHl : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hnet : NetService r g z) (hzH : z ≤ r.2.horizon) {Q : Lock → Nat → Prop}
    (hC : RefinedCountedBefore r Q)
    (hQg : ∀ L n, Q L n → g ≤ 4 * r.1.ΔAC * L.slot) :
    StatusLineSampled r Q z := by
  rw [statusLineSampled_iff]
  intro L n hL _ c j hc hjz hlt hab
  obtain ⟨P, hPr, k, hkj, hPk, hkt⟩ :=
    source_stored_by_freeze hv hnc hHl hnet hzH hC hQg L n hL c j hc hjz hlt hab
  have hjl := emittedAt_lt_length hv hc
  refine ⟨P, fg_blocks_mono hv _ hkj hPk, hPr, lineSampled_iff.mpr ?_⟩
  dsimp only
  intro C hC D hD' hpar hbind hDP
  obtain ⟨e, he, hb, τ, hτ, hobs⟩ :=
    full_parent_ready_on_early_line hv hkj hjl.le hPk hC hD' hpar hbind hDP
  have hΔ := r.1.ΔAC_pos
  have hs : (c.slot : Time) = ((c.slot - 1 : Nat) : Time) + 1 := by
    exact_mod_cast (show c.slot = (c.slot - 1) + 1 by omega)
  have hfd : 4 * r.1.ΔAC * (c.slot - 1 : Nat) + 3 * r.1.ΔAC <
      4 * r.1.ΔAC * c.slot + r.1.ΔAC := by
    rw [hs, mul_add, mul_one]
    linarith
  exact ⟨e, he, hb, τ, (hτ.trans hkt).trans_lt hfd, hobs⟩

/-- `statusLineSampled_of_service` in a drained run. -/
theorem statusLineSampled_of_drained_cast (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {Q : Lock → Nat → Prop} (hC : RefinedCountedBefore r Q)
    (hQg : ∀ L n, Q L n → g ≤ 4 * r.1.ΔAC * L.slot) :
    StatusLineSampled r Q z :=
  statusLineSampled_of_service hv hnc hD.2.2.1 hD.2.2.2.1.1 hD.2.2.2.2.2 hC hQg

/-- Source readiness in a drained run; the cast frame determines finalized ancestry. -/
theorem statusLineSampled_of_drained_by (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {Q : Lock → Nat → Prop} (hC : RefinedCountedBefore r Q)
    (hQg : ∀ L n, Q L n → g ≤ 4 * r.1.ΔAC * L.slot)
    (_hFB : ∀ L n, Q L n → ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z →
      L.slot < c.slot → ∀ B ∈ HonestBlocks r, B.root = c.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key c.signer) (j + 1)).node.fg.F B) :
    StatusLineSampled r Q z :=
  statusLineSampled_of_drained_cast hv hnc hD hC hQg

/-- Source readiness from finalized ancestry at all queried slots and cuts. -/
theorem statusLineSampled_of_drained (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {Q : Lock → Nat → Prop} (hC : RefinedCountedBefore r Q)
    (hQg : ∀ L n, Q L n → g ≤ 4 * r.1.ΔAC * L.slot)
    (hFB : ∀ L n, Q L n → ∀ v j s, L.slot < s → r.2.point.HonestAt v (r.2.cutTime (j + 1)) →
      ∀ a i, EmittedAt r a i → a.slot = s → ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (j + 1)).node.fg.F B) :
    StatusLineSampled r Q z :=
  statusLineSampled_of_drained_by hv hnc hD hC hQg fun L n hL c j hc _ hlt =>
    hFB L n hL _ j c.slot hlt (cast_honest hv hc) c j hc rfl

/-- A FULL source's counted cast supplies its own envelope and sample by the source deadline.
If the ballot names a strict descendant, the first refined edge is a child that bound FULL. -/
theorem full_source_evidence (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {P : Beacon (Fintype.card V)}
    (hP : P ∈ HonestBlocks r) {a : HeadVote (Fintype.card V)} {i : Nat}
    (ha : EmittedAt r a i) (hExt : RunExtends r ⟨P.root, .full⟩ a.target) :
    ReadyPayload P (Reads.atCut r (r.2.key a.signer) (i + 1)).node.ac.holds
      (Reads.atCut r (r.2.key a.signer) (i + 1)).node.ac.sampled id := by
  obtain ⟨F, _, hExt⟩ := runExtends_iff.mp hExt
  obtain ⟨q, hq, hqe, _⟩ := emittedAt_iff.mp ha
  have hil := emittedAt_lt_length hv ha
  have hcoh := heldBlocks_coherent hv hnc
  have hinj := hcoh.1.mono (honestBlocks_subset_held (r := r))
  rcases hExt.cases_head with he | ⟨x, ⟨B, hB, hBr, hf | ⟨hxp, D, hD, hDr, hb⟩⟩, htail⟩
  · obtain ⟨A, self, e, he', hem, hEnv, hObs⟩ := head_cast_payload_at_next_cut r hv hq hqe
    obtain ⟨B, hB, htar, _⟩ := tryHead_full_source _ A q.frame q.time self e he' hem
      (congrArg Node.status he).symm
    obtain ⟨P', hP', rfl⟩ := (tally_frame_retained r.2 hv _ i hil q hq).2 hB
    have hP'P := hcoh.1 (mem_heldBlocks.mpr ⟨_, _, hP'⟩) (honestBlocks_subset_held hP)
      (congrArg Node.root (htar.symm.trans he.symm))
    subst P'
    obtain ⟨E, ⟨u, hu⟩, hb, τ, _, hτ⟩ :=
      tryHead_full_ready _ A q.frame q.time self e he' hem hB htar
    refine ⟨E, ⟨u, hEnv hu⟩, ?_, τ, hObs hτ⟩
    exact hb
  · cases hf.1
  · obtain rfl : B = P := hinj hB hP hBr
    have hxe : x = ⟨D.root, .pending⟩ := by
      cases x
      exact Node.mk.injEq .. |>.mpr ⟨hDr.symm, hxp⟩
    rw [hxe] at htail
    obtain ⟨T, hT, hTr, hDT⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩) hinj hD htail
    have hDi := source_held_at_cast hv hnc ha hT hTr hDT
    have hPi := source_held_at_cast hv hnc ha hT hTr
      ((Relation.ReflTransGen.single ⟨hP, hD, hb.1⟩).trans hDT)
    exact full_parent_ready hv hil hDi hb.1 hPi hb.2.2

/-- A sample held by an honest counted FULL voter makes the payload available by that cast.
Relay its binding envelope and sample strictly before the later voter's freeze. -/
theorem full_source_sampled_before_freeze_of_service (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time}
    (hHl : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hnet : NetService r g z) (hzH : z ≤ r.2.horizon) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail)
    {Q : Lock → Nat → Prop} (hC : RefinedCountedBefore r Q)
    (hQg : ∀ L n, Q L n → g ≤ 4 * r.1.ΔAC * L.slot)
    {L : Lock} {n : Nat} (hL : Q L n) (hfull : L.target.status = .full)
    {c : HeadVote (Fintype.card V)} {j : Nat} (hc : EmittedAt r c j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hlt : L.slot < c.slot)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key c.signer) j)
    (hqe : q.emittedHead = some c) {C : Beacon (Fintype.card V)} (hC' : C ∈ q.frame.tree)
    (hCr : C.root = L.target.root) :
    let A := (Reads.atCut r (r.2.key c.signer) j).node.ac
    let f : Time := 4 * r.1.ΔAC * (c.slot - 1 : Nat) + 3 * r.1.ΔAC
    ∃ E : Envelope (Fintype.card V), E.Binds C id ∧
      (∃ u < f, (E, u) ∈ A.envelopes) ∧
      ∃ ρ < f, (⟨E.slot, E.root, E.payload⟩, ρ) ∈ A.observations := by
  classical
  obtain ⟨⟨P, hP, hPr⟩, a, i, -, ha, has, hExt⟩ := refinedCountedBefore_iff.mp hC L n hL
  have htarget : L.target = ⟨P.root, .full⟩ := by
    cases hL' : L.target
    rw [hL'] at hPr hfull
    exact congrArg₂ Node.mk hPr.symm hfull
  obtain ⟨E, hE, hEb, τ, hτ⟩ := full_source_evidence hv hnc hP ha (htarget ▸ hExt)
  let x := r.2.key a.signer
  let y := r.2.key c.signer
  have hi := emittedAt_lt_length hv ha
  have hx := cast_honest hv ha
  have hid : (⟨E.slot, E.root, E.payload⟩ : PayloadId) = payloadId P := by
    obtain ⟨-, h1, h2, h3⟩ := hEb
    simp only [payloadId, h1, h2, ← h3, id]
  have hav := hAdm.2 x (i + 1) hi hx _ τ (hid ▸ hτ)
  have hτt := sample_time_le_cut r.2 hv x hi hτ
  obtain ⟨i₀, hi₀, hsend⟩ := envelope_admitted hv x hE
  have hi₀t : evtTime r i₀ ≤ r.2.cutTime (i + 1) := evtTime_le_evtTime hv (by omega) hi
  have hi₀h : r.2.point.HonestAt x (evtTime r i₀) :=
    fun hf => hx (r.2.point.faultyAt_mono hi₀t hf)
  obtain ⟨⟨-, hjl, e, he, -⟩, -, hjlo, -⟩ := head_cast_sends hv hq hqe
  have hy := cast_honest hv hc
  let s := c.slot - 1
  let T : Time := 4 * r.1.ΔAC * s
  have hΔ := r.1.ΔAC_pos
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have hs : s + 1 = c.slot := by dsimp [s]; omega
  have hslot : (c.slot : Time) = (s : Time) + 1 := by exact_mod_cast hs.symm
  rw [hslot, mul_add, mul_one] at hjlo
  change T + 4 * r.1.ΔAC ≤ evtTime r j at hjlo
  have hltT : (4 * r.1.ΔAC * L.slot : Time) ≤ T := by dsimp [T, s]; gcongr; omega
  have hg := (hQg L n hL).trans hltT
  have hit := has ▸ (emittedAt_time hv ha).2
  have hd : deadline r y j (max (evtTime r i₀) g) r.1.ΔAC ≤ T + 2 * r.1.ΔAC := by
    have h := deadline_le (r := r) (y := y) (k := j) (τ := max (evtTime r i₀) g)
      (δ := r.1.ΔAC) (head_cast_restarts hv hq hqe)
    change _ ≤ max (max (evtTime r i₀) g) T + r.1.ΔAC at h
    have ht : max (max (evtTime r i₀) g) T ≤ T + r.1.ΔAC :=
      max_le (max_le (by linarith) (by linarith)) (by linarith)
    linarith
  obtain ⟨w, hw, hwE⟩ := envelope_held_before_of_max hv hnet hi₀h hsend hy
    ⟨hjl, List.ne_nil_of_mem he⟩ hjz hd (by linarith)
  let pool := (Reads.atCut r y r.2.events.length).node.ac.envelopes
  let hits := pool.toFinset.filter (fun p : Envelope (Fintype.card V) × Time => p.1 = E)
  have hwf := envelope_mono r.2 hv y hjl.le le_rfl hwE
  obtain ⟨p, hp, hmin⟩ := hits.exists_min_image Prod.snd
    ⟨(E, w), Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hwf, rfl⟩⟩
  obtain ⟨E', e₀⟩ := p
  obtain ⟨hp', hEq⟩ := Finset.mem_filter.mp hp
  change E' = E at hEq
  subst E'
  have hfirst : ∀ u, (E, u) ∈ pool → e₀ ≤ u := fun u hu =>
    hmin (E, u) (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu, rfl⟩)
  have he₀ := (hfirst w hwf).trans_lt hw
  have hbound : max (max τ T) e₀ + r.1.ΔAC ≤ T + 3 * r.1.ΔAC := by
    have h : max (max τ T) e₀ ≤ T + 2 * r.1.ΔAC :=
      max_le (max_le (by linarith) (by linarith)) he₀.le
    linarith
  have hds := hbound.trans (show T + 3 * r.1.ΔAC ≤ evtTime r j by linarith)
  have hdh := hds.trans (hjz.trans hzH)
  obtain ⟨k, hkl, -, hkt, hEk, ρ, hρt, hρ⟩ := sample_before_max hAdm.1 hEb hav hT0
    (List.mem_toFinset.mp hp') hfirst hdh
    (fun hf => hy (r.2.point.faultyAt_mono hds hf))
    (fun t ht htd => hHl.2.1.2 y t (max_le (hg.trans ht) (hT0.trans ht))
      (htd.trans hdh) (fun hf => hy (r.2.point.faultyAt_mono (htd.trans hds) hf)))
  have hkj : k ≤ j := by
    by_contra hn
    have hm := cutTime_le hv (show j + 1 ≤ k by omega) hkl
    change evtTime r j ≤ r.2.cutTime k at hm
    exact (hkt.trans_le hds).not_ge hm
  have hcoh := heldBlocks_coherent hv hnc
  obtain ⟨P', hP', rfl⟩ := (tally_frame_retained r.2 hv y j hjl q hq).2 hC'
  have hEq : P' = P := hcoh.1 (mem_heldBlocks.mpr ⟨_, _, hP'⟩) (honestBlocks_subset_held hP)
    (hCr.trans hPr.symm)
  subst P'
  exact ⟨E, hEb, ⟨e₀, he₀.trans_le (by dsimp [T]; linarith),
    envelope_mono r.2 hv y hkj hjl.le hEk⟩,
    ρ, hρt.trans_lt (hkt.trans_le hbound), samples_mono r.2 y hkj (hid.symm ▸ hρ)⟩

/-- `full_source_sampled_before_freeze_of_service` in a drained run. -/
theorem full_source_sampled_before_freeze (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Relayed r avail)
    {Q : Lock → Nat → Prop} (hC : RefinedCountedBefore r Q)
    (hQg : ∀ L n, Q L n → g ≤ 4 * r.1.ΔAC * L.slot)
    {L : Lock} {n : Nat} (hL : Q L n) (hfull : L.target.status = .full)
    {c : HeadVote (Fintype.card V)} {j : Nat} (hc : EmittedAt r c j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hlt : L.slot < c.slot)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key c.signer) j)
    (hqe : q.emittedHead = some c) {C : Beacon (Fintype.card V)} (hC' : C ∈ q.frame.tree)
    (hCr : C.root = L.target.root) :
    let A := (Reads.atCut r (r.2.key c.signer) j).node.ac
    let f : Time := 4 * r.1.ΔAC * (c.slot - 1 : Nat) + 3 * r.1.ΔAC
    ∃ E : Envelope (Fintype.card V), E.Binds C id ∧
      (∃ u < f, (E, u) ∈ A.envelopes) ∧
      ∃ ρ < f, (⟨E.slot, E.root, E.payload⟩, ρ) ∈ A.observations :=
  full_source_sampled_before_freeze_of_service hv hnc hD.2.2.1 hD.2.2.2.1.1 hD.2.2.2.2.2 hAdm hC hQg
    hL hfull hc hjz hlt hq hqe hC' hCr

/-- The source's FULL envelope and sample are retained by the later HEAD deadline. -/
theorem statusFullRetained_of_service (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time}
    (hHl : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hnet : NetService r g z) (hzH : z ≤ r.2.horizon) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail)
    {Q : Lock → Nat → Prop} (hC : RefinedCountedBefore r Q)
    (hQg : ∀ L n, Q L n → g ≤ 4 * r.1.ΔAC * L.slot) : StatusFullRetained r Q z := by
  rw [statusFullRetained_iff]
  intro L n hL hfull c j hc hjz hlt _ q hq hqe C hC' hCr
  obtain ⟨E, hE, ⟨u, -, hu⟩, ρ, hρ, hobs⟩ :=
    full_source_sampled_before_freeze_of_service hv hnc hHl hnet hzH hAdm hC hQg hL hfull hc hjz hlt
      hq hqe hC' hCr
  have hΔ := r.1.ΔAC_pos
  have hs : (c.slot : Time) = ((c.slot - 1 : Nat) : Time) + 1 := by
    exact_mod_cast (show c.slot = (c.slot - 1) + 1 by omega)
  refine ⟨E, ⟨u, hu⟩, hE, ρ, ?_, hobs⟩
  change ρ < 4 * r.1.ΔAC * c.slot + r.1.ΔAC
  rw [hs, mul_add, mul_one]
  linarith

/-- `statusFullRetained_of_service` in a drained run. -/
theorem statusFullRetained_of_drained (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Relayed r avail)
    {Q : Lock → Nat → Prop} (hC : RefinedCountedBefore r Q)
    (hQg : ∀ L n, Q L n → g ≤ 4 * r.1.ΔAC * L.slot) : StatusFullRetained r Q z :=
  statusFullRetained_of_service hv hnc hD.2.2.1 hD.2.2.2.1.1 hD.2.2.2.2.2 hAdm hC hQg

/-- A non-PENDING counted source is strictly older than its counting slot. -/
theorem source_slot_lt (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {Q : Lock → Nat → Prop} (hC : RefinedCountedBefore r Q)
    {L : Lock} {n : Nat} (hL : Q L n) (hst : L.target.status ≠ .pending)
    {B : Beacon (Fintype.card V)} (hB : B ∈ HonestBlocks r) (hBr : B.root = L.target.root) :
    B.slot < L.slot := by
  obtain ⟨-, a, i, -, ha, has, hext⟩ := refinedCountedBefore_iff.mp hC L n hL
  obtain ⟨F, -, hE⟩ := runExtends_iff.mp hext
  have hinj := (heldBlocks_coherent hv hnc).1.mono (honestBlocks_subset_held (r := r))
  have hTS := honestTargetSlot_of_run hv hnc
  rcases root_or_slot_lt hinj hE (Φ := ⟨HonestBlocks r, F, ∅⟩) hB hBr with
    ⟨hr, hp | he⟩ | ⟨C, hC', hCr, hlt⟩
  · exact (hst hp).elim
  · obtain ⟨h₁, h₂⟩ := honestTargetSlot_iff.mp hTS a i ha B hB (hBr.trans hr.symm)
    rw [← has]
    exact lt_of_le_of_ne h₁ fun h => hst (he ▸ h₂ h)
  · exact has ▸ hlt.trans_le (honestTargetSlot_iff.mp hTS a i ha C hC' hCr).1

/-- At the recorded walk input, a counted FULL source's own payload meets both the local
sample check and the stamp check, given its early block receipt. Freshness is vacuous for
both source statuses: the source block predates even the counting ballot's slot. -/
theorem status_checks_at_cast (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Relayed r avail)
    {Q : Lock → Nat → Prop} (hC : RefinedCountedBefore r Q)
    (hQg : ∀ L n, Q L n → g ≤ 4 * r.1.ΔAC * L.slot)
    {L : Lock} {n : Nat} (hL : Q L n) (hst : L.target.status ≠ .pending)
    {c : HeadVote (Fintype.card V)} {j : Nat} (hc : EmittedAt r c j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hlt : L.slot < c.slot)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key c.signer) j)
    (hqe : q.emittedHead = some c) {B : Beacon (Fintype.card V)} (hB : B ∈ q.frame.tree)
    (hBr : B.root = L.target.root) :
    let L₀ := Reads.atCut r (r.2.key c.signer) j
    let sp := params L₀
    let f := Goldilocks.AC.freeze sp (sp.slot q.time)
    ∀ A : State sp.n, (∀ e ∈ L₀.node.ac.envelopes, e ∈ A.envelopes) →
      (∀ o ∈ L₀.node.ac.observations, o ∈ A.observations) →
      (∃ w < f, (B, w) ∈ A.blocks) →
      (L.target.status = .full → ReadyPayload B A.holds A.sampled id ∧
        A.targetStamp ⟨B.root, .full⟩ < Goldilocks.AC.ETime.of f) ∧
      AC.freshFullReady sp A q.frame (sp.slot q.time) ⟨B.root, L.target.status⟩ := by
  dsimp only
  intro A hEnv hObs hblock
  obtain ⟨w, hw, hwB⟩ := hblock
  obtain ⟨hslot, hfreeze, -⟩ := cast_times hv hq hqe (by omega)
  have hjl := emittedAt_lt_length hv hc
  have hHon := cast_honest hv hc
  obtain ⟨B₀, hB₀, he⟩ := (tally_frame_retained r.2 hv _ j hjl q hq).2 hB
  have hB₀H := store_subset_honestBlocks hv hjl hHon hB₀
  have hr₀ : B₀.root = L.target.root := (congrArg (fun X : Beacon _ => X.root) he).trans hBr
  have hs₀ := congrArg (fun X : Beacon _ => X.slot) he
  change B₀.slot = B.slot at hs₀
  have hbslot₀ := source_slot_lt hv hnc hC hL hst hB₀H hr₀
  have hbslot : B.slot < L.slot := hs₀ ▸ hbslot₀
  refine ⟨fun hfull => ?_, fun C hC' hCs hEq => ?_⟩
  · obtain ⟨E, hEb, ⟨u, huf, hu⟩, ρ, -, hρ⟩ :=
      full_source_sampled_before_freeze hv hnc hD hAdm hC hQg hL hfull hc hjz hlt hq hqe hB hBr
    have huA := hEnv _ hu
    refine ⟨⟨E, ⟨u, huA⟩, hEb, ρ, hObs _ hρ⟩, ?_⟩
    simp only [State.targetStamp, ↓reduceIte, max_lt_iff]
    exact ⟨stamp_lt_of_receipt hwB rfl hw,
      stamp_lt_of_receipt huA ⟨B, w, hwB, rfl, hEb⟩ (huf.trans_eq hfreeze.symm)⟩
  · obtain ⟨-, -, -, -, -, -, hinj, -⟩ := walkInput_of_head_cast_lower r hv hq hqe
    have heq : C = B := hinj hC' hB (congrArg Node.root hEq).symm
    rw [heq, hslot] at hCs
    omega

end Consensus.EpbsGoldilocks

end
