module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The candidate line at a next-slot cast

An honest HEAD for `b` in slot `s` supplies the early acceptance of `b` at a slot-`(s+1)`
voter. The early store contains the whole accepted ancestry of `b`, including every FULL
binding child on that line. Admission of each such child required its parent's envelope
and sample; neither a fresh FULL edge nor a second sampling deadline is needed. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Goldilocks.AC Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- A matching receipt strictly before the deadline bounds the stamp. -/
theorem stamp_lt_of_entry {α : Type} {entries : List (α × Time)} {ok : α → Prop}
    {e : α × Time} {d : Time} (he : e ∈ entries) (hok : ok e.1) (ht : e.2 < d) :
    State.stamp entries ok < ETime.of d := by
  classical
  have htime : ETime.of e.2 < ETime.of d := WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr ht)
  unfold State.stamp
  suffices ∀ acc : ETime,
      entries.foldl (fun u x => if ok x.1 then min u (ETime.of x.2) else u) acc < ETime.of d
    from this ⊤
  intro acc
  induction entries generalizing acc with
  | nil => cases he
  | cons x xs ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp he with rfl | he
    · rw [ite_eq_left hok]
      exact List.foldlRecOn (motive := fun v => v < ETime.of d) xs _
        ((min_le_right _ _).trans_lt htime) (fun u hu x _ => by
          split
          · exact (min_le_left _ _).trans_lt hu
          · exact hu)
    · exact ih he _

/-- A block stored at an early cut keeps its early AC receipt in the later reader. -/
theorem block_entry_of_early_cut (hv : (epbsSystem ep V).Valid r) {v : V} {k j : Nat}
    (hjl : j < r.2.events.length) (hkj : k ≤ j) {B : Beacon (Fintype.card V)}
    (hBk : B ∈ (Reads.atCut r v k).node.fg.tree) :
    ∃ u ≤ r.2.cutTime k, (eraseBlock B, u) ∈ (Reads.atCut r v j).node.ac.blocks := by
  cases k with
  | zero =>
    obtain ⟨u, hu⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r v 0)).1 B hBk
    change (eraseBlock B, u) ∈ [((params (Reads.atCut r v 0)).toParams.genesisBlock
      (epbsAC (params (Reads.atCut r v 0))).genesisPayload, (0 : Time))] at hu
    have hu0 := (Prod.mk.inj (List.mem_singleton.mp hu)).2
    exact ⟨u, hu0.le, blocks_persist hv v hkj hu⟩
  | succ k =>
    obtain ⟨u, hu, hut⟩ := stored_block_entry hv v (by omega) hkj hBk
    exact ⟨u, hut, hu⟩

/-- A line held honestly by an earlier voting deadline reaches a reader before freeze,
including when the service call is the tick at freeze itself. -/
theorem line_stored_before_freeze_call (hv : (epbsSystem ep V).Valid r)
    {g z : Time} (hnet : NetService r g z) {b : Beacon (Fintype.card V)}
    {v : V} {j : Nat} (hvh : r.2.point.HonestAt v (evtTime r j)) (hjz : evtTime r j ≤ z)
    (hc : IsCall r v j) {s : Nat} (hg : g ≤ 4 * r.1.ΔAC * s)
    (hjlo : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ evtTime r j)
    (hrs : ∀ i ≤ j, RestartAt r v i → evtTime r i ≤ 4 * r.1.ΔAC * s)
    {l : Nat} (hl : l ≤ s)
    (hx : ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
      b ∈ (Reads.atCut r x i).node.fg.tree ∧ r.2.cutTime i ≤ 4 * r.1.ΔAC * l + r.1.ΔAC)
    (hFb : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F b) :
    ∃ k ≤ j, b ∈ (Reads.atCut r v k).node.fg.tree ∧
      r.2.cutTime k < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  let T : Time := 4 * r.1.ΔAC * s
  obtain ⟨x, i, hil, hxh, hbx, hit⟩ := hx
  rcases tree_first x hbx with h0 | ⟨i', hi, hn, hD1⟩
  · exact ⟨0, Nat.zero_le _, h0, by
      change (0 : Time) < T + 3 * r.1.ΔAC
      have hT : 0 ≤ T := by dsimp [T]; positivity
      linarith⟩
  obtain ⟨hAi, -⟩ := new_block hv x hn hD1
  have hiTime : evtTime r i' ≤ r.2.cutTime i :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      (i' + 1) i (Nat.succ_le_of_lt hi) hil
  have hiHon : r.2.point.HonestAt x (evtTime r i') := by
    intro hf
    exact hxh (r.2.point.faultyAt_mono hiTime hf)
  have hlT : (4 * r.1.ΔAC * l : Time) ≤ T := by
    dsimp [T]
    gcongr
  have hd (k) (hk : k ≤ j) :
      deadline r v k (max (evtTime r i') g) r.1.ΔAC ≤ T + 2 * r.1.ΔAC := by
    have h := deadline_le (r := r) (y := v) (k := k) (τ := max (evtTime r i') g)
      (δ := r.1.ΔAC) (fun l hl hR => hrs l (hl.trans hk) hR)
    change g ≤ T at hg
    have hmax : max (max (evtTime r i') g) T ≤ T + r.1.ΔAC :=
      max_le (max_le (by linarith) (by linarith)) (by linarith)
    linarith
  obtain ⟨k, hkj, hAk, hkt⟩ := hnet.block x i' b hiHon (Or.inl hAi) v j hvh hc hjz
    ((hd j le_rfl).trans (by linarith)) hFb
  have ht := hkt.trans_le (hd k hkj)
  have hlt : k < j := lt_of_le_of_ne hkj (by rintro rfl; linarith)
  exact ⟨k + 1, hlt, accept_tree hv hAk, by change evtTime r k < T + 3 * r.1.ΔAC; linarith⟩

/-- A line held honestly by an earlier slot's voting deadline reaches the caster before freeze. -/
theorem line_stored_before_cast_freeze (hv : (epbsSystem ep V).Valid r)
    {g z : Time} (hnet : NetService r g z) {b : Beacon (Fintype.card V)}
    {v : V} {j : Nat} (hvh : r.2.point.HonestAt v (evtTime r j)) (hjz : evtTime r j ≤ z)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat)) {l : Nat} (hl : l < a.slot)
    (hx : ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
      b ∈ (Reads.atCut r x i).node.fg.tree ∧ r.2.cutTime i ≤ 4 * r.1.ΔAC * l + r.1.ΔAC)
    (hFb : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F b) :
    ∃ k ≤ j, b ∈ (Reads.atCut r v k).node.fg.tree ∧
      r.2.cutTime k < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC := by
  obtain ⟨⟨-, hjl, e, he, -⟩, -, hjlo, -⟩ := head_cast_sends hv hq ha
  have hΔ := r.1.ΔAC_pos
  have hs : (a.slot - 1) + 1 = a.slot := by omega
  have hslot : (a.slot : Time) = ((a.slot - 1 : Nat) : Time) + 1 := by exact_mod_cast hs.symm
  rw [hslot, mul_add, mul_one] at hjlo
  exact line_stored_before_freeze_call hv hnet hvh hjz ⟨hjl, List.ne_nil_of_mem he⟩ hg
    (by linarith) (head_cast_restarts hv hq ha) (by omega) hx hFb

/-- A binding child on a line already stored at an early cut certifies the parent's
payload at that cut. The binding evidence and its timestamp persist to the later cut. -/
theorem full_parent_ready_on_early_line (hv : (epbsSystem ep V).Valid r)
    {v : V} {k j : Nat} (hkj : k ≤ j) (hjl : j ≤ r.2.events.length)
    {P C D : Beacon (Fintype.card V)} (hPk : P ∈ (Reads.atCut r v k).node.fg.tree)
    (hC : C ∈ (Reads.atCut r v j).node.fg.tree) (hD : D ∈ (Reads.atCut r v j).node.fg.tree)
    (hpar : D.parent = some C.root)
    (hbind : D.acPayload.parentPayload = some C.acPayload.bid.digest)
    (hDP : (Reads.atCut r v j).node.fg.Anc D P) :
    ∃ e : Envelope (Fintype.card V), (∃ u, (e, u) ∈ (Reads.atCut r v j).node.ac.envelopes) ∧
      e.Binds C id ∧ ∃ τ ≤ r.2.cutTime k,
        (⟨e.slot, e.root, e.payload⟩, τ) ∈ (Reads.atCut r v j).node.ac.observations := by
  have hDk := anc_stored hv v hkj hPk hDP
  have hCk := anc_stored hv v hkj hDk (Relation.ReflTransGen.single ⟨hC, hD, hpar⟩)
  have hkl := hkj.trans hjl
  obtain ⟨e, ⟨u, hu⟩, he, τ, hτ⟩ := full_parent_ready hv hkl hDk hpar hCk hbind
  exact ⟨e, ⟨u, envelope_mono r.2 hv v hkj hjl hu⟩, he, τ,
    sample_time_le_cut r.2 hv v hkl hτ, samples_mono r.2 v hkj hτ⟩

/-- At an early cut containing `b`, every FULL ancestor in the actual cast frame already
has a binding envelope and a sample. The first refined edge must be a FULL-binding child,
and the child is in the accepted ancestry of `b` at that cut. -/
private theorem full_line_at_early_cut (hv : (epbsSystem ep V).Valid r)
    {v : V} {j k : Nat} (hjl : j < r.2.events.length) (hkj : k ≤ j)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {b : Beacon (Fintype.card V)} (hb : b ∈ (Reads.atCut r v k).node.fg.tree)
    {B : Beacon (Fintype.card V)} (hB : B ∈ q.frame.tree)
    (hpath : Extends q.frame ⟨B.root, .full⟩ ⟨b.root, .pending⟩) :
    B.slot < b.slot ∧
      (∃ B₀ ∈ (Reads.atCut r v k).node.fg.tree, eraseBlock B₀ = B) ∧
      ReadyPayload B (Reads.atCut r v k).node.ac.holds (Reads.atCut r v k).node.ac.sampled id := by
  let st := (Reads.atCut r v (j + 1)).node.fg
  have hr := (AC.nodeChain_iff.mp (nodeChain_atCut r v (j + 1))).1
  have hinj := (Store.accepted_tree _ _ _ _ hr).2.1.1
  have hsub := (tally_frame_retained r.2 hv v j hjl q hq).2
  have hroot : Set.InjOn (fun X : Beacon _ => X.root) q.frame.tree := by
    intro X hX Y hY hXY
    obtain ⟨X₀, hX₀, rfl⟩ := hsub hX
    obtain ⟨Y₀, hY₀, rfl⟩ := hsub hY
    rw [hinj hX₀ hY₀ hXY]
  have hb' : b ∈ st.tree := fg_blocks_mono hv v (by omega : k ≤ j + 1) hb
  have hAnc {C : Beacon (Fintype.card V)} (hC : C ∈ q.frame.tree)
      (hp : Extends q.frame ⟨C.root, .pending⟩ ⟨b.root, .pending⟩) :
      ∃ C₀ ∈ (Reads.atCut r v k).node.fg.tree, eraseBlock C₀ = C ∧ C.slot ≤ b.slot := by
    obtain ⟨D, hD, hDr, hCD⟩ := anc_of_extends hroot hC hp
    obtain ⟨C₀, hC₀, rfl⟩ := hsub hC
    obtain ⟨D₀, hD₀, rfl⟩ := hsub hD
    have hCD' := hCD.mono hsub
    let Φ : Frame (Fintype.card V) := ⟨st.tree, st.F, ∅⟩
    have he : (eraseFrame Φ).Anc (eraseBlock C₀) (eraseBlock D₀) := hCD'
    obtain ⟨Y, hY, heY, hCY⟩ := anc_of_anc_erase (Φ := Φ) hinj hC₀ he
    have hYb : Y = b := hinj hY hb' ((root_of_erase heY).trans hDr)
    have hCb : st.Anc C₀ b := hYb ▸ hCY
    obtain ⟨Z, hZ, hZr, hle⟩ := slot_le_of_extends hroot hp hC rfl
    obtain ⟨Z₀, hZ₀, rfl⟩ := hsub hZ
    have hZb : Z₀ = b := hinj hZ₀ hb' hZr
    exact ⟨C₀, anc_stored hv v (by omega : k ≤ j + 1) hb hCb, rfl, hZb ▸ hle⟩
  rcases hpath.cases_head with he | ⟨x, ⟨D, hD, hDr, he | ⟨hx, C, hC, hCr, hbind⟩⟩, htail⟩
  · cases (congrArg Node.status he)
  · cases he.1
  have hDB := hroot hD hB hDr
  subst D
  have hxC : x = ⟨C.root, .pending⟩ := by cases x; exact (Node.mk.injEq ..).mpr ⟨hCr.symm, hx⟩
  obtain ⟨C₀, hC₀, rfl, hCs⟩ := hAnc hC (hxC ▸ htail)
  obtain ⟨B₀, hB₀, rfl⟩ := hsub hB
  have hp : C₀.parent = some B₀.root := hbind.1
  have hf : C₀.acPayload.parentPayload = some B₀.acPayload.bid.digest := hbind.2.2
  have hB₀k : B₀ ∈ (Reads.atCut r v k).node.fg.tree := by
    have hreach := (AC.nodeChain_iff.mp (nodeChain_atCut r v k)).1
    rcases (Store.accepted_tree _ _ _ _ hreach).2.2.2 _ hC₀ |>.cases_tail with hgen | ⟨P, -, hP⟩
    · rw [hgen] at hp
      cases hp
    · have hPr := Option.some.inj (hP.2.2.symm.trans hp)
      have hP' : P ∈ st.tree := fg_blocks_mono hv v (by omega : k ≤ j + 1) hP.1
      exact (hinj hP' hB₀ hPr) ▸ hP.1
  have hrdy := full_parent_ready (C := B₀) hv (by omega) hC₀ hp hB₀k hf
  obtain ⟨P, hP, hPb, hObs⟩ := hrdy
  exact ⟨hbind.2.1.trans_le hCs, ⟨B₀, hB₀k, rfl⟩, P, hP, hPb, hObs⟩

/-- The recorded cast uses its ballot's slot, and its freeze is before its sampling deadline. -/
theorem cast_times (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) (ha1 : 0 < a.slot) :
    let sp := params (Reads.atCut r v j)
    sp.slot q.time = a.slot ∧
    freeze sp (sp.slot q.time) = 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC ∧
    freeze sp (sp.slot q.time) < sp.ts (sp.slot q.time) + sp.Δ := by
  obtain ⟨_, _, hs, _, _⟩ := walkInput_of_head_cast r hv hq ha
  intro sp
  refine ⟨hs.symm, ?_⟩
  have hsub : ((a.slot - 1 : Nat) : Time) = (a.slot : Time) - 1 := by
    change ((a.slot - 1 : Nat) : Int) = (a.slot : Int) - 1
    omega
  rw [← hs]
  change 4 * r.1.ΔAC * ((a.slot : Time) - 1) + 3 * r.1.ΔAC = _ ∧
    4 * r.1.ΔAC * ((a.slot : Time) - 1) + 3 * r.1.ΔAC <
      4 * r.1.ΔAC * a.slot + r.1.ΔAC
  rw [hsub, mul_sub, mul_one]
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  constructor <;> linarith

/-- The retained binding envelope and sample of a strict FULL ancestor are stamped no later
than the early cut holding the candidate. -/
theorem full_line_observations (hv : (epbsSystem ep V).Valid r)
    {v : V} {j k : Nat} (hjl : j < r.2.events.length) (hkj : k ≤ j)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {b : Beacon (Fintype.card V)} (hb : b ∈ (Reads.atCut r v k).node.fg.tree)
    {A : State (Fintype.card V)}
    (hEnv : ∀ x ∈ (Reads.atCut r v j).node.ac.envelopes, x ∈ A.envelopes)
    (hObs : ∀ x ∈ (Reads.atCut r v j).node.ac.observations, x ∈ A.observations)
    {B : Beacon (Fintype.card V)} (hB : B ∈ q.frame.tree)
    (hpath : Extends q.frame ⟨B.root, .full⟩ ⟨b.root, .pending⟩) :
    B.slot < b.slot ∧ (∃ B₀ ∈ (Reads.atCut r v k).node.fg.tree, eraseBlock B₀ = B) ∧
      ∃ (P : Envelope (Fintype.card V)) (u τ : Time), P.Binds B id ∧
      (P, u) ∈ A.envelopes ∧ u ≤ r.2.cutTime k ∧
      (⟨P.slot, P.root, P.payload⟩, τ) ∈ A.observations ∧ τ ≤ r.2.cutTime k := by
  have hkl := hkj.trans hjl.le
  obtain ⟨hbs, hB₀, P, ⟨u, hu⟩, hbP, τ, hτ⟩ := full_line_at_early_cut hv hjl hkj hq hb hB hpath
  obtain ⟨m, hm, hmu, -⟩ := envelope_receipt_cut r.2 hv v hkl hu
  have hu' := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono m k hm hkl
  change r.2.cutTime m ≤ r.2.cutTime k at hu'
  rw [hmu] at hu'
  exact ⟨hbs, hB₀, P, u, τ, hbP, hEnv _ (envelope_mono r.2 hv v hkj hjl.le hu), hu',
    hObs _ (samples_mono r.2 v hkj hτ), sample_time_le_cut r.2 hv v hkl hτ⟩

/-- **FULL ancestors of an earlier honest held block are ready at a later cast.** Relay the
block to the reader by freeze; accepting its ancestry supplies the samples, which the cast's
input retains. This is the `ready` test of `tryHead` at the candidate's PENDING node. -/
theorem cast_full_line_ready_of_relay (hv : (epbsSystem ep V).Valid r)
    {g z : Time} (hnet : NetService r g z) {b : Beacon (Fintype.card V)}
    {v : V} {j : Nat} (hvh : r.2.point.HonestAt v (evtTime r j)) (hjz : evtTime r j ≤ z)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat)) {l : Nat} (hl : l < a.slot)
    (hx : ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
      b ∈ (Reads.atCut r x i).node.fg.tree ∧ r.2.cutTime i ≤ 4 * r.1.ΔAC * l + r.1.ΔAC)
    (hFb : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F b)
    {A : State (Fintype.card V)}
    (hEnv : ∀ x ∈ (Reads.atCut r v j).node.ac.envelopes, x ∈ A.envelopes)
    (hObs : ∀ x ∈ (Reads.atCut r v j).node.ac.observations, x ∈ A.observations) :
    let sp := params (Reads.atCut r v j)
    ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ ⟨b.root, .pending⟩ →
      ReadyPayload B A.holds (fun P => ∃ τ < sp.ts (sp.slot q.time) + sp.Δ,
        (⟨P.slot, P.root, P.payload⟩, τ) ∈ A.observations) id := by
  intro sp B hB hpath
  obtain ⟨-, hfreeze, hdl⟩ := cast_times hv hq ha (by omega)
  have hjl := (head_cast_sends hv hq ha).1.2.1
  obtain ⟨k, hkj, hb, hkt⟩ := line_stored_before_cast_freeze hv hnet hvh hjz hq ha hg hl hx hFb
  obtain ⟨-, -, P, u, τ, hP, hu, -, hτ, hτle⟩ :=
    full_line_observations hv hjl hkj hq hb hEnv hObs hB hpath
  exact ⟨P, ⟨u, hu⟩, hP, τ, hτle.trans_lt ((hkt.trans_eq hfreeze.symm).trans hdl), hτ⟩

/-- **FULL ancestors in a regular reader's own frame are ready.** A FULL node strictly
below a PENDING node must have a stored child binding it FULL. The cut already has the
envelope and sample required to admit that child. -/
theorem regular_full_line_ready (hv : (epbsSystem ep V).Valid r) {v : V} {k : Nat}
    (hk : k ≤ r.2.events.length) (b : Beacon (Fintype.card V)) :
    let L := Reads.atCut r v k
    let Ψ := Goldilocks.Node.frame L.node
    ∀ C ∈ Ψ.tree, Extends Ψ ⟨C.root, .full⟩ ⟨b.root, .pending⟩ →
      ReadyPayload C L.node.ac.holds L.node.ac.sampled id := by
  intro L Ψ C hC hpath
  rcases hpath.cases_head with he | ⟨_, ⟨D, hD, hDr, he | ⟨-, E, hE, -, hbind⟩⟩, -⟩
  · cases (congrArg Node.status he)
  · cases he.1
  have hr := (AC.nodeChain_iff.mp (nodeChain_atCut r v k)).1
  have hDC := (Store.accepted_tree _ _ _ _ hr).2.1.1 hD.1 hC.1 hDr
  subst D
  exact full_parent_ready (C := C) hv hk hE.1 hbind.1 hC.1 hbind.2.2

end Consensus.EpbsGoldilocks

end
