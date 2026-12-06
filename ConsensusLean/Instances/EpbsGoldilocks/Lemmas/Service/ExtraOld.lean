module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.NoEarlyCopyRun
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WalkStable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Finality
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Service
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Invariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # The caster's extra old blocks above the proposer's floor

At an honest deadline cast `q` of the slot `k + 1` of an honest proposal `B`, a block `X` of a slot
`≤ k` in the caster's frame, outside the proposer's frame and above the proposer's finalized block
(or the caster's finalized block is in the proposer's frame, so `X` is above it), was stamped by the
caster no earlier than the freeze of slot `k + 1`: an earlier acceptance is relayed to the proposer
before its slot-start read (NetService, from Healthy), and an accepted block above the proposer's
finalized block is in its frame (`extraOld_entry_late`). Nor does such a block have a slot-`(k + 1)`
descendant in the caster's frame: the only such block is `B`, whose parent is in the proposer's
frame (`extraOld_late`). -/

namespace Consensus.EpbsGoldilocks

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- A block of a node's store equals its erasure: the store holds the retained AC headers. -/
private theorem erase_of_tree {y : V} {i : Nat} {X : Beacon (Fintype.card V)}
    (hX : X ∈ (Reads.atCut r y i).node.fg.tree) : eraseBlock X = X := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ((Family.store_header_retained r y i X).mp hX)
  have h := ((Family.headers_iff _).mp (Family.headers_atCut r y i) e he).2.1
  obtain ⟨⟨_, _, _, _, _, _, ⟨_, _, _, ev⟩⟩, _⟩ := e
  change ev = [] at h
  subst h
  rfl

/-- The store of a node honest at `t`, at a cut whose earlier events are at most `t`, holds
honest blocks. -/
private theorem tree_honest {y : V} {i : Nat} {t : Time} (hi : i ≤ r.2.events.length)
    (ht0 : 0 ≤ t) (hle : ∀ k < i, evtTime r k ≤ t) (hy : r.2.point.HonestAt y t) :
    (Reads.atCut r y i).node.fg.tree ⊆ HonestBlocks r :=
  fun _ hX => ⟨y, i, t, hi, ht0, hle, hy, hX⟩

/-- Honest blocks are determined by their roots. -/
private theorem honest_root_inj (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) :
    Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) := by
  intro X hX Y hY h
  obtain ⟨y, i, -, -, -, -, -, hXt⟩ := hX
  obtain ⟨w, l, -, -, -, -, -, hYt⟩ := hY
  exact (heldBlocks_coherent hv hnc).1 (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨y, i, hXt⟩)
    (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, l, hYt⟩) h

omit [DecidableEq V] in
/-- An ancestor of a store block, inside the store, is a store block. -/
private theorem mem_of_anc {S : Set (Beacon (Fintype.card V))} {X Y : Beacon (Fintype.card V)}
    (h : Goldilocks.Anc S X Y) (hY : Y ∈ S) : X ∈ S := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨Z, hXZ, -⟩
  · exact hY
  · exact hXZ.1

/-- A stamp is at least `c` when every matching entry is. -/
private theorem le_stamp {α : Type} (P : α → Prop) (c : Time) :
    ∀ (es : List (α × Time)) (u : Goldilocks.AC.ETime), Goldilocks.AC.ETime.of c ≤ u →
      (∀ e ∈ es, P e.1 → c ≤ e.2) →
      Goldilocks.AC.ETime.of c ≤ (by classical exact es.foldl (fun u e =>
        if P e.1 then min u (Goldilocks.AC.ETime.of e.2) else u) u) := by
  classical
  intro es
  induction es with
  | nil => intro u hu _; exact hu
  | cons e es ih =>
    intro u hu hes
    refine ih _ ?_ fun e' he' => hes e' (List.mem_cons_of_mem _ he')
    dsimp only
    split
    · rename_i hp
      exact le_min hu
        (WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (hes e List.mem_cons_self hp)))
    · exact hu

/-- The proposer's slot-start frame is the erased frame of its store at the proposal's cut. -/
private theorem proposer_frame {i k : Nat} {B : Beacon (Fintype.card V)} (hk : B.slot = k + 1)
    (hB : Proposed ep r i B) {p : Tally (Fintype.card V)}
    (hp : p ∈ Reads.talliesAt r (r.2.key B.proposer) i) (hpk : p.kind = .proposer) :
    p.frame = eraseFrame (Reads.atCut r (r.2.key B.proposer) i).node.fg.toFrame ∧
      B.parent = some (AC.walk (Family.params (proposalRead ep r i (r.2.key B.proposer)
        (4 * r.1.ΔAC * (k + 1 : Nat))))
        (eraseState (proposalRead ep r i (r.2.key B.proposer)
          (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame (4 * r.1.ΔAC * (k + 1 : Nat))
          true).2.2.head.root := by
  obtain ⟨-, hfr, -, -, hpar, -⟩ := proposed_read_walk r hk hB hp hpk
  have hfg := proposalRead_fg_eq_atCut r (r.2.key B.proposer) i k
  refine ⟨?_, ?_⟩
  · rw [hfr]
    change eraseFrame (proposalRead ep r i (r.2.key B.proposer)
      (slotStart r (k + 1))).node.fg.toFrame = _
    rw [hfg]
  · rw [hpar, hfr]

/-- The guard on the caster's extra blocks gives ancestry from the proposer's finalized block
among the honest blocks: directly when the caster's finalized block is outside the proposer's
frame, and through the caster's finalized block when it is inside. -/
private theorem guard_anc {p q : Tally (Fintype.card V)} {X : Beacon (Fintype.card V)}
    (hX : X ∈ q.frame.tree) (hQsub : q.frame.tree ⊆ HonestBlocks r)
    (hqF : ∀ Z ∈ q.frame.tree, Goldilocks.Anc (HonestBlocks r) q.frame.F Z)
    (hpT : ∀ Z ∈ p.frame.tree, Goldilocks.Anc (HonestBlocks r) p.frame.F Z)
    (hFX : q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F X) :
    Goldilocks.Anc (HonestBlocks r) p.frame.F X := by
  by_cases hm : q.frame.F ∈ p.frame.tree
  · exact (hpT _ hm).trans (hqF X hX)
  · exact Goldilocks.Anc.mono hQsub (hFX hm)

/-- Every block of an honest cast's frame is above the frame's finalized block among the
honest blocks. -/
private theorem cast_frame_anc (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h)
    (hsub : (Reads.atCut r y (j + 1)).node.fg.tree ⊆ HonestBlocks r) :
    ∀ Z ∈ q.frame.tree, Goldilocks.Anc (HonestBlocks r) q.frame.F Z := by
  obtain ⟨-, -, -, hfa⟩ := Family.mem_talliesAt hv hq hh
  obtain ⟨st, hqf, hstsub, -, -, hstreach⟩ := Family.frameAbove_iff.mp hfa
  have hstr := hstreach _ (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).1
  have hSF : st.F ∈ st.tree := (Goldilocks.Store.cache_invariants _ _ _ st hstr).1
  intro Z hZ
  rw [hqf] at hZ ⊢
  obtain ⟨Z0, ⟨hZ0, hZa⟩, hZe⟩ := hZ
  have hZZ : Z = Z0 := hZe.symm.trans (erase_of_tree (hstsub Z0 hZ0))
  subst hZZ
  exact (congrArg (fun B => Goldilocks.Anc (HonestBlocks r) B Z)
    (erase_of_tree (hstsub _ hSF))).mpr (Goldilocks.Anc.mono (fun _ h => hsub (hstsub _ h)) hZa)

/-- **The caster stamped an extra old block above the proposer's floor no earlier than the
freeze.** Every entry of the caster's AC block list after the cast with `X`'s root is at the
freeze of slot `k + 1` or later. -/
theorem extraOld_entry_late {g : Time} (hH : HealthyRun r g) {i k : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hk : B.slot = k + 1)
    (hgB : max g 0 + 4 * r.1.ΔAC ≤ slotStart r B.slot)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key B.proposer) i)
    (hpk : p.kind = .proposer)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hh : q.emittedHead = some h)
    (hy : r.2.point.HonestAt y q.time)
    {X : Beacon (Fintype.card V)} (hX : X ∈ q.frame.tree) (hXp : X ∉ p.frame.tree)
    (hFX : q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F X) :
    ∀ e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks, e.1.root = X.root →
      Goldilocks.AC.freeze (Family.params (Reads.atCut r y j)) (k + 1) ≤ e.2 := by
  classical
  intro e he hroot
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  obtain ⟨hclean, ⟨avail, hadm⟩, hHl⟩ := hH
  have hv := hclean.1
  have hnc := hclean.2
  have hinj := honest_root_inj hclean.1 hclean.2
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hfz : Goldilocks.AC.freeze (Family.params (Reads.atCut r y j)) (k + 1) =
      4 * r.1.ΔAC * (k : Int) + 3 * r.1.ΔAC := by
    have hd : (Family.params (Reads.atCut r y j)).Δ = r.1.ΔAC := rfl
    simp only [Goldilocks.AC.freeze, Goldilocks.AC.ACParams.ts, hd]
    push_cast
    ring
  set v := r.2.key B.proposer with hvdef
  set fg := (Reads.atCut r v i).node.fg with hfgdef
  obtain ⟨hpf, -⟩ := proposer_frame hk hB.1 hp hpk
  have hev := hB.1.1
  have hti : evtTime r i = 4 * r.1.ΔAC * (B.slot : Int) := evtTime_of_getElem hev
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hvh : r.2.point.HonestAt v (evtTime r i) := honestAt_of_le (by
    rw [hti]; change _ ≤ 4 * r.1.ΔAC * (B.slot : Int) + r.1.ΔAC; linarith) hB.2
  obtain ⟨ev, hevj, hevt⟩ := cast_event r hv hq hh
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hevj).1
  have htq : evtTime r j = q.time := (evtTime_of_getElem hevj).trans hevt
  have hq0 : 0 ≤ q.time := htq ▸ evtTime_nonneg hv j
  have hQsub : q.frame.tree ⊆ HonestBlocks r := by
    intro Z hZ
    obtain ⟨Z0, hZ0, rfl⟩ := (tally_frame_retained r.2 hv y j hjl q hq).2 hZ
    rw [erase_of_tree hZ0]
    exact tree_honest (by omega) hq0 (fun k' hk' => htq ▸ evtTime_mono hv (by omega) hjl) hy hZ0
  have hPsub : fg.tree ⊆ HonestBlocks r :=
    tree_honest hil.le (evtTime_nonneg hv i) (fun k' hk' => evtTime_mono hv hk'.le hil) hvh
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)).1
  have hFtree : fg.F ∈ fg.tree := (Goldilocks.Store.cache_invariants _ _ _ fg hr).1
  have hpF : p.frame.F = fg.F := by
    rw [hpf]; exact erase_of_tree hFtree
  have hpT : ∀ Z ∈ p.frame.tree, Goldilocks.Anc (HonestBlocks r) p.frame.F Z := by
    intro Z hZ
    rw [hpF]
    rw [hpf] at hZ
    obtain ⟨Z0, ⟨hZ0, hZa⟩, hZe⟩ := hZ
    have hZZ : Z = Z0 := hZe.symm.trans (erase_of_tree hZ0)
    subst hZZ
    exact Goldilocks.Anc.mono hPsub hZa
  have hCsub : (Reads.atCut r y (j + 1)).node.fg.tree ⊆ HonestBlocks r :=
    tree_honest (by omega) hq0 (fun k' hk' => htq ▸ evtTime_mono hv (by omega) hjl) hy
  have hAncH : Goldilocks.Anc (HonestBlocks r) fg.F X :=
    hpF ▸ guard_anc hX hQsub (cast_frame_anc hv hq hh hCsub) hpT hFX
  have hin : X ∈ fg.tree → False := fun hXf => by
    have hanc : fg.Anc fg.F X := reachable_anc_of_honest_anc hinj hr hPsub hAncH hXf
    apply hXp
    rw [hpf]
    exact ⟨X, ⟨hXf, hanc⟩, erase_of_tree hXf⟩
  have hXh : X ∈ HonestBlocks r := hQsub hX
  rcases block_entry_inserted r hv y (j + 1) e he with h0 | ⟨k', hk', hte, D, hDe, hacc⟩
  · -- the genesis entry: `X` is the genesis block, which the proposer's store keeps
    change e ∈ [((Family.params (Reads.atCut r y 0)).toParams.genesisBlock
      (epbsAC (Family.params (Reads.atCut r y 0))).genesisPayload, (0 : Time))] at h0
    obtain rfl := List.mem_singleton.mp h0
    set G := (Family.params (Reads.atCut r y 0)).toParams.genesisBlock
      (epbsAC (Family.params (Reads.atCut r y 0))).genesisPayload
    have hG0 : (Reads.atCut r v 0).node.fg.blocks G.root = some G := by
      change (if G.root = _ then some _ else none) = some G
      exact ite_eq_left_of_eq_true _ _ (eq_true rfl)
    have hGi : G ∈ fg.tree := Family.fg_blocks_mono hv v (Nat.zero_le i) hG0
    exact hin (hinj hXh (hPsub hGi) hroot.symm ▸ hGi)
  · have hD := Family.accept_tree hv hacc
    have hDh : D ∈ HonestBlocks r := tree_honest (by omega) hq0
      (fun k'' hk'' => htq ▸ evtTime_mono hv (by omega) hjl) hy hD
    have hDX : D = X := hinj hDh hXh (by change D.root = X.root; rw [← hroot, ← hDe]; rfl)
    subst hDX
    have hτ0 : 0 ≤ e.2 := hte ▸ evtTime_nonneg hv k'
    have hdl : deadline r v i (max (evtTime r k') g) r.1.ΔAC ≤ evtTime r i := by
      rw [deadline_eq_of_healthy hv hHl v i (max_le (le_max_right _ _)
        ((hte ▸ hτ0).trans (le_max_left _ _))) _]
      have hg := (le_max_left g 0).trans (le_trans (le_add_of_nonneg_right (by linarith)) hgB)
      change max g 0 + 4 * r.1.ΔAC ≤ 4 * r.1.ΔAC * (B.slot : Int) at hgB
      rw [hti, hk]
      rw [hk] at hgB
      push_cast at hgB ⊢
      rw [hfz, hte] at hlt
      rcases le_total (evtTime r k') g with h1 | h1
      · rw [max_eq_right h1]; linarith [le_max_left g 0]
      · rw [max_eq_left h1]; linarith
    have hA := (proposal_own_accept hv hnc hB (by omega)).1
    have hcall : IsCall r v i := ⟨hil, fun hnil => by
      obtain ⟨-, e', he', -⟩ := hA
      rw [hnil] at he'
      cases he'⟩
    have hzh : evtTime r i ≤ r.2.horizon := by
      rw [evtTime_of_getElem hev]; exact (hv.in_horizon _ (List.mem_of_getElem? hev)).2
    obtain ⟨k'', hk''i, hacc', hlt'⟩ := netService_block_of_valid hv hnc hadm hHl hzh
      y k' D (honestAt_of_le (htq ▸ evtTime_mono hv (by omega) hjl) hy) (Or.inl hacc) v i hvh
      hcall le_rfl hdl hAncH
    have hdl' := (deadline_eq_of_healthy hv hHl v k'' (max_le (le_max_right _ _)
      ((hte ▸ hτ0).trans (le_max_left _ _))) r.1.ΔAC)
    have hk''lt : k'' < i := lt_of_evtTime_lt hv (lt_of_le_of_lt hk''i hil) (by
      rw [hdl'] at hlt'
      rw [deadline_eq_of_healthy hv hHl v i (max_le (le_max_right _ _)
        ((hte ▸ hτ0).trans (le_max_left _ _))) _] at hdl
      linarith)
    exact hin (store_tree_mono_le hk''lt hil.le (Family.accept_tree hv hacc'))

/-- **The caster's extra old blocks above the proposer's floor**, at an honest deadline cast of
the slot `k + 1` of an honest proposal: each was stamped no earlier than the freeze of slot
`k + 1` in every walk input whose block entries are entries of the caster's AC block list after
the cast (or their erasures), and has no slot-`(k + 1)` descendant in the caster's frame. -/
theorem extraOld_late {g : Time} (hH : HealthyRun r g) {i k : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hk : B.slot = k + 1)
    (hgB : max g 0 + 4 * r.1.ΔAC ≤ slotStart r B.slot)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key B.proposer) i)
    (hpk : p.kind = .proposer)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hh : q.emittedHead = some h)
    (ht : q.time = slotStart r B.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time) :
    let sp := Family.params (Reads.atCut r y j)
    ∀ X ∈ q.frame.tree, X.slot ≤ k → X ∉ p.frame.tree →
      (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F X) →
      (∀ A, WalkInput sp q false A →
        (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
          (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) →
        Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (k + 1)) ≤
          A.targetStamp ⟨X.root, .pending⟩) ∧
      ∀ C ∈ q.frame.tree, C.slot = k + 1 → ¬ q.frame.Anc X C := by
  classical
  intro sp X hX hXs hXp hFX
  have hcore := extraOld_entry_late hH hB hk hgB hp hpk hq hh hy hX hXp hFX
  refine ⟨fun A _ hA => ?_, fun C hC hCs hXC => ?_⟩
  · unfold State.targetStamp
    rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => by cases h))]
    unfold State.stamp
    refine le_stamp (fun B : Beacon (Fintype.card V) => B.root = X.root) _ A.blocks ⊤ le_top
      fun e he hroot => ?_
    rcases hA e he with h1 | h1
    · exact hcore e h1 hroot
    · exact hcore (eraseBlock e.1, e.2) h1 hroot
  · obtain ⟨hclean, -, -⟩ := hH
    have hv := hclean.1
    have hinj := honest_root_inj hclean.1 hclean.2
    set v := r.2.key B.proposer with hvdef
    set fg := (Reads.atCut r v i).node.fg with hfgdef
    obtain ⟨hpf, hpar⟩ := proposer_frame hk hB.1 hp hpk
    have hev := hB.1.1
    have hti : evtTime r i = 4 * r.1.ΔAC * (B.slot : Int) := evtTime_of_getElem hev
    have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
    have hvh : r.2.point.HonestAt v (evtTime r i) := honestAt_of_le (by
      rw [hti]; change _ ≤ 4 * r.1.ΔAC * (B.slot : Int) + r.1.ΔAC; linarith [r.1.ΔAC_pos])
      hB.2
    obtain ⟨ev, hevj, hevt⟩ := cast_event r hv hq hh
    have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hevj).1
    have htq : evtTime r j = q.time := (evtTime_of_getElem hevj).trans hevt
    have hq0 : 0 ≤ q.time := htq ▸ evtTime_nonneg hv j
    have hQtree : ∀ Z ∈ q.frame.tree, Z ∈ (Reads.atCut r y (j + 1)).node.fg.tree := by
      intro Z hZ
      obtain ⟨Z0, hZ0, rfl⟩ := (tally_frame_retained r.2 hv y j hjl q hq).2 hZ
      rw [erase_of_tree hZ0]
      exact hZ0
    have hQsub : q.frame.tree ⊆ HonestBlocks r := fun Z hZ =>
      tree_honest (by omega) hq0 (fun k' hk' => htq ▸ evtTime_mono hv (by omega) hjl) hy
        (hQtree Z hZ)
    have hPsub : fg.tree ⊆ HonestBlocks r :=
      tree_honest hil.le (evtTime_nonneg hv i) (fun k' hk' => evtTime_mono hv hk'.le hil) hvh
    have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)).1
    have hFtree : fg.F ∈ fg.tree := (Goldilocks.Store.cache_invariants _ _ _ fg hr).1
    have hpF : p.frame.F = fg.F := by
      rw [hpf]; exact erase_of_tree hFtree
    have hpFt : p.frame.F ∈ p.frame.tree := by
      rw [hpf]; exact ⟨fg.F, ⟨hFtree, .refl⟩, rfl⟩
    have hPtree : ∀ Z ∈ p.frame.tree, Z ∈ fg.tree ∧ fg.Anc fg.F Z := by
      intro Z hZ
      rw [hpf] at hZ
      obtain ⟨Z0, ⟨hZ0, hZa⟩, hZe⟩ := hZ
      have hZZ : Z = Z0 := hZe.symm.trans (erase_of_tree hZ0)
      subst hZZ
      exact ⟨hZ0, hZa⟩
    -- the slot-`(k + 1)` block is `B`
    have hCB : C = B := by
      have he := slot_succ_tree_unique r hv hk hB.1 hq hh (ht ▸ hB.2) C hC hCs
      rwa [erase_of_tree (hQtree C hC)] at he
    subst hCB
    -- `X` is below `B`'s parent, which is the proposer's walk head
    rcases Relation.ReflTransGen.cases_tail hXC with hXB | ⟨Y, hXY, hYB⟩
    · rw [← hXB] at hXs; omega
    set W := AC.walk (Family.params (proposalRead ep r i v (4 * r.1.ΔAC * (k + 1 : Nat))))
        (eraseState (proposalRead ep r i v (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame
        (4 * r.1.ΔAC * (k + 1 : Nat)) true with hW
    have hR : W.2.2.head ∈ p.frame.tree :=
      AC.beacon_mem_of_F (sp := Family.params (proposalRead ep r i v
        (4 * r.1.ΔAC * (k + 1 : Nat)))) (Φ := p.frame) hpFt W.2.1
    obtain ⟨hRf, -⟩ := hPtree _ hR
    have hYR : Y = W.2.2.head := by
      refine hinj (hQsub hYB.1) (hPsub hRf) ?_
      have h1 := hYB.2.2
      rw [hpar] at h1
      exact (Option.some.inj h1).symm
    rw [hYR] at hXY
    have hXf : X ∈ fg.tree := mem_of_anc
      (reachable_anc_of_honest_anc hinj hr hPsub (Goldilocks.Anc.mono hQsub hXY) hRf) hRf
    have hpT : ∀ Z ∈ p.frame.tree, Goldilocks.Anc (HonestBlocks r) p.frame.F Z := by
      intro Z hZ
      rw [hpF]
      exact Goldilocks.Anc.mono hPsub (hPtree Z hZ).2
    have hCsub : (Reads.atCut r y (j + 1)).node.fg.tree ⊆ HonestBlocks r :=
      tree_honest (by omega) hq0 (fun k' hk' => htq ▸ evtTime_mono hv (by omega) hjl) hy
    have hanc : fg.Anc fg.F X := reachable_anc_of_honest_anc hinj hr hPsub
      (hpF ▸ guard_anc hX hQsub (cast_frame_anc hv hq hh hCsub) hpT hFX) hXf
    apply hXp
    rw [hpf]
    exact ⟨X, ⟨hXf, hanc⟩, erase_of_tree hXf⟩

end Consensus.EpbsGoldilocks

end
