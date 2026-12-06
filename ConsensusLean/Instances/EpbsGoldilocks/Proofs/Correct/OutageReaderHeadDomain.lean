module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderHeadWindow
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderAnchor
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.DomainLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusNoSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.FullDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadProtection
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredStatusDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadClock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadFrameProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.FullParentReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Run
import ConsensusLean.ProtocolBlocks.Lemmas.Outage.Window

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks ProtocolBlocks FGProjection.RunCuts

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- Every split below the source read is at least two slots behind the
recovered reader's clock. In particular there is no fresh FULL split on
that span, even when the read is later than the arming window. -/
theorem outage_reader_split_not_fresh {T b₀ b₁ t : Time} {x y : V}
    (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁)
    (hx : ReadyRead ep r x T) (ht : b₁ + 9 * r.1.ΔAC ≤ t) (hy : ReadyRead ep r y t) :
    let k := ((epbsSystem ep V).trace r).endCut t
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    ∀ C ∈ Φ.tree, ∀ st, Extends Φ ⟨C.root, st⟩ (confirmedRead r x T) →
      C.slot + 2 ≤ (Family.params L).slot L.time := by
  intro k L Φ C hC st hCa
  have hv := clean.1
  let j := ((epbsSystem ep V).trace r).endCut T
  let S := Reads.atCut r x j
  have hj := honestCut_endCut hv hx.1 hx.2.2.1
  have hk := honestCut_endCut hv hy.1 hy.2.2.1
  obtain ⟨_, _, hF, _⟩ := rawFrame_wellFormed r x j
  obtain ⟨B, hB, hBa⟩ := root_of_extends ⟨_, hF, rfl⟩
    (confirmedReadAtCut_record_or_floor r x j).1
  have hHon {v i} (hi : HonestCut r v i) {D : Beacon (Fintype.card V)}
      (hD : D ∈ (Goldilocks.Node.frame (Reads.atCut r v i).node).tree) : D ∈ HonestBlocks r :=
    (store_honest_erased hv hi hD.1).2 ▸ (store_honest_erased hv hi hD.1).1
  obtain ⟨F, _, hpath⟩ := runExtends_of_honestCut hv hk hCa
  obtain ⟨D, hD, hDa, hCD⟩ := slot_le_of_extends
    (Φ := ⟨HonestBlocks r, F, ∅⟩) (honestBlocks_root_inj clean) hpath (hHon hk hC) rfl
  obtain rfl : D = B := honestBlocks_root_inj clean hD (hHon hj hB) (hDa.trans hBa.symm)
  have hBs := frame_block_slot_le_clock hv hj.1 hB
  obtain ⟨_, hS₀, hSclock, _, _⟩ := Family.key_time_queuedHeads r hv x hj.1
  have hCT : 4 * r.1.ΔAC * (C.slot : Time) ≤ T := by
    have h := (ts_le_iff_le_slot (Family.params S) hS₀ (C.slot : Time)).mpr
      (by exact_mod_cast hCD.trans hBs)
    exact h.trans (hSclock.trans (cutTime_endCut_le hv hx.1))
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
  obtain ⟨s, hs, hgate, _, _, haw⟩ := outage_reader_window hout hn ht hy
  have hg : 4 * r.1.ΔAC * s + 6 * r.1.ΔAC ≤ t := hgate
  obtain ⟨i, _, _, hik, _, hev, _⟩ := regular_gate_logged hv s hg hy.2.1 hy.2.2.1 haw
  have hclock : 4 * r.1.ΔAC * s + 6 * r.1.ΔAC ≤ L.time := clock_ge_of_event hv hev rfl hik
  obtain ⟨hT, hlag, hstop, hbud⟩ := hout.1
  change T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ at hlag
  change b₁ ≤ b₀ + ((4 * ep.k - 5 : Nat) : Time) * r.1.ΔAC at hbud
  push_cast [Nat.cast_sub (show 5 ≤ 4 * ep.k by have := ep.two_le_k; omega)] at hlag hbud
  let sp := clock ep (Model.pubOf r.1) hn
  have hs' : (outageRestoredLabel sp b₁ : Int) ≤ (s : Int) := by exact_mod_cast hs
  have hrestore := (outageRestoredLabel_spec (sp := sp) hT hlag hstop hbud).1.trans
    (add_le_add_left ((ts_le_iff sp).mpr hs') sp.Δ)
  change b₁ ≤ 4 * r.1.ΔAC * (s : Time) + r.1.ΔAC at hrestore
  have hΔ := r.1.ΔAC_pos
  have hlag' : T + 3 * r.1.ΔAC ≤ b₀ := by
    linarith [show 0 ≤ (4 * (ep.k : Time)) * r.1.ΔAC by positivity]
  obtain ⟨_, hL₀, _, _, _⟩ := Family.key_time_queuedHeads r hv y hk.1
  have hts : (Family.params L).ts ((C.slot + 2 : Nat) : Int) ≤ L.time := by
    change 4 * r.1.ΔAC * ((C.slot + 2 : Nat) : Time) ≤ L.time
    push_cast
    linarith
  exact_mod_cast (ts_le_iff_le_slot (Family.params L) hL₀ _).mp hts

/-- Unlike `OutageLiveFastCompatible`, raw read anchor compatibility concerns
both fast and slow locks, including locks written after the reader's last gate. -/
def OutageReaderStoredLocks (r : (epbsSystem ep V).Run) (y : V) (t : Time) (a : Node) : Prop :=
  let k := ((epbsSystem ep V).trace r).endCut t
  let L := Reads.atCut r y k
  let Φ := Goldilocks.Node.frame L.node
  ∀ l ∈ L.node.ac.locks, (Family.params L).slot L.time ≤ l.expiry →
    (∃ B ∈ Φ.tree, B.root = l.target.root) → CompatibleNodes r a l.target

/-- The read uses the locks and frame at the end cut, not the gate's pre-state.
Only locks that have not expired and whose roots are still in that frame matter. -/
theorem outage_reader_anchor_of_read_locks {T t : Time} {x y : V}
    (clean : CleanRun r) (hy : ReadyRead ep r y t) :
    let k := ((epbsSystem ep V).trace r).endCut t
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    let a := confirmedRead r x T
    let an := AC.anchor (Family.params L) L.node.ac Φ L.time
    Extends Φ ⟨Φ.F.root, .pending⟩ a →
    OutageReaderStoredLocks r y t a →
    Extends Φ a an ∨ Extends Φ an a := by
  intro k L Φ a an hFa locks
  have hv := clean.1
  have hk := honestCut_endCut hv hy.1 hy.2.2.1
  obtain ⟨_, hR, hF, _⟩ := rawFrame_wellFormed r y k
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1
  have hsub := store_subset_honestBlocks hv hk.1 hk.2
  have erased {u : Node} (hu : ∃ B ∈ Φ.tree, B.root = u.root) :
      ∃ B ∈ (eraseFrame Φ).tree, B.root = u.root := by
    obtain ⟨B, hB, hBr⟩ := hu
    exact ⟨eraseBlock B, ⟨B, hB, rfl⟩, hBr⟩
  have ha := erased (root_of_extends ⟨Φ.F, hF, rfl⟩ hFa)
  refine gate_anchor_comparable_of_locks hR hFa fun l hl he hL => ?_
  have hL' := erased hL
  unfold OutageReaderStoredLocks at locks
  rcases locks l hl he hL with h | h
  · exact Or.inl (extends_raw_of_erase
      (frame_extends_of_runExtends (honestBlocks_root_inj clean) hr hsub ha hL' h))
  · exact Or.inr (extends_raw_of_erase
      (frame_extends_of_runExtends (honestBlocks_root_inj clean) hr hsub hL' ha h))

/-- A resolved source in the read frame needs support only at its terminal
beacon. Every interior status gets its binding child from the path itself. -/
theorem outage_reader_domain_of_read_line {T t : Time} {x y : V} :
    let k := ((epbsSystem ep V).trace r).endCut t
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    let a := confirmedRead r x T
    ∀ B ∈ Φ.viableTree Φ.tree, a.root = B.root →
      (a.status ≠ .pending → B ∈ Φ.viableHeads ∨
        ∃ C ∈ Φ.viableTree Φ.tree, ChildBinds B C a.status) →
      (∀ C ∈ Φ.tree, Extends Φ ⟨C.root, .full⟩ a →
        ReadyPayload C L.node.ac.holds L.node.ac.sampled id) →
      ∀ u, Extends Φ u a → AC.domain (Family.params L) L.node.ac Φ Φ.tree u := by
  intro k L Φ a B hB hroot htop hready
  obtain ⟨_, hR, _, _⟩ := rawFrame_wellFormed r y k
  exact AC.domain_on_line_tree (Φ := Φ) hR
    (fun _ h => Goldilocks.Anc.restrict .refl h.2) hB hroot hready htop

/-- A FULL node strictly below the source beacon has a FULL-binding child in
the read frame; admitting that child already made the parent's payload ready. -/
theorem outage_reader_full_ready_of_child {y : V} {k : Nat} {a : Node}
    {B : Beacon (Fintype.card V)} :
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    B ∈ Φ.tree → Extends Φ ⟨B.root, .full⟩ a → a.root ≠ B.root →
    ReadyPayload B L.node.ac.holds L.node.ac.sampled id := by
  intro L Φ hB hBa hne
  obtain ⟨_, hR, _, _⟩ := rawFrame_wellFormed r y k
  obtain ⟨st, C, hC, hbind, hs, _⟩ := extends_child hR hB hBa hne
  have hst : .full = st := hs.resolve_left (by decide)
  exact (run_fullParentsReady r.2 k y).ready_of_binding hB.1 hC.1 (hst.symm ▸ hbind)

/-- A protected node held above the floor is viable in the raw read frame.
The live-fast line is needed through the read cut, not only through its gate. -/
theorem outage_reader_viable_of_live_fast {T b₀ b₁ t : Time} {y : V} {p : Node}
    (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁) (hy : ReadyRead ep r y t) :
    let k := ((epbsSystem ep V).trace r).endCut t
    let Φ := Goldilocks.Node.frame (Reads.atCut r y k).node
    OutageLiveFastCompatible r p k → ∀ P ∈ Φ.tree, P.root = p.root →
      P ∈ Φ.viableTree Φ.tree := by
  intro k Φ live P hP hp
  have hi := honestCut_endCut clean.1 hy.1 hy.2.2.1
  obtain ⟨_, _, W, _, hW, hPW⟩ := outage_fg_viable_of_live_fast clean hout hi live
    hP.1 hp hP.1 hP.2 .refl
  exact ⟨hP, Goldilocks.Anc.restrict .refl hP.2, W, ⟨hW.1, hW.2.1⟩, hW,
    Goldilocks.Anc.restrict hP.2 (Goldilocks.Anc.mono (fun _ h => h.1) hPW)⟩

/-- A refined source can stop at its beacon or continue through a viable child
binding its status. The comparison with a pending row respects the child binding. -/
theorem outage_reader_terminal_support {T b₀ b₁ t : Time} {y : V} {a : Node}
    (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁) (hy : ReadyRead ep r y t) :
    let k := ((epbsSystem ep V).trace r).endCut t
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    OutageLiveFastCompatible r a k → ∀ B ∈ Φ.tree, B.root = a.root → a.status ≠ .pending →
      B ∈ Φ.viableHeads ∨ ∃ C ∈ Φ.viableTree Φ.tree, ChildBinds B C a.status := by
  intro k L Φ live B hB hBr hs
  let st := L.node.fg
  have hi := honestCut_endCut clean.1 hy.1 hy.2.2.1
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1
  have htrace := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r clean.1
  let H : Set (Fin (Fintype.card V)) := {i | r.2.point.HonestAt (r.2.key i) (r.2.cutTime k)}
  have hq : Hᶜ.ncard < (Family.params L).toParams.fg.q := by
    have he : Hᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt (r.2.cutTime k)) : Set V) := by
      ext i
      simp [H, EnvPoint.HonestAt]
    rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective, Set.ncard_coe_finset]
    · exact outage_fg_faults_lt hout (htrace.cutTime_mono 0 k (Nat.zero_le _) hi.1)
        (htrace.cutTime_le_horizon k hi.1)
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  have hcoh := heldBlocks_coherent clean.1 clean.2
  have hsub {Z} (hZ : Z ∈ st.tree) := honestBlocks_of_cut clean.1 hi hZ
  have ha : a = ⟨B.root, a.status⟩ := congrArg (fun root => Node.mk root a.status) hBr.symm
  have hrows : ∀ Y ∈ st.tree, ∀ row ∈ Y.fgPayload, row.val ∈ H → 0 < row.h →
      ∀ E ∈ st.tree, E.root = row.T → st.Anc E B ∨
        ∃ C ∈ st.tree, ChildBinds B C a.status ∧ st.Anc C E := by
    intro Y hY row hrow hon _ E hE he
    by_cases eq : E.root = B.root
    · have hEq := honestBlocks_root_inj clean (hsub hE) (hsub hB.1) eq
      exact Or.inl (hEq ▸ .refl)
    have hc := outage_held_row_pending_compatible clean hi.1 live hY hrow hon
    rw [← he] at hc
    rcases hc with h | h
    · exact Or.inr (outage_status_binding_child_of_runExtends clean hi hs
        hE rfl hB.1 eq (ha ▸ h))
    · obtain ⟨F, _, hpath⟩ := h
      obtain ⟨D, hD, hDr, hED⟩ := anc_of_extends
        (Φ := ⟨HonestBlocks r, F, ∅⟩) (honestBlocks_root_inj clean) (hsub hE) hpath
      have hEq := honestBlocks_root_inj clean hD (hsub hB.1) (hDr.trans hBr.symm)
      exact Or.inl (storeAnc_of_held_anc hcoh hr (fun _ hZ => honestBlocks_subset_held (hsub hZ))
        ((hEq ▸ hED).mono honestBlocks_subset_held) hB.1)
  rcases viable_or_child hr hq 0 hrows hB.1 (Goldilocks.Store.entry_input hr B.root).1 with
    hv | ⟨C, hC, hb, E, hE, hCE, _, hv, _⟩
  · exact Or.inl ⟨hB.1, hB.2, hv⟩
  · have hFC := hB.2.tail ⟨hB.1, hC, hb.1⟩
    exact Or.inr ⟨C, ⟨⟨hC, hFC⟩, Goldilocks.Anc.restrict .refl hFC, E,
      ⟨hE, hFC.trans hCE⟩, ⟨hE, hFC.trans hCE, hv⟩, Goldilocks.Anc.restrict hFC hCE⟩, hb⟩

/-- A strict protected continuation in the raw read frame supplies both the
terminal support and the payload readiness of every FULL node below the source. -/
theorem outage_reader_domain_of_viable_continuation {T t : Time} {x y : V} {p : Node} :
    let k := ((epbsSystem ep V).trace r).endCut t
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    let a := confirmedRead r x T
    ∀ B ∈ Φ.tree, B.root = a.root →
      (∃ P ∈ Φ.viableTree Φ.tree, P.root = p.root) →
      Extends Φ a p → a.root ≠ p.root →
      ∀ u, Extends Φ u a → AC.domain (Family.params L) L.node.ac Φ Φ.tree u := by
  intro k L Φ a B hB hBr hp hap hne
  obtain ⟨_, hR, _, _⟩ := rawFrame_wellFormed r y k
  obtain ⟨P, hP, hPr⟩ := hp
  have ha : a = ⟨B.root, a.status⟩ := congrArg (fun root => Node.mk root a.status) hBr.symm
  have hline := AC.viable_on_line (Φ := Φ) hR (fun _ h => Goldilocks.Anc.restrict .refl h.2)
    hP hPr.symm
  have hpend : Extends Φ ⟨B.root, .pending⟩ p := by
    by_cases hs : a.status = .pending
    · exact (ha.trans (congrArg (Node.mk B.root) hs)) ▸ hap
    · have hsplit : Extends Φ ⟨B.root, .pending⟩ a :=
        Relation.ReflTransGen.single ⟨B, hB, rfl, Or.inl ⟨rfl, hBr.symm, hs⟩⟩
      exact hsplit.trans hap
  have hready (C : Beacon (Fintype.card V)) (hC : C ∈ Φ.tree)
      (hCa : Extends Φ ⟨C.root, .full⟩ a) :
      ReadyPayload C L.node.ac.holds L.node.ac.sampled id := by
    by_cases h : a.root = C.root
    · exact outage_reader_full_ready_of_child hC (hCa.trans hap) (fun he => hne (h.trans he.symm))
    · exact outage_reader_full_ready_of_child hC hCa h
  refine outage_reader_domain_of_read_line B (hline B hB hpend) hBr.symm ?_ hready
  intro hs
  obtain ⟨st, C, hC, hbind, hst, hCp⟩ := extends_child hR hB (ha ▸ hap)
    (fun h => hne (hBr.symm.trans h.symm))
  exact Or.inr ⟨C, hline C hC hCp, (hst.resolve_left hs).symm ▸ hbind⟩

/-- At the source root, the live-fast line supplies viability. A refined terminal
status still needs a stopping head or a matching child; a terminal FULL with no
such child needs its own payload evidence. Interior FULL nodes use admission. -/
theorem outage_reader_domain_of_terminal {T b₀ b₁ t : Time} {x y : V}
    (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁) (hy : ReadyRead ep r y t) :
    let k := ((epbsSystem ep V).trace r).endCut t
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    let a := confirmedRead r x T
    OutageLiveFastCompatible r a k → ∀ B ∈ Φ.tree, B.root = a.root →
      (a.status ≠ .pending → B ∈ Φ.viableHeads ∨
        ∃ C ∈ Φ.viableTree Φ.tree, ChildBinds B C a.status) →
      (a.status = .full → ReadyPayload B L.node.ac.holds L.node.ac.sampled id) →
      ∀ u, Extends Φ u a → AC.domain (Family.params L) L.node.ac Φ Φ.tree u := by
  intro k L Φ a live B hB hBr htop hfull
  have hV := outage_reader_viable_of_live_fast clean hout hy live B hB hBr
  obtain ⟨_, hR, _, _⟩ := rawFrame_wellFormed r y k
  refine outage_reader_domain_of_read_line B hV hBr.symm htop fun C hC hCa => ?_
  by_cases hr : a.root = C.root
  · have he : C = B := hR hC hB (hr.symm.trans hBr.symm)
    subst C
    have ha : a = ⟨B.root, a.status⟩ := congrArg (fun root => Node.mk root a.status) hBr.symm
    exact hfull (status_eq_of_extends_same hR hB (by decide) (ha ▸ hCa)).symm
  · exact outage_reader_full_ready_of_child hC hCa hr

/-- Readiness established by service before the read survives to the end cut:
neither the envelope receipt nor the payload observation is lost. -/
theorem outage_reader_full_ready_of_cut (hv : (epbsSystem ep V).Valid r)
    {t : Time} {y : V} {i : Nat} {B : Beacon (Fintype.card V)}
    (hi : i ≤ r.2.events.length) (hit : r.2.cutTime i ≤ t)
    (ready : ReadyPayload B (Reads.atCut r y i).node.ac.holds
      (Reads.atCut r y i).node.ac.sampled id) :
    let L := Reads.atCut r y (((epbsSystem ep V).trace r).endCut t)
    ReadyPayload B L.node.ac.holds L.node.ac.sampled id := by
  intro L
  let k := ((epbsSystem ep V).trace r).endCut t
  have hik : i ≤ k := Nat.le_findGreatest (P := fun i => r.2.cutTime i ≤ t) hi hit
  obtain ⟨P, ⟨e, he⟩, hb, u, hu⟩ := ready
  exact ⟨P, ⟨e, envelope_mono r.2 hv y hik (Nat.findGreatest_le _) he⟩,
    hb, u, samples_mono r.2 y hik hu⟩

/-- At the original read, a terminal FULL source has a ready payload even if
the read stops at that beacon. This can supply the old envelope for relay. -/
theorem outage_source_full_ready {T : Time} {x : V} {B : Beacon (Fintype.card V)} :
    let k := ((epbsSystem ep V).trace r).endCut T
    let L := Reads.atCut r x k
    B ∈ (Goldilocks.Node.frame L.node).tree → confirmedRead r x T = ⟨B.root, .full⟩ →
      ReadyPayload B L.node.ac.holds L.node.ac.sampled id := by
  intro k L hB htip
  let Φ := Goldilocks.Node.frame L.node
  let H := AC.outputHead (Family.params L) L.node.ac Φ L.time
  classical
  have hext : Extends Φ ⟨B.root, .full⟩ H := by
    change AC.refinedTip (Family.params L) L.node.ac Φ L.time = _ at htip
    simp only [AC.refinedTip, Confirmation.deepest] at htip
    split at htip
    · rename_i hex
      exact htip ▸ hex.choose_spec.1.2.2
    · exact (Status.noConfusion (congrArg Node.status htip))
  obtain ⟨_, hR, _, _⟩ := rawFrame_wellFormed r x k
  rcases hext.cases_head with he | ⟨_, ⟨D, hD, hr, hsplit | ⟨_, C, hC, _, hbind⟩⟩, _⟩
  · have hs : H.status = .full := (congrArg Node.status he).symm
    obtain ⟨D, hD, hr, hdom⟩ := outputHead_full_in_domain _ _ _ _ hs
    have heq : D = B := hR hD.1 hB (hr.trans (congrArg Node.root he).symm)
    subst D
    exact ((hdom.resolve_left (by rw [hs]; decide)).1 hs)
  · cases hsplit.1
  · have heq : D = B := hR hD hB hr
    subst D
    exact (run_fullParentsReady r.2 k x).ready_of_binding hB.1 hC.1 hbind

/-- A FULL source read supplies an honest envelope admission by the source
time and payload availability at that time, even without an event at `T`. -/
theorem outage_source_full_envelope {avail : PayloadId → Time → Prop} {T : Time} {x : V}
    (hv : (epbsSystem ep V).Valid r) (adm : Admissible ep r avail) (hx : ReadyRead ep r x T)
    {B : Beacon (Fintype.card V)}
    (hB : B ∈ (Goldilocks.Node.frame (localAt ep r x T).node).tree)
    (hfull : confirmedRead r x T = ⟨B.root, .full⟩) :
    ∃ P j, P.Binds B id ∧ avail (payloadId B) T ∧ r.2.point.HonestAt x (evtTime r j) ∧
      SendOrAdmitAt r x j (.envelope P) ∧ 0 ≤ evtTime r j ∧ evtTime r j ≤ T := by
  let k := ((epbsSystem ep V).trace r).endCut T
  obtain ⟨P, held, binds, u, sample⟩ := outage_source_full_ready hB hfull
  obtain ⟨j, hj, hsend⟩ := Family.envelope_admitted hv x held
  have hk := honestCut_endCut hv hx.1 hx.2.2.1
  have hjk : j < k := hj
  have hjn := hjk.trans_le hk.1
  have htrace := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hjT := (htrace.cutTime_mono (j + 1) k hjk hk.1).trans (cutTime_endCut_le hv hx.1)
  have hj₀ := (hv.in_horizon _ (List.mem_of_getElem? (List.getElem?_eq_getElem hjn))).1
  rw [← Family.evtTime_of (List.getElem?_eq_getElem hjn)] at hj₀
  have hs : (payloadId B, u) ∈ (localAt ep r x T).node.ac.observations := by
    rw [payloadId_of_binds binds, envelopePayload_eq]
    exact sample
  have hc : 0 ≤ (epbsSystem ep V).cDur (epbsContract ep) r :=
    mul_nonneg (Int.natCast_nonneg _) r.1.ΔAC_pos.le
  have hr : HonestRead r x T := ⟨hx.1, hx.2.1, hx.2.2.1,
    fun τ hτ hτ' => hx.2.2.2 τ ((max_le hx.1 (by linarith)).trans hτ) hτ'⟩
  exact ⟨P, j, binds, read_sample_available hv adm hr hs,
    fun hf => hx.2.2.1 (r.2.faultyAt_mono hjT hf), hsend, hj₀, hjT⟩

open Classical in
/-- The first call of the recovered regular gate serves an old envelope even when the
gate does not consume it. Its earlier logged witness bounds the durable receipt stamp. -/
private theorem outage_envelope_before_gate (hv : (epbsSystem ep V).Valid r)
    {b₁ d : Time} (post : PostStopService r b₁) {x y : V} {i j : Nat}
    {P : Envelope (Fintype.card V)} {use : LogEntry (Family.params (Reads.atCut r y j))}
    (hx : r.2.point.HonestAt x (evtTime r i)) (source : SendOrAdmitAt r x i (.envelope P))
    (hy : r.2.point.HonestAt y (evtTime r j)) (huse : (eventLog r y j)[0]? = some use)
    (deadline_le : deadline r y j (max (evtTime r i) b₁) r.1.ΔAC ≤ d)
    (call : d ≤ evtTime r j) :
    ∃ u < d, (P, u) ∈ (Reads.atCut r y r.2.events.length).node.ac.envelopes := by
  obtain ⟨_, _, k, p, e, earlier, hlog, hw, htime, _⟩ :=
    post.message x i (.envelope P) hx source y j 0 hy
      (List.getElem?_eq_some_iff.mp huse).1 (deadline_le.trans call)
  have hkj : k < j := earlier.elim id fun h => (Nat.not_lt_zero p h.2).elim
  have hk : k < r.2.events.length := by
    by_contra! h
    simp [eventLog, List.getElem?_eq_none h] at hlog
  have he := List.mem_of_getElem? hlog
  have hheld : e.acPost.holds P := by
    rcases hw with ⟨_, ℓ, hcut, hcall⟩ | hheld | ⟨hf, _⟩
    · obtain ⟨self, hstep⟩ := eventLog_ac_step r hv he hcut
      rw [hcall] at hstep
      have h := congrArg Prod.fst hstep
      change (AC.tryHead _ (AC.optimistic _ (AC.receive _ (eraseState e.acPre) _ (.envelope P))
        (eraseFrame ℓ.frame) _) (eraseFrame ℓ.frame) _ self).1 = e.acPost at h
      rw [← h]
      change ∃ u, (P, u) ∈ _
      rw [tryHead_envelopes, optimistic_envelopes]
      simp only [AC.receive]
      split
      · assumption
      · exact ⟨evtTime r k, List.mem_cons_self⟩
    · exact hheld
    · exact hf.elim
  obtain ⟨u, hu⟩ := hheld
  have hmem := entry_envelopes_cut hv y he _ hu
  obtain ⟨k', hk', hstamp, _⟩ := envelope_receipt_cut r.2 hv y (Nat.succ_le_of_lt hk) hmem
  have hu' : u ≤ evtTime r k := by
    change r.2.cutTime k' = u at hstamp
    rw [← hstamp]
    exact ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      k' (k + 1) hk' (Nat.succ_le_of_lt hk)
  exact ⟨u, (hu'.trans_lt htime).trans_le ((Family.deadline_mono hv hkj.le _ _).trans deadline_le),
    envelope_mono r.2 hv y (Nat.succ_le_of_lt hk) le_rfl hmem⟩

/-- Source FULL evidence is relayed and sampled by the recovered reader before the
actual read cut. The frame at the service gate need not yet contain the source beacon. -/
theorem outage_reader_terminal_full_ready {avail : PayloadId → Time → Prop} {T b₀ b₁ t : Time}
    {x y : V} (clean : CleanRun r) (adm : Admissible ep r avail) (hout : OutagePolicy r T b₀ b₁)
    (post : PostStopService r b₁) (hx : ReadyRead ep r x T)
    (ht : b₁ + 9 * r.1.ΔAC ≤ t) (hy : ReadyRead ep r y t) :
    let L := localAt ep r y t
    ∀ B ∈ (Goldilocks.Node.frame L.node).tree, confirmedRead r x T = ⟨B.root, .full⟩ →
      ReadyPayload B L.node.ac.holds L.node.ac.sampled id := by
  intro L B hB hfull
  have hv := clean.1
  let j := ((epbsSystem ep V).trace r).endCut T
  let k := ((epbsSystem ep V).trace r).endCut t
  have hj := honestCut_endCut hv hx.1 hx.2.2.1
  have hk := honestCut_endCut hv hy.1 hy.2.2.1
  obtain ⟨_, _, hF, _⟩ := rawFrame_wellFormed r x j
  obtain ⟨D, hD, hDr⟩ := root_of_extends ⟨_, hF, rfl⟩
    (confirmedReadAtCut_record_or_floor r x j).1
  have hHon {v i} (hi : HonestCut r v i) {C : Beacon (Fintype.card V)}
      (hC : C ∈ (Goldilocks.Node.frame (Reads.atCut r v i).node).tree) : C ∈ HonestBlocks r :=
    (store_honest_erased hv hi hC.1).2 ▸ (store_honest_erased hv hi hC.1).1
  have hDB := honestBlocks_root_inj clean (hHon hj hD) (hHon hk hB)
    (hDr.trans (congrArg Node.root hfull))
  subst D
  obtain ⟨P, i, hb, hav, hxi, hsrc, _, hiT⟩ := outage_source_full_envelope hv adm hx hD hfull
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
  obtain ⟨s, hs, hgate, _, _, haw⟩ := outage_reader_window hout hn ht hy
  let a : Time := 4 * r.1.ΔAC * s
  let g : Time := a + 6 * r.1.ΔAC
  have hg : g ≤ t := hgate
  obtain ⟨q, use, _, _, hqg, htick, huse, _⟩ :=
    regular_gate_logged hv s hg hy.2.1 hy.2.2.1 haw
  let sp := clock ep (Model.pubOf r.1) hn
  have hs' : (outageRestoredLabel sp b₁ : Int) ≤ (s : Int) := by exact_mod_cast hs
  have hrestore : b₁ ≤ a + r.1.ΔAC :=
    (outage_restored_window hout hn).2.2.2.trans
      (add_le_add_left ((ts_le_iff sp).mpr hs') sp.Δ)
  have hΔ := r.1.ΔAC_pos
  obtain ⟨_, hlag, hstop, _⟩ := hout.1
  change T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ at hlag
  have hTb : T ≤ b₁ := (le_add_of_nonneg_right (by positivity)).trans (hlag.trans hstop)
  let w := a + r.1.ΔAC
  have haw' : a ≤ w := le_add_of_nonneg_right hΔ.le
  have hw : 0 ≤ w := (show 0 ≤ a by dsimp only [a]; positivity).trans haw'
  have hd := restored_regular_deadline hv htick (fun u hu hut => haw u hu (hut.trans hg))
    hrestore ((hiT.trans hTb).trans hrestore)
  have hwd : max T w + r.1.ΔAC = a + 2 * r.1.ΔAC := by
    rw [max_eq_right (show T ≤ w from hTb.trans hrestore)]
    change (a + r.1.ΔAC) + r.1.ΔAC = a + 2 * r.1.ΔAC
    linarith
  have hd' : deadline r y q (max (evtTime r i) b₁) r.1.ΔAC ≤ max T w + r.1.ΔAC := by
    rw [hwd]
    exact hd
  have hcall : max T w + r.1.ΔAC ≤ evtTime r q := by
    rw [hwd, hqg]
    change a + 2 * r.1.ΔAC ≤ a + 6 * r.1.ΔAC
    linarith
  have hqHon : r.2.point.HonestAt y (evtTime r q) :=
    fun hf => hy.2.2.1 (r.2.point.faultyAt_mono (hqg.le.trans hg) hf)
  obtain ⟨u, hult, hheld⟩ := outage_envelope_before_gate hv post hxi hsrc hqHon huse hd' hcall
  have hdt := hcall.trans (hqg.le.trans hg)
  obtain ⟨l, hl, hlt, hready⟩ := full_ready_cut_of_early_envelope adm.2.2.1 hb hav hw hheld hult
    (hdt.trans hy.2.1) (fun hf => hy.2.2.1 (r.2.point.faultyAt_mono hdt hf))
    (fun u hu hut => haw u (haw'.trans hu) (hut.trans hdt))
  exact outage_reader_full_ready_of_cut hv hl (hlt.le.trans hdt) hready

/-- Read-cut domain assembly from the joint induction's lines and post-stop service.
The raw anchor also needs compatibility for all stored locks, not just live fast locks. -/
theorem outage_reader_head_domain_of_read_cut {avail : PayloadId → Time → Prop} {T b₀ b₁ t : Time}
    {x y : V} (clean : CleanRun r) (adm : Admissible ep r avail) (hout : OutagePolicy r T b₀ b₁)
    (post : PostStopService r b₁) (hx : ReadyRead ep r x T)
    (ht : b₁ + 9 * r.1.ΔAC ≤ t) (hy : ReadyRead ep r y t) :
    let k := ((epbsSystem ep V).trace r).endCut t
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    let a := confirmedRead r x T
    let sp := Family.params L
    let s := sp.slot L.time
    let an := AC.anchor sp L.node.ac Φ L.time
    let hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨x⟩
    (∀ n ≤ r.2.events.length,
      OutageHolderLine (r := r) hn T b₀ b₁ a n ∧ OutageLiveFastCompatible r a n) →
    OutageReaderStoredLocks r y t a →
    Extends Φ ⟨Φ.F.root, .pending⟩ a →
    (Extends Φ a an ∨ Extends Φ an a) ∧
      (∀ u, Extends Φ an u → Extends Φ u a → AC.domain sp L.node.ac Φ Φ.tree u) ∧
      (∀ C ∈ Φ.tree, ∀ st, st ≠ .pending → Extends Φ an ⟨C.root, st⟩ →
        Extends Φ ⟨C.root, st⟩ a → C.slot < s ∧
          (s = C.slot + 1 → st = .full → FullHeld L.node.ac.holds id C)) := by
  intro k L Φ a sp s an hn lines locks hFa
  refine ⟨outage_reader_anchor_of_read_locks clean hy hFa locks, ?_, ?_⟩
  · intro u _ hua
    obtain ⟨_, _, hF, _⟩ := rawFrame_wellFormed r y k
    obtain ⟨B, hB, hBr⟩ := root_of_extends ⟨Φ.F, hF, rfl⟩ hFa
    have live := (lines k (Nat.findGreatest_le _)).2
    have htop := outage_reader_terminal_support clean hout hy live B hB hBr
    refine outage_reader_domain_of_terminal clean hout hy live B hB hBr htop ?_ u hua
    intro hs
    apply outage_reader_terminal_full_ready clean adm hout post hx ht hy B hB
    change a = ⟨B.root, .full⟩
    rw [hBr, ← hs]
  · intro C hC st _ _ hCa
    have hgap : C.slot + 2 ≤ s := outage_reader_split_not_fresh clean hout hx ht hy C hC st hCa
    exact ⟨by omega, fun he _ => False.elim (by omega)⟩

/-- The per-cut result of `outage_post_window_carry_and_lines` supplies both the
domain input and the stored-lock comparison at the honest reader's end cut. -/
theorem outage_reader_head_domain_of_post_window_lines {avail : PayloadId → Time → Prop}
    {T b₀ b₁ t : Time} {x y : V} (clean : CleanRun r) (adm : Admissible ep r avail)
    (hout : OutagePolicy r T b₀ b₁) (post : PostStopService r b₁) (hx : ReadyRead ep r x T)
    (ht : b₁ + 9 * r.1.ΔAC ≤ t) (hy : ReadyRead ep r y t) :
    let hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨x⟩
    let a := confirmedRead r x T
    (∀ n ≤ r.2.events.length,
      OutageHolderLine (r := r) hn T b₀ b₁ a n ∧ OutageLiveFastCompatible r a n ∧
      (∀ y, HonestCut r y n →
        let L := Reads.atCut r y n
        let Φ := Goldilocks.Node.frame L.node
        ∀ l ∈ L.node.ac.locks, (Family.params L).slot L.time ≤ l.expiry →
          (∃ B ∈ Φ.tree, B.root = l.target.root) → CompatibleNodes r a l.target)) →
    let k := ((epbsSystem ep V).trace r).endCut t
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    let sp := Family.params L
    let s := sp.slot L.time
    let an := AC.anchor sp L.node.ac Φ L.time
    Extends Φ ⟨Φ.F.root, .pending⟩ a →
    (Extends Φ a an ∨ Extends Φ an a) ∧
      (∀ u, Extends Φ an u → Extends Φ u a → AC.domain sp L.node.ac Φ Φ.tree u) ∧
      (∀ C ∈ Φ.tree, ∀ st, st ≠ .pending → Extends Φ an ⟨C.root, st⟩ →
        Extends Φ ⟨C.root, st⟩ a → C.slot < s ∧
          (s = C.slot + 1 → st = .full → FullHeld L.node.ac.holds id C)) := by
  intro hn a lines k L Φ sp s an hFa
  have hk : HonestCut r y k := honestCut_endCut clean.1 hy.1 hy.2.2.1
  exact outage_reader_head_domain_of_read_cut clean adm hout post hx ht hy
    (fun n hn' => ⟨(lines n hn').1, (lines n hn').2.1⟩) ((lines k hk.1).2.2 y hk) hFa

end Consensus.EpbsGoldilocks.Correct

end
