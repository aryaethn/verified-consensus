module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderHeadWindow
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderAnchor
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.DomainLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadProtection
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadClock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadFrameProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.FullParentReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.Outage.Window

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks ProtocolBlocks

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
      (hCa : Extends Φ ⟨C.root, .full⟩ a) : ReadyPayload C L.node.ac.holds L.node.ac.sampled id := by
    by_cases h : a.root = C.root
    · exact outage_reader_full_ready_of_child hC (hCa.trans hap) (fun he => hne (h.trans he.symm))
    · exact outage_reader_full_ready_of_child hC hCa h
  refine outage_reader_domain_of_read_line B (hline B hB hpend) hBr.symm ?_ hready
  intro hs
  obtain ⟨st, C, hC, hbind, hst, hCp⟩ := extends_child hR hB (ha ▸ hap)
    (fun h => hne (hBr.symm.trans h.symm))
  exact Or.inr ⟨C, hline C hC hCp, (hst.resolve_left hs).symm ▸ hbind⟩

/-- Readiness established by service before the read survives to the end cut:
neither the envelope receipt nor the payload observation is lost. -/
theorem outage_reader_full_ready_of_cut (hv : (epbsSystem ep V).Valid r)
    {t : Time} {y : V} {i : Nat} {B : Beacon (Fintype.card V)}
    (hi : i ≤ r.2.events.length) (hit : r.2.cutTime i ≤ t)
    (ready : ReadyPayload B (Reads.atCut r y i).node.ac.holds (Reads.atCut r y i).node.ac.sampled id) :
    let L := Reads.atCut r y (((epbsSystem ep V).trace r).endCut t)
    ReadyPayload B L.node.ac.holds L.node.ac.sampled id := by
  intro L
  let k := ((epbsSystem ep V).trace r).endCut t
  have hik : i ≤ k := Nat.le_findGreatest (P := fun i => r.2.cutTime i ≤ t) hi hit
  obtain ⟨P, ⟨e, he⟩, hb, u, hu⟩ := ready
  exact ⟨P, ⟨e, envelope_mono r.2 hv y hik (Nat.findGreatest_le _) he⟩,
    hb, u, samples_mono r.2 y hik hu⟩

end Consensus.EpbsGoldilocks.Correct

end
