module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadWildcardCover
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockWrite
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SlottedConfirmation
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadMajority
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StatusSelection
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadDomainProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadWindow
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability

/-! # The score margin for a same-slot FULL read -/

public section

namespace Consensus.EpbsGoldilocks

open Classical in
/-- A resolved supporter at the optimistic selection is still held and resolved above
the selection at a later honest cut, if the reader did not restart and the selection is
rooted in the later frame. The block and envelope receipts need not be served again. -/
theorem optimistic_supporter_atCut {ep : EpbsParams} {V : Type}
    [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {y : V} {j k : Nat} (hjk : j + 1 ≤ k) (hk : HonestCut r y k)
    (hno : ∀ i, j + 1 ≤ i → i < k → ∀ w, r.2.events[i]? ≠ some (.restart y w))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j) (hkind : q.kind = .optimistic)
    {x : Node} {a : HeadVote (Fintype.card V)} (ha : a ∈ q.heads.support)
    (he : Extends q.frame x a.target) :
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    (∃ X ∈ Φ.tree, X.root = x.root) →
    let W := L.node.ac.headView Φ q.slot ⊤
    a ∈ W.held ∧ a ∈ W.support ∧ Extends Φ x a.target := by
  intro L Φ hx W
  have hj : j < r.2.events.length := by have := hk.1; omega
  obtain ⟨-, -, hpool⟩ := AC.optTally_iff.mp (Family.optimistic_event hv y hq hkind)
  obtain ⟨u, hu, hs⟩ := hpool a ha
  have huk := Family.heads_persist hv y hjk hno _ hu
  have hpost := (honestCut_of_le hv hjk hk).2
  have hxe := runExtends_of_tally hv hj hpost hq he
  obtain ⟨⟨B, hB, hBr, hBs, hBp⟩, ⟨C, w, hC, hCr⟩, hfull⟩ :=
    (optReceipts_iff _ _ _).mp (optimistic_tally_receipts r hv hq) hkind a ha
  obtain ⟨Y, hY, rfl⟩ := (tally_frame_retained r.2 hv y j hj q hq).2 hB
  have htree : (Reads.atCut r y (j + 1)).node.fg.tree ⊆ L.node.fg.tree := by
    change (Reads.atCut r y (j + 1)).node.fg.tree ⊆ (Reads.atCut r y k).node.fg.tree
    have hkl := hk.1
    clear hk hx W huk hno
    induction k, hjk using Nat.le_induction with
    | base => exact fun _ h => h
    | succ i hi ih => exact fun _ h => store_tree_mono_atCut r y (by omega) (ih (by omega) h)
  have hYL := htree hY
  obtain ⟨X, ⟨hX, hFX⟩, hXr⟩ := hx
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1
  have hinj := (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.1.1
  have heL := extends_store_of_run_valid hv hnc hk hxe ⟨Y, hYL, hBr⟩
  have heX : Extends ⟨L.node.fg.tree, L.node.fg.F, ∅⟩ ⟨X.root, x.status⟩ a.target := by
    rw [hXr]
    exact heL
  obtain ⟨Z, hZ, hZr, hXZ⟩ := anc_of_extends hinj hX heX
  have hZY : Z = Y := hinj hZ hYL (hZr.trans hBr.symm)
  rw [hZY] at hXZ
  have hYΦ : Y ∈ Φ.tree := ⟨hYL, hFX.trans hXZ⟩
  refine ⟨mem_headView_top_held huk hs, ?_, ?_⟩
  · refine mem_headView_top_support.mpr ⟨⟨u, huk, hs⟩, ?_⟩
    unfold State.headStamp
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Y, hYΦ, hBr, hBs, hBp⟩)]
    have hblocks {E t} (h : (E, t) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) :
        (E, t) ∈ L.node.ac.blocks := Family.blocks_persist hv y hjk h
    have next (t : Time) : t < t + 1 := lt_add_of_pos_right _ zero_lt_one
    have hblock : State.stamp L.node.ac.blocks (fun B => B.root = a.target.root) < ⊤ := by
      rcases hC with h | h <;>
        exact (stamp_lt_of_entry (d := w + 1) (hblocks h) hCr (next w)).trans_le le_top
    unfold State.targetStamp
    split
    · rename_i hf
      obtain ⟨E, t, hE, D, z, hD, hDr, hED⟩ := hfull hf
      refine max_lt hblock ((stamp_lt_of_entry (d := t + 1)
        (envelope_mono r.2 hv y hjk hk.1 hE) ?_ (next t)).trans_le le_top)
      rcases hD with h | h
      · exact ⟨D, z, hblocks h, hDr, hED⟩
      · exact ⟨eraseBlock D, z, hblocks h, hDr, hED⟩
    · exact hblock
  · exact extends_raw_of_erase (runExtends_to_frame (L := L) hv hnc hr
      (store_subset_honestBlocks hv hk.1 hk.2) ⟨X, ⟨hX, hFX⟩, hXr⟩ ⟨Y, hYΦ, hBr⟩ hxe)

open Classical in
/-- A carried optimistic quorum gives the wildcard cover when the read scores that batch.
Only equivocators in the carried quorum have to be charged to the rival side. -/
private theorem readWildcardCover_of_carried_quorum {ep : EpbsParams} {V : Type}
    [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run} {y : V} {k : Nat} {x : Node}
    (K S : Finset (Fin (Fintype.card V))) (hOpt : 3 * K.card ≤ 4 * S.card) :
    let L := Reads.atCut r y k
    let sp := Family.params L
    let Φ := Goldilocks.Node.frame L.node
    let s := sp.slot L.time
    let W := if sp.ts s + 2 * sp.Δ ≤ L.time then L.node.ac.headView Φ s ⊤
      else AC.views sp L.node.ac Φ L.time true
    W.participants ⊆ K →
    2 * (S.filter fun v => 1 < (W.held.filter fun c => c.signer = v).card).card < K.card →
    (∀ v ∈ S, ∃ c ∈ W.held, c.signer = v ∧ c ∈ W.support ∧ Extends Φ x c.target) →
    ReadWildcardCover r y k x := by
  intro L sp Φ s W hSeats hFault hCarry
  let E := S.filter fun v => 1 < (W.held.filter fun c => c.signer = v).card
  have hMargin := optimistic_cover_margin S K E hOpt hFault
  have hPart := Finset.card_le_card hSeats
  rw [readWildcardCover_iff]
  refine ⟨S, E, (Nat.add_le_add_right hPart E.card).trans_lt hMargin, ?_, ?_⟩
  · intro v hv
    obtain ⟨c, hc, hcv, hsup, hext⟩ := hCarry v hv
    exact ⟨Finset.mem_image.mpr ⟨c, hc, hcv⟩, Or.inr ⟨c, hc, hcv, hsup, hext⟩⟩
  · intro v hv he
    exact Finset.mem_filter.mpr ⟨hv, he⟩

open Classical in
/-- The retained signers of an optimistic quorum give wildcard cover whenever the read
scores that batch. The run supplies committee membership and bounds equivocators by the
faulty seats at the read cut. -/
private theorem readWildcardCover_of_top_batch {ep : EpbsParams} {V : Type}
    [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) {y : V} {k s : Nat}
    (hk : k ≤ r.2.events.length) {x : Node} (S : Finset (Fin (Fintype.card V)))
    (hOpt : 3 * (r.2.sel (.c1 s)).card ≤ 4 * S.card)
    (hFault : 2 * ((r.2.sel (.c1 s)).filter fun v =>
      ¬ r.2.point.HonestAt (r.2.key v) (r.2.cutTime k)).card < (r.2.sel (.c1 s)).card) :
    let L := Reads.atCut r y k
    let sp := Family.params L
    let Φ := Goldilocks.Node.frame L.node
    let W := if sp.ts (sp.slot L.time) + 2 * sp.Δ ≤ L.time then
        L.node.ac.headView Φ (sp.slot L.time) ⊤ else AC.views sp L.node.ac Φ L.time true
    W = L.node.ac.headView Φ s ⊤ →
    (∀ v ∈ S, ∃ c ∈ W.held, c.signer = v ∧ c ∈ W.support ∧ Extends Φ x c.target) →
    ReadWildcardCover r y k x := by
  intro L sp Φ W hW hCarry
  refine readWildcardCover_of_carried_quorum (r.2.sel (.c1 s)) S hOpt ?_ ?_ hCarry
  · change W.participants ⊆ _
    rw [hW]
    intro v hvp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hvp
    obtain ⟨t, ht, hs⟩ := AC.mem_headView_held ha
    exact hs ▸ (Compat.seated_iff.mp (Compat.seated_atCut hv y k)).2 (a, t) ht
  · change 2 * (S.filter fun v => 1 < (W.held.filter fun c => c.signer = v).card).card < _
    rw [hW]
    refine (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_)).trans_lt hFault
    intro v hvE
    obtain ⟨hvS, hvE⟩ := Finset.mem_filter.mp hvE
    obtain ⟨a, ha, hav, -, -⟩ := hCarry v hvS
    rw [hW] at ha
    obtain ⟨t, ht, hs⟩ := AC.mem_headView_held ha
    have hseat := (Compat.seated_iff.mp (Compat.seated_atCut hv y k)).2 (a, t) ht
    refine Finset.mem_filter.mpr ⟨hav ▸ hs ▸ hseat, ?_⟩
    intro hh
    obtain ⟨j, -, hj⟩ := pool_ballot_emitted hv hk ht (hav ▸ hh)
    suffices h : (L.node.ac.headView Φ s ⊤).held.filter (fun c => c.signer = v) ⊆ {a} by
      have hCard := Finset.card_le_card h
      rw [Finset.card_singleton] at hCard
      omega
    intro b hb
    obtain ⟨hb, hbv⟩ := Finset.mem_filter.mp hb
    obtain ⟨u, hu, hbs⟩ := AC.mem_headView_held hb
    obtain ⟨j', -, hj'⟩ := pool_ballot_emitted hv hk hu (hbv ▸ hh)
    exact Finset.mem_singleton.mpr ((honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv))
      b a j' j hj' hj (hbv.trans hav.symm) (hbs.trans hs.symm))

open Classical in
/-- From the scoring cutoff of slot `m + 1` until the next cutoff, a carried quorum
of slot `m + 1` suffices for wildcard cover. The Sleepy fault bound applies through
the read because the next cutoff is also the slot's committee look-ahead. -/
theorem readWildcardCover_of_sleepy_quorum {ep : EpbsParams} {V : Type}
    [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run} (sleepy : SleepyRun r)
    {y : V} {k m : Nat} (hk : k ≤ r.2.events.length) {x : Node}
    (hne : (r.2.sel (.c1 (m + 1))).Nonempty)
    (hlo : 4 * r.1.ΔAC * (m + 1 : Nat) + 2 * r.1.ΔAC ≤ (Reads.atCut r y k).time)
    (hhi : r.2.cutTime k ≤ 4 * r.1.ΔAC * (m + 1 : Nat) + 6 * r.1.ΔAC)
    (hclockHi : (Reads.atCut r y k).time < 4 * r.1.ΔAC * (m + 1 : Nat) + 6 * r.1.ΔAC)
    (S : Finset (Fin (Fintype.card V)))
    (hOpt : 3 * (r.2.sel (.c1 (m + 1))).card ≤ 4 * S.card)
    (hCarry : let L := Reads.atCut r y k
      let Φ := Goldilocks.Node.frame L.node
      let W := L.node.ac.headView Φ (m + 1) ⊤
      ∀ v ∈ S, ∃ c ∈ W.held, c.signer = v ∧ c ∈ W.support ∧ Extends Φ x c.target) :
    ReadWildcardCover r y k x := by
  let L := Reads.atCut r y k
  have hv := sleepy.1.1
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hclock : L.time ≤ r.2.cutTime k := by
    obtain ⟨-, -, ht, -, -⟩ := Family.key_time_queuedHeads r hv y hk
    cases k <;> exact ht
  have hth : 4 * r.1.ΔAC * (m + 1 : Nat) + r.1.ΔAC ≤ r.2.horizon := by
    have hh : r.2.cutTime k ≤ r.2.horizon := laws.cutTime_le_horizon k hk
    have := (hlo.trans hclock).trans hh
    linarith [r.1.ΔAC_pos]
  have hb := sleepy_committee_faults sleepy (m + 1) hth hne
  have hsel := (show r.2.ExecutionValid from hv).selValid (.c1 (m + 1))
  change (r.2.sel (.c1 (m + 1))).card = min ep.headSeats (Fintype.card V) at hsel
  have hFault : 2 * ((r.2.sel (.c1 (m + 1))).filter fun v =>
      ¬ r.2.point.HonestAt (r.2.key v) (r.2.cutTime k)).card <
        (r.2.sel (.c1 (m + 1))).card := by
    rw [hsel, min_comm]
    refine (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_)).trans_lt hb
    intro v hv'
    obtain ⟨hv', hf⟩ := Finset.mem_filter.mp hv'
    refine Finset.mem_filter.mpr ⟨hv', fun h => hf ?_⟩
    exact fun hbad => h (r.2.faultyAt_mono
      (le_min hhi (laws.cutTime_le_horizon k hk)) hbad)
  have ht : L.time < (Family.params L).ts ((m + 2 : Nat) : Int) + 2 * (Family.params L).Δ := by
    change L.time < 4 * r.1.ΔAC * (m + 2 : Nat) + 2 * r.1.ΔAC
    push_cast at hclockHi ⊢
    linarith
  have hw := (scoreView_eq (sp := Family.params L) L.node.ac (Goldilocks.Node.frame L.node)
    (m := m) hlo ht).1
  refine readWildcardCover_of_top_batch hv hk S hOpt hFault hw ?_
  rw [hw]
  exact hCarry

open Classical in
/-- The original optimistic tally gives wildcard cover at a later honest cut that
still scores its batch, provided the reader has not restarted and the selected node
is rooted in the later frame. -/
theorem readWildcardCover_of_optimistic_atCut {ep : EpbsParams} {V : Type}
    [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run} (sleepy : SleepyRun r)
    {y : V} {j k m : Nat} (hjk : j + 1 ≤ k) (hk : HonestCut r y k)
    (hno : ∀ i, j + 1 ≤ i → i < k → ∀ w, r.2.events[i]? ≠ some (.restart y w))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j) (hkind : q.kind = .optimistic)
    (hslot : q.slot = m + 1) {x : Node}
    (hc : Compat.Confirms (Family.params (Reads.atCut r y j)) q x)
    (hlo : 4 * r.1.ΔAC * (m + 1 : Nat) + 2 * r.1.ΔAC ≤ (Reads.atCut r y k).time)
    (hhi : r.2.cutTime k ≤ 4 * r.1.ΔAC * (m + 1 : Nat) + 6 * r.1.ΔAC)
    (hclockHi : (Reads.atCut r y k).time < 4 * r.1.ΔAC * (m + 1 : Nat) + 6 * r.1.ΔAC)
    (hx : ∃ X ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, X.root = x.root) :
    ReadWildcardCover r y k x := by
  have hv := sleepy.1.1
  have hsel := (show r.2.ExecutionValid from hv).selValid (.c1 (m + 1))
  change (r.2.sel (.c1 (m + 1))).card = min ep.headSeats (Fintype.card V) at hsel
  have hne : (r.2.sel (.c1 (m + 1))).Nonempty := Finset.card_pos.mp (by
    rw [hsel]
    exact lt_min ep.headSeats_pos (Fintype.card_pos_iff.mpr ⟨y⟩))
  obtain ⟨hQ, hS⟩ := optimistic_quorum (r := r) hkind hc
  refine readWildcardCover_of_sleepy_quorum sleepy hk.1 hne hlo hhi hclockHi
    ((optimisticSupporters q x).image Ballot.signer) (by rwa [hsel, min_comm]) ?_
  dsimp only
  intro v hvS
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hvS
  obtain ⟨hh, hs, he⟩ := optimistic_supporter_atCut hv sleepy.1.2 hjk hk hno hq hkind
    (hS a ha).1 (hS a ha).2 hx
  rw [hslot] at hh hs
  exact ⟨a, hh, rfl, hs, he⟩

open Classical in
/-- From the selection's cutoff to the next cutoff, a ready reader scores the
original optimistic tally. Its awake window excludes a restart since selection. -/
theorem readWildcardCover_of_sameSlot_confirmation {ep : EpbsParams} {V : Type}
    [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run} (sleepy : SleepyRun r)
    {y : V} {j p k s : Nat} (hjk : j < k) (hk : ReadyCut r y k) {x : Node}
    (hc : SlottedConfirmation r y j p s x)
    (hslot : s = (Family.params (Reads.atCut r y j)).slot (evtTime r j))
    (hlo : 4 * r.1.ΔAC * s + 2 * r.1.ΔAC ≤ (Reads.atCut r y k).time)
    (hhi : r.2.cutTime k ≤ 4 * r.1.ΔAC * s + 6 * r.1.ΔAC)
    (hclockHi : (Reads.atCut r y k).time < 4 * r.1.ΔAC * s + 6 * r.1.ΔAC)
    (hx : ∃ X ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, X.root = x.root) :
    ReadWildcardCover r y k x := by
  have hv := sleepy.1.1
  obtain ⟨e, he, ℓ, hℓ, hc'⟩ := slottedConfirmation_iff.mp hc
  rcases hc' with ⟨t, ht, htk, rfl, -⟩ | ⟨-, U, hU, hselect⟩
  · have htq := (mem_talliesAt_iff hv).mpr ⟨p, e, he, tallyDelta_eq e ▸ ht⟩
    obtain ⟨-, -, -, -, A, hreg, -⟩ := Family.regular_event hv y htq htk
    have hcallTime := (tally_frame_retained r.2 hv y j hc.event_lt_length t htq).1
    have ht' : evtTime r j = _ := hcallTime.symm.trans (AC.regTally_iff.mp hreg).1
    let sp := Family.params (Reads.atCut r y j)
    have law := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
    have ht0 : 0 ≤ evtTime r j :=
      law.cutTime_zero ▸ law.cutTime_mono 0 (j + 1) (Nat.zero_le _) hc.event_lt_length
    have hn : (t.slot + 1 : Nat) ≤ sp.slot (evtTime r j) := by
      apply Int.ofNat_le.mp
      apply (ProtocolBlocks.ts_le_iff_le_slot sp ht0 _).mp
      rw [ht']
      exact le_add_of_nonneg_right (mul_nonneg (by decide : (0 : Int) ≤ 2) r.1.ΔAC_pos.le)
    change (t.slot + 1 : Nat) ≤ (Family.params (Reads.atCut r y j)).slot (evtTime r j) at hn
    omega
  have hpos : 0 < s := by
    have h := hselect
    simp only [Confirmation.optimisticSelect] at h
    split at h
    · rename_i hgate
      exact hslot ▸ hgate.2.1
    · contradiction
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hno : ∀ i, j + 1 ≤ i → i < k → ∀ w, r.2.events[i]? ≠ some (.restart y w) := by
    intro i hji hik w hi
    have law := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
    have ht : evtTime r i = w := Family.evtTime_of hi
    have hw : w ≤ r.2.cutTime k := by
      rw [← ht]
      exact law.cutTime_mono (i + 1) k (by omega) hk.1
    have hready : ReadyRead ep r y (r.2.cutTime k) :=
      ⟨law.cutTime_zero ▸ law.cutTime_mono 0 k (Nat.zero_le _) hk.1,
        law.cutTime_le_horizon k hk.1, hk.2⟩
    have hrew := ready_restart_event_le hv hready hi hw
    have hlow := (slottedConfirmation_time hv hc).1.trans
      (Family.evtTime_le_evtTime hv (show j ≤ i by omega) (List.getElem?_eq_some_iff.mp hi).1)
    rw [ht] at hlow
    have hΔ := r.1.ΔAC_pos
    have hstart : 0 < 4 * r.1.ΔAC * (m + 1 : Nat) := by positivity
    exact (not_lt_of_ge hrew) (max_lt hstart (by linarith) |>.trans_le hlow)
  obtain ⟨q, hq, -, hkind, hframe, htime, hqs, hheads, -, -⟩ :=
    optimistic_quorum_at_call hv he hℓ hU hselect
  have hconf : Compat.Confirms (Family.params (Reads.atCut r y j)) q x := by
    let sp := Family.params (Reads.atCut r y j)
    refine Compat.confirms_iff.mpr (Or.inr ⟨hkind, AC.joined sp U (evtTime r j),
      AC.veto sp U (eraseFrame ℓ.frame) (evtTime r j), ?_⟩)
    rw [hheads, hframe, htime, hqs]
    exact hselect
  exact readWildcardCover_of_optimistic_atCut sleepy (by omega) ⟨hk.1, hk.2.1⟩ hno
    hq hkind (hqs.trans hslot.symm) hconf hlo hhi hclockHi hx

/-- The wildcard branch of the same-slot FULL case for reads whose clock and cut
are still in the selection's scoring interval. -/
theorem sameSlotRead_wildcard_between_cutoffs {ep : EpbsParams} {V : Type}
    [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run} (sleepy : SleepyRun r)
    (hfr : AnchoredFrames r)
    (hsafe : ∀ i x y, i ≤ r.2.events.length → EventWithin r i x → EventWithin r i y →
      CompatibleNodes r x y)
    {y : V} {j p i k s : Nat} (hji : j < i) (hik : i ≤ k)
    (hi : ReadyCut r y i) (hk : ReadyCut r y k)
    (hc : SlottedConfirmation r y j p s (confirmedReadAtCut r y i))
    (hslot : s = (Family.params (Reads.atCut r y j)).slot (evtTime r j))
    (hlo : 4 * r.1.ΔAC * s + 2 * r.1.ΔAC ≤ (Reads.atCut r y k).time)
    (hhi : r.2.cutTime k < 4 * r.1.ΔAC * s + 6 * r.1.ΔAC)
    (hfloor : ¬ RunExtends r (confirmedReadAtCut r y i)
      ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩) :
    ReadWildcardCover r y k (confirmedReadAtCut r y i) := by
  obtain ⟨B, hB, hBr, -⟩ :=
    readDomainAt_iff.mp (readDomainAt_of_sleepy sleepy hfr hsafe) y i k hik hi hk hfloor
  obtain ⟨-, -, ht, -, -⟩ := Family.key_time_queuedHeads r sleepy.1.1 y hk.1
  have hclock : (Reads.atCut r y k).time ≤ r.2.cutTime k := by cases k <;> exact ht
  exact readWildcardCover_of_sameSlot_confirmation sleepy (hji.trans_le hik) hk hc hslot hlo hhi.le
    (hclock.trans_lt hhi)
    ⟨B, Goldilocks.Frame.viableTree_subset hB, hBr⟩

open Classical in
/-- From the next cutoff on, the same-slot selection is covered by the scoring batch.
Before the reader's own update tick at the boundary it still scores the original quorum;
after that tick, the next batch has a strict honest majority above the selection. -/
theorem sameSlotFull_cover_after_cutoff {ep : EpbsParams} {V : Type}
    [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run} (sleepy : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    (hsafe : ∀ i x y, i ≤ r.2.events.length → EventWithin r i x → EventWithin r i y →
      CompatibleNodes r x y)
    {y : V} {i k : Nat} (hik : i ≤ k) (hi : ReadyCut r y i) (hk : ReadyCut r y k)
    {j₀ q s : Nat} (hj₀ : j₀ < i)
    (hS : SlottedConfirmation r y j₀ q s (Reads.atCut r y i).node.ac.latestConfirmed)
    (hopt : s = (Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀))
    (hx : confirmedReadAtCut r y i = (Reads.atCut r y i).node.ac.latestConfirmed)
    (hheads : ∀ a j, EmittedAt r a j → a.slot = s + 1 →
      RunExtends r (confirmedReadAtCut r y i) a.target)
    (hsl : (Family.params (Reads.atCut r y k)).slot (Reads.atCut r y k).time ≤ s + 1)
    (hF : ¬ RunExtends r (confirmedReadAtCut r y i)
      ⟨(Goldilocks.Node.frame (Reads.atCut r y k).node).F.root, .pending⟩)
    (hlo : 4 * r.1.ΔAC * s + 2 * r.1.ΔAC ≤ (Reads.atCut r y k).time)
    (hpost : 4 * r.1.ΔAC * s + 6 * r.1.ΔAC ≤ r.2.cutTime k) :
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    (∃ l₀ : Lock, l₀ ∈ L.node.ac.locks ∧ (Family.params L).slot L.time ≤ l₀.expiry ∧
      (∃ C ∈ Φ.tree, C.root = l₀.target.root) ∧
      Extends Φ (confirmedReadAtCut r y i) l₀.target) ∨
    ReadWildcardCover r y k (confirmedReadAtCut r y i) := by
  intro L Φ
  refine Or.inr ?_
  have hv := sleepy.1.1
  have hΔ := r.1.ΔAC_pos
  have hck : HonestCut r y k := ⟨hk.1, hk.2.1⟩
  have hc : SlottedConfirmation r y j₀ q s (confirmedReadAtCut r y i) := hx ▸ hS
  obtain ⟨B, hB, hBr, -⟩ :=
    readDomainAt_iff.mp (readDomainAt_of_sleepy sleepy hfr hsafe) y i k hik hi hk hF
  have hxΦ : ∃ X ∈ Φ.tree, X.root = (confirmedReadAtCut r y i).root :=
    ⟨B, Goldilocks.Frame.viableTree_subset hB, hBr⟩
  have hs : 0 < s := by
    obtain ⟨e, he, ℓ, hℓ, hreg | ⟨-, U, -, hsel⟩⟩ := slottedConfirmation_iff.mp hc
    · obtain ⟨t, ht, htk, rfl, -⟩ := hreg
      have htq := (mem_talliesAt_iff hv).mpr ⟨q, e, he, tallyDelta_eq e ▸ ht⟩
      obtain ⟨-, -, -, -, A, hreg, -⟩ := Family.regular_event hv y htq htk
      have hcall := (tally_frame_retained r.2 hv y j₀ hc.event_lt_length t htq).1
      have htime := hcall.symm.trans (AC.regTally_iff.mp hreg).1
      change evtTime r j₀ = 4 * r.1.ΔAC * (t.slot + 1 : Nat) + 2 * r.1.ΔAC at htime
      have h0 : 0 ≤ evtTime r j₀ := le_trans (by positivity) (slottedConfirmation_time hv hc).1
      have hn := (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y j₀))
        h0 ((t.slot : Int) + 1)).mp (by
          change 4 * r.1.ΔAC * ((t.slot : Int) + 1) ≤ _
          rw [htime]
          push_cast; linarith)
      omega
    · simp only [Confirmation.optimisticSelect] at hsel
      split at hsel
      · rename_i hgate
        exact hopt ▸ hgate.2.1
      · contradiction
  have hstart : 10 * r.1.ΔAC ≤ r.2.cutTime k := by
    have hs' : (1 : Int) ≤ s := by exact_mod_cast hs
    nlinarith
  obtain ⟨m, g, hg, hgk, hRead, hum, hmu, hjoin, ht1, ht2, -⟩ :=
    readWindow_of_readyCut hv hk hstart
  have hms : m ≤ s := by
    by_contra! hsm
    have h0 : 0 ≤ L.time := le_trans (by unfold updateTime; positivity) ht1
    have ht := (ProtocolBlocks.ts_le_iff_le_slot (Family.params L) h0 ((s : Int) + 2)).mp (by
      change 4 * r.1.ΔAC * ((s : Int) + 2) ≤ L.time
      have hsm' : (s : Int) + 1 ≤ m := by exact_mod_cast hsm
      unfold updateTime at ht1
      change _ ≤ L.time at ht1
      nlinarith)
    change (Family.params L).slot L.time ≤ s + 1 at hsl
    omega
  rcases Nat.lt_or_eq_of_le hms with hms | hms
  · have hms' : (m : Int) + 1 ≤ s := by exact_mod_cast hms
    unfold updateTime at hmu ht2
    exact readWildcardCover_of_sameSlot_confirmation sleepy (hj₀.trans_le hik) hk hc hopt hlo
      (by nlinarith) (by nlinarith) hxΦ
  · subst m
    obtain ⟨-, -, -, hanch⟩ := rawFrame_wellFormed r y k
    have hFg := runExtends_trans (finalized_pending_runExtends hv sleepy.1.2 hgk.le hck)
      (runExtends_of_honestCut hv hck (hanch _ hxΦ))
    obtain ⟨Hs, hHs, hmaj, hVotes⟩ := read_majority sleepy hsvc hg hRead hum hmu hjoin hgk
      hk.1 le_rfl hFg hxΦ hheads
    have hW := (scoreView_eq (sp := Family.params L) L.node.ac Φ (t := L.time) (m := s)
      (by
        change 4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC ≤ L.time
        unfold updateTime at ht1; push_cast; linarith)
      (by
        change L.time < 4 * r.1.ΔAC * (s + 2 : Nat) + 2 * r.1.ΔAC
        unfold updateTime at ht2; push_cast; linarith)).1
    rw [readWildcardCover_iff]
    dsimp only
    dsimp only [L, Φ] at hW
    rw [hW]
    refine ⟨Hs, ∅, ?_, ?_, ?_⟩
    · have hcard := Finset.card_sdiff_add_card_eq_card hHs
      simp only [Finset.card_empty, Nat.add_zero]
      omega
    · intro v hv'
      obtain ⟨a, ha, hav, -, hsup, hext⟩ := hVotes v hv'
      exact ⟨hHs hv', Or.inr ⟨a, ha, hav, hsup, hext⟩⟩
    · intro v hv' hE
      obtain ⟨a, ha, hav, huniq, -, -⟩ := hVotes v hv'
      let held := ((Reads.atCut r y k).node.ac.headView
        (Goldilocks.Node.frame (Reads.atCut r y k).node) (s + 1) ⊤).held
      have hsub : (held.filter fun c => c.signer = v) ⊆ {a} :=
        fun c hc => Finset.mem_singleton.mpr
          (huniq c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hcard
      change 1 < (held.filter fun c => c.signer = v).card at hE
      omega

end Consensus.EpbsGoldilocks

end
