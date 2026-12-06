module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCastService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HeadEmitted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.TreeFrom
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Attest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CacheQuorum
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Prefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredWalkReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
/-! # Named entries at a restored cast: stamped or below a current-slot block

The `timing` input of `restored_cast_walk_domain_ready_of`, in the voter-set form of the
adversarial notes (§80b): at a restored cast of slot `s + 1` (caster `y`, event `i`, entry `p`),
every block of the call store below an entry `E` named by an honest row is stamped in the walk
input before `freeze (s + 1) = ts s + 3Δ`, or is below a current-slot block of the call store
above the finalized block (`restored_cast_named_line_before_freeze`).

The route splits in three:
* `restored_row_entry_supporter`: the row's toFG source is below a live fast lock, whose quorum
  has an honest supporter `b` with `E ⪯ b.target`, emitted no later than the row's release;
* `restored_named_line_of_older_supporter` (`b.slot ≤ s`): `b`'s caster held its target block by
  `ts s + Δ`, and post-stop service relays it to `y` before the freeze;
* `restored_named_line_of_current_supporter` (`b.slot = s + 1`): the row was signed at
  `ts (s + 1)`, and the supporters' current-slot block above `E` reaches `y` before its cast. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

-- Copies of private helpers of `Lemmas/Outage/Prefix` and `Proofs/Correct/Persists`.

section Copied

variable {r : (epbsSystem ep V).Run}

open Goldilocks in
private theorem outage_store_onBlock_sub' {P : Goldilocks.Params} {A : NodeAC P}
    (L : NodeState A) (hr : L.fg.Reachable A.genesisPayload)
    (k : Fin P.n) (t : Time) (B : A.Blk) :
    L.fg.tree ⊆ (Node.onBlock k L t B).1.fg.tree := by
  classical
  unfold Node.onBlock
  split
  · exact Set.Subset.rfl
  · split
    · exact Set.Subset.rfl
    · rename_i st hst
      change L.fg.tree ⊆ st.tree
      rw [(Store.tree_grows _ _ _ _ hr).1 B st hst]
      exact Set.subset_insert _ _

open Goldilocks Model Family in
/-- The signing store embeds in the honest block universe via the same tick's exit cut. -/
private theorem outage_tick_pre_honest' (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {t : Time} (he : r.2.events[j]? = some (.tick v t))
    (hon : r.2.point.HonestAt v (evtTime r j)) (awake : r.1.awake v t = true)
    {pre post : List Duty} (hds : (protoOf (epbsFamily ep) r.1).duties t = pre ++ post) :
    (Family.tickPre r v j t pre).1.st.node.fg.tree ⊆ HonestBlocks r := by
  let A := (Family.tickPre r v j t pre).1.st
  have hgrow : NodeStepOn
      (fun x => ∃ w τ o, (r.2.releases w o τ ∨ r.2.receives w o τ) ∧ x ∈ o.parts) (fun _ => True)
      (fun L => A.node.fg.tree ⊆ L.node.fg.tree) := by
    refine ⟨?_, ?_, fun _ _ _ _ h _ _ => h, ?_, ?_, fun _ _ _ _ h _ => h⟩
    · intro L U _ _ h _ hn B hB
      rw [hn]
      exact h hB
    · intro L U _ _ h _ hf _ B hB
      rw [show U.node.fg.tree = L.node.fg.tree from congrArg Store.tree hf]
      exact h hB
    · intro L B hchain _ h _ _
      exact h.trans (outage_store_onBlock_sub' L.node (AC.nodeChain_iff.mp hchain).1 L.key L.time B)
    · intro L a hchain _ h _
      change A.node.fg.tree ⊆ (L.node.fg.onAttestation a).tree
      rw [(Store.tree_grows _ _ _ _ (AC.nodeChain_iff.mp hchain).1).2 a]
      exact h
  have hstep := Family.nodeStepOn_tickPost r hgrow v he awake trivial hds
    (show A.node.fg.tree ⊆ A.node.fg.tree from Set.Subset.rfl)
  have hj := Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp he).choose
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  exact fun B hB => ⟨v, j + 1, evtTime r j, hj, hl.cutTime_mono 0 (j + 1) (by omega) hj,
    fun k hk => hl.cutTime_mono (k + 1) (j + 1) hk hj, hon, hstep hB⟩

private theorem run_extends_of_frame_subset' {Φ : Frame (Fintype.card V)}
    (htree : ∀ B ∈ Φ.tree, ∃ C ∈ HonestBlocks r, eraseBlock C = eraseBlock B)
    {D : Beacon (Fintype.card V)} (hD : D ∈ Φ.tree)
    {x z : Node} (hxz : Extends Φ x z) : RunExtends r x z := by
  obtain ⟨G, hG, _⟩ := htree D hD
  refine ⟨G, hG, Relation.ReflTransGen.mono ?_ _ _ hxz⟩
  rintro u v ⟨C, hC, hr, hedge⟩
  obtain ⟨C', hC', heC⟩ := htree C hC
  have hrC : C'.root = C.root := congrArg (·.root) heC
  refine ⟨C', hC', hrC.trans hr, ?_⟩
  rcases hedge with ⟨hu, hv, hn⟩ | ⟨hp, E, hE, hEr, hbind⟩
  · exact Or.inl ⟨hu, hv.trans hrC.symm, hn⟩
  · obtain ⟨E', hE', heE⟩ := htree E hE
    have hrE : E'.root = E.root := congrArg (·.root) heE
    have hb : ChildBinds (eraseBlock C) (eraseBlock E) u.status := hbind
    rw [← heC, ← heE] at hb
    exact Or.inr ⟨hp, E', hE', hrE.trans hEr, hb⟩

end Copied

open Classical in
/-- An optimistic writer may use a same-event HEAD, before the voting deadline. -/
private theorem outage_optimistic_writer_cast_before_deadline' {r : (epbsSystem ep V).Run}
    {T b₀ b₁ z : Time}
    (hv : (epbsSystem ep V).Valid r) (hout : OutagePolicy r T b₀ b₁)
    (hz : z ≤ r.2.horizon)
    {l : Lock} {n : Nat} {y : V} {i : Nat} {q : Tally (Fintype.card V)} {x : Node}
    (hw : WrittenBy r l n y i q x) (hk : q.kind = .optimistic) :
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let R := (r.2.point.retain z).readyAt c z
    max 0 (z - η) ≤ 4 * r.1.ΔAC * q.slot →
    4 * r.1.ΔAC * q.slot ≤ z → evtTime r i ≤ z →
    ∃ a ∈ q.heads.support, ∃ j ≤ i, a.slot = q.slot ∧ r.2.key a.signer ∈ R ∧
      EmittedAt r a j ∧ RunExtends r l.target a.target := by
  intro η c R hstart hvote htime_le
  let sp := Family.params (Reads.atCut r y i)
  obtain ⟨_, hi, hy, hq, _, pool, hconfirm, hlx⟩ := writtenBy_iff.mp hw
  obtain ⟨_, join, veto, hselect⟩ := (Compat.confirms_iff.mp hconfirm).resolve_left
    (fun h => by rw [hk] at h; cases h.1)
  let D := {q.heads with held := q.heads.support}
  let K := r.2.sel (.c1 q.slot)
  let B := K.filter fun k => r.2.key k ∈
    ((r.2.point.retain z).awakeIn (max 0 (z - η)) z \ R) ∪ r.2.point.faultyAt z
  have hcard := hv.selValid (.c1 q.slot)
  change K.card = min ep.headSeats (Fintype.card V) at hcard
  have hne : K.Nonempty := Finset.card_pos.mp
    (hcard ▸ lt_min ep.headSeats_pos (Fintype.card_pos_iff.mpr ⟨y⟩))
  have counts : 2 * B.card < K.card := (outage_signer_counts_in_slot hout q.slot z hz hne
    ⟨le_rfl, lt_add_of_pos_right _ (Int.mul_pos (by decide) r.1.ΔAC_pos)⟩ ⟨hstart, hvote⟩).2
  have hquorum := Confirmation.actual_quorum_of_optimisticSelect hselect
    (.refl : Extends q.frame x x)
  have hseats : K.card = sp.committeeSize := hcard.trans (min_comm ..)
  change 3 * sp.committeeSize ≤ 4 * (Confirmation.actual q.frame D x).card at hquorum
  have outside : ∃ k ∈ Confirmation.actual q.frame D x, k ∉ B := by
    by_contra! h
    have hs := Finset.card_le_card h
    omega
  obtain ⟨k, hk, hkB⟩ := outside
  obtain ⟨a, ha, rfl, hxa, _⟩ := Compat.mem_actual hk
  have backed b (hb : b ∈ D.held) :
      b.slot = q.slot ∧ (Reads.atCut r y (i + 1)).node.ac.heads.counts b := by
    obtain ⟨hs, u, hu⟩ := readPooled_iff.mp pool b (Finset.mem_union_right _ hb)
    exact ⟨hs, Or.inl (List.mem_map.mpr ⟨(b, u), hu, rfl⟩)⟩
  obtain ⟨parts, emits⟩ := outage_declaration_signers hv hi backed hstart htime_le
  have hR := ((Finset.mem_filter.mp
    ((Finset.mem_union.mp (parts (Finset.mem_image_of_mem _ ha))).resolve_right hkB)).2)
  obtain ⟨j, hj, hE⟩ := emits a ha hkB
  exact ⟨a, ha, j, Nat.le_of_lt_succ hj, (backed a ha).1, hR, hE,
    hlx.trans (runExtends_of_tally hv hi hy hq hxa)⟩

open Classical in
/-- **The supporter behind an honestly released row.** The row's toFG source at its signing
duty is below a live fast lock of the signer; the lock's writer has an honest supporting HEAD
`b`, emitted no later than the release, whose target is above the row's entry. -/
theorem released_row_supporter {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) {row : Goldilocks.FG.Att (Fintype.card V)}
    {j : Nat} {t : Time} {o : Wire.Object (Fintype.card V)}
    (hs : r.2.SendsAt (r.2.key row.val) j t) (ho : o ∈ r.2.releasesAt j)
    (hm : o.msg = .data (.fg row)) (hwj : r.2.point.HonestAt (r.2.key row.val) (evtTime r j)) :
    ∃ b k, EmittedAt r b k ∧ k ≤ j ∧ RunExtends r ⟨row.T, .pending⟩ b.target := by
  have hv := clean.1
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hΔ := r.1.ΔAC_pos
  set w := r.2.key row.val
  have hjl : j < r.2.events.length := by
    obtain ⟨he, -⟩ := FGProjection.RunCuts.released_fg_attest r.2 hs ho hm
    exact (List.getElem?_eq_some_iff.mp he).1
  -- the signing duty's toFG source and its live fast lock
  obtain ⟨pre, post, hsplit, he, haw, B, Λ, hsign, e, hlog, ℓ, hcut, hcall, hframe, -, hB⟩ :=
    outage_attest_logged_entry hs ho hm
  let L := (Family.tickPre r w j t pre).1.st
  have hheld := outage_tick_pre_honest' hv he hwj haw
    (show (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ (.attest :: post) from hsplit)
  have htree : ∀ B ∈ (eraseFrame ℓ.frame).tree,
      ∃ C ∈ HonestBlocks r, eraseBlock C = eraseBlock B := by
    rw [hframe]
    rintro _ ⟨C, hC, rfl⟩
    exact ⟨C, hheld hC.1, rfl⟩
  let sp := Family.params (Reads.atCut r w j)
  let Φ := eraseFrame ℓ.frame
  let A := eraseState e.acPre
  change (if AC.joined sp A (evtTime r j) then _ else none) = some B at hB
  by_cases hjn : AC.joined sp A (evtTime r j)
  swap
  · rw (config := {transparency := .default}) [ite_eq_right hjn] at hB
    cases hB
  rw (config := {transparency := .default}) [ite_eq_left hjn] at hB
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hB
  obtain ⟨⟨D, hD, hDr, _⟩, lv, hlv, hlf, hls, hxl⟩ := (Confirmation.deepest_spec hx).1
  obtain ⟨hBmem, hroot⟩ := AC.beacon_spec (sp := sp) (Φ := Φ) ⟨D, hD.1, hDr⟩
  have hxlv := run_extends_of_frame_subset' htree hD.1 hxl
  obtain ⟨m, hmL, _, ⟨D', hD', _⟩, hslot, hfast, _, _, hbelow⟩ := AC.mem_live hlv
  have hlvm := run_extends_of_frame_subset' htree hD' hbelow
  -- the lock's writer and its honest supporter
  obtain ⟨pe, hpe⟩ := List.mem_iff_getElem?.mp hlog
  obtain ⟨w', k', q', x', hw, hfw⟩ := entry_fastLock_writer hv hwj hpe hmL (hfast ▸ hlf)
  obtain ⟨hk'n, hk'l, hw'y, hq', hq's, -, hconf, -⟩ := writtenBy_iff.mp hw
  have hk'j : k' ≤ j := by omega
  have hk't : evtTime r k' ≤ evtTime r j := Family.evtTime_le_evtTime hv hk'j hjl
  have hjt : 0 ≤ evtTime r j := evtTime_nonneg hv j
  have hjz : evtTime r j ≤ r.2.horizon :=
    hl.cutTime_le_horizon (j + 1) (Nat.succ_le_of_lt hjl)
  -- the lock is recent at the signing time
  have hrecent : evtTime r j < 4 * r.1.ΔAC * (m.slot : Int) + 12 * r.1.ΔAC := by
    have h1 := (ProtocolBlocks.ts_le_iff_le_slot sp hjt (sp.slot (evtTime r j) + 1)).not.mpr
      (by push_cast; omega)
    change ¬ 4 * r.1.ΔAC * ((sp.slot (evtTime r j) + 1 : Nat) : Int) ≤ evtTime r j at h1
    have h2 : (sp.slot (evtTime r j) : Int) ≤ m.slot + 2 := by
      have := hls; rw [hslot] at this; exact_mod_cast this
    push_cast at h1
    have hm := Int.mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * r.1.ΔAC by positivity)
    linarith
  have hstart : max 0 (evtTime r j - (12 * (ep.k : Time) + 7) * r.1.ΔAC) ≤
      4 * r.1.ΔAC * q'.slot := by
    rw [hq's]
    have hk : (2 : Time) ≤ ep.k := by exact_mod_cast ep.two_le_k
    apply max_le (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) hΔ.le]
  have hsupp : ∃ b ∈ q'.heads.support, ∃ jb ≤ k', EmittedAt r b jb ∧
      RunExtends r m.target b.target := by
    rcases Compat.confirms_iff.mp hconf with ⟨hreg, -⟩ | ⟨hopt, -⟩
    · obtain ⟨b, hb, jb, hjb, -, -, hE, hext⟩ := outage_regular_fast_writer_cast hv hout hjz hw
        hfw hreg (hfast ▸ hlf) hstart (by
          obtain ⟨_, _, _, htle, _, hr, _⟩ := Family.regular_event hv w' hq' hreg
          have ht := (AC.regTally_iff.mp hr).1
          have hqt := (tally_frame_retained r.2 hv w' k' hk'l q' hq').1
          change q'.time = 4 * r.1.ΔAC * (q'.slot + 1 : Nat) + 2 * r.1.ΔAC at ht
          change q'.time = evtTime r k' at hqt
          push_cast at ht
          linarith) hk't
      exact ⟨b, hb, jb, hjb.le, hE, hext⟩
    · obtain ⟨b, hb, jb, hjb, -, -, hE, hext⟩ :=
        outage_optimistic_writer_cast_before_deadline' hv hout hjz hw hopt hstart (by
          have hs := (AC.optTally_iff.mp (Family.optimistic_event hv w' hq' hopt)).1
          have hqt := (tally_frame_retained r.2 hv w' k' hk'l q' hq').1
          have h0 : 0 ≤ evtTime r k' := evtTime_nonneg hv k'
          let sp' := Family.params (Reads.atCut r w' k')
          have hts := (ProtocolBlocks.ts_le_iff_le_slot sp' h0 q'.slot).mpr (by
            rw [hs, hqt]; exact le_rfl)
          change 4 * r.1.ΔAC * (q'.slot : Int) ≤ evtTime r k' at hts
          linarith) hk't
      exact ⟨b, hb, jb, hjb, hE, hext⟩
  obtain ⟨b, -, jb, hjb, hbE, hmb⟩ := hsupp
  -- the row's entry is below the source
  have hBmem' : AC.beacon sp Φ x ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree := by
    rw [← hframe]; exact hBmem
  obtain ⟨C, hC, hCB⟩ := hBmem'
  obtain ⟨_, hchain, _⟩ := Family.nodeStepOn_tickPre r
    ((Family.nodeLift_true _).on fun _ => True).toStep w he haw trivial hsplit trivial
  obtain ⟨hr, hbound, _, _⟩ := AC.nodeChain_iff.mp hchain
  have hCr : C.root = x.root := (congrArg (·.root) hCB).trans hroot
  have hsign' : L.node.record.createAtt L.key (L.node.fg.σ (L.node.fg.σ C.root).Th) =
      some (row, Λ) := by rw [hCr, ← hroot]; exact hsign
  obtain ⟨E', hE', hE'r, hEC, _, _, _, _⟩ := ProtocolBlocks.entry_of_createAtt hr hC.1 hsign'
  have path : Extends ⟨HonestBlocks r, E', ∅⟩ ⟨E'.root, .pending⟩ ⟨C.root, .pending⟩ := by
    clear * - hEC hheld hbound
    induction hEC with
    | refl => exact .refl
    | tail _ edge ih =>
      obtain ⟨hP, hQ, hpar⟩ := edge
      obtain ⟨s, hb⟩ := boundTree_iff.mp hbound _ hQ _ hP hpar
      have hn : s ≠ .pending := by rintro rfl; exact hb.2.2
      have h₁ : RefinedEdge ⟨HonestBlocks r, E', ∅⟩ ⟨_, .pending⟩ ⟨_, s⟩ :=
        ⟨_, hheld hP, rfl, Or.inl ⟨rfl, rfl, hn⟩⟩
      exact (ih.tail h₁).tail ⟨_, hheld hP, rfl, Or.inr ⟨rfl, _, hheld hQ, rfl, hb⟩⟩
  have hEx : RunExtends r ⟨E'.root, .pending⟩ x := by
    refine ⟨E', hheld hE', ?_⟩
    rw [show x = ⟨C.root, x.status⟩ by rw [hCr]]
    exact path.trans (split_extends (hheld hC.1) .pending x.status (fun h => (h rfl).elim))
  refine ⟨b, jb, hbE, hjb.trans hk'j, ?_⟩
  rw [← hE'r]
  exact hEx.trans (hxlv.trans (hlvm.trans hmb))


open Classical in
/-- **The supporter behind an honest row of a call store.** An honest row of `y`'s call store
was released by its signer at an event `j ≤ i`; its entry `E` is below the target of an
honest HEAD `b` (a supporter of the live fast lock above the row's toFG source), emitted at an
event `k ≤ j`. -/
theorem restored_row_entry_supporter {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) {y : V} {i p : Nat}
    (hi : HonestCut r y (i + 1)) {Y : Beacon (Fintype.card V)}
    (hY : Y ∈ (fgBeforeCall r y i p).tree) {row : Goldilocks.FG.Att (Fintype.card V)}
    (hrow : row ∈ Y.fgPayload) (hon : r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (i + 1)))
    {E : Beacon (Fintype.card V)} (_hE : E ∈ (fgBeforeCall r y i p).tree) (hEr : E.root = row.T) :
    ∃ j t o b k, j ≤ i ∧ r.2.SendsAt (r.2.key row.val) j t ∧ o ∈ r.2.releasesAt j ∧
      o.msg = .data (.fg row) ∧ EmittedAt r b k ∧ k ≤ j ∧
      RunExtends r ⟨E.root, .pending⟩ b.target := by
  have hv := clean.1
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  obtain ⟨j, hj, t, o, hs, ho, hm⟩ := held_att_released_before_of_cut hv hn hi.1
    ((fgBeforeCall_tree_bounds y i p).2 hY) hrow hon
  have hwj : r.2.point.HonestAt (r.2.key row.val) (evtTime r j) :=
    fun hf => hon (r.2.faultyAt_mono (hl.cutTime_mono (j + 1) (i + 1) (by omega) hi.1) hf)
  obtain ⟨b, k, hb, hkj, hext⟩ := released_row_supporter clean hout hs ho hm hwj
  exact ⟨j, t, o, b, k, by omega, hs, ho, hm, hb, hkj, hEr ▸ hext⟩

open Classical in
/-- **An entry below an older honest HEAD is stamped before the freeze** (`b.slot ≤ s`). The
caster of `b` held its target block by `ts s + Δ`; post-stop service relays it to `y` at a cut
before `ts s + 3Δ`, with `E`'s whole line. -/
theorem restored_named_line_of_older_supporter {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {b₁ : Time} (post : PostStopService r b₁) {v : HeadVote (Fintype.card V)} {i p s : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i)
    (hqv : q.emittedHead = some v) (cast : HonestHeadAt r (r.2.key v.signer) i p v)
    (slot : v.slot = s + 1)
    (awake : r.2.point.AwakeOnClosed (r.2.key v.signer) (4 * r.1.ΔAC * s) (evtTime r i))
    (restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC) {E : Beacon (Fintype.card V)}
    (hE : E ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree)
    (hFE : Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r (r.2.key v.signer) i p).F E)
    {b : HeadVote (Fintype.card V)} {k : Nat} (hb : EmittedAt r b k) (hbs : b.slot ≤ s)
    (hEb : RunExtends r ⟨E.root, .pending⟩ b.target) {A : State (Fintype.card V)}
    (hKeep : ∀ e ∈ (Reads.atCut r (r.2.key v.signer) i).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) :
    let y := r.2.key v.signer
    let st := fgBeforeCall r y i p
    let sp := Family.params (Reads.atCut r y i)
    ∀ B ∈ st.tree, st.Anc B E →
      A.targetStamp ⟨B.root, .pending⟩ <
        Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) := by
  intro y st sp B hB hBE
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  obtain ⟨len, hy, e₀, he₀, -⟩ := honestHeadAt_iff.mp cast
  -- the freeze is `ts s + 3Δ`
  have hf : Goldilocks.AC.freeze sp (sp.slot q.time) = 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
    rw [(cast_times hv hq hqv (by omega)).2.1, slot, Nat.add_sub_cancel]
  -- `b`'s caster and its target block `D`
  let w := r.2.key b.signer
  obtain ⟨q₁, hq₁, ha₁, hw₁⟩ := emittedAt_iff.mp hb
  obtain ⟨-, hkt, -, hkhi⟩ := head_cast_sends hv hq₁ ha₁
  have hkl : k < r.2.events.length := emittedAt_lt_length hv hb
  have hw : r.2.point.HonestAt w (evtTime r k) := hkt ▸ hw₁
  obtain ⟨A₁, -, -, -, -, -, -, -, -, -, -, ⟨self, e₁, he₁, hm⟩, -⟩ :=
    walkInput_of_head_cast r hv hq₁ ha₁
  obtain ⟨B₀, hB₀, hB₀r⟩ := tryHead_target_root A₁ q₁.frame q₁.time self
    (cast_frame_F_mem r hv hq₁ ha₁) e₁ he₁ b hm
  obtain ⟨D, hD, rfl⟩ := (tally_frame_retained r.2 hv w k hkl q₁ hq₁).2 hB₀
  have hDr : D.root = b.target.root := hB₀r
  have hDh : D ∈ HonestBlocks r := honestBlocks_of_cut hv ⟨hkl, hw⟩ hD
  -- the call store is honest
  have hst : st.tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv len hy
  have hinj := honestBlocks_root_inj clean
  -- `D` is above `E`, hence above the call store's finalized block
  have hED : Goldilocks.Anc (HonestBlocks r) E D := by
    obtain ⟨B1, -, hext⟩ := hEb
    obtain ⟨C, hC, hCr, hXC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B1, ∅⟩) hinj (hst hE) hext
    obtain rfl : C = D := hinj hC hDh (hCr.trans hDr.symm)
    exact hXC
  have hFD : Goldilocks.Anc (HonestBlocks r) st.F D := hFE.trans hED
  -- `D` is in `y`'s store at a cut before the freeze
  have early : ∃ k ≤ i, D ∈ (Reads.atCut r y k).node.fg.tree ∧
      r.2.cutTime k < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
    rcases Family.tree_first w hD with h0 | ⟨i₁, hi₁, hn, hP1⟩
    · refine ⟨0, Nat.zero_le _, h0, ?_⟩
      change (0 : Time) < _
      have : (0 : Time) ≤ 4 * r.1.ΔAC * s := by positivity
      linarith
    obtain ⟨hacc, -⟩ := Family.new_block hv w hn hP1
    have hi₁k : i₁ ≤ k := by omega
    have hwi₁ : r.2.point.HonestAt w (evtTime r i₁) := fun hf =>
      hw (r.2.faultyAt_mono (Family.evtTime_le_evtTime hv hi₁k hkl) hf)
    have hbs' : 4 * r.1.ΔAC * (b.slot : Int) ≤ 4 * r.1.ΔAC * s := by
      have : (b.slot : Int) ≤ s := by exact_mod_cast hbs
      nlinarith
    have timeout : evtTime r i₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC :=
      (Family.evtTime_le_evtTime hv hi₁k hkl).trans (by linarith)
    have hd := restored_cast_prev_deadline hv cast slot awake restore timeout
    obtain ⟨k₂, l, f, hki, hfk, hc, htime⟩ := post.relay _ _ _ hwi₁ hacc y i p hy
      (List.getElem?_eq_some_iff.mp he₀).1 hd hFD
    obtain ⟨q₂, hq₂, hvq₂, _⟩ := tally_of_honestHeadAt hv cast
    have hr := head_cast_restarts hv hq₂ hvq₂
    rw [slot, Nat.add_sub_cancel] at hr
    have hk : k₂ ≤ i := hki.elim Nat.le_of_lt (fun h => h.1.le)
    have hD' := Family.deadline_le (τ := max (evtTime r i₁) b₁) (δ := r.1.ΔAC)
      (fun l hl hR => hr l (hl.trans hk) hR)
    have hm : max (max (evtTime r i₁) b₁) (4 * r.1.ΔAC * s) ≤
        4 * r.1.ΔAC * s + r.1.ΔAC :=
      max_le (max_le timeout restore) (le_add_of_nonneg_right r.1.ΔAC_pos.le)
    have hearly : evtTime r k₂ < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC :=
      htime.trans_le (hD'.trans (by linarith))
    have lo : 4 * r.1.ΔAC * v.slot ≤ evtTime r i :=
      (emittedAt_time hv (emittedAt_of_honestHeadAt hv cast)).1
    rw [slot] at lo
    push_cast at lo
    have hlt : k₂ < i := lt_of_le_of_ne hk (fun heq => by subst k₂; linarith)
    have hacc' : AcceptAt r y k₂ D := ⟨hlt.trans len, f, List.mem_of_getElem? hfk, hc⟩
    exact ⟨k₂ + 1, hlt, Family.accept_tree hv hacc', hearly⟩
  obtain ⟨k', hki, hDk, hkf⟩ := early
  -- `B` is below `D` in that store
  have hBD : Goldilocks.Anc (HonestBlocks r) B D :=
    (Goldilocks.Anc.mono hst hBE).trans hED
  have hcoh := heldBlocks_coherent hv clean.2
  have hstk := store_anc_of_held_anc hcoh (Goldilocks.Anc.mono honestBlocks_subset_held hBD) hDk
  have hBk : B ∈ (Reads.atCut r y k').node.fg.tree := by
    by_cases h : B = D
    · exact h ▸ hDk
    · exact (hstk.mem h).1
  rw [hf]
  exact cast_pending_stamp_of_early_cut hv len hki hBk hkf hKeep

open Classical in
/-- **A line accepted honestly by `ts s + 2Δ` is stamped before the restored cast's freeze.** An
honest acceptance of `D` by `ts s + 2Δ`, above the call store's finalized block, is relayed to the
caster at a cut before `ts s + 3Δ` (post-stop service), with `D`'s whole line; the walk input keeps
those receipts. -/
theorem restored_line_stamped_of_early_accept {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {b₁ : Time} (post : PostStopService r b₁) {v : HeadVote (Fintype.card V)} {i p s : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i)
    (hqv : q.emittedHead = some v) (cast : HonestHeadAt r (r.2.key v.signer) i p v)
    (slot : v.slot = s + 1) (restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    {D : Beacon (Fintype.card V)} {x : V} {j : Nat}
    (hx : r.2.point.HonestAt x (evtTime r j)) (hacc : AcceptAt r x j D)
    (hjt : evtTime r j ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC)
    (hFD : Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r (r.2.key v.signer) i p).F D)
    {A : State (Fintype.card V)}
    (hKeep : ∀ e ∈ (Reads.atCut r (r.2.key v.signer) i).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) :
    let y := r.2.key v.signer
    let st := fgBeforeCall r y i p
    let sp := Family.params (Reads.atCut r y i)
    ∀ B ∈ st.tree, st.Anc B D →
      A.targetStamp ⟨B.root, .pending⟩ <
        Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) := by
  intro y st sp B hB hBD
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  obtain ⟨len, hy, e₀, he₀, -⟩ := honestHeadAt_iff.mp cast
  have hf : Goldilocks.AC.freeze sp (sp.slot q.time) = 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
    rw [(cast_times hv hq hqv (by omega)).2.1, slot, Nat.add_sub_cancel]
  have lo : 4 * r.1.ΔAC * v.slot ≤ evtTime r i :=
    (emittedAt_time hv (emittedAt_of_honestHeadAt hv cast)).1
  rw [slot] at lo
  push_cast at lo
  have hr := head_cast_restarts hv hq hqv
  rw [slot, Nat.add_sub_cancel] at hr
  have hdl (m : Nat) (hm : m ≤ i) :
      deadline r y m (max (evtTime r j) b₁) r.1.ΔAC ≤ 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
    have h1 := Family.deadline_le (r := r) (y := y) (k := m) (τ := max (evtTime r j) b₁)
      (δ := r.1.ΔAC) (fun l hl hR => hr l (hl.trans hm) hR)
    have h2 : max (max (evtTime r j) b₁) (4 * r.1.ΔAC * s) ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC :=
      max_le (max_le hjt (by linarith)) (by linarith)
    linarith
  obtain ⟨m, p', e', hm, he', hc', htm⟩ := post.relay _ _ _ hx hacc y i p hy
    (List.getElem?_eq_some_iff.mp he₀).1 ((hdl i le_rfl).trans (by linarith)) hFD
  have hmi : m ≤ i := by rcases hm with h | ⟨h, -⟩ <;> omega
  have hmt : evtTime r m < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := htm.trans_le (hdl m hmi)
  have hlt : m < i := lt_of_le_of_ne hmi (fun h => by rw [h] at hmt; linarith)
  have hDm : D ∈ (Reads.atCut r y (m + 1)).node.fg.tree :=
    Family.accept_tree hv ⟨hlt.trans len, e', List.mem_of_getElem? he', hc'⟩
  have hst : st.tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv len hy
  have hcoh := heldBlocks_coherent hv clean.2
  have hBD' : Goldilocks.Anc (HonestBlocks r) B D := Goldilocks.Anc.mono hst hBD
  have hstk := store_anc_of_held_anc hcoh (Goldilocks.Anc.mono honestBlocks_subset_held hBD') hDm
  have hBk : B ∈ (Reads.atCut r y (m + 1)).node.fg.tree := by
    by_cases h : B = D
    · exact h ▸ hDm
    · exact (hstk.mem h).1
  rw [hf]
  exact cast_pending_stamp_of_early_cut hv len (Nat.succ_le_of_lt hlt) hBk hmt hKeep

open Classical in
/-- **A line held honestly by `ts s + 2Δ` is stamped before the restored cast's freeze.** As
`restored_line_stamped_of_early_accept`, from the block held by an honest node at a cut by
`ts s + 2Δ` (its acceptance is no later; genesis is held by everyone from the start). -/
theorem restored_line_stamped_of_early_held {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {b₁ : Time} (post : PostStopService r b₁) {v : HeadVote (Fintype.card V)} {i p s : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i)
    (hqv : q.emittedHead = some v) (cast : HonestHeadAt r (r.2.key v.signer) i p v)
    (slot : v.slot = s + 1) (restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    {D : Beacon (Fintype.card V)} {x : V} {k : Nat} (hk : k ≤ r.2.events.length)
    (hx : r.2.point.HonestAt x (r.2.cutTime k)) (hDk : D ∈ (Reads.atCut r x k).node.fg.tree)
    (hkt : r.2.cutTime k ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC)
    (hFD : Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r (r.2.key v.signer) i p).F D)
    {A : State (Fintype.card V)}
    (hKeep : ∀ e ∈ (Reads.atCut r (r.2.key v.signer) i).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) :
    let y := r.2.key v.signer
    let st := fgBeforeCall r y i p
    let sp := Family.params (Reads.atCut r y i)
    ∀ B ∈ st.tree, st.Anc B D →
      A.targetStamp ⟨B.root, .pending⟩ <
        Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) := by
  intro y st sp B hB hBD
  have hv := clean.1
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  rcases Family.tree_first x hDk with h0 | ⟨k₁, hk₁, hnew, hheld⟩
  · -- genesis: held by the caster from the start
    obtain ⟨len, hy, -⟩ := honestHeadAt_iff.mp cast
    have hD0 : D ∈ (Reads.atCut r y 0).node.fg.tree := h0
    have hst : st.tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv len hy
    have hcoh := heldBlocks_coherent hv clean.2
    have hstk := store_anc_of_held_anc hcoh
      (Goldilocks.Anc.mono honestBlocks_subset_held (Goldilocks.Anc.mono hst hBD)) hD0
    have hB0 : B ∈ (Reads.atCut r y 0).node.fg.tree := by
      by_cases h : B = D
      · exact h ▸ hD0
      · exact (hstk.mem h).1
    have hf : Goldilocks.AC.freeze sp (sp.slot q.time) = 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
      rw [(cast_times hv hq hqv (by omega)).2.1, slot, Nat.add_sub_cancel]
    rw [hf]
    have hΔ := r.1.ΔAC_pos
    exact cast_pending_stamp_of_early_cut hv len (Nat.zero_le _) hB0
      (by change (0 : Time) < _; have : (0 : Time) ≤ 4 * r.1.ΔAC * s := by positivity
          linarith) hKeep
  obtain ⟨hacc, -⟩ := Family.new_block hv x hnew hheld
  have hk₁t : evtTime r k₁ ≤ r.2.cutTime k := hl.cutTime_mono (k₁ + 1) k (by omega) hk
  exact restored_line_stamped_of_early_accept clean post hq hqv cast slot restore
    (fun hf => hx (r.2.faultyAt_mono hk₁t hf)) hacc (hk₁t.trans hkt) hFD hKeep B hB hBD

open Classical in
/-- **An entry below a current-slot honest HEAD** (`b.slot = s + 1`): its line is stamped before
the freeze or below a current-slot block of the call store. From the residual fact of the
adversarial notes (§80i): the entry is current-slot, or was held by an honest node by
`ts s + 2Δ` (then `restored_line_stamped_of_early_held`). -/
theorem restored_named_line_of_current_supporter {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {b₁ : Time} (post : PostStopService r b₁) {v : HeadVote (Fintype.card V)} {i p s : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i)
    (hqv : q.emittedHead = some v) (cast : HonestHeadAt r (r.2.key v.signer) i p v)
    (slot : v.slot = s + 1) (restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    {E : Beacon (Fintype.card V)} (hE : E ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree)
    (hFE : Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r (r.2.key v.signer) i p).F E)
    (residual : E.slot = (Family.params (Reads.atCut r (r.2.key v.signer) i)).slot q.time ∨
      ∃ x k, k ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime k) ∧
        E ∈ (Reads.atCut r x k).node.fg.tree ∧ r.2.cutTime k ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC)
    {A : State (Fintype.card V)}
    (hKeep : ∀ e ∈ (Reads.atCut r (r.2.key v.signer) i).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) :
    let y := r.2.key v.signer
    let st := fgBeforeCall r y i p
    let sp := Family.params (Reads.atCut r y i)
    ∀ B ∈ st.tree, st.Anc B E →
      A.targetStamp ⟨B.root, .pending⟩ <
        Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
      ∃ C ∈ st.tree, st.Anc st.F C ∧ C.slot = sp.slot q.time ∧ st.Anc B C := by
  intro y st sp B hB hBE
  have hv := clean.1
  obtain ⟨len, hy, -⟩ := honestHeadAt_iff.mp cast
  rcases residual with hcur | ⟨x, k, hk, hx, hEk, hkt⟩
  · have hcoh := heldBlocks_coherent hv clean.2
    have hr := reachable_fgBeforeCall (r := r) y i p
    have hsubH : ∀ X ∈ st.tree, X ∈ FGProjection.RunCuts.HeldBlocks r := fun _ h =>
      honestBlocks_subset_held (fgBeforeCall_honestBlocks hv len hy h)
    exact Or.inr ⟨E, hE, storeAnc_of_held_anc hcoh hr hsubH
      (Goldilocks.Anc.mono honestBlocks_subset_held hFE) hE, hcur, hBE⟩
  · exact Or.inl (restored_line_stamped_of_early_held clean post hq hqv cast slot restore hk hx
      hEk hkt hFE hKeep B hB hBE)

open Classical in
/-- **At a deadline cast, a named entry is stamped or below a current-slot block.** For a cast
at its slot's deadline `ts (s + 1) + Δ` (the caster's tick), the honest row naming `E` in the
call store was released strictly before the deadline (`cast_row_released_before_deadline`), so its
supporter is older (stamped, `restored_named_line_of_older_supporter`) or cast at `ts (s + 1)`
(`row_cast_before_deadline`). That early cast targets a current-slot block `D ⪰ E`
(`early_cast_target_slot`), held by its caster by `ts (s + 1)`, which post-stop service relays into
the call store strictly before the deadline. -/
theorem restored_named_line_at_deadline_cast {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) (post : PostStopService r b₁)
    {v : HeadVote (Fintype.card V)} {i p s : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i)
    (hqv : q.emittedHead = some v) (cast : HonestHeadAt r (r.2.key v.signer) i p v)
    (slot : v.slot = s + 1)
    (awake : r.2.point.AwakeOnClosed (r.2.key v.signer) (4 * r.1.ΔAC * s) (evtTime r i))
    (restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (atDeadline : evtTime r i = 4 * r.1.ΔAC * v.slot + r.1.ΔAC) {E : Beacon (Fintype.card V)}
    (hE : E ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree)
    (hFE : Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r (r.2.key v.signer) i p).F E)
    {Y : Beacon (Fintype.card V)} (hY : Y ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree)
    {row : Goldilocks.FG.Att (Fintype.card V)} (hrow : row ∈ Y.fgPayload)
    (hon : r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (i + 1))) (hEr : E.root = row.T)
    {A : State (Fintype.card V)}
    (hKeep : ∀ e ∈ (Reads.atCut r (r.2.key v.signer) i).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) :
    let y := r.2.key v.signer
    let st := fgBeforeCall r y i p
    let sp := Family.params (Reads.atCut r y i)
    ∀ B ∈ st.tree, st.Anc B E →
      A.targetStamp ⟨B.root, .pending⟩ <
        Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
      ∃ C ∈ st.tree, st.Anc st.F C ∧ C.slot = sp.slot q.time ∧ st.Anc B C := by
  intro y st sp B hB hBE
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  obtain ⟨len, hy, e₀, he₀, -⟩ := honestHeadAt_iff.mp cast
  have hs0 : 0 < v.slot := by omega
  -- the row was released strictly before the deadline
  obtain ⟨i', hi', t', o, ht', hsend, ho, hm⟩ := cast_row_released_before_deadline hv hq hqv hs0
    le_rfl ((fgBeforeCall_tree_bounds y i p).2 hY) hrow hon
  have hwi' : r.2.point.HonestAt (r.2.key row.val) (evtTime r i') :=
    fun hf => hon (r.2.faultyAt_mono (hl.cutTime_mono (i' + 1) (i + 1) (by omega) len) hf)
  obtain ⟨b, k, hb, hki', hEb⟩ := released_row_supporter clean hout hsend ho hm hwi'
  rw [← hEr] at hEb
  rcases row_cast_before_deadline hv hb hki' hsend ho hm ht' with hlt | ⟨hbs, hkt⟩
  · exact Or.inl (restored_named_line_of_older_supporter clean post hq hqv cast slot awake
      restore hE hFE hb (by omega) hEb hKeep B hB hBE)
  right
  -- the supporter's early cast targets a current-slot block held by its caster
  obtain ⟨P', hP', hP'b, hHon⟩ := emittedAt_iff.mp hb
  have hk := emittedAt_lt_length hv hb
  have hHon' := (head_cast_sends hv hP' hP'b).2.1.symm ▸ hHon
  obtain ⟨Bq, hBq, hBqr, hBqs⟩ := early_cast_target_slot hv hP' hP'b (by
    rw [← (head_cast_sends hv hP' hP'b).2.1, hbs, hkt]
    exact lt_add_of_pos_right _ hΔ)
  obtain ⟨st', _, _, hf', _, hhi', _, _⟩ := Family.castStore_in_cut hP' hP'b
  rw [hf'] at hBq
  obtain ⟨D, hD, rfl⟩ := hBq
  have hDk := hhi' hD.1
  have hDh := honestBlocks_of_cut hv ⟨hk, hHon'⟩ hDk
  have hinj := honestBlocks_root_inj clean
  -- `E ⪯ D`
  have hED : Goldilocks.Anc (HonestBlocks r) E D := by
    obtain ⟨G, -, hext⟩ := hEb
    have hst : st.tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv len hy
    obtain ⟨C, hC, hCr, hEC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G, ∅⟩) hinj (hst hE) hext
    obtain rfl : C = D := hinj hC hDh (hCr.trans hBqr.symm)
    exact hEC
  have hFD := hFE.trans hED
  -- post-stop relay brings `D` into `y`'s store before the deadline
  have hDy : D ∈ (Reads.atCut r y i).node.fg.tree := by
    rcases Family.tree_first (r.2.key b.signer) hDk with h0 | ⟨k₁, hk₁, hnew, hheld⟩
    · exact Family.fg_blocks_mono hv y (Nat.zero_le _) h0
    obtain ⟨hacc, -⟩ := Family.new_block hv (r.2.key b.signer) hnew hheld
    have hk₁k : k₁ ≤ k := by omega
    have hk₁t : evtTime r k₁ ≤ 4 * r.1.ΔAC * (s + 1 : Nat) := by
      have h := Family.evtTime_le_evtTime hv hk₁k hk
      rw [hkt, slot] at h
      exact h
    have hw₁ : r.2.point.HonestAt (r.2.key b.signer) (evtTime r k₁) :=
      fun hf => hHon' (r.2.faultyAt_mono (Family.evtTime_le_evtTime hv hk₁k hk) hf)
    have hr := head_cast_restarts hv hq hqv
    rw [slot, Nat.add_sub_cancel] at hr
    have hdl (m : Nat) (hm : m ≤ i) :
        deadline r y m (max (evtTime r k₁) b₁) r.1.ΔAC ≤ evtTime r i := by
      have h1 := Family.deadline_le (r := r) (y := y) (k := m) (τ := max (evtTime r k₁) b₁)
        (δ := r.1.ΔAC) (fun l hl hR => hr l (hl.trans hm) hR)
      rw [atDeadline, slot]
      push_cast at hk₁t ⊢
      have h2 : max (max (evtTime r k₁) b₁) (4 * r.1.ΔAC * s) ≤ 4 * r.1.ΔAC * (s + 1) :=
        max_le (max_le hk₁t (by linarith)) (by linarith)
      linarith
    obtain ⟨m, p', e', hm, he', hc', htm⟩ := post.relay _ _ _ hw₁ hacc y i p hy
      (List.getElem?_eq_some_iff.mp he₀).1 (hdl i le_rfl) hFD
    have hmi : m ≤ i := by rcases hm with h | ⟨h, -⟩ <;> omega
    have hlt : m < i := lt_of_le_of_ne hmi (fun h => by
      rw [h] at htm; exact (htm.trans_le (hdl i le_rfl)).false)
    exact Family.fg_blocks_mono hv y (Nat.succ_le_of_lt hlt)
      (Family.accept_tree hv ⟨hlt.trans len, e', List.mem_of_getElem? he', hc'⟩)
  have hDst : D ∈ st.tree := (fgBeforeCall_tree_bounds y i p).1 hDy
  have hcoh := heldBlocks_coherent hv clean.2
  have hr := reachable_fgBeforeCall (r := r) y i p
  have hsubH : ∀ X ∈ st.tree, X ∈ FGProjection.RunCuts.HeldBlocks r := fun _ h =>
    honestBlocks_subset_held (fgBeforeCall_honestBlocks hv len hy h)
  refine ⟨D, hDst, storeAnc_of_held_anc hcoh hr hsubH
    (Goldilocks.Anc.mono honestBlocks_subset_held hFD) hDst, ?_, storeAnc_of_held_anc hcoh hr
    hsubH (Goldilocks.Anc.mono honestBlocks_subset_held
      ((Goldilocks.Anc.mono (fgBeforeCall_honestBlocks hv len hy) hBE).trans hED)) hDst⟩
  rw [(cast_times hv hq hqv hs0).1]
  exact hBqs.trans hbs

open Classical FGProjection.RunCuts in
/-- **The frozen witness at a restored cast** (the `timing` input of
`restored_cast_walk_domain_ready_of`). When `P`'s block `Bx` is not viable, some viable block `W`
above it, bound to `P` when `P` is not PENDING, has its line stamped before the freeze or below a
current-slot block. For a deadline cast, `W` is the honestly named height entry above `Bx`
(`viable_or_named_above`, the rows being comparable with `P` through the live fast locks), whose
line is delivered by `restored_named_line_at_deadline_cast`. Early casts are the input
`earlyCast`. -/
theorem restored_cast_named_line_before_freeze {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) (post : PostStopService r b₁)
    {v : HeadVote (Fintype.card V)} {i p s : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i)
    (hqv : q.emittedHead = some v) (cast : HonestHeadAt r (r.2.key v.signer) i p v)
    (slot : v.slot = s + 1)
    (awake : r.2.point.AwakeOnClosed (r.2.key v.signer) (4 * r.1.ΔAC * s) (evtTime r i))
    (restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC) {P : Node} (fast : OutageLiveFastCompatible r P i)
    (floor : RunExtends r ⟨(fgBeforeCall r (r.2.key v.signer) i p).F.root, .pending⟩ P)
    {A : State (Fintype.card V)}
    (hKeep : ∀ e ∈ (Reads.atCut r (r.2.key v.signer) i).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks)
    (earlyCast : evtTime r i < 4 * r.1.ΔAC * v.slot + r.1.ΔAC →
      let st := fgBeforeCall r (r.2.key v.signer) i p
      let sp := Family.params (Reads.atCut r (r.2.key v.signer) i)
      ∀ Bx ∈ st.tree, Bx.root = P.root → ¬ st.IsViable Bx →
      ∃ W ∈ st.tree, st.Anc st.F W ∧ st.IsViable W ∧ st.Anc Bx W ∧
        (P.status ≠ .pending → RunExtends r P ⟨W.root, .pending⟩) ∧
        ∀ B ∈ st.tree, st.Anc B W →
          A.targetStamp ⟨B.root, .pending⟩ <
            Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
          ∃ C ∈ st.tree, st.Anc st.F C ∧ C.slot = sp.slot q.time ∧ st.Anc B C) :
    let y := r.2.key v.signer
    let st := fgBeforeCall r y i p
    let sp := Family.params (Reads.atCut r y i)
    ∀ Bx ∈ st.tree, Bx.root = P.root → ¬ st.IsViable Bx →
      ∃ W ∈ st.tree, st.Anc st.F W ∧ st.IsViable W ∧ st.Anc Bx W ∧
        (P.status ≠ .pending → RunExtends r P ⟨W.root, .pending⟩) ∧
        ∀ B ∈ st.tree, st.Anc B W →
          A.targetStamp ⟨B.root, .pending⟩ <
            Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
          ∃ C ∈ st.tree, st.Anc st.F C ∧ C.slot = sp.slot q.time ∧ st.Anc B C := by
  intro y st sp Bx hBx hBxr hBxv
  have hv := clean.1
  obtain ⟨len, hy, -⟩ := honestHeadAt_iff.mp cast
  rcases (head_cast_sends hv hq hqv).2.2.2.lt_or_eq with hlt | atDeadline
  · exact earlyCast hlt Bx hBx hBxr hBxv
  have hi : HonestCut r y (i + 1) := ⟨Nat.succ_le_of_lt len, hy⟩
  have hr := reachable_fgBeforeCall (r := r) y i p
  have hcoh := heldBlocks_coherent hv clean.2
  have hst : st.tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv len hy
  have hHeld : st.tree ⊆ HeldBlocks r := fun _ h => honestBlocks_subset_held (hst h)
  have hstcoh := (Goldilocks.Store.accepted_tree _ _ _ st hr).2.1
  have hinj := honestBlocks_root_inj clean
  -- rows of the call store are comparable with `P`
  have rows : ∀ Y ∈ st.tree, ∀ row ∈ Y.fgPayload,
      r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (i + 1)) →
      CompatibleNodes r P ⟨row.T, .pending⟩ :=
    fun Y hY row hrow hon => outage_replayed_row_pending_compatible clean hi.1 fast hY hrow hon
  let tc := r.2.cutTime (i + 1)
  let H : Set (Fin (Fintype.card V)) := {k | r.2.point.HonestAt (r.2.key k) tc}
  have hqF : Hᶜ.ncard < (Family.params (Reads.atCut r y i)).toParams.fg.q := by
    have hEq : Hᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt tc) : Set V) := by
      ext k
      simp [H, EnvPoint.HonestAt]
    rw [hEq, Set.ncard_preimage_of_injective_subset_range r.2.key.injective, Set.ncard_coe_finset]
    · have htrace := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r clean.1
      exact outage_fg_faults_lt hout (htrace.cutTime_mono 0 (i + 1) (Nat.zero_le _) hi.1)
        (htrace.cutTime_le_horizon (i + 1) hi.1)
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  have hTargets : ∀ Y ∈ st.tree, ∀ row ∈ Y.fgPayload, row.val ∈ H → 0 < row.h →
      ∀ E ∈ st.tree, E.root = row.T → st.Anc E Bx ∨ st.Anc Bx E := by
    intro Y hY row hrow hrowH _ E hE hEr
    have hcmp := rootsComparable_of_nodesComparable clean.1 clean.2 ⟨Bx, hst hBx, hBxr⟩
      ⟨E, hst hE, hEr⟩ (nodesComparable_iff.mpr (rows Y hY row hrow hrowH))
    rcases rootsComparable_iff.mp hcmp Bx (hHeld hBx) hBxr E (hHeld hE) hEr with h | h
    · exact Or.inr (storeAnc_of_held_anc hcoh hr hHeld h hE)
    · exact Or.inl (storeAnc_of_held_anc hcoh hr hHeld h hBx)
  rcases ProtocolBlocks.viable_or_named_above hr hqF hBx hTargets with
    hBv | ⟨E, hE, hBxE, hEv, -, -, Y, hY, row, hrow, hon, hrT⟩
  · exact (hBxv hBv).elim
  -- the finalized block is below `P`'s block, hence below `E`
  have hFst : st.F ∈ st.tree :=
    (Store.cache_invariants _ _ _ _ (reachable_fgBeforeCall (r := r) y i p)).1
  obtain ⟨B1, -, hext⟩ := floor
  obtain ⟨C, hC, hCr, hFC⟩ :=
    anc_of_extends (Φ := ⟨HonestBlocks r, B1, ∅⟩) hinj (hst hFst) hext
  have hCB : C = Bx := hinj hC (hst hBx) (hCr.trans hBxr.symm)
  rw [hCB] at hFC
  have hFE : Goldilocks.Anc (HonestBlocks r) st.F E := hFC.trans (Goldilocks.Anc.mono hst hBxE)
  refine ⟨E, hE, storeAnc_of_held_anc hcoh hr hHeld
    (Goldilocks.Anc.mono honestBlocks_subset_held hFE) hE, hEv, hBxE, fun _ => ?_,
    restored_named_line_at_deadline_cast clean hout post hq hqv cast slot awake restore
      atDeadline hE hFE hY hrow hon hrT.symm hKeep⟩
  -- `P`'s binding: the row naming `E` is comparable with `P`, and `E` is strictly above `Bx`
  rcases rows Y hY row hrow hon with hPE | hEP
  · exact hrT ▸ hPE
  exfalso
  obtain ⟨B2, -, hext2⟩ := hEP
  have hPx : P = ⟨Bx.root, P.status⟩ := by rw [hBxr]
  rw [hPx, hrT] at hext2
  obtain ⟨C2, hC2, hC2r, hEC2⟩ :=
    anc_of_extends (Φ := ⟨HonestBlocks r, B2, ∅⟩) hinj (hst hE) hext2
  have hC2B : C2 = Bx := hinj hC2 (hst hBx) hC2r
  rw [hC2B] at hEC2
  have hEBx : st.Anc E Bx :=
    storeAnc_of_held_anc hcoh hr hHeld (Goldilocks.Anc.mono honestBlocks_subset_held hEC2) hBx
  have hEq := Goldilocks.Anc.antisymm hstcoh hEBx hBxE
  exact hBxv (hEq ▸ hEv)

end Consensus.EpbsGoldilocks.Correct

end
