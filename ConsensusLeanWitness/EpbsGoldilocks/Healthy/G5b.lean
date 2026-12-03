module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.G5
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.KernelRfl

@[expose] public section

/-! # Healthy kit: the G5(b) bundles on HK

At time `8`, `v1` proposes `C2` on B1 and binds it FULL; at `12`, `v0` proposes `C3` on `C2`.
Each proposer tally is the first tally of its tick (`v1`'s event `cutH 7 + 1`, `v0`'s event
`cutH 11`), and its frame is the chain frame the proposer holds before the tick (`propFrame8`,
`propFrame12`, equalities checked by the kernel). -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

theorem itemData_some {o : Obj} {x : Wire.Item N × Fin N × Nat} (h : itemData o = some x) :
    o.msg = .item x.1 ∧ o.auth = .signed x.2.1 (.proposer x.2.2) := by
  unfold itemData at h
  split at h
  · cases h; exact ⟨by assumption, by assumption⟩
  · cases h

/-- The beacon of a proposal's item data. -/
def beaconOf (x : Wire.Item N × Fin N × Nat) : Blk := x.1.beacon epH.genesisRoot (hashH x.1) x.2.1

theorem signedProposal_of {o : Obj} {x : Wire.Item N × Fin N × Nat} (h : itemData o = some x)
    (hs : x.1.slot = x.2.2) : SignedProposal epH RH o (beaconOf x) := by
  obtain ⟨hm, ha⟩ := itemData_some h
  exact ⟨x.1, hm, by rw [ha, ← hs]; rfl, rfl⟩

/-- The validators, each as one constant: a numeral elaborated twice carries two different proofs
of `NeZero 2`, and unifying the two copies of a world unfolds the world and evaluates the run. -/
def v0 : VH := 0
def v1 : VH := 1

/-- The world before `v1`'s tick at `8`. -/
noncomputable def W8 : Wd := (stepE (worldH 7) (.tick v0 8)).1

/-- B1, as `v1`'s frame holds it. -/
noncomputable def B1f : Blk := beaconC (W8 v1).S.c (W8 v1).S.F ⟨2, .pending⟩

/-- The checks on `v1`'s proposal data at `8`: slot `2`, signer `v1`,
child of B1 binding it FULL. -/
noncomputable def nextB (x : Wire.Item N × Fin N × Nat) : Bool :=
  decide (x.1.slot = x.2.2 ∧ x.2.2 = 2 ∧ x.2.1 = 1 ∧ (beaconOf x).parent = some B1f.root ∧
    B1f.slot + 1 = (beaconOf x).slot ∧ B1f.slot < (beaconOf x).slot ∧
    (beaconOf x).acPayload.parentPayload = some B1f.acPayload.bid.digest)

/-- What G5(b) at the next slot reads of `v1`'s proposal at `8`. -/
def NextFacts : Prop :=
  B1f.root = 2 ∧ ((talW W8 (.tick v1 8) v1).head?.map (·.kind)) = some .proposer ∧
    availH (payloadId B1f) 8 ∧ ∃ o ∈ (stepE W8 (.tick v1 8)).2, (itemData o).any nextB = true

noncomputable instance : Decidable NextFacts := by unfold NextFacts; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- One kernel evaluation of HK up to `v1`'s tick at `8`.
theorem nextFacts : NextFacts := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- The proposer tally's frame is `v1`'s chain frame before the tick: equal by evaluation.
theorem propFrame8 : (talW W8 (.tick v1 8) v1).head?.map (·.frame) =
    some (chainFrame (W8 v1).S.c (W8 v1).S.F (W8 v1).S.hr) := by
  kernel_rfl

theorem W8_eq : simW w0 (esH.take (cutH 7 + 1)) = W8 := simW_tick0 (hz := 18) (z := 7) (by decide)

theorem esH_C2 : esH[cutH 7 + 1]? = some (.tick v1 8) := esH_tick1 (hz := 18) (z := 7) (by decide)

/-- The reads of G5(b) at the next slot, on HK: `v1`'s proposal `C2` at event `cutH 7 + 1` is
`Proposed`, its proposer tally is among the event's tallies, its frame's beacon of B1's root is
B1, `C2` is B1's child binding it FULL, and B1's payload was released by `8`. -/
theorem next_reads (h : HKOk) : ∃ (i : Nat) (B C : Blk) (q : Tally N), Proposed epH RH i C ∧
    C.slot = B.slot + 1 ∧ RH.2.point.HonestAt (RH.2.key C.proposer) (4 * RH.1.ΔAC * C.slot) ∧
    q ∈ Reads.talliesAt RH (RH.2.key C.proposer) i ∧ q.kind = .proposer ∧
    C.parent = some B.root ∧
    B = AC.beacon (Family.params (Reads.atCut RH (RH.2.key C.proposer) i)) q.frame
      ⟨B.root, .pending⟩ ∧
    ChildBinds B C .full ∧ availH (payloadId B) (4 * RH.1.ΔAC * C.slot) := by
  obtain ⟨hroot, hkind, havail, o, ho, hx⟩ := nextFacts
  obtain ⟨x, hxo⟩ : ∃ x, itemData o = some x := by
    cases e : itemData o with
    | none => rw [e] at hx; cases hx
    | some x => exact ⟨x, rfl⟩
  have hnb : nextB x = true := by rw [hxo] at hx; exact hx
  simp only [nextB, decide_eq_true_eq] at hnb
  obtain ⟨hs, hs2, hk, hpar, hsl, hlt, hpp⟩ := hnb
  obtain ⟨q, hq⟩ : ∃ q, (talW W8 (.tick v1 8) v1).head? = some q := by
    cases e : (talW W8 (.tick v1 8) v1).head? with
    | none => rw [e] at hkind; cases hkind
    | some q => exact ⟨q, rfl⟩
  have hqk : q.kind = .proposer := by rw [hq] at hkind; exact Option.some.inj hkind
  have hqf : q.frame = chainFrame (W8 v1).S.c (W8 v1).S.F (W8 v1).S.hr := by
    have := propFrame8; rw [hq] at this; exact Option.some.inj this
  have hkey : RH.2.key (beaconOf x).proposer = v1 := hk
  have hslot : (4 * RH.1.ΔAC * (beaconOf x).slot : Time) = 8 := by
    change (4 * 1 * ((x.1.slot : Nat) : Time)) = 8; rw [hs, hs2]; rfl
  have hok : (W8 v1).S.Ok := by
    have := (good_sim h.1 (cutH 7 + 1) v1).ok; rwa [W8_eq] at this
  refine ⟨cutH 7 + 1, B1f, beaconOf x, q, ⟨?_, o, ?_, signedProposal_of hxo hs⟩, hsl.symm, ?_, ?_,
    hqk, hpar, ?_, ⟨hpar, hlt, hpp⟩, ?_⟩
  · rw [hkey, hslot, events_RH]; exact esH_C2
  · change o ∈ (runH esH).releasesAt _
    rw [releasesAt_sim h.1 esH_C2, W8_eq]; exact ho
  · exact Finset.notMem_empty _
  · rw [hkey, talliesAt_eq h esH_C2, W8_eq]; exact List.mem_of_mem_head? hq
  · change B1f = AC.beacon spH q.frame ⟨B1f.root, .pending⟩
    have hb := beacon_eq (F := (W8 v1).S.F) (hr := (W8 v1).S.hr) hok.rooted.chain
      ⟨B1f.root, .pending⟩
    rw [hqf, hb, hroot]
    conv_lhs => unfold B1f
  · rw [hslot]; exact havail

/-! ## Two slots later -/

/-- B1, as `v0`'s frame holds it before its tick at `12`. -/
noncomputable def B1g : Blk := beaconC (worldH 11 v0).S.c (worldH 11 v0).S.F ⟨2, .pending⟩

/-- The checks on `v0`'s proposal data at `12`: slot `3`, signer `v0`, two slots after B1, and
`(B1, FULL)` extends to the parent node it binds in `v0`'s frame chain. -/
noncomputable def laterB (x : Wire.Item N × Fin N × Nat) : Bool :=
  decide (x.1.slot = x.2.2 ∧ x.2.2 = 3 ∧ x.2.1 = 0 ∧ B1g.slot + 2 ≤ (beaconOf x).slot ∧
    Ext (worldH 11 v0).S.c ⟨B1g.root, .full⟩ ⟨(beaconOf x).parent.getD epH.genesisRoot,
      if (beaconOf x).acPayload.parentPayload.isSome then .full else .empty⟩)

/-- What G5(b) two slots later reads of `v0`'s proposal at `12`. -/
def LaterFacts : Prop :=
  B1g.root = 2 ∧
    ((talW (worldH 11) (.tick v0 12) v0).head?.map (·.kind)) = some .proposer ∧
    availH (payloadId B1g) 12 ∧
    ∃ o ∈ (stepE (worldH 11) (.tick v0 12)).2, (itemData o).any laterB = true

noncomputable instance : Decidable LaterFacts := by unfold LaterFacts; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- One kernel evaluation of HK up to `v0`'s tick at `12`.
theorem laterFacts : LaterFacts := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- The proposer tally's frame is `v0`'s chain frame before the tick: equal by evaluation.
theorem propFrame12 : (talW (worldH 11) (.tick v0 12) v0).head?.map (·.frame) =
    some (chainFrame (worldH 11 v0).S.c (worldH 11 v0).S.F (worldH 11 v0).S.hr) := by
  kernel_rfl

theorem esH_C3 : esH[cutH 11]? = some (.tick v0 12) := esH_tick0 (hz := 18) (z := 11) (by decide)

/-- The reads of G5(b) two slots later, on HK: `v0`'s proposal `C3` at event `cutH 11` is
`Proposed`, its proposer tally is among the event's tallies, B1 is in the tally's frame, and
`(B1, FULL)` extends to the parent node `C3` binds; B1's payload was released by `12`. -/
theorem later_reads (h : HKOk) : ∃ (i : Nat) (B C : Blk) (q : Tally N), Proposed epH RH i C ∧
    B.slot + 2 ≤ C.slot ∧ q ∈ Reads.talliesAt RH (RH.2.key C.proposer) i ∧ q.kind = .proposer ∧
    RH.2.point.HonestAt (RH.2.key C.proposer) (4 * RH.1.ΔAC * C.slot) ∧ B ∈ q.frame.tree ∧
    Extends q.frame ⟨B.root, .full⟩ ⟨C.parent.getD epH.genesisRoot,
      if C.acPayload.parentPayload.isSome then .full else .empty⟩ ∧
    availH (payloadId B) (4 * RH.1.ΔAC * C.slot) := by
  obtain ⟨hroot, hkind, havail, o, ho, hx⟩ := laterFacts
  obtain ⟨x, hxo⟩ : ∃ x, itemData o = some x := by
    cases e : itemData o with
    | none => rw [e] at hx; cases hx
    | some x => exact ⟨x, rfl⟩
  have hnb : laterB x = true := by rw [hxo] at hx; exact hx
  simp only [laterB, decide_eq_true_eq] at hnb
  obtain ⟨hs, hs3, hk, hsl, hext⟩ := hnb
  obtain ⟨q, hq⟩ : ∃ q, (talW (worldH 11) (.tick v0 12) v0).head? = some q := by
    cases e : (talW (worldH 11) (.tick v0 12) v0).head? with
    | none => rw [e] at hkind; cases hkind
    | some q => exact ⟨q, rfl⟩
  have hqk : q.kind = .proposer := by rw [hq] at hkind; exact Option.some.inj hkind
  have hqf : q.frame = chainFrame (worldH 11 v0).S.c (worldH 11 v0).S.F (worldH 11 v0).S.hr := by
    have := propFrame12; rw [hq] at this; exact Option.some.inj this
  have hkey : RH.2.key (beaconOf x).proposer = v0 := hk
  have hslot : (4 * RH.1.ΔAC * (beaconOf x).slot : Time) = 12 := by
    change (4 * 1 * ((x.1.slot : Nat) : Time)) = 12; rw [hs, hs3]; rfl
  have hok : (worldH 11 v0).S.Ok := (good_worldH h (by decide) v0).ok
  have hw : simW w0 (esH.take (cutH 11)) = worldH 11 := simW_cutH (by decide)
  -- Explicit types throughout: unifying a projection of a metavariable with one of `worldH 11`
  -- would evaluate the run.
  have hR : Rooted (worldH 11 v0).S.c (worldH 11 v0).S.F := Sym.Ok.rooted hok
  have hC : Chain (worldH 11 v0).S.c := hR.chain
  have hmem' := beaconC_mem hR.mem ⟨2, .pending⟩
  have hmem : B1g ∈ (worldH 11 v0).S.c := by unfold B1g; exact hmem'
  refine ⟨cutH 11, B1g, beaconOf x, q, ⟨?_, o, ?_, signedProposal_of hxo hs⟩, hsl, ?_, hqk,
    Finset.notMem_empty _, ?_, ?_, ?_⟩
  · rw [hkey, hslot, events_RH]; exact esH_C3
  · change o ∈ (runH esH).releasesAt _
    rw [releasesAt_sim h.1 esH_C3, hw]; exact ho
  · rw [hkey, talliesAt_eq h esH_C3, hw]; exact List.mem_of_mem_head? hq
  · rw [hqf]; exact hmem
  · rw [hqf]; exact (hC.extends_iff (F := (worldH 11 v0).S.F) (hv := (worldH 11 v0).S.hr)).2 hext
  · rw [hslot]; exact havail

/-! ## The bundles -/

/-- **G5(b) next-slot bundle.** HK is valid without excuse and admissible for its released
envelopes, and every premise of `NextProposalFullAvailable` holds at `v1`'s proposal `C2`: an
honest proposer, its proposer tally, B1 as its frame's beacon of B1's root, and `C2` binding B1
FULL. The conclusion holds too: B1's payload was released at `4`. -/
theorem g5b_next_bundle : (epbsSystem epH VH).Valid RH ∧ ¬ (epbsSystem epH VH).Excuse RH ∧
    Admissible epH RH availH ∧ ∃ (i : Nat) (B C : Blk) (q : Tally N), Proposed epH RH i C ∧
    C.slot = B.slot + 1 ∧ RH.2.point.HonestAt (RH.2.key C.proposer) (4 * RH.1.ΔAC * C.slot) ∧
    q ∈ Reads.talliesAt RH (RH.2.key C.proposer) i ∧ q.kind = .proposer ∧
    C.parent = some B.root ∧
    B = AC.beacon (Family.params (Reads.atCut RH (RH.2.key C.proposer) i)) q.frame
      ⟨B.root, .pending⟩ ∧
    ChildBinds B C .full ∧ availH (payloadId B) (4 * RH.1.ΔAC * C.slot) :=
  ⟨hk_valid', hk_noExcuse', hk_admissible', next_reads hkOk⟩

/-- **G5(b) two-slots-later bundle**, for the positive statement of `08d5f93fd`. HK is valid
without excuse and admissible for its released envelopes, and every premise of
`LaterProposalRejectsUnavailableFull` holds at `v0`'s proposal `C3` for B1: an honest proposer, its
proposer tally, B1 in the tally's frame, and `(B1, FULL)` extending to the parent node `C3` binds.
The conclusion holds too: B1's payload was released at `4`. -/
theorem g5b_later_bundle : (epbsSystem epH VH).Valid RH ∧ ¬ (epbsSystem epH VH).Excuse RH ∧
    Admissible epH RH availH ∧ ∃ (i : Nat) (B C : Blk) (q : Tally N), Proposed epH RH i C ∧
    B.slot + 2 ≤ C.slot ∧ q ∈ Reads.talliesAt RH (RH.2.key C.proposer) i ∧ q.kind = .proposer ∧
    RH.2.point.HonestAt (RH.2.key C.proposer) (4 * RH.1.ΔAC * C.slot) ∧ B ∈ q.frame.tree ∧
    Extends q.frame ⟨B.root, .full⟩ ⟨C.parent.getD epH.genesisRoot,
      if C.acPayload.parentPayload.isSome then .full else .empty⟩ ∧
    availH (payloadId B) (4 * RH.1.ΔAC * C.slot) :=
  ⟨hk_valid', hk_noExcuse', hk_admissible', later_reads hkOk⟩

end Consensus.EpbsGoldilocks.Healthy

end
