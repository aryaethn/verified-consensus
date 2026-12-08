module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedSources
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedCarryPrior
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedSameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadHeadReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.OpeningBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadWindow
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The FULL cover of the next batch at a read after an optimistic write

An honest optimistic write of slot `m` selecting `q ⪰ ⟨X, FULL⟩` after the healing base is
carried by every later ballot (`carriedOn_confLock_drained`). At a ready read of the writer in
slot `m + 1` at or after `ts(m+1) + 2Δ`, the read's update tick at `ts(m+1) + 2Δ` is in its
prefix, so every honest slot-`(m+1)` committee member's single ballot is held and resolved in the
read's top view and extends `⟨X, FULL⟩` (`headView_top_majority_of_tick`). Those members are a
strict majority of the view's participants and none of them equivocates, which is the cover of
the read's status split at `X` (`read_cover_later_batch`). -/

public section

namespace Consensus.EpbsGoldilocks

open Family Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The cover of the next batch at a later ready read.** -/
theorem read_cover_later_batch
    (clean : CleanRun r) {g aR z : Time} {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : HonestProposal r i B) (drained : DrainedAt ep r g aR B.slot z)
    {avail : PayloadId → Time → Prop} (adm : Relayed r avail)
    {y : V} {e p j k : Nat} (hjk : j ≤ k) (hej : e < j)
    (hd : slotStart r B.slot + 6 * r.1.ΔAC < r.2.cutTime j) (hkz : r.2.cutTime k ≤ z)
    (hk : ReadyCut r y k) (hes : slotStart r B.slot ≤ evtTime r e)
    {q : Node} {en : LogEntry (params (Reads.atCut r y e))}
    {ℓ : ACLabel (epbsAC (params (Reads.atCut r y e)))} {U : State (Fintype.card V)}
    (he : (eventLog r y e)[p]? = some en) (hc : en.cut = .ac ℓ)
    (hU : OptimisticInput en ℓ (evtTime r e) U)
    (hsel : let sp := params (Reads.atCut r y e); let t := evtTime r e
      Confirmation.optimisticSelect sp (eraseFrame ℓ.frame) t (AC.joined sp U t)
        (AC.veto sp U (eraseFrame ℓ.frame) t) (U.headView (eraseFrame ℓ.frame) (sp.slot t) ⊤)
        = some q)
    {X : Beacon (Fintype.card V)} (hxq : RunExtends r ⟨X.root, .full⟩ q)
    (hX : X ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree)
    (hs : (params (Reads.atCut r y k)).slot (Reads.atCut r y k).time =
      (params (Reads.atCut r y e)).slot (evtTime r e) + 1)
    (hcut : (params (Reads.atCut r y k)).ts
        ((params (Reads.atCut r y k)).slot (Reads.atCut r y k).time) +
      2 * (params (Reads.atCut r y k)).Δ ≤ (Reads.atCut r y k).time) :
    let L := Reads.atCut r y k
    let sp := params L
    let Φ := Goldilocks.Node.frame L.node
    let s := sp.slot L.time
    let W := L.node.ac.headView Φ s ⊤
    ∃ S K : Finset (Fin sp.n), S ⊆ K ∧ W.participants ⊆ K ∧
      (∀ i ∈ S, 1 < (W.held.filter fun v => v.signer = i).card ∨
        ∃ v ∈ W.held, v.signer = i ∧ v ∈ W.support ∧ Extends Φ ⟨X.root, .full⟩ v.target) ∧
      K.card + (S.filter fun i => 1 < (W.held.filter fun v => v.signer = i).card).card <
        2 * S.card := by
  intro L sp Φ s W
  classical
  have : Nonempty V := ⟨y⟩
  have hv := clean.1
  have hnc := clean.2
  have hΔ := r.1.ΔAC_pos
  set m := (params (Reads.atCut r y e)).slot (evtTime r e) with hm
  have hhonk : HonestCut r y k := ⟨hk.1, hk.2.1⟩
  have hek : e + 1 ≤ k := by omega
  have hez : evtTime r e ≤ z := (cutTime_le hv hek hk.1).trans hkz
  have hehon : r.2.point.HonestAt y (evtTime r e) := (honestCut_of_le hv hek hhonk).2
  -- the write and its carry
  have hwrite : ConfirmedEventAt r y e p q m :=
    confirmedEventAt_iff.mpr ⟨en, he, ℓ, hc, Or.inr ⟨rfl, U, hU, hsel⟩⟩
  have hbase := Int.le_sub_one_of_lt (gst_margin_of_drained drained)
  have hbu : 4 * r.1.ΔAC * B.slot ≤ slotStart r B.slot - 1 + 1 := by
    rw [sub_add_cancel]; rfl
  have hcarry := carriedOn_confLock_drained hv hnc drained adm hbase hbu
  have hbe : slotStart r B.slot - 1 < evtTime r e := by linarith
  have hballots := (carriedOn_iff.mp hcarry _ _ _ _ _ hwrite hbe hez hehon trivial).2.1
  have hgm : g ≤ 4 * r.1.ΔAC * m := hwrite.gst_le hv (b := slotStart r B.slot - 1)
    (by linarith only [hbase, le_max_left g 0, hΔ]) hbe
  -- the read's update tick at `ts(m+1) + 2Δ`
  have hBpos := proposed_slot_pos hB.1
  have hT : 10 * r.1.ΔAC ≤ r.2.cutTime k := by
    have h1 : (1 : Int) ≤ B.slot := by exact_mod_cast hBpos
    have h2 := hd.trans_le (cutTime_le hv hjk hk.1)
    change 4 * r.1.ΔAC * (B.slot : Int) + 6 * r.1.ΔAC < _ at h2
    nlinarith only [h2, hΔ, h1]
  obtain ⟨m', i', htick, hik, -, -, -, -, hlo, hhi, -⟩ := readWindow_of_readyCut hv hk hT
  have h0 : 0 ≤ L.time := (by unfold updateTime; positivity : 0 ≤ updateTime r m').trans hlo
  have hslo : sp.ts (s : Int) ≤ L.time :=
    (ProtocolBlocks.ts_le_iff_le_slot sp h0 (s : Int)).mpr le_rfl
  have hshi : ¬ sp.ts ((s + 1 : Nat) : Int) ≤ L.time := fun h => by
    have := (ProtocolBlocks.ts_le_iff_le_slot sp h0 ((s + 1 : Nat) : Int)).mp h
    omega
  change 4 * r.1.ΔAC * (s : Int) ≤ L.time at hslo
  change ¬ 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) ≤ L.time at hshi
  change 4 * r.1.ΔAC * (s : Int) + 2 * r.1.ΔAC ≤ L.time at hcut
  unfold updateTime at hlo hhi
  push_cast at hshi
  have hm's : m' + 1 = s := by
    have a1 : (m' : Int) + 1 < s + 1 := by
      by_contra hc'
      push Not at hc'
      nlinarith only [hlo, hshi, hΔ, hc']
    have a2 : (s : Int) < m' + 2 := by
      by_contra hc'
      push Not at hc'
      nlinarith only [hcut, hhi, hΔ, hc']
    omega
  have hsm : s = m + 1 := hs
  -- every slot-`s` ballot extends `⟨X, FULL⟩`
  have hcasts : ∀ a j', EmittedAt r a j' → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      RunExtends r ⟨X.root, .full⟩ a.target := by
    intro a j' ha has _
    have hft := (emittedAt_time hv ha).2
    have hat : updateTime r m' ≤ z :=
      (evtTime_of htick).symm.trans_le ((cutTime_le hv hik hk.1).trans hkz)
    have hfz : r.2.cutTime (j' + 1) ≤ z := by
      unfold updateTime at hat
      rw [has, ← hm's] at hft
      push_cast at hft
      linarith only [hat, hft, hΔ]
    exact runExtends_trans hxq (hballots a j' ha (by omega) hfz)
  -- `⟨X, FULL⟩` is rooted above the read's finalized block
  have hstore := store_subset_honestBlocks hv hk.1 hhonk.2
  obtain ⟨hXk, hFX⟩ := hX
  have hFx : RunExtends r ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ ⟨X.root, .full⟩ :=
    runExtends_pending_of_anc (honestChildBinds hv hnc)
      (hstore (Goldilocks.Store.cache_invariants _ _ _ _
        (AC.nodeChain_iff.mp (nodeChain_atCut r y k)).1).1)
      (hFX.mono hstore) .full
  obtain ⟨S, hSP, hmaj, hseat⟩ := headView_top_majority_of_tick clean drained (s := s) (y := y)
    (x := ⟨X.root, .full⟩) (by omega) (by rw [hsm]; simpa using hgm) htick
    (by unfold updateTime; rw [← hm's]; push_cast; linarith) hik hhonk hkz hFx
    ⟨X, ⟨hXk, hFX⟩, rfl⟩ hcasts
  have hEq : (S.filter fun i => 1 < (W.held.filter fun v => v.signer = i).card) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun v hv h => ?_
    obtain ⟨a, -, -, -, -, huniq⟩ := hseat v hv
    have : (W.held.filter fun c => c.signer = v).card ≤ 1 :=
      Finset.card_le_one.mpr fun c hc c' hc' => by
        rw [Finset.mem_filter] at hc hc'
        rw [huniq c hc.1 hc.2, huniq c' hc'.1 hc'.2]
    omega
  refine ⟨S, W.participants, hSP, subset_rfl, fun v hv => ?_,
    by rw [hEq, Finset.card_empty, Nat.add_zero]; exact hmaj⟩
  obtain ⟨a, ha, hav, hsup, hxa, -⟩ := hseat v hv
  exact Or.inr ⟨a, ha, hav, hsup, hxa⟩

end Consensus.EpbsGoldilocks

end
