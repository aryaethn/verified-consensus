module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReadFrame
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReaderWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ChainReads
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RegularVotes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.RegularRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReaderOld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReaderLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Conjunct 1, Healthy branch: the regular beacon read

`onChain_regular_beacon`: in a drained run with the Healthy batch premise (denominator 3) for the
honest proposal `b` at slot `s`, every reader ready at `ts(s) + 6Δ` has `b` on its confirmed chain.
The read is the reader's regular tick at `ts(s + 1) + 2Δ` (`onChain_of_regular_chain`):
- the batch votes in the regular view (`regularView_batch`, R2), on the tally the tick appends
  (`regularClose_read`, R1);
- the lock chain of the pre-tick state, and its anchor on `b`'s line (`readerLocks_at_tick`,
  `readerAnchor_comparable`, R4), from the next-slot ballots (`nextSlotBallot_above`);
- the read frame (`readFrame_line`, R5) and the FULL ancestors' payloads
  (`regular_full_line_ready`);
- the read's locks and record are the regular update's (`regularClose_read`, R1). -/

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- Store ancestry from the finalized tip is ancestry in the store's frame. -/
private theorem anc_toFrame {y : V} {K : Nat} {X : Beacon (Fintype.card V)}
    (h : (Reads.atCut r y K).node.fg.Anc (Reads.atCut r y K).node.fg.F X) :
    (Goldilocks.Node.frame (Reads.atCut r y K).node).Anc
      (Goldilocks.Node.frame (Reads.atCut r y K).node).F X := by
  induction h with
  | refl => exact .refl
  | @tail P Q hFP hp ih => exact ih.tail ⟨⟨hp.1, hFP⟩, ⟨hp.2.1, hFP.tail hp⟩, hp.2.2⟩

/-- **G4(b) conjunct 1, Healthy branch.** In a run drained to the read `T = ts s + 6Δ` of the
honest proposal `b` at slot `s ≥ 1`, with the Healthy batch premise (denominator 3), a seed ballot
of slot `s` naming `b` cast by `ts s + Δ`, `b`'s line voted by `T` and an honest half in the
committees of slot `s` and the drain, every reader ready at `T` has `b` on its confirmed chain. -/
theorem onChain_regular_beacon (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {b : Beacon (Fintype.card V)} {g aR : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u (4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC)) (hu : u ≤ b.slot)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    {full : Option (Beacon (Fintype.card V))}
    (hB : HealthyBatch ep r b.slot 3 ⟨b.root, .pending⟩ full)
    (hFrame : ∀ (w : V) i, ∀ q ∈ Reads.talliesAt r w i, q.kind = .voter →
      (∃ a : HeadVote (Fintype.card V), q.emittedHead = some a ∧ a.slot = b.slot ∧
        Extends q.frame ⟨b.root, .pending⟩ a.target) →
      r.2.point.HonestAt w q.time →
      (∀ B ∈ q.frame.tree, 4 * r.1.ΔAC * B.slot ≤ q.time) ∧
        Set.InjOn (fun C : Beacon (Fintype.card V) => C.root) q.frame.tree ∧ b ∈ q.frame.tree)
    (hbH : b ∈ HonestBlocks r) (hs1 : 1 ≤ b.slot)
    (hg : g ≤ 4 * r.1.ΔAC * (b.slot - 1 : Nat))
    {a₀ : HeadVote (Fintype.card V)} {j₀ : Nat} (ha₀ : EmittedAt r a₀ j₀)
    (ha₀z : r.2.cutTime (j₀ + 1) ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC) (ha₀s : a₀.slot = b.slot)
    (ha₀b : a₀.target.root = b.root)
    (hVoted : LineVotedBy r b (4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC))
    (hFs : CommitteeHonestHalf r b.slot)
    {v : V} (hv6 : ReadyRead ep r v (4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC)) :
    ∃ status, OnChain ep r .confirmed v (4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC) b status := by
  set T : Time := 4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC with hTdef
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hs0 : (0 : Time) ≤ 4 * r.1.ΔAC * b.slot := by positivity
  have hTH : T ≤ r.2.horizon := hv6.2.1
  have hvT : r.2.point.HonestAt v T := hv6.2.2.1
  have hH : 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC ≤ r.2.horizon := by linarith
  have hg4 : g ≤ 4 * r.1.ΔAC * b.slot := hg.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le b.slot 1) (by linarith))
  have hT1 : 4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Time) + 2 * r.1.ΔAC = T := by
    rw [hTdef]; push_cast; ring
  have hT1' : 4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Time) + r.1.ΔAC = T - r.1.ΔAC := by
    rw [hTdef]; push_cast; ring
  have honest_le : ∀ t, t ≤ T → r.2.point.HonestAt v t := fun t ht hf =>
    hvT (r.2.point.faultyAt_mono ht hf)
  have hcut : ∀ {a c : Nat}, a ≤ c → c ≤ r.2.events.length → r.2.cutTime a ≤ r.2.cutTime c :=
    fun hac hc => ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono _ _
      hac hc
  -- the honest ballots of slots `s` and `s + 1` are above `⟨b, PENDING⟩`
  have hNext := nextSlotBallot_above hv hnc hD hF hK hB hH hFrame hbH hs1 hg (by linarith) ha₀
    (ha₀z.trans (by linarith)) (hu.trans ha₀s.ge) ha₀s ha₀b (by linarith) hVoted hFs
  -- the reader's ticks at `T - Δ` and `T`
  have hc : (epbsSystem ep V).cDur (epbsContract ep) r = 19 * r.1.ΔAC := rfl
  obtain ⟨jT, hjT⟩ := List.mem_iff_getElem?.mp (hv.tick_total v T (by linarith) hTH hvT
    (hv6.2.2.2 T (max_le (by linarith) (by rw [hc]; linarith)) le_rfl))
  obtain ⟨kD, hkD⟩ := List.mem_iff_getElem?.mp (hv.tick_total v (T - r.1.ΔAC) (by linarith)
    (by linarith) (honest_le _ (by linarith))
    (hv6.2.2.2 _ (max_le (by linarith) (by rw [hc]; linarith)) (by linarith)))
  have hjTl : jT < r.2.events.length := (List.getElem?_eq_some_iff.mp hjT).1
  have hkDl : kD < r.2.events.length := (List.getElem?_eq_some_iff.mp hkD).1
  have hjT1 : r.2.cutTime (jT + 1) = T := Family.evtTime_of hjT
  have hkD1 : r.2.cutTime (kD + 1) = T - r.1.ΔAC := Family.evtTime_of hkD
  have hvjT : r.2.point.HonestAt v (r.2.cutTime jT) :=
    honest_le _ ((hcut (Nat.le_succ jT) hjTl).trans hjT1.le)
  -- the read frame facts (R5)
  have hfin := fun k (hk : k ≤ r.2.events.length) (hvk : r.2.point.HonestAt v (r.2.cutTime k))
      (hkT : r.2.cutTime k ≤ T) =>
    readerFinalized_below hv hnc hD hu hF hK hbH hs1 hNext hVoted ha₀ ha₀z ha₀s ha₀b hv6 hk hvk hkT
  obtain ⟨hbT, hFbT⟩ :=
    readerTick_holds hv hnc hD hu hF hK hbH hs1 hNext hVoted ha₀ ha₀z ha₀s ha₀b hv6 hjT
  obtain ⟨hFΨ, hbΨ, hextΨ, hviab⟩ :=
    readFrame_line hv hnc hD hu hF hK hbH hs1 hNext hVoted ha₀ ha₀z ha₀s ha₀b hv6
  -- horizon-honest slot-`s` ballots are PENDING
  have hPend : ∀ c jc, EmittedAt r c jc → c.slot = b.slot →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → c.target.status = .pending := by
    intro c jc hc hcs hch
    obtain ⟨qc, hqc, hec, -⟩ := emittedAt_iff.mp hc
    obtain ⟨X, hX, hXr⟩ := emitted_target_held hv hqc hec
    have hroot := healthyBallot_root hv hB hH hFrame hc hch (hcs ▸ emittedAt_seated hv hc) hcs
    have hXb : X = b := (heldBlocks_coherent hv hnc).1
      (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨_, _, hX⟩) (honestBlocks_subset_held hbH)
      (hXr.trans hroot)
    exact emitted_target_pending hv hc hX hXr (by rw [hXb, hcs])
  -- the locks before the regular tick are on `b`'s line (R4)
  have hlocks := readerLocks_at_tick hv hnc hD.2.2.1 hbH hFs (max_le hg4 hs0)
    (by rw [hT1']; exact hkD) (by rw [hT1]; exact hjT) (by rw [hT1]; exact hvT) hNext
    fun q j' hj' hq hk hqs st _ _ hf hsub => by
      have hj'1 : r.2.cutTime (j' + 1) ≤ T :=
        (hcut (by omega) hkDl).trans (by rw [hkD1]; linarith)
      exact unlock_of_view hv hnc hD hbH hs1 hg (by linarith)
        (fun c jc hc hch hseat hcs => healthyBallot_root hv hB hH hFrame hc hch hseat hcs) hPend
        (by omega) (honest_le _ hj'1) hq hk hqs (hfin _ (by omega) (honest_le _ hj'1) hj'1)
        hkDl (honest_le _ (by rw [hkD1]; linarith)) hf hsub
  have hanchor := readerAnchor_comparable hv hnc hjTl.le hvjT hbT hFbT hlocks
    (eraseState (Reads.atCut r v jT).node.ac) rfl T
  -- the regular tick's read (R1)
  have hST : slotStart r (b.slot + 1) + 2 * r.1.ΔAC = T := hT1
  obtain ⟨hLt, hsl, hlk, hlc, hS, hC, q, hq, hqk, hqs, hqf, hqh⟩ :=
    regularClose_read (s := b.slot) hv hD.2.2.1 (max_le hg4 hs0) (by rw [hST]; exact hjT)
      (by rw [hST]; exact hvT)
  rw [hST] at hLt hsl hlk hlc hS hC
  -- the batch votes in the regular view (R2)
  have hB1 := regularView_batch hv hnc hD hbH hB hH hFrame hg4 (by linarith) hq hqk hqs
    (by rw [hjT1]; exact hvT) (hfin _ hjTl (by rw [hjT1]; exact hvT) hjT1.le)
  rw [hqh] at hB1
  obtain ⟨hHs, hcard, hfault, hpart, hheld⟩ := hB1
  -- the erased tick frame
  obtain ⟨hΦfin, hΦinj, -, hΦanc, hΦlc⟩ := Family.frame_wellFormed_atCut r v jT
  obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r v jT)
  have hFb' : (Goldilocks.Node.frame (Reads.atCut r v jT).node).Anc
      (Goldilocks.Node.frame (Reads.atCut r v jT).node).F b := anc_toFrame hFbT
  have hroot : b.root ≠ ep.genesisRoot := fun he => by
    have hacc := Goldilocks.Store.accepted_tree _ _ _ _ hr
    have hbg := hacc.2.1.1 hbT hacc.2.2.1 he
    have : b.slot = 0 := by rw [hbg]; simp [Goldilocks.Params.genesisBlock]
    omega
  exact onChain_of_regular_chain (s := b.slot) (eraseState (Reads.atCut r v jT).node.ac)
    (eraseFrame (Goldilocks.Node.frame (Reads.atCut r v jT).node)) (r.2.sel (.c1 b.slot))
    _ ⟨hΦfin, hΦinj, hΦanc,
      ⟨eraseBlock b, ⟨b, ⟨hbT, hFbT⟩, rfl⟩, anc_erase hFb', rfl, Or.inl rfl⟩, hroot,
      hHs, hcard, hfault, hpart, hheld,
      AC.lockChain_of_locks_eq (A := (Reads.atCut r v jT).node.ac) rfl hΦlc, hanchor,
      hFΨ, hbΨ, hextΨ, hviab, regular_full_line_ready hv (Nat.findGreatest_le _) b,
      hS, hC, hLt, hsl, hlk, hlc⟩

end Consensus.EpbsGoldilocks

end
