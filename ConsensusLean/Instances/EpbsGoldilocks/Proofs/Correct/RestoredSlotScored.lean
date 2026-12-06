module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCastService
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutagePostWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.WalkViews
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastBeacon
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ReselectCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTallyNative
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.PrefixSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Settlement
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.EarlierFullReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HeadEmitted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageInteriorSlow
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutagePreTallyLocks
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderObligations
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderRegular
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderTiming
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReadPoint
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy

/-! # The slot-`s` votes in every honest slot-`(s + 1)` cast view

The `scored` input of `restored_early_timing`: at a restored slot `s` (`b₁ ≤ ts s + Δ`), every
honest slot-`(s + 1)` HEAD cast's recorded scored declaration splits its participants into `H`
(the slot-`s` seats ready at the cast's time) and fewer others, with `H` among the participants,
and each `H`-signed held ballot an honest slot-`s` emission by `ts s + Δ` above `P`. The holders
cast by `ts s + Δ` (`restored_cast_prev_holder`), post-stop service relays the ballots to the
joined caster before the freeze, and the outage counts give `|O| < |H|`
(`outage_vote_signer_counts`, at the cast's time); `carry` is needed only for those holders, ready
at the recipient cast's time. Every honest slot-`(s + 1)` cast is covered,
emitting or not before `y`'s; only emitting casts are needed, since locks, toFG sources and
anchors above a block descend from honest HEAD targets. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- Composing the strict-cut path with the replayed floor gives ordinary honest-block ancestry. -/
private theorem restored_cast_floor_ancestry' {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {y : V} {i p : Nat} (honest : HonestCut r y (i + 1)) {P a : Node}
    (floor : RunExtends r ⟨(fgBeforeCall r y i p).F.root, .pending⟩ P)
    (path : RunExtends r P a) :
    ∀ B ∈ HonestBlocks r, B.root = a.root →
      Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r y i p).F B := by
  intro B hB hBr
  obtain ⟨K, _, hpath⟩ := runExtends_iff.mp (runExtends_trans floor path)
  have hr := reachable_fgBeforeCall (r := r) y i p
  have hF := (Store.cache_invariants _ _ _ _ hr).1
  have hFH := honestBlocks_of_cut clean.1 honest ((fgBeforeCall_tree_bounds y i p).2 hF)
  change Extends _ _ ⟨a.root, a.status⟩ at hpath
  rw [← hBr] at hpath
  obtain ⟨A, hA, hAr, hAB⟩ := anc_of_extends_to (Φ := ⟨HonestBlocks r, K, ∅⟩)
    (honestBlocks_coherent clean).1 hB hpath
  rwa [(honestBlocks_coherent clean).1 hA hFH hAr] at hAB

private theorem restored_cast_initial_block_stamp' {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) {x y : V} {j : Nat} {B : Beacon (Fintype.card V)}
    (hg : B ∈ (Reads.atCut r x 0).node.fg.tree) :
    (eraseBlock B, 0) ∈ (Reads.atCut r y j).node.ac.blocks := by
  have hy : B ∈ (Reads.atCut r y 0).node.fg.tree := hg
  obtain ⟨u, hu⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y 0)).1 B hy
  change (eraseBlock B, u) ∈ [((Family.params (Reads.atCut r y 0)).toParams.genesisBlock
    (epbsAC (Family.params (Reads.atCut r y 0))).genesisPayload, (0 : Time))] at hu
  obtain rfl : u = 0 := (Prod.mk.inj (List.mem_singleton.mp hu)).2
  exact Family.blocks_persist hv y (Nat.zero_le j) hu

-- `pre` is kept so the statement matches its consumer; the proof needs only post-stop service.
set_option linter.unusedVariables false in
open Classical in
/-- **Every honest slot-`(s + 1)` cast view holds the ready slot-`s` holders' ballots above `P`,
outnumbering the others.** The cast must be honest at its time, and its finalized block must be
at or below `P`: a holder's ballot is held only when its target is in the cast's frame. -/
theorem restored_slot_scored {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {avail : PayloadId → Time → Prop} (adm : Admissible ep r avail) {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) (pre : ACServiceBefore r b₀) (post : PostStopService r b₁)
    {s : Nat} (restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC) {P : Node}
    (carry : ∀ (w c : HeadVote (Fintype.card V)) (k m : Nat), EmittedAt r w k → w.slot = s + 1 →
      EmittedAt r c m → c.slot = s →
      let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
      let cc := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
      r.2.key c.signer ∈ (r.2.point.retain (evtTime r k)).readyAt cc (evtTime r k) →
      RunExtends r P c.target) :
    ∀ (w : HeadVote (Fintype.card V)) (k : Nat) (qw : Tally (Fintype.card V)),
      qw ∈ Reads.talliesAt r (r.2.key w.signer) k → qw.emittedHead = some w → w.slot = s + 1 →
      r.2.point.HonestAt (r.2.key w.signer) (evtTime r k) →
      RunExtends r ⟨qw.frame.F.root, .pending⟩ P →
      ∃ H O : Finset (Fin (Fintype.card V)), O.card < H.card ∧ H ⊆ qw.heads.participants ∧
        qw.heads.participants ⊆ H ∪ O ∧
        ∀ c ∈ qw.heads.held, c.signer ∈ H → ∃ m, EmittedAt r c m ∧
          RunExtends r P c.target ∧ evtTime r m ≤ 4 * r.1.ΔAC * s + r.1.ΔAC := by
  intro w k qw hq hqw slot honest floor
  have hv := clean.1
  let d := evtTime r k
  let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
  let cc := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
  let K := r.2.sel (.c1 s)
  let H := K.filter fun k' => r.2.key k' ∈ (r.2.point.retain d).readyAt cc d
  let O := K.filter fun k' => r.2.key k' ∈ ((r.2.point.retain d).awakeIn (max 0 (d - η)) d \
    (r.2.point.retain d).readyAt cc d) ∪ r.2.point.faultyAt d
  obtain ⟨send, htime, lo, hi⟩ := head_cast_sends hv hq hqw
  have hl := send.2.1
  have honestCut : HonestCut r (r.2.key w.signer) (k + 1) :=
    ⟨Nat.succ_le_of_lt hl, by change r.2.point.HonestAt _ (evtTime r k); exact honest⟩
  have he : EmittedAt r w k := emittedAt_iff.mpr ⟨qw, hq, hqw, by rw [← htime]; exact honest⟩
  obtain ⟨p, e, ℓ, W, log, cut, cast, frame, joined, delta, qs, views, preH, pool, blocks, env⟩ :=
    restored_cast_voter_pool hv hq hqw honest
  have hΔ := r.1.ΔAC_pos
  have hpos : 1 ≤ s := by
    by_contra h0
    obtain rfl : s = 0 := by omega
    obtain ⟨hT, lag, stopOrder, _⟩ := hout.1
    change T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ at lag
    push_cast at lag restore
    have hk : (2 : Time) ≤ ep.k := by exact_mod_cast ep.two_le_k
    nlinarith
  have floorℓ : RunExtends r ⟨ℓ.frame.F.root, .pending⟩ P := by
    rw [frame] at floor
    exact floor
  have floor' := (acCall_frame_eq_replay log cut) ▸ floorℓ
  have support : ∀ k' ∈ H, ∃ j a, a.signer = k' ∧ EmittedAt r a j ∧ RunExtends r P a.target ∧
      evtTime r j ≤ 4 * r.1.ΔAC * s + r.1.ΔAC ∧ a ∈ qw.heads.held ∧
      ∀ b ∈ qw.heads.held, b.signer = k' → b = a := by
    intro k' hk'
    obtain ⟨hseat, hready⟩ := Finset.mem_filter.mp hk'
    obtain ⟨j, a, _, signer, label, emitted, time⟩ :=
      restored_cast_prev_holder hv he slot hpos hseat hready
    have ready : r.2.key a.signer ∈ (r.2.point.retain d).readyAt cc d := signer.symm ▸ hready
    have path := carry w a k j he slot emitted label ready
    have ha : r.2.point.HonestAt (r.2.key a.signer) d := (Finset.mem_filter.mp ready).2.1
    obtain ⟨held, _, unique, -⟩ := restored_cast_prev_support clean adm post hq hqw ha
      (slot.trans (congrArg (· + 1) label).symm) (label.symm ▸ restore) emitted p e ℓ W log cut
      cast frame joined delta qs views preH pool blocks env
      (restored_cast_floor_ancestry' clean honestCut floor' path)
      (fun B hB => ⟨0, restored_cast_initial_block_stamp' hv hB, le_rfl⟩)
    exact ⟨j, a, signer, emitted, path, time, held,
      fun b hb hbk => unique b hb (hbk.trans signer.symm)⟩
  have hor : d ≤ r.2.horizon :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon (k + 1) hl
  change 4 * r.1.ΔAC * w.slot ≤ d at lo
  change d ≤ 4 * r.1.ΔAC * w.slot + r.1.ΔAC at hi
  rw [slot] at lo hi
  push_cast at lo hi
  have lower : max 0 (d - η) ≤ 4 * r.1.ΔAC * s := by
    apply max_le (by positivity)
    have hη : 5 * r.1.ΔAC ≤ η := by
      dsimp only [η]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := Time) ep.k) hΔ.le]
    linarith
  have hne : K.Nonempty := Finset.card_pos.mp (by
    change 0 < (r.2.sel (.c1 s)).card
    rw [show (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) from hv.selValid (.c1 s)]
    exact lt_min ep.headSeats_pos (Fintype.card_pos_iff.mpr ⟨r.2.key w.signer⟩))
  have count : O.card < H.card := (outage_vote_signer_counts hout s d hor hne
    ⟨lower.trans (by linarith), by linarith⟩).1
  have hs : (Family.params (Reads.atCut r (r.2.key w.signer) k)).slot qw.time = s + 1 :=
    (cast_times hv hq hqw (by omega)).1.trans slot
  have backed a (ha : a ∈ qw.heads.held) :
      a.slot = s ∧ (Reads.atCut r (r.2.key w.signer) (k + 1)).node.ac.heads.counts a := by
    rw [views] at ha
    obtain ⟨haS, haP⟩ := AC.views_held_counts ha
    rw [hs, Nat.add_sub_cancel] at haS
    exact ⟨haS, AC.counts_mono haP pool⟩
  have parts : qw.heads.participants ⊆ H ∪ O :=
    (outage_declaration_signers hv (Nat.succ_le_of_lt hl) backed lower le_rfl).1
  refine ⟨H, O, count, fun k' hk' => ?_, parts, fun c hc hcH => ?_⟩
  · obtain ⟨_, a, signer, _, _, _, held, _⟩ := support k' hk'
    exact Finset.mem_image.mpr ⟨a, held, signer⟩
  · obtain ⟨j, a, _, emitted, path, time, _, unique⟩ := support c.signer hcH
    obtain rfl := unique c hc rfl
    exact ⟨j, emitted, path, time⟩

end Consensus.EpbsGoldilocks.Correct

end
