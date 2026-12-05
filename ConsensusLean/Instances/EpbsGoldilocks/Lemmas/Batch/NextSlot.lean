module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReaderLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastLocksLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Honest ballots of the candidate's slot and the next are above the candidate

G4(b) conjunct 1's ballot step (`nextSlotBallot_above`), by strong induction on the event index:
a seated, horizon-honest ballot of slot `b.slot` is above `⟨b, PENDING⟩` (`healthyBallot_above`);
one of slot `b.slot + 1` is (`nextCast_above`), given the lines of the high joint locks
(`linesStep_of_line`) and of the pre-cast locks (`castLocks_comparable`), which follow from the
claim for the earlier events. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Goldilocks.AC

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The candidate's next-slot line before event `j`**: every seated, horizon-honest ballot of
slot `b.slot` or `b.slot + 1` emitted before event `j` is at or above `⟨b, PENDING⟩`. -/
def NextLineBefore (r : (epbsSystem ep V).Run) (b : Beacon (Fintype.card V)) (j : Nat) : Prop :=
  ∀ c jc, jc < j → EmittedAt r c jc → r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
    c.signer ∈ r.2.sel (.c1 c.slot) → b.slot ≤ c.slot → c.slot ≤ b.slot + 1 →
    RunExtends r ⟨b.root, .pending⟩ c.target

theorem nextLineBefore_iff {b : Beacon (Fintype.card V)} {j : Nat} : NextLineBefore r b j ↔
    ∀ c jc, jc < j → EmittedAt r c jc → r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
      c.signer ∈ r.2.sel (.c1 c.slot) → b.slot ≤ c.slot → c.slot ≤ b.slot + 1 →
      RunExtends r ⟨b.root, .pending⟩ c.target := Iff.rfl

/-- **An honest ballot emitted at an event before the start of slot `c + 1` has slot at most
`c`**: the cast is in its slot (`head_cast_sends`). -/
theorem emittedAt_slot_le (hv : (epbsSystem ep V).Valid r) {a : HeadVote (Fintype.card V)}
    {j : Nat} (ha : EmittedAt r a j) {c : Nat}
    (hj : evtTime r j < 4 * r.1.ΔAC * (c + 1 : Nat)) : a.slot ≤ c := by
  obtain ⟨q, hq, hem, -⟩ := emittedAt_iff.mp ha
  obtain ⟨-, -, hlo, -⟩ := head_cast_sends hv hq hem
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  by_contra h
  have : ((c + 1 : Nat) : Int) ≤ a.slot := by exact_mod_cast (by omega : c + 1 ≤ a.slot)
  have := mul_le_mul_of_nonneg_left this (by linarith : (0 : Int) ≤ 4 * r.1.ΔAC)
  linarith

/-- **The high joint locks are on the candidate's line given the next-slot line before an event.**
`hLinesStep` of `nextSlotBallot_above` at an event before the start of slot `b.slot + 2`, from
`rootsComparable_high`: a lock's counted ballot is horizon-honest, emitted before the event, of a
slot at least `b.slot`, so at most `b.slot + 1` and covered by `NextLineBefore`; it is seated
(`hSeat`), and `b`'s line is voted by `z` (`hVoted`). -/
theorem linesStep_of_line (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g aR : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    {b : Beacon (Fintype.card V)} (hbH : b ∈ HonestBlocks r) (hVoted : LineVotedBy r b z)
    (hSeat : ∀ c jc, EmittedAt r c jc → c.signer ∈ r.2.sel (.c1 c.slot))
    {j : Nat} (hjl : j < r.2.events.length)
    (hjt : evtTime r j < 4 * r.1.ΔAC * (b.slot + 2 : Nat)) (hjz : r.2.cutTime j ≤ z)
    (hL : NextLineBefore r b j) :
    ∀ l n, n ≤ j → HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n →
      RootsComparable r l.target.root b.root := by
  intro l n hn hl
  have hcoh := heldBlocks_coherent hv hnc
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  refine rootsComparable_high hv hnc hD hbH hF hK hVoted hl (hn.trans hjl.le)
    ((cutTime_le hv hn hjl.le).trans hjz) fun c jc hc hcH hjc hcs T hT hTr => ?_
  have hcj : jc < j := by omega
  have hsl : c.slot ≤ b.slot + 1 :=
    emittedAt_slot_le hv hc ((Family.evtTime_le_evtTime hv hcj.le hjl).trans_lt hjt)
  obtain ⟨B, -, hext⟩ := hL c jc hcj hc hcH (hSeat c jc hc) hcs hsl
  obtain ⟨C, hC, hCr, hbC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B, ∅⟩) hinj hbH hext
  obtain rfl : C = T := hinj hC hT (hCr.trans hTr.symm)
  exact Or.inr hbC


open Classical in
/-- **The pre-cast locks of an honest next-slot cast are on the candidate's line**
(`castLocks_comparable_gen` with the claim for the earlier events, `NextLineBefore`). -/
theorem castLocks_comparable (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {b : Beacon (Fintype.card V)} (hF : CommitteeHonestHalf r b.slot)
    {v : V} {j : Nat} (hjl : j < r.2.events.length)
    (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hhs : h.slot = b.slot + 1)
    (hsig : r.2.key h.signer = v) (IH : NextLineBefore r b j)
    (hOpt : ∀ q' ∈ Reads.talliesAt r v j, q'.kind = .optimistic → b.slot ≤ q'.slot →
      2 * ((r.2.sel (.c1 q'.slot)).filter
        (fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon)).card <
        min (Fintype.card V) ep.headSeats)
    {A : State (Fintype.card V)}
    (hlocks : ∀ l ∈ A.locks,
      (∃ l₀ ∈ (Reads.atCut r v j).node.ac.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧
        l₀.expiry = l.expiry ∧ LocalExtends (Reads.atCut r v (j + 1)) l.target l₀.target) ∨
      ∃ q' ∈ Reads.talliesAt r v j, q'.slot = l.slot ∧ (q'.kind = .optimistic → l.fast = true) ∧
        (∃ x, Compat.Confirms (Family.params (Reads.atCut r v j)) q' x ∧
          LocalExtends (Reads.atCut r v (j + 1)) l.target x) ∧
        (∀ B ∈ q'.frame.tree, ∃ D ∈ (Reads.atCut r v (j + 1)).node.fg.tree,
          eraseBlock D = eraseBlock B) ∧
        ∀ c ∈ q'.heads.held ∪ q'.heads.support, c.slot = q'.slot ∧ ∃ u, (c, u) ∈ A.heads)
    (hOwn : ∀ u, (h, u) ∉ A.heads) :
    ∀ l ∈ A.locks, b.slot ≤ l.slot → NodesComparable r ⟨b.root, .pending⟩ l.target := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨-, -, -, hhi⟩ := head_cast_sends hv hq hh
  rw [hhs] at hhi
  push_cast at hhi
  have hjt : evtTime r j < 4 * r.1.ΔAC * (b.slot + 2 : Nat) := by push_cast; linarith
  refine castLocks_comparable_gen hv hnc hF hjl hvh hq hh hhs hsig ?_ hOpt hlocks hOwn
  exact fun a jc hjc ha hah hs hb => nodesComparable_iff.mpr (Or.inl (nextLineBefore_iff.mp IH a jc
    hjc ha hah hs hb
    (emittedAt_slot_le hv ha ((Family.evtTime_le_evtTime hv hjc.le hjl).trans_lt hjt))))

/-- **Seated, horizon-honest ballots of the candidate's slot and the next are above it, from the
slot's casts.** `nextSlotBallot_above` with the Healthy batch premise replaced by what it is used
for: every horizon-honest seated ballot of slot `b.slot` names `⟨b, PENDING⟩` (`hCast`). -/
theorem nextSlotBallot_above_of_pending_casts (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    {b : Beacon (Fintype.card V)}
    (hCast : ∀ c jc, EmittedAt r c jc → r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
      c.signer ∈ r.2.sel (.c1 b.slot) → c.slot = b.slot → c.target = ⟨b.root, .pending⟩)
    (hbH : b ∈ HonestBlocks r) (hs1 : 1 ≤ b.slot)
    (hg : g ≤ 4 * r.1.ΔAC * (b.slot - 1 : Nat))
    (hbz : 4 * r.1.ΔAC * b.slot + 3 * r.1.ΔAC ≤ z)
    {a₀ : HeadVote (Fintype.card V)} {j₀ : Nat} (ha₀ : EmittedAt r a₀ j₀)
    (ha₀z : r.2.cutTime (j₀ + 1) ≤ z) (ha₀u : u ≤ a₀.slot) (ha₀s : a₀.slot = b.slot)
    (ha₀b : a₀.target.root = b.root) (hz5 : 4 * r.1.ΔAC * b.slot + 5 * r.1.ΔAC ≤ z)
    (hVoted : LineVotedBy r b z)
    (hFs : CommitteeHonestHalf r b.slot) :
    ∀ a j, EmittedAt r a j → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      a.signer ∈ r.2.sel (.c1 a.slot) → b.slot ≤ a.slot → a.slot ≤ b.slot + 1 →
      RunExtends r ⟨b.root, .pending⟩ a.target := by
  intro a j
  induction j using Nat.strong_induction_on generalizing a with
  | _ j ih =>
  intro ha hah hseat hlo hhi
  rcases (by omega : a.slot = b.slot ∨ a.slot = b.slot + 1) with has | has
  · rw [hCast a j ha hah (has ▸ hseat) has]
    exact ⟨b, hbH, .refl⟩
  obtain ⟨q, hq, hem, hqh⟩ := emittedAt_iff.mp ha
  obtain ⟨e, he, het⟩ := cast_event r hv hq hem
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hcutT : r.2.cutTime (j + 1) = q.time := by simpa only [Model.Run.cutTime, he] using het
  have hvh : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (j + 1)) := hcutT ▸ hqh
  have IH : NextLineBefore r b j := fun c jc hjc => ih jc hjc c
  -- horizon-honest slot-`b.slot` ballots name `⟨b, PENDING⟩`
  have hS2 : ∀ c jc, EmittedAt r c jc → c.slot = b.slot →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → c.target.status = .pending := by
    intro c jc hc hcs hch
    rw [hCast c jc hc hch (hcs ▸ emittedAt_seated hv hc) hcs]
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨-, hct, -, hhi⟩ := head_cast_sends hv hq hem
  have hjt : evtTime r j < 4 * r.1.ΔAC * (b.slot + 2 : Nat) := by
    rw [has] at hhi
    push_cast at hhi ⊢
    linarith
  have hseat := fun c jc (hc : EmittedAt r c jc) => emittedAt_seated hv hc
  -- the voter's finalized block before the event is below `b`
  have hvE : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) := hct ▸ hqh
  have hjz : evtTime r j ≤ z := by
    rw [has] at hhi
    push_cast at hhi
    linarith
  have hlines := linesStep_of_line hv hnc hD hF hK hbH hVoted hseat hjl hjt
    ((cutTime_le hv (Nat.le_succ j) hjl).trans hjz) IH
  have hvj : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime j) := fun hf =>
    hvh (r.2.point.faultyAt_mono
      (((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono j (j + 1)
        (Nat.le_succ j) hjl) hf)
  obtain ⟨q₀, hq₀, he₀, hh₀⟩ := emittedAt_iff.mp ha₀
  obtain ⟨T, hT, hTr⟩ := emitted_target_held hv hq₀ he₀
  have hTb : T = b := (heldBlocks_coherent hv hnc).1
    (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨_, _, hT⟩) (honestBlocks_subset_held hbH)
    (hTr.trans ha₀b)
  rw [hTb] at hT
  have hx : r.2.point.HonestAt (r.2.key a₀.signer) (r.2.cutTime (j₀ + 1)) := by
    obtain ⟨e₀, hev₀, het₀⟩ := cast_event r hv hq₀ he₀
    have : r.2.cutTime (j₀ + 1) = q₀.time := by simpa only [Model.Run.cutTime, hev₀] using het₀
    exact this ▸ hh₀
  have hbh := hHigh_of_drained hv hnc hD hF hK ha₀ ha₀z ha₀u hbH ha₀b hT
  have hslotj : ∀ B ∈ (Reads.atCut r (r.2.key a.signer) j).node.fg.tree, B.slot ≤ b.slot + 1 :=
    fun B hB => has ▸ castCut_slot_le hv hq hem B (Family.fg_blocks_mono hv _ (Nat.le_succ j) hB)
  have hA := attSourcedByLock_high hv hnc (resetCut_le_horizon hD)
    (highSourceFloor_of hv hnc hD hF)
  have hFb := finalized_anc_candidate_run hv hnc hD hA (emittedAt_lt_length hv ha₀) hx hT hbh
    hjl.le hvj hlines hslotj
  have hg4 : g ≤ 4 * r.1.ΔAC * b.slot := hg.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le b.slot 1) (by linarith))
  have hbj := nextCast_holds_candidate hv hnc hD hbH hg4 ha₀ ha₀s ha₀b hvE hjz hq hem has hFb
  -- the pre-cast locks (`castLocks_comparable`, with the own-ballot freshness)
  have hzH : z ≤ r.2.horizon := hD.2.2.2.2.2
  have hRun : ∃ A : State (Fintype.card V),
      WalkInput (Family.params (Reads.atCut r (r.2.key a.signer) j)) q false A ∧
      ∀ l ∈ A.locks, (Family.params (Reads.atCut r (r.2.key a.signer) j)).slot q.time - 1 ≤
          l.slot → (∃ B ∈ q.frame.tree, B.root = l.target.root) →
        NodesComparable r ⟨b.root, .pending⟩ l.target := by
    obtain ⟨A, hOwn, -, -, hsl, -, -, -, hWI, -, -, -, -, -, -, -, -, -, -, hlocks, -⟩ :=
      walkInput_of_head_cast_locks_own hv hq hem hvh
    refine ⟨A, hWI, fun l hl hls _ => ?_⟩
    have hst : (Family.params (Reads.atCut r (r.2.key a.signer) j)).slot q.time = b.slot + 1 :=
      hsl.symm.trans has
    refine castLocks_comparable hv hnc hFs hjl hvh hq hem has (emitted_signer_key hv hq hem) IH
      (fun q' hq' hk hlo => ?_) hlocks hOwn l hl (by omega)
    have hq'l := optimistic_slot_le_cast hv hq hem hq' hk
    refine (committeeHonestHalf_iff.mp hFs) q'.slot hlo ?_
    have hle : ((q'.slot : Nat) : Int) ≤ ((b.slot + 1 : Nat) : Int) := by
      exact_mod_cast (by omega : q'.slot ≤ b.slot + 1)
    have := mul_le_mul_of_nonneg_left hle (by linarith : (0 : Int) ≤ 4 * r.1.ΔAC)
    push_cast at this hz5
    linarith
  exact nextCast_above hv hnc hD hF hK hbH hs1 hg hbz ha₀ ha₀z ha₀u ha₀b
    (fun c jc hc hch hcs hcsl => by rw [hCast c jc hc hch hcs hcsl])
    hjl hvh hq hem has hbj hlines hS2
    (fun hbF => nextCast_ready hv hnc hD hbH hg4 ha₀ ha₀s ha₀b hvE hjz hq hem has hFb hbj
      fun st hf hlo hhi => by
        obtain ⟨st₀, hr₀, -, hf₀, hlo₀, -, hFF₀, hanc₀, -⟩ := Family.castStore_in_cut hq hem
        have hb₀ : st₀.Anc st₀.F b := hanc₀ _ (Goldilocks.Store.cache_invariants _ _ _ st₀ hr₀).1
          _ (hlo₀ hbj) (hFF₀.trans hbF)
        have hbq : eraseBlock b ∈ q.frame.tree := by rw [hf₀]; exact ⟨b, ⟨hlo₀ hbj, hb₀⟩, rfl⟩
        rw [hf] at hbq
        obtain ⟨X, ⟨hX, hFX⟩, hXe⟩ := hbq
        have hinj := (Goldilocks.Store.accepted_tree _ _ _ _
          (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key a.signer) (j + 1))).1).2.1.1
        obtain rfl : X = b := hinj (hhi hX) (hhi (hlo hbj)) (root_of_erase hXe)
        exact hFX)
    hRun


/-- **Seated, horizon-honest ballots of the candidate's slot and the next are above it.** In a
drained run with the Healthy batch premise for `⟨b, PENDING⟩`, an honest block `b` of slot at
least one, a seated-slot seed ballot naming `b` and `b`'s line voted by `z` (the drain at or after
`ts(b.slot) + 5Δ`), and the committee bound at `b.slot` (`hFs`). The pre-cast locks of a cast
are on `b`'s line from the earlier events (`castLocks_comparable`, with the cast fresh in its
pre-cast pool, `walkInput_of_head_cast_locks_own`). Horizon-honest slot-`b.slot` ballots name
`⟨b, PENDING⟩` (`healthyBallot_root`, `emitted_target_pending`). At an honest next-slot cast,
the voter's finalized block is below `b` (`finalized_anc_candidate_run`, with the high joint locks
from the earlier events, `linesStep_of_line`), so it holds `b` (`nextCast_holds_candidate`) and is
ready (`nextCast_ready`). -/
theorem nextSlotBallot_above (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    {b : Beacon (Fintype.card V)} {den : Nat} {full : Option (Beacon (Fintype.card V))}
    (hB : HealthyBatch ep r b.slot den ⟨b.root, .pending⟩ full)
    (hH : 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hFrame : ∀ (w : V) i, ∀ q ∈ Reads.talliesAt r w i, q.kind = .voter →
      (∃ a : HeadVote (Fintype.card V), q.emittedHead = some a ∧ a.slot = b.slot ∧
        Extends q.frame ⟨b.root, .pending⟩ a.target) →
      r.2.point.HonestAt w q.time →
      (∀ B ∈ q.frame.tree, 4 * r.1.ΔAC * B.slot ≤ q.time) ∧
        Set.InjOn (fun C : Beacon (Fintype.card V) => C.root) q.frame.tree ∧ b ∈ q.frame.tree)
    (hbH : b ∈ HonestBlocks r) (hs1 : 1 ≤ b.slot)
    (hg : g ≤ 4 * r.1.ΔAC * (b.slot - 1 : Nat))
    (hbz : 4 * r.1.ΔAC * b.slot + 3 * r.1.ΔAC ≤ z)
    {a₀ : HeadVote (Fintype.card V)} {j₀ : Nat} (ha₀ : EmittedAt r a₀ j₀)
    (ha₀z : r.2.cutTime (j₀ + 1) ≤ z) (ha₀u : u ≤ a₀.slot) (ha₀s : a₀.slot = b.slot)
    (ha₀b : a₀.target.root = b.root) (hz5 : 4 * r.1.ΔAC * b.slot + 5 * r.1.ΔAC ≤ z)
    (hVoted : LineVotedBy r b z)
    (hFs : CommitteeHonestHalf r b.slot) :
    ∀ a j, EmittedAt r a j → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      a.signer ∈ r.2.sel (.c1 a.slot) → b.slot ≤ a.slot → a.slot ≤ b.slot + 1 →
      RunExtends r ⟨b.root, .pending⟩ a.target := by
  refine nextSlotBallot_above_of_pending_casts hv hnc hD hF hK ?_ hbH hs1 hg hbz ha₀ ha₀z ha₀u ha₀s
    ha₀b hz5 hVoted hFs
  intro c jc hc hch hcs hcsl
  obtain ⟨qc, hqc, hec, -⟩ := emittedAt_iff.mp hc
  obtain ⟨T, hT, hTr⟩ := emitted_target_held hv hqc hec
  have hroot := healthyBallot_root hv hB hH hFrame hc hch hcs hcsl
  have hTb : T = b := (heldBlocks_coherent hv hnc).1
    (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨_, _, hT⟩) (honestBlocks_subset_held hbH)
    (hTr.trans hroot)
  have hpend := emitted_target_pending hv hc hT hTr (by rw [hTb, hcsl])
  cases hct : c.target with
  | mk tr ts =>
    rw [hct] at hroot hpend
    change tr = b.root at hroot
    change ts = .pending at hpend
    rw [hroot, hpend]

end Consensus.EpbsGoldilocks

end
