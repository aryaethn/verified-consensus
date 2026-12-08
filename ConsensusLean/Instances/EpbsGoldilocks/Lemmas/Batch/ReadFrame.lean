module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.NextSlotLine
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RefinedAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.FGLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The read frame of a regular beacon read

At the regular read `T = ts s + 6Δ` of slot `s = b.slot`, in a run drained to `T` (Joint's fault
bound `hF` and carry step `hK`), with the horizon-honest ballots of slots `s` and `s + 1` at or
above `⟨b, PENDING⟩` (`nextSlotBallot_above`'s conclusion), `b` voted by `T`, and a seed ballot of
slot `s` naming `b` cast by `ts s + Δ` (`readFrame_line`):

* the reader's store holds `b`: the seed's voter accepted `b` by `ts s + Δ`, and the block row of
  the network service relays it to the reader's tick at `T`, whose finalized tip is below `b`
  (`finalized_anc_candidate_run`);
* the finalized tip of the read store is below `b` (`finalized_anc_candidate`);
* `b`'s line is viable in the read store (`fg_line_viable_step`, the honest targets on `b`'s line
  from `honestTargetsOnLine_of_drained'`, `b`'s state above the reset height from
  `hHigh_of_drained`). -/

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- A store block of the initial cut is the genesis block, of slot `0`. -/
private theorem slot_zero_of_initial {y : V} {D : Beacon (Fintype.card V)}
    (h : D ∈ (Reads.atCut r y 0).node.fg.tree) : D.slot = 0 := by
  have h0 : (Reads.atCut r y 0).node.fg =
      Goldilocks.Store.init (epbsAC (Family.params (Reads.atCut r y 0))).genesisPayload := rfl
  change (Reads.atCut r y 0).node.fg.blocks D.root = some D at h
  rw [h0] at h
  unfold Goldilocks.Store.init at h
  dsimp only at h
  split_ifs at h
  obtain rfl := (Option.some.inj h).symm
  simp [Goldilocks.Params.genesisBlock]

/-- Cut times are monotone. -/
private theorem cutTime_mono' (hv : (epbsSystem ep V).Valid r) {a c : Nat} (hac : a ≤ c)
    (hc : c ≤ r.2.events.length) : r.2.cutTime a ≤ r.2.cutTime c :=
  ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono a c hac hc

/-- Store ancestry from the finalized tip is ancestry in the store's frame. -/
private theorem anc_toFrame {y : V} {K : Nat} {X : Beacon (Fintype.card V)}
    (h : (Reads.atCut r y K).node.fg.Anc (Reads.atCut r y K).node.fg.F X) :
    (Goldilocks.Node.frame (Reads.atCut r y K).node).Anc
      (Goldilocks.Node.frame (Reads.atCut r y K).node).F X := by
  induction h with
  | refl => exact .refl
  | @tail P Q hFP hp ih => exact ih.tail ⟨⟨hp.1, hFP⟩, ⟨hp.2.1, hFP.tail hp⟩, hp.2.2⟩

/-- All the read-frame facts, at the early reader cuts, before the regular tick and at the read. -/
private theorem readFrame_all (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {b : Beacon (Fintype.card V)} {g aR : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u (4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC)) (hu : u ≤ b.slot)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    (hb : b ∈ HonestBlocks r) (hs1 : 1 ≤ b.slot)
    (hNext : ∀ a j, EmittedAt r a j → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      a.signer ∈ r.2.sel (.c1 a.slot) → b.slot ≤ a.slot → a.slot ≤ b.slot + 1 →
      RunExtends r ⟨b.root, .pending⟩ a.target)
    (hVoted : LineVotedBy r b (4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC))
    {a₀ : HeadVote (Fintype.card V)} {j₀ : Nat} (ha₀ : EmittedAt r a₀ j₀)
    (ha₀z : r.2.cutTime (j₀ + 1) ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC) (ha₀s : a₀.slot = b.slot)
    (ha₀b : a₀.target.root = b.root)
    {v : V} (hv6 : ReadyRead ep r v (4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC)) :
    (∀ k, k ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime k) →
      r.2.cutTime k ≤ 4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v k).node.fg.F b) ∧
    (∀ jT, r.2.events[jT]? = some (.tick v (4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC)) →
      b ∈ (Reads.atCut r v jT).node.fg.tree ∧
        (Reads.atCut r v jT).node.fg.Anc (Reads.atCut r v jT).node.fg.F b) ∧
    (let L := localAt ep r v (4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC)
    let Ψ := Goldilocks.Node.frame L.node
    Ψ.F ∈ Ψ.tree ∧ b ∈ Ψ.tree ∧ Extends Ψ ⟨Ψ.F.root, .pending⟩ ⟨b.root, .pending⟩ ∧
      ∀ C ∈ Ψ.tree, Ψ.Anc Ψ.F C → Ψ.Anc C b → C ∈ Ψ.viableTree Ψ.tree) := by
  set T : Time := 4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC with hTdef
  have hΔ := r.1.ΔAC_pos
  have hcoh := heldBlocks_coherent hv hnc
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  have hT0 : (0 : Time) ≤ 4 * r.1.ΔAC * b.slot :=
    mul_nonneg (mul_nonneg (by decide) hΔ.le) (by positivity)
  have hTs2 : T < 4 * r.1.ΔAC * (b.slot + 1 + 1 : Nat) := by
    rw [hTdef]; push_cast; linarith
  have hg : g ≤ 4 * r.1.ΔAC * b.slot - r.1.ΔAC := by
    have h := hD.2.1
    have : (4 * r.1.ΔAC * u : Time) ≤ 4 * r.1.ΔAC * b.slot :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hu) (by linarith)
    linarith
  have hA := attSourcedByLock_high hv hnc (resetCut_le_horizon hD) (highSourceFloor_of hv hnc hD hF)
  -- the high joint locks held before a cut of time at most `T` are on `b`'s line
  have hlines : ∀ K, K ≤ r.2.events.length → (∀ jc < K, evtTime r jc ≤ T) → ∀ l n, n ≤ K →
      HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n →
      RootsComparable r l.target.root b.root := by
    intro K hKl hKc l n hn hl
    have hnz : r.2.cutTime n ≤ T := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · change (0 : Time) ≤ T; linarith
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        exact hKc m (by omega)
    refine rootsComparable_high hv hnc hD hb hF hK hVoted hl (hn.trans hKl) hnz
      fun c jc hc hcH hjc hcs T' hT' hTr => ?_
    have hsl : c.slot ≤ b.slot + 1 :=
      emittedAt_slot_le hv hc ((hKc jc (lt_of_lt_of_le hjc hn)).trans_lt hTs2)
    obtain ⟨B', -, hext⟩ := hNext c jc hc hcH (emittedAt_seated hv hc) hcs hsl
    obtain ⟨C, hC, hCr, hbC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B', ∅⟩) hinj hb hext
    obtain rfl : C = T' := hinj hC hT' (hCr.trans hTr.symm)
    exact Or.inr hbC
  -- blocks of a store at a cut of time at most `T` have slot at most `s + 1`
  have hslot : ∀ y K, K ≤ r.2.events.length → (∀ jc < K, evtTime r jc ≤ T) →
      ∀ B ∈ (Reads.atCut r y K).node.fg.tree, B.slot ≤ b.slot + 1 := by
    intro y K hKl hK
    have hls := Family.lockSlot_atCut r hv y hKl (b.slot + 1) fun j hj e he _ _ => by
      have := hK j hj
      rw [Family.evtTime_of he] at this
      exact this.trans_lt hTs2
    exact (AC.lockSlot_iff.mp hls).1
  -- `b`'s state above the reset height in every store holding it
  have hHigh : ∀ y K, b ∈ (Reads.atCut r y K).node.fg.tree →
      resetHeight r g + 1 ≤ ((Reads.atCut r y K).node.fg.σ b.root).h := fun y K hbk =>
    hHigh_of_drained hv hnc hD hF hK ha₀ (ha₀z.trans (by linarith)) (hu.trans ha₀s.ge) hb ha₀b hbk
  -- the seed's voter holds `b` after its cast, by `ts s + Δ`
  obtain ⟨q, hq, hem, hqh⟩ := emittedAt_iff.mp ha₀
  obtain ⟨e₀, he₀, he₀t⟩ := cast_event r hv hq hem
  have hj₀l : j₀ < r.2.events.length := (List.getElem?_eq_some_iff.mp he₀).1
  have hj₀t : r.2.cutTime (j₀ + 1) = q.time := by
    simpa only [Model.Run.cutTime, he₀] using he₀t
  have hxj : r.2.point.HonestAt (r.2.key a₀.signer) (r.2.cutTime (j₀ + 1)) := hj₀t ▸ hqh
  obtain ⟨T₀, hT₀, hT₀r⟩ := emitted_target_held hv hq hem
  have hbx : b ∈ (Reads.atCut r (r.2.key a₀.signer) (j₀ + 1)).node.fg.tree := by
    obtain rfl : T₀ = b := hinj (store_subset_honestBlocks hv hj₀l hxj hT₀) hb
      (hT₀r.trans ha₀b)
    exact hT₀
  -- its acceptance of `b`
  obtain ⟨i, hij, hacc⟩ : ∃ i < j₀ + 1, AcceptAt r (r.2.key a₀.signer) i b := by
    rcases Family.tree_first (r.2.key a₀.signer) hbx with h0 | ⟨i, hi, hn, hp⟩
    · have := slot_zero_of_initial h0; omega
    · exact ⟨i, hi, (Family.new_block hv (r.2.key a₀.signer) hn hp).1⟩
  have hil : i < r.2.events.length := by omega
  have hit : evtTime r i ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC :=
    (cutTime_mono' hv (by omega : i + 1 ≤ j₀ + 1) hj₀l).trans ha₀z
  have hxi : r.2.point.HonestAt (r.2.key a₀.signer) (evtTime r i) :=
    fun hf => hxj (r.2.point.faultyAt_mono (cutTime_mono' hv (by omega) hj₀l) hf)
  have hTH : T ≤ r.2.horizon := hv6.2.1
  have hvT : r.2.point.HonestAt v T := hv6.2.2.1
  have hbefore' : ∀ k, k ≤ r.2.events.length → r.2.cutTime k ≤ T → ∀ jc < k, evtTime r jc ≤ T :=
    fun k hk hkT jc hjc => (cutTime_mono' hv (by omega : jc + 1 ≤ k) hk).trans hkT
  -- the reader's finalized tip at its cuts up to `T` is below `b`
  have hAfin : ∀ k, k ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime k) →
      r.2.cutTime k ≤ T → Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v k).node.fg.F b :=
    fun k hk hvk hkT => finalized_anc_candidate_run hv hnc hD hA hj₀l hxj hbx
      (hHigh (r.2.key a₀.signer) _ hbx) hk hvk (hlines k hk (hbefore' k hk hkT))
      (hslot v k hk (hbefore' k hk hkT))
  -- the block row relays `b` to the reader before its tick at `T`
  have hBtick : ∀ jT, r.2.events[jT]? = some (.tick v T) →
      b ∈ (Reads.atCut r v jT).node.fg.tree ∧
        (Reads.atCut r v jT).node.fg.Anc (Reads.atCut r v jT).node.fg.F b := by
    intro jT hjT
    have hjTl : jT < r.2.events.length := (List.getElem?_eq_some_iff.mp hjT).1
    have hjTt : evtTime r jT = T := Family.evtTime_of hjT
    have hcj : r.2.cutTime jT ≤ T :=
      (cutTime_mono' hv (Nat.le_succ jT) hjTl).trans hjTt.le
    have hvj : r.2.point.HonestAt v (r.2.cutTime jT) :=
      fun hf => hvT (r.2.point.faultyAt_mono hcj hf)
    have hdl : deadline r v jT (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r jT := by
      refine (Family.deadline_le (S := max g 0) fun j hj hR => ?_).trans ?_
      · have hjt : evtTime r j ≤ T := (Family.evtTime_le_evtTime hv hj hjTl).trans hjTt.le
        exact hD.2.2.2.1.2.2.2.2.2 v j (fun hf => hvT (r.2.point.faultyAt_mono hjt hf)) hR hjt
      · rw [hjTt]
        have : max (max (evtTime r i) g) (max g 0) ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC :=
          max_le (max_le hit (by linarith)) (max_le (by linarith) (by linarith))
        linarith
    obtain ⟨k', hk', hacc', hlt⟩ := hD.2.2.2.1.1.block (r.2.key a₀.signer) i b hxi (Or.inl hacc)
      v jT (by rw [hjTt]; exact hvT) (Family.tick_isCall hv hjT) (by rw [hjTt]) hdl
      (hAfin jT hjTl.le hvj hcj)
    have hk'T : evtTime r k' < evtTime r jT :=
      hlt.trans_le ((Family.deadline_mono hv hk' _ _).trans hdl)
    have hk'j : k' < jT := by
      rcases hk'.lt_or_eq with h | rfl
      · exact h
      · exact absurd hk'T (lt_irrefl _)
    have hbj : b ∈ (Reads.atCut r v jT).node.fg.tree :=
      Family.fg_blocks_mono hv v (by omega) (Family.accept_tree hv hacc')
    exact ⟨hbj, finalized_anc_candidate hv hnc hD hA hj₀l hxj hbx
      (hHigh (r.2.key a₀.signer) _ hbx) hjTl.le hvj (hlines jT hjTl.le (hbefore' jT hjTl.le hcj))
      hbj (hslot v jT hjTl.le (hbefore' jT hjTl.le hcj))⟩
  refine ⟨hAfin, hBtick, ?_⟩
  intro L Ψ
  -- the reader's tick at `T`
  have hc0 : 0 ≤ (epbsSystem ep V).cDur (epbsContract ep) r :=
    mul_nonneg (Int.natCast_nonneg _) r.1.ΔAC_pos.le
  obtain ⟨kT, hkT⟩ := List.mem_iff_getElem?.mp (hv.tick_total v T (by linarith) hTH hvT
    (hv6.2.2.2 T (max_le (by linarith) (by linarith)) le_rfl))
  have hkTl : kT < r.2.events.length := (List.getElem?_eq_some_iff.mp hkT).1
  have hkTt : evtTime r kT = T := Family.evtTime_of hkT
  have hkK : kT < ((epbsSystem ep V).trace r).endCut T := event_lt_endCut hkTl hkTt.le
  -- the read store holds `b`
  set K := ((epbsSystem ep V).trace r).endCut T with hKdef
  have hKl : K ≤ r.2.events.length := Nat.findGreatest_le _
  have hbK : b ∈ (Reads.atCut r v K).node.fg.tree :=
    Family.fg_blocks_mono hv v (by omega) (hBtick kT hkT).1
  have hKT : ∀ jc < K, evtTime r jc ≤ T := fun jc hjc => by
    have hne : K ≠ 0 := by omega
    have hle : r.2.cutTime K ≤ T := Nat.findGreatest_of_ne_zero rfl hne
    obtain ⟨m, hm⟩ : ∃ m, K = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
    rw [hm] at hle hKl
    exact (Family.evtTime_le_evtTime hv (by omega) (by omega)).trans hle
  have hcutK : r.2.cutTime K ≤ T := by
    have hne : K ≠ 0 := by omega
    exact Nat.findGreatest_of_ne_zero rfl hne
  have hvK : r.2.point.HonestAt v (r.2.cutTime K) :=
    fun hf => hvT (r.2.point.faultyAt_mono hcutK hf)
  -- the read store's finalized tip is below `b`
  have hFbK : (Reads.atCut r v K).node.fg.Anc (Reads.atCut r v K).node.fg.F b :=
    finalized_anc_candidate hv hnc hD hA hj₀l hxj hbx (hHigh (r.2.key a₀.signer) _ hbx) hKl hvK
      (hlines K hKl hKT) hbK (hslot v K hKl hKT)
  -- `b`'s line is viable in the read store
  have hLine : LineKeptByHonest r b T := by
    refine lineKeptByHonest_iff.mpr fun c jc hc hcH hjc hcs T' hT' hTr => ?_
    have hjcl : jc < r.2.events.length := emittedAt_lt_length hv hc
    have hsl : c.slot ≤ b.slot + 1 := emittedAt_slot_le hv hc (hjc.trans_lt hTs2)
    obtain ⟨B', -, hext⟩ := hNext c jc hc hcH (emittedAt_seated hv hc) hcs hsl
    obtain ⟨C, hC, hCr, hbC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B', ∅⟩) hinj hb hext
    obtain rfl : C = T' := hinj hC hT' (hCr.trans hTr.symm)
    exact Or.inr hbC
  have hTL := honestTargetsOnLine_of_drained' hv hnc hD hb hF hK hVoted hLine hKl hcutK
  have hbv := fg_line_viable_step hv hD hb K hKl hTL v hvK b hbK hFbK .refl (hHigh v K hbK)
  obtain ⟨hr, hBound, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r v K)
  have hFmem : (Reads.atCut r v K).node.fg.F ∈ (Reads.atCut r v K).node.fg.tree :=
    (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  change (Goldilocks.Node.frame (Reads.atCut r v K).node).F ∈
      (Goldilocks.Node.frame (Reads.atCut r v K).node).tree ∧
    b ∈ (Goldilocks.Node.frame (Reads.atCut r v K).node).tree ∧
    Extends (Goldilocks.Node.frame (Reads.atCut r v K).node)
      ⟨(Goldilocks.Node.frame (Reads.atCut r v K).node).F.root, .pending⟩ ⟨b.root, .pending⟩ ∧
    ∀ C ∈ (Goldilocks.Node.frame (Reads.atCut r v K).node).tree,
      (Goldilocks.Node.frame (Reads.atCut r v K).node).Anc
        (Goldilocks.Node.frame (Reads.atCut r v K).node).F C →
      (Goldilocks.Node.frame (Reads.atCut r v K).node).Anc C b →
      C ∈ (Goldilocks.Node.frame (Reads.atCut r v K).node).viableTree
        (Goldilocks.Node.frame (Reads.atCut r v K).node).tree
  refine ⟨⟨hFmem, .refl⟩, ⟨hbK, hFbK⟩, ?_, fun C hC hFC hCB => ?_⟩
  · refine extends_pending_of_anc (fun hp => ?_) (anc_toFrame hFbK)
    obtain ⟨st, hs⟩ := boundTree_iff.mp hBound _ hp.2.1.1 _ hp.1.1 hp.2.2
    refine ⟨hs.2.1, ?_⟩
    cases st with
    | pending => exact hs.2.2.elim
    | full => exact Or.inr hs.2.2
    | empty => exact Or.inl hs.2.2
  · obtain ⟨-, -, W, -, hWv, hBW⟩ := hbv
    exact ⟨hC, hFC, W, ⟨hWv.1, hWv.2.1⟩, hWv, hCB.trans hBW⟩

/-- **The read frame of a regular beacon read**: at the regular read `T = ts s + 6Δ`, the read
store holds `b` above its finalized tip, and `b`'s line is viable there. -/
theorem readFrame_line (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {b : Beacon (Fintype.card V)} {g aR : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u (4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC)) (hu : u ≤ b.slot)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    (hb : b ∈ HonestBlocks r) (hs1 : 1 ≤ b.slot)
    (hNext : ∀ a j, EmittedAt r a j → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      a.signer ∈ r.2.sel (.c1 a.slot) → b.slot ≤ a.slot → a.slot ≤ b.slot + 1 →
      RunExtends r ⟨b.root, .pending⟩ a.target)
    (hVoted : LineVotedBy r b (4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC))
    {a₀ : HeadVote (Fintype.card V)} {j₀ : Nat} (ha₀ : EmittedAt r a₀ j₀)
    (ha₀z : r.2.cutTime (j₀ + 1) ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC) (ha₀s : a₀.slot = b.slot)
    (ha₀b : a₀.target.root = b.root)
    {v : V} (hv6 : ReadyRead ep r v (4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC)) :
    let L := localAt ep r v (4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC)
    let Ψ := Goldilocks.Node.frame L.node
    Ψ.F ∈ Ψ.tree ∧ b ∈ Ψ.tree ∧ Extends Ψ ⟨Ψ.F.root, .pending⟩ ⟨b.root, .pending⟩ ∧
      ∀ C ∈ Ψ.tree, Ψ.Anc Ψ.F C → Ψ.Anc C b → C ∈ Ψ.viableTree Ψ.tree :=
  (readFrame_all hv hnc hD hu hF hK hb hs1 hNext hVoted ha₀ ha₀z ha₀s ha₀b hv6).2.2

/-- **The reader's finalized tip is below `b` at its cuts up to the regular read.** -/
theorem readerFinalized_below (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {b : Beacon (Fintype.card V)} {g aR : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u (4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC)) (hu : u ≤ b.slot)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    (hb : b ∈ HonestBlocks r) (hs1 : 1 ≤ b.slot)
    (hNext : ∀ a j, EmittedAt r a j → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      a.signer ∈ r.2.sel (.c1 a.slot) → b.slot ≤ a.slot → a.slot ≤ b.slot + 1 →
      RunExtends r ⟨b.root, .pending⟩ a.target)
    (hVoted : LineVotedBy r b (4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC))
    {a₀ : HeadVote (Fintype.card V)} {j₀ : Nat} (ha₀ : EmittedAt r a₀ j₀)
    (ha₀z : r.2.cutTime (j₀ + 1) ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC) (ha₀s : a₀.slot = b.slot)
    (ha₀b : a₀.target.root = b.root)
    {v : V} (hv6 : ReadyRead ep r v (4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC))
    {k : Nat} (hk : k ≤ r.2.events.length)
    (hvk : r.2.point.HonestAt v (r.2.cutTime k))
    (hkT : r.2.cutTime k ≤ 4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC) :
    Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v k).node.fg.F b :=
  (readFrame_all hv hnc hD hu hF hK hb hs1 hNext hVoted ha₀ ha₀z ha₀s ha₀b hv6).1 k hk hvk hkT

/-- **The reader holds `b` above its finalized tip before its regular tick**: the block row
relays `b` at an event strictly before the tick. -/
theorem readerTick_holds (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {b : Beacon (Fintype.card V)} {g aR : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u (4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC)) (hu : u ≤ b.slot)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    (hb : b ∈ HonestBlocks r) (hs1 : 1 ≤ b.slot)
    (hNext : ∀ a j, EmittedAt r a j → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      a.signer ∈ r.2.sel (.c1 a.slot) → b.slot ≤ a.slot → a.slot ≤ b.slot + 1 →
      RunExtends r ⟨b.root, .pending⟩ a.target)
    (hVoted : LineVotedBy r b (4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC))
    {a₀ : HeadVote (Fintype.card V)} {j₀ : Nat} (ha₀ : EmittedAt r a₀ j₀)
    (ha₀z : r.2.cutTime (j₀ + 1) ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC) (ha₀s : a₀.slot = b.slot)
    (ha₀b : a₀.target.root = b.root)
    {v : V} (hv6 : ReadyRead ep r v (4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC)) {jT : Nat}
    (hjT : r.2.events[jT]? = some (.tick v (4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC))) :
    b ∈ (Reads.atCut r v jT).node.fg.tree ∧
      (Reads.atCut r v jT).node.fg.Anc (Reads.atCut r v jT).node.fg.F b :=
  (readFrame_all hv hnc hD hu hF hK hb hs1 hNext hVoted ha₀ ha₀z ha₀s ha₀b hv6).2.1 jT hjT

end Consensus.EpbsGoldilocks

end
