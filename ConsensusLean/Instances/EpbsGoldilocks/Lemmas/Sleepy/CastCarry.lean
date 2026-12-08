module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotStore
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HeadEmitted
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SlottedConfirmation
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.RestrictedViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.EarlierFullReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.VoterDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotWalk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusChoice
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SuccessorCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.RefinedSubset
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.WalkViews
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ChildBinds
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CoverThrough
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticSupporter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusFirst
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTallyNative
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SlotStartOwn
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum

/-! # The Sleepy directed carry at one cast

Strict event-index induction (`sleepy_votesBefore`) carries the exact refined origin to
every honest later-slot HEAD. If the origin is below the cast root, the cast already extends it.
Otherwise the walk needs compatible locks, restricted viability and pre-freeze receipts on the
origin line, and enough predecessor votes to carry that line through the walk. The predecessor
cover comes from the strict-cut induction for older origins and from receipt transport for
adjacent regular or optimistic origins. -/

set_option linter.style.longFile 2100

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- The call-time finalized block compares with the origin at its exact status.
If the justified block conflicts, no honest attestation in the cast store can name
it. Its entry would then be kept without increasing height, contradicting justification. -/
theorem cast_root_compatible_with_origin (sleepy : SleepyRun r) {v : V} {j : Nat}
    (hj : j < r.2.events.length) (hy : r.2.point.HonestAt v (evtTime r j))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) {x : Node}
    (hg : RunExtends r ⟨ep.genesisRoot, .pending⟩ x)
    (hP : ∀ c, EventWithin r j c → CompatibleNodes r x c) :
    CompatibleNodes r x ⟨q.frame.F.root, .pending⟩ := by
  have hv := sleepy.1.1
  obtain ⟨st, hr, _, hfr, _, hhi, _, _, _⟩ := Family.castStore_in_cut hq ha
  have hsub := hhi.trans (store_subset_honestBlocks hv (Nat.succ_le_of_lt hj) hy)
  let H : Set (Fin (Fintype.card V)) := {i | r.2.point.HonestAt (r.2.key i) r.2.horizon}
  have hF : Hᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
    ext i
    simp [H, EnvPoint.HonestAt]
  have hcard : Hᶜ.ncard = r.2.point.faultCount r.2.horizon := by
    rw [hF, Set.ncard_preimage_of_injective_subset_range r.2.key.injective,
      Set.ncard_coe_finset]
    · rfl
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have h0 := laws.cutTime_zero ▸ (laws.cutTime_mono 0 (j + 1) (Nat.zero_le _) hj).trans
    (laws.cutTime_le_horizon (j + 1) hj)
  have hquorum : Hᶜ.ncard < (Family.params (Reads.atCut r v (j + 1))).toParams.fg.q := by
    rw [hcard]
    change r.2.point.faultCount r.2.horizon < (2 * Fintype.card V + 2) / 3
    have := sleepy_faults_half sleepy h0
    omega
  obtain ⟨hFm, hJm, hFJ, ⟨B, hB, hBJ, _⟩, _⟩ := Goldilocks.Store.cache_invariants _ _ _ st hr
  obtain ⟨E, hE, hEr, hEB, hentry⟩ := ProtocolBlocks.J_entry_of_reachable hr hB
  have huniq := (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.1.1
  obtain rfl : E = st.J := huniq hE hJm (hEr.trans hBJ)
  have hJ : CompatibleNodes r x ⟨st.J.root, .pending⟩ := by
    rcases hentry with hG | ⟨_, hJh⟩
    · rw [hG]; exact Or.inr hg
    · by_contra hb
      have hrow : ∀ W ∈ st.tree, ∀ b ∈ W.fgPayload, b.T = st.J.root → b.val ∉ H := by
        intro W hW b hbW hbJ hon
        have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨v⟩
        obtain ⟨i, hi, t, o, hs, ho, hm⟩ := held_att_released_before hv hn (hhi hW) hbW hon
        exact hb (hbJ ▸ compatible_of_attestation_before_cast sleepy.1 hP hg hs ho hm hi hon)
      have h := (ProtocolBlocks.entry_kept hr hquorum hrow hEB hJh).1
      have hlt := ProtocolBlocks.hj_lt_h hr hB
      omega
  have hCB := honestChildBinds_iff.mpr (honestChildBinds_of_run hv sleepy.1.2)
  have hline := runExtends_pending_of_anc hCB (hsub hFm) (Goldilocks.Anc.mono hsub hFJ) .pending
  rw [hfr]
  rcases hJ with hxJ | hJx
  · exact run_extends_total sleepy.1 hxJ hline
  · exact Or.inr (runExtends_trans hline hJx)

/-- When finality is already above the origin, the cast extends it without a
previous-slot carrier or a vote count. -/
theorem cast_extends_below_root (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    (hj : j < r.2.events.length) (hy : r.2.point.HonestAt v (evtTime r j))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) {x : Node}
    (hx : RunExtends r x ⟨q.frame.F.root, .pending⟩) : RunExtends r x a.target := by
  obtain ⟨st, hr, hbt, hf, _, _, _, _, _⟩ := Family.castStore_in_cut hq ha
  have hF : q.frame.F ∈ q.frame.tree := hf ▸ AC.erase_F_mem hr
  obtain ⟨A, -, -, -, -, -, -, -, -, -, -, ⟨self, e, he, hem⟩, -⟩ :=
    walkInput_of_head_cast r hv hq ha
  have hroot := tryHead_target_root A q.frame q.time self hF e he a hem
  have hanch : Extends q.frame ⟨q.frame.F.root, .pending⟩ a.target := by
    rw [hf]
    exact AC.erase_anchored hbt _ (hf ▸ hroot)
  exact runExtends_trans hx (nextSlot_cast_above_run hv hj hy hq ha ⟨q.frame.F, hF, rfl⟩ hanch)

/-- **One cast of the Sleepy directed carry.** -/
theorem sleepy_cast_extends (hrun : SleepyRun r) {v : V} {j : Nat}
    (hjl : j < r.2.events.length) (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) {x : Node}
    (hgx : RunExtends r ⟨ep.genesisRoot, .pending⟩ x)
    (hAnch : ∀ l ∈ (Reads.atCut r v j).node.ac.locks, Anchored r j l.target)
    (hEv : ∀ c, EventWithin r j c → CompatibleNodes r x c)
    (hSame : ∀ (i i' : Nat) q' c, (Reads.talliesAt r v j)[i]? = some q →
      (Reads.talliesAt r v j)[i']? = some q' → i' < i →
      Compat.Confirms (Family.params (Reads.atCut r v j)) q' c → CompatibleNodes r x c)
    {k : Nat} (hkj : k ≤ j) {T₀ : Beacon (Fintype.card V)}
    (hT₀k : T₀ ∈ (Reads.atCut r v k).node.fg.tree)
    (hkf : r.2.cutTime k < Goldilocks.AC.freeze (Family.params (Reads.atCut r v j))
      ((Family.params (Reads.atCut r v j)).slot q.time))
    (hTs : T₀.slot + 1 = a.slot)
    (hxT : Extends q.frame x ⟨T₀.root, .pending⟩)
    (hP : ∀ c, EventWithin r j c → CompatibleNodes r c ⟨T₀.root, .pending⟩)
    (hgb : RunExtends r ⟨ep.genesisRoot, .pending⟩ ⟨T₀.root, .pending⟩)
    (hFB₀ : RunExtends r ⟨q.frame.F.root, .pending⟩ ⟨T₀.root, .pending⟩)
    (H K : Finset (Fin (Fintype.card V))) (hHK : H ⊆ K) (hPK : q.heads.participants ⊆ K)
    (hMaj : K.card < 2 * H.card)
    (hVotes : ∀ k ∈ H, ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧
      Extends q.frame x c.target ∧ ∀ c' ∈ q.heads.held, c'.signer = k → c' = c) :
    RunExtends r x a.target := by
  have hv := hrun.1.1
  have hnc := hrun.1.2
  -- a viable head of the whole frame above `T₀`
  obtain ⟨hTx, W, hW, hWv, hBW⟩ :=
    cast_proposal_viable hrun hjl hvh hq ha hP hgb hkj hT₀k hFB₀
  -- the walk input's locks and the recorded anchor
  obtain ⟨A, hWI, -, hlocks, _⟩ := castLocks_compatible hrun.1 hjl hvh hq ha hgx hAnch hEv hSame
  obtain ⟨aq, dq, hqd⟩ := recorded_domain_exists hWI
  obtain ⟨st, hr, hbt, hf, -, -, -, -, -⟩ := Family.castStore_in_cut hq ha
  obtain ⟨st', hst', -, hf', -, hhi', -⟩ := Family.castStore_of_cast hq ha
  have hsubH := store_subset_honestBlocks hv (by omega : j + 1 ≤ r.2.events.length) hvh
  have hst'H : st'.tree ⊆ HonestBlocks r := fun _ h => hsubH (hhi' h)
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  have hRoot : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) q.frame.tree := by
    rw [hf']
    rintro _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩ he
    exact congrArg eraseBlock (hinj (hst'H hB.1) (hst'H hC.1) he)
  have hTroot : ∃ B ∈ q.frame.tree, B.root = (⟨T₀.root, .pending⟩ : Node).root :=
    ⟨eraseBlock T₀, hTx, rfl⟩
  have hxroot := root_of_extends_left hTroot hxT
  have hFx : Extends q.frame ⟨q.frame.F.root, .pending⟩ x := by
    rw [hf]
    exact AC.erase_anchored hbt _ (hf ▸ hxroot)
  have hcmp := walk_anchor_comparable hWI hqd hRoot hFx fun l hl _ hlr => by
    rcases hlocks l hl with h | h
    · exact Or.inl (hf' ▸ frame_extends_of_runExtends hinj hst' hst'H (hf' ▸ hxroot)
        (hf' ▸ hlr) h)
    · exact Or.inr (hf' ▸ frame_extends_of_runExtends hinj hst' hst'H (hf' ▸ hlr)
        (hf' ▸ hxroot) h)
  have hext := nextSlot_cast_above_status hv hq ha hqd hkj hT₀k hkf hTx rfl
    (by rw [← hTs]; rfl) (by omega) hxT hcmp H K hHK hPK hMaj hVotes hW hWv hBW
  exact nextSlot_cast_above_run hv hjl hvh hq ha hxroot hext

/-- **The inputs of one carried cast** (the hypotheses of `sleepy_cast_extends` beyond the cast
itself): an early-stored previous-slot block `T₀` above the origin `x`, the strict-cut event
safety, the same-event writers, the cut's locks anchored, the cast frame's root below `T₀` and
the honest majority of the cast view at or above `x`. An origin whose line has no early-stored
previous-slot block (the old-origin case, adversarial checks §26) is exactly where these inputs
are not yet supplied. -/
def CarryCastInputs (r : (epbsSystem ep V).Run) (x : Node) (v : V) (j : Nat)
    (q : Tally (Fintype.card V)) (a : HeadVote (Fintype.card V)) : Prop :=
  RunExtends r ⟨ep.genesisRoot, .pending⟩ x ∧
  (∀ l ∈ (Reads.atCut r v j).node.ac.locks, Anchored r j l.target) ∧
  (∀ c, EventWithin r j c → CompatibleNodes r x c) ∧
  (∀ (i i' : Nat) q' c, (Reads.talliesAt r v j)[i]? = some q →
    (Reads.talliesAt r v j)[i']? = some q' → i' < i →
    Compat.Confirms (Family.params (Reads.atCut r v j)) q' c → CompatibleNodes r x c) ∧
  ∃ k, k ≤ j ∧ ∃ T₀ : Beacon (Fintype.card V), T₀ ∈ (Reads.atCut r v k).node.fg.tree ∧
    r.2.cutTime k < Goldilocks.AC.freeze (Family.params (Reads.atCut r v j))
      ((Family.params (Reads.atCut r v j)).slot q.time) ∧
    T₀.slot + 1 = a.slot ∧ Extends q.frame x ⟨T₀.root, .pending⟩ ∧
    (∀ c, EventWithin r j c → CompatibleNodes r c ⟨T₀.root, .pending⟩) ∧
    RunExtends r ⟨ep.genesisRoot, .pending⟩ ⟨T₀.root, .pending⟩ ∧
    RunExtends r ⟨q.frame.F.root, .pending⟩ ⟨T₀.root, .pending⟩ ∧
    ∃ H K : Finset (Fin (Fintype.card V)), H ⊆ K ∧ q.heads.participants ⊆ K ∧
      K.card < 2 * H.card ∧
      ∀ k ∈ H, ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧
        Extends q.frame x c.target ∧ ∀ c' ∈ q.heads.held, c'.signer = k → c' = c

/-- **The Sleepy directed carry (`prefixKernel_of_steps`' `carry`) from the carried casts' inputs.**
With `OriginBy` unfolded (so this module sits below `Sleepy.Invariant`): if every origin of
label at most `s` is compatible with the others and extended by the honest HEADs of slots up to
`s`, and every honest slot-`(s + 1)` cast by `b` of an origin `x` has its inputs
(`CarryCastInputs`), then the honest HEADs up to slot `s + 1` extend every earlier origin. -/
theorem sleepy_carry_of_inputs (hrun : SleepyRun r) {b : Time} (s : Nat)
    (hV : ∀ k x, (∃ y i p, i < r.2.events.length ∧ evtTime r i ≤ b ∧
        r.2.point.HonestAt y (evtTime r i) ∧ SlottedConfirmation r y i p k x) →
      ∀ y i p v, HonestHeadAt r y i p v → evtTime r i ≤ b → k < v.slot → v.slot ≤ s →
        RunExtends r x v.target)
    (hIn : ∀ k x, (∃ y i p, i < r.2.events.length ∧ evtTime r i ≤ b ∧
        r.2.point.HonestAt y (evtTime r i) ∧ SlottedConfirmation r y i p k x) →
      ∀ y i (q : Tally (Fintype.card V)) (a : HeadVote (Fintype.card V)),
        q ∈ Reads.talliesAt r y i → q.emittedHead = some a →
        r.2.point.HonestAt y (evtTime r i) → evtTime r i ≤ b → k < a.slot → a.slot = s + 1 →
        CarryCastInputs r x y i q a) :
    ∀ k x, (∃ y i p, i < r.2.events.length ∧ evtTime r i ≤ b ∧
        r.2.point.HonestAt y (evtTime r i) ∧ SlottedConfirmation r y i p k x) →
      ∀ y i p v, HonestHeadAt r y i p v → evtTime r i ≤ b → k < v.slot → v.slot ≤ s + 1 →
        RunExtends r x v.target := by
  intro k x hx y i p v hhv hib hk hs
  rcases Nat.lt_or_ge v.slot (s + 1) with hlt | hge
  · exact hV k x hx y i p v hhv hib hk (by omega)
  obtain ⟨hil, hyi, -⟩ := honestHeadAt_iff.mp hhv
  obtain ⟨q, hq, hqv, hqt⟩ := tally_of_honestHeadAt hrun.1.1 hhv
  have hyq : r.2.point.HonestAt y q.time := hqt ▸ hyi
  obtain ⟨hgx, hAnch, hEv, hSame, k', hk'j, T₀, hT₀k, hkf, hTs, hxT, hP, hgb, hFB₀, H, K, hHK,
    hPK, hMaj, hVotes⟩ := hIn k x hx y i q v hq hqv hyi hib hk (by omega)
  exact sleepy_cast_extends hrun hil hyi hq hqv hgx hAnch hEv hSame hk'j hT₀k hkf hTs hxT hP hgb
    hFB₀ H K hHK hPK hMaj hVotes

/-- **The early-stored block of a carried cast**: a block `T₀` named by an honest HEAD `c`
of any earlier slot is stored by the honest caster before the freeze, when the caster's
finalized block at the cut is an honest
ancestor of `T₀`. `c`'s voter holds `T₀` by `ts(c.slot) + Δ` (`emitted_target_held`,
`emittedAt_time`), and the service relays it to the caster before the freeze
(`cast_line_stored_svc`). -/
theorem castT₀_of_supporter (clean : CleanRun r) {b₀ : Time} (hsvc : ACServiceBefore r b₀)
    {v : V} {j : Nat} (hvh : r.2.point.HonestAt v (evtTime r j))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hb₀ : 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 2 * r.1.ΔAC ≤ b₀)
    {c : HeadVote (Fintype.card V)} {jc : Nat} (hc : EmittedAt r c jc) (hcs : c.slot < a.slot)
    {T₀ : Beacon (Fintype.card V)} (hT₀ : T₀ ∈ HonestBlocks r) (hT₀r : T₀.root = c.target.root)
    (hFb : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F T₀) :
    ∃ k ≤ j, T₀ ∈ (Reads.atCut r v k).node.fg.tree ∧
      r.2.cutTime k < Goldilocks.AC.freeze (Family.params (Reads.atCut r v j))
        ((Family.params (Reads.atCut r v j)).slot q.time) := by
  have hv := clean.1
  have hcoh := heldBlocks_coherent hv clean.2
  obtain ⟨qc, hqc, hqcc, hqch⟩ := emittedAt_iff.mp hc
  obtain ⟨T', hT', hT'r⟩ := emitted_target_held hv hqc hqcc
  obtain rfl : T' = T₀ := hcoh.1 (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨_, _, hT'⟩)
    (honestBlocks_subset_held hT₀) (hT'r.trans hT₀r.symm)
  obtain ⟨e, hev, het⟩ := cast_event r hv hqc hqcc
  have hcut : r.2.cutTime (jc + 1) = qc.time := by
    simpa only [Model.Run.cutTime, hev] using het
  exact cast_line_stored_svc hv hsvc hvh hq ha hb₀ (l := c.slot) (by omega)
    ⟨_, jc + 1, emittedAt_lt_length hv hc, hcut ▸ hqch, hT', (emittedAt_time hv hc).2⟩ hFb

/-- A predecessor HEAD need not target a predecessor-slot block. If the cast root is below
its target, that target is nevertheless in the cast frame and has a pre-freeze block entry
at the cut before the emitting event. -/
theorem cast_predecessor_target_stamp (clean : CleanRun r)
    {b : Time} (svc : ACServiceBefore r b) {a c : HeadVote (Fintype.card V)} {j i : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (ha : q.emittedHead = some a) (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j))
    (hjb : evtTime r j ≤ b)
    (hc : EmittedAt r c i) (hs : c.slot + 1 = a.slot)
    (hF : RunExtends r ⟨q.frame.F.root, .pending⟩ c.target)
    (hFj : RunExtends r ⟨(Reads.atCut r (r.2.key a.signer) j).node.fg.F.root, .pending⟩
      ⟨q.frame.F.root, .pending⟩) :
    let y := r.2.key a.signer
    let sp := Family.params (Reads.atCut r y j)
    ∃ B ∈ q.frame.tree, B.root = c.target.root ∧ B.slot ≤ c.slot ∧
      (B.slot = c.slot → c.target.status = .pending) ∧
      ∃ u < Goldilocks.AC.freeze sp (sp.slot q.time),
        (B, u) ∈ (Reads.atCut r y j).node.ac.blocks := by
  intro y sp
  have hv := clean.1
  have hnc := clean.2
  have hΔ := r.1.ΔAC_pos
  have hj := (head_cast_sends hv hq ha).1.2.1
  have hi := emittedAt_lt_length hv hc
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  obtain ⟨T, hT, hTr, hTs⟩ := emitted_target_slot_le hv hc
  have hTh : T ∈ HonestBlocks r := by
    obtain ⟨qc, hqc, hqa, hh⟩ := emittedAt_iff.mp hc
    refine honestBlocks_of_cut hv ⟨hi, ?_⟩ hT
    change r.2.point.HonestAt (r.2.key c.signer) (evtTime r i)
    rwa [(head_cast_sends hv hqc hqa).2.1]
  have hR := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).1
  have hFmem := (Goldilocks.Store.cache_invariants _ _ _ _ hR).1
  have hFh := store_subset_honestBlocks hv (k := j) hj.le
    (fun hf => hy (r.2.point.faultyAt_mono (laws.cutTime_mono j (j + 1) (by omega) hj) hf)) hFmem
  have hinj := (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  have hFb : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F T := by
    obtain ⟨G, _, he⟩ := runExtends_iff.mp (runExtends_trans hFj hF)
    obtain ⟨C, hC, hCr, hFC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G, ∅⟩) hinj hFh he
    obtain rfl : C = T := hinj hC hTh (hCr.trans hTr.symm)
    exact hFC
  have hbudget : 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 2 * r.1.ΔAC ≤ b := by
    have ht := (head_cast_sends hv hq ha).2.2.1
    have he : a.slot - 1 = c.slot := by omega
    rw [he]
    rw [← hs, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at ht
    linarith
  obtain ⟨k, hkj, hTk, hkf⟩ :=
    castT₀_of_supporter clean svc hy hq ha hbudget hc (by omega) hTh hTr hFb
  obtain ⟨st, hr, _, hfr, hlo, hhi, _, hanc, _⟩ := Family.castStore_in_cut hq ha
  have hTst := hlo (Family.fg_blocks_mono hv y hkj hTk)
  have hFs := (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  have hFst : st.Anc st.F T := by
    have h := hF
    rw [hfr] at h
    change RunExtends r ⟨st.F.root, .pending⟩ c.target at h
    have he := extends_store_of_run_valid hv hnc ⟨hj, hy⟩ h ⟨T, hhi hTst, hTr⟩
    have hR' := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))).1
    obtain ⟨D, hD, hDr, hFD⟩ := anc_of_extends
      (Goldilocks.Store.accepted_tree _ _ _ _ hR').2.1.1 (hhi hFs) he
    obtain rfl : D = T := hinj (store_subset_honestBlocks hv (Nat.succ_le_of_lt hj) hy hD) hTh
      (hDr.trans hTr.symm)
    exact hanc _ hFs _ hTst hFD
  obtain ⟨u, hu, hBu⟩ := block_entry_of_early_cut hv hj hkj hTk
  exact ⟨eraseBlock T, hfr ▸ ⟨T, ⟨hTst, hFst⟩, rfl⟩, hTr, hTs,
    fun ht => emitted_target_pending hv hc hT hTr ht, u, hu.trans_lt hkf, hBu⟩

/-- A FULL predecessor ballot supplies a binding envelope to the actual successor call once
its target is in that call's frame. The consuming service row gives the receipt's stamp. -/
theorem cast_predecessor_envelope_stamp (clean : CleanRun r)
    {b : Time} (svc : ACServiceBefore r b) {a c : HeadVote (Fintype.card V)} {j i p : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (ha : EmittedAt r a j)
    (hjb : evtTime r j ≤ b)
    (hc : EmittedAt r c i) (hs : a.slot = c.slot + 1) (hf : c.target.status = .full)
    {e : LogEntry (Family.params (Reads.atCut r (r.2.key a.signer) j))}
    (he : (eventLog r (r.2.key a.signer) j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r (r.2.key a.signer) j)))}
    (hℓ : e.cut = .ac ℓ) (hfr : q.frame = eraseFrame ℓ.frame)
    (hjoin : AC.joined (Family.params (Reads.atCut r (r.2.key a.signer) j)) e.acPre (evtTime r j))
    (hrow : q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length))
    {B : Beacon (Fintype.card V)} (hB : B ∈ q.frame.tree) (hBr : B.root = c.target.root) :
    ∃ P u, (P, u) ∈ e.acPre.envelopes ∧
      u < Goldilocks.AC.freeze (Family.params (Reads.atCut r (r.2.key a.signer) j))
        ((Family.params (Reads.atCut r (r.2.key a.signer) j)).slot q.time) ∧ P.Binds B id := by
  have hv := clean.1
  obtain ⟨Q, hQ, hQc, hch⟩ := emittedAt_iff.mp hc
  have hci := emittedAt_lt_length hv hc
  have haj := emittedAt_lt_length hv ha
  obtain ⟨_, _, hready, _⟩ := Family.mem_talliesAt hv hQ hQc
  obtain ⟨D, hD, hDr, P, hP, hbind⟩ :=
    AC.fullReady_iff.mp hready (cast_frame_F_mem r hv hQ hQc) hf
  obtain ⟨D₀, hD₀, rfl⟩ := (tally_frame_retained r.2 hv _ i hci Q hQ).2 hD
  have hcutC : HonestCut r (r.2.key c.signer) (i + 1) := by
    refine ⟨hci, ?_⟩
    change r.2.point.HonestAt (r.2.key c.signer) (evtTime r i)
    rwa [(head_cast_sends hv hQ hQc).2.1]
  have hBa := hB
  rw [hfr] at hBa
  obtain ⟨B₀, hB₀, rfl⟩ := hBa
  obtain ⟨B₁, hB₁, hBeq⟩ := (tally_frame_retained r.2 hv _ j haj q hq).2 hB
  have hcutA : HonestCut r (r.2.key a.signer) (j + 1) := by
    refine ⟨haj, ?_⟩
    change r.2.point.HonestAt (r.2.key a.signer) (evtTime r j)
    obtain ⟨R, hR, hRa, hRh⟩ := emittedAt_iff.mp ha
    rwa [(head_cast_sends hv hR hRa).2.1]
  have hBh : eraseBlock B₀ ∈ HonestBlocks r := hBeq ▸ (store_honest_erased hv hcutA hB₁).1
  have hEq : eraseBlock D₀ = eraseBlock B₀ :=
    (heldBlocks_coherent hv clean.2).1.mono honestBlocks_subset_held
      (store_honest_erased hv hcutC hD₀).1 hBh (hDr.trans hBr.symm)
  rw [hEq] at hbind
  have hbind₀ : P.Binds B₀ id := hbind
  have huse : Consumes e (evtTime r j) (.envelope P) :=
    ⟨ℓ, hℓ, hjoin, Or.inl (List.ne_nil_of_mem hrow), B₀, hB₀, hbind₀⟩
  obtain ⟨m, hm, had⟩ := Family.envelope_admitted hv _ hP
  obtain ⟨u, hu, hum⟩ :=
    nextSlot_envelope_relay_at_call hv svc hc ha hs (by omega) hjb had he hℓ huse
  obtain ⟨_, hfreeze, _⟩ := cast_times hv hq hqa (by omega)
  rw [hs, Nat.add_sub_cancel] at hfreeze
  exact ⟨P, u, hum, hfreeze.symm ▸ hu, hbind⟩

/-- An honest acceptance before the early cutoff gives a block receipt before the
successor freeze, provided the target is above the consuming call's FG floor. -/
theorem nextSlot_block_receipt_of_early_accept (hv : (epbsSystem ep V).Valid r)
    {stop : Time} (svc : ACServiceBefore r stop) {w : V} {i j p s : Nat}
    {a : HeadVote (Fintype.card V)} (ha : EmittedAt r a j) (hs : a.slot = s + 1)
    (hjb : evtTime r j ≤ stop)
    {B : Beacon (Fintype.card V)} (hB : AcceptAt r w i B)
    (hw : r.2.point.HonestAt w (evtTime r i)) (hi : 0 ≤ evtTime r i)
    (ht : evtTime r i < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC)
    (hp : p < (eventLog r (r.2.key a.signer) j).length)
    (hFB : Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r (r.2.key a.signer) j p).F B) :
    ∃ k ≤ j, B ∈ (Reads.atCut r (r.2.key a.signer) k).node.fg.tree ∧
      r.2.cutTime k < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
  obtain ⟨q, hq, hqa, hh⟩ := emittedAt_iff.mp ha
  obtain ⟨hSend, hqt, hlo, _⟩ := head_cast_sends hv hq hqa
  let F : Time := 4 * r.1.ΔAC * s + 3 * r.1.ΔAC
  have hΔ := r.1.ΔAC_pos
  have hF : F < evtTime r j := by
    rw [hs] at hlo
    push_cast at hlo
    dsimp [F]
    linarith
  have hrs := head_cast_restarts hv hq hqa
  rw [hs, Nat.add_sub_cancel] at hrs
  have hdeadline {k : Nat} (hk : k ≤ j) :
      deadline r (r.2.key a.signer) k (evtTime r i) r.1.ΔAC < F := by
    have h := Family.deadline_le (τ := evtTime r i) (δ := r.1.ΔAC)
      (fun l hl hR => hrs l (hl.trans hk) hR)
    have hm := max_lt ht (show 4 * r.1.ΔAC * s < _ by linarith)
    dsimp [F]
    linarith
  have hd := ((hdeadline le_rfl).trans hF).le
  obtain ⟨k, l, e, hkl, he, hcut, hkt⟩ := svc.relay w i B hw hB hi _ j p (hqt ▸ hh) hp
    (hd.trans hjb) hd hFB
  have hk : k ≤ j := hkl.elim (fun h => h.le) (fun h => h.1.le)
  have hkF := hkt.trans (hdeadline hk)
  have hkj : k < j := lt_of_le_of_ne hk (fun eq => (not_lt_of_ge hF.le) (eq ▸ hkF))
  exact ⟨k + 1, hkj, Family.accept_tree hv
    ⟨hkj.trans hSend.2.1, e, List.mem_of_getElem? he, hcut⟩, hkF⟩

/-- A binding envelope in an honest reader's early view reaches the writing call
of the successor. The reader need not be the ballot signer. -/
theorem nextSlot_envelope_receipt_of_early_pool (hv : (epbsSystem ep V).Valid r)
    {stop : Time} (svc : ACServiceBefore r stop) {w : V} {i j p s : Nat}
    (hi : i ≤ r.2.events.length) (hw : r.2.point.HonestAt w (r.2.cutTime i))
    {a : HeadVote (Fintype.card V)} (ha : EmittedAt r a j) (hs : a.slot = s + 1)
    (hjb : evtTime r j ≤ stop)
    {P : Envelope (Fintype.card V)} {u : Time}
    (hP : (P, u) ∈ (Reads.atCut r w i).node.ac.envelopes)
    (hu : u < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC)
    {e : LogEntry (Family.params (Reads.atCut r (r.2.key a.signer) j))}
    (he : (eventLog r (r.2.key a.signer) j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r (r.2.key a.signer) j)))}
    (hℓ : e.cut = .ac ℓ) (huse : Consumes e (evtTime r j) (.envelope P)) :
    RetainedBefore e.acPre (.envelope P) (4 * r.1.ΔAC * s + 3 * r.1.ΔAC) := by
  obtain ⟨m, hm, had, ht⟩ := envelope_admitted_stamped hv w hP
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hmt : evtTime r m ≤ r.2.cutTime i := laws.cutTime_mono (m + 1) i hm hi
  have hm0 : 0 ≤ evtTime r m := laws.cutTime_mono 0 (m + 1) (by omega) (hm.trans_le hi)
  exact nextSlot_early_envelope_relay_at_call hv svc ha hs hjb
    (fun hf => hw (r.2.faultyAt_mono hmt hf)) hm0 (ht.trans_lt hu) had he hℓ huse

/-- A prior-slot emission extends the origin by the strict-event induction whenever
its slot is strictly newer than the origin's. Same-label votes need separate counting. -/
theorem predecessor_extends_of_votesBefore (hv : (epbsSystem ep V).Valid r)
    {a c : HeadVote (Fintype.card V)} {i j s : Nat} {x : Node}
    (votes : VotesBefore r j) (hx : OriginBy r r.2.horizon s x)
    (ha : EmittedAt r a j) (hc : EmittedAt r c i) (hca : c.slot + 1 = a.slot) (hs : s < c.slot) :
    RunExtends r x c.target := by
  obtain ⟨Q, hQ, hQa, _⟩ := emittedAt_iff.mp ha
  obtain ⟨C, hC, hCc, hCh⟩ := emittedAt_iff.mp hc
  have hlo := (head_cast_sends hv hQ hQa).2.2.1
  have hhi := (head_cast_sends hv hC hCc).2.2.2
  rw [← hca, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at hlo
  have hlt : evtTime r i < evtTime r j := by linarith [r.1.ΔAC_pos]
  have hij : i < j := by
    by_contra! hji
    exact (not_lt_of_ge (Family.evtTime_le_evtTime hv hji (emittedAt_lt_length hv hc))) hlt
  obtain ⟨p, hp⟩ := honestHeadAt_of_recorded hv hC hCc hCh
  exact votes.extends hx hij hp hs

theorem castFrame_mem_between (clean : CleanRun r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (hqa : q.emittedHead = some a)
    (hy : r.2.point.HonestAt v (evtTime r j)) {x b : Node}
    (hFx : RunExtends r ⟨q.frame.F.root, .pending⟩ x) (hxb : RunExtends r x b)
    (hb : ∃ B ∈ q.frame.tree, B.root = b.root) : ∃ X ∈ q.frame.tree, X.root = x.root := by
  have hv := clean.1
  have hj := (head_cast_sends hv hq hqa).1.2.1
  obtain ⟨st, hr, _, hfr, _, hhi, _, _, _⟩ := Family.castStore_in_cut hq hqa
  rw [hfr] at hFx hb ⊢
  obtain ⟨_, ⟨B, ⟨hB, _⟩, rfl⟩, hBr⟩ := hb
  have hsub : st.tree ⊆ HonestBlocks r :=
    fun _ h => honestBlocks_of_cut hv ⟨hj, hy⟩ (hhi h)
  have hF := (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  have hinj := (heldBlocks_coherent hv clean.2).1.mono honestBlocks_subset_held
  obtain ⟨G, _, hFx⟩ := runExtends_iff.mp hFx
  obtain ⟨X, hX, hXr, hFX⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G, ∅⟩) hinj (hsub hF) hFx
  obtain ⟨G', _, hxb⟩ := runExtends_iff.mp hxb
  have hx' : (⟨X.root, x.status⟩ : Node) = x := by rw [hXr]
  rw [← hx'] at hxb
  obtain ⟨B', hB', hB'r, hXB⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G', ∅⟩) hinj hX hxb
  have heq : B' = B := hinj hB' (hsub hB) (hB'r.trans hBr.symm)
  rw [heq] at hXB
  have hXB' := reachable_anc_of_honest_anc hinj (v := v) (j := j + 1) hr hsub hXB hB
  have hXst : X ∈ st.tree := by
    by_cases h : X = B
    · exact h ▸ hB
    · exact (Goldilocks.Anc.mem hXB' h).1
  exact ⟨eraseBlock X, ⟨X, ⟨hXst, reachable_anc_of_honest_anc hinj hr hsub hFX hXst⟩, rfl⟩, hXr⟩

/-- An origin's honest supporting HEAD supplies a beacon at an actual pre-freeze
cut. Keep the ballot's status: its beacon need not be a strict descendant of `x`. -/
theorem emitted_line_early_cut (clean : CleanRun r) {stop : Time} (svc : ACServiceBefore r stop)
    {a c : HeadVote (Fintype.card V)} {i j : Nat} {x : Node}
    (hc : EmittedAt r c i) (hs : c.slot < a.slot) (hxc : RunExtends r x c.target)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j))
    (hjb : evtTime r j ≤ stop)
    (hF : RunExtends r ⟨q.frame.F.root, .pending⟩ x) :
    let y := r.2.key a.signer
    let sp := Family.params (Reads.atCut r y j)
    ∃ k ≤ j, r.2.cutTime k < Goldilocks.AC.freeze sp (sp.slot q.time) ∧
      ∃ B ∈ (Reads.atCut r y k).node.fg.tree, B.root = c.target.root ∧ B.slot ≤ c.slot ∧
        eraseBlock B ∈ q.frame.tree ∧ Extends q.frame x c.target := by
  intro y sp
  have hv := clean.1
  obtain ⟨B, hB, hBr, hBs⟩ := emitted_target_slot_le hv hc
  obtain ⟨Q, hQ, hQc, hHon⟩ := emittedAt_iff.mp hc
  have hi := emittedAt_lt_length hv hc
  have hHon' : r.2.point.HonestAt (r.2.key c.signer) (evtTime r i) :=
    (head_cast_sends hv hQ hQc).2.1.symm ▸ hHon
  have hBh := honestBlocks_of_cut hv ⟨hi, hHon'⟩ hB
  obtain ⟨⟨-, hj, -⟩, _, hlo, _⟩ := head_cast_sends hv hq hqa
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hy₀ : r.2.point.HonestAt y (r.2.cutTime j) := fun hf =>
    hy (r.2.point.faultyAt_mono (laws.cutTime_mono j (j + 1) (by omega) hj) hf)
  have hinj := (heldBlocks_coherent hv clean.2).1.mono honestBlocks_subset_held
  have hjRoot := (Goldilocks.Store.cache_invariants _ _ _ _
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).1).1
  have hFj := castFrame_root_above_cut clean hj hy hq hqa
  have hFC := runExtends_trans hF hxc
  obtain ⟨G, _, hpath⟩ := runExtends_iff.mp (runExtends_trans hFj hFC)
  obtain ⟨D, hD, hDr, hFD⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G, ∅⟩) hinj
    (store_subset_honestBlocks hv hj.le hy₀ hjRoot) hpath
  have hAnc : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F B :=
    hinj hD hBh (hDr.trans hBr.symm) ▸ hFD
  have hb : 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 2 * r.1.ΔAC ≤ stop := by
    have hΔ := r.1.ΔAC_pos
    have hslot : (a.slot : Time) = ((a.slot - 1 : Nat) : Time) + 1 := by
      exact_mod_cast (show a.slot = (a.slot - 1) + 1 by omega)
    rw [hslot, mul_add, mul_one] at hlo
    linarith
  obtain ⟨k, hkj, hBk, hkf⟩ :=
    castT₀_of_supporter clean svc hy hq hqa hb hc hs hBh hBr hAnc
  obtain ⟨st, hr, _, hfr, hlo, hhi, _, _, _⟩ := Family.castStore_in_cut hq hqa
  have hBst := hlo (Family.fg_blocks_mono hv y hkj hBk)
  have hFst := (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  have hsub := hhi.trans (store_subset_honestBlocks hv (Nat.succ_le_of_lt hj) hy)
  rw [hfr] at hFC
  have hFC' : RunExtends r ⟨st.F.root, .pending⟩ c.target := hFC
  obtain ⟨G', _, hpath'⟩ := runExtends_iff.mp hFC'
  obtain ⟨E, hE, hEr, hFE⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G', ∅⟩) hinj (hsub hFst) hpath'
  have hFB : st.Anc st.F B := reachable_anc_of_honest_anc hinj hr hsub
    (hinj hE hBh (hEr.trans hBr.symm) ▸ hFE) hBst
  have hBq : eraseBlock B ∈ q.frame.tree := hfr ▸ ⟨B, ⟨hBst, hFB⟩, rfl⟩
  have hCq : ∃ C ∈ q.frame.tree, C.root = c.target.root := ⟨eraseBlock B, hBq, hBr⟩
  exact ⟨k, hkj, hkf, B, hBk, hBr, hBs, hBq,
    castFrame_extends_of_run clean hj hy hq hqa
      (castFrame_mem_between clean hq hqa hy hF hxc hCq)
      hCq hxc⟩

/-- The origin's honest supporting cast supplies a beacon in the destination's pre-freeze store. -/
theorem origin_supporter_early_cut (sleepy : SleepyRun r) (svc : ACServiceBefore r r.2.horizon)
    {a : HeadVote (Fintype.card V)} {j s : Nat} {x : Node}
    (hx : OriginBy r r.2.horizon s x) (hs : s < a.slot)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j))
    (hF : RunExtends r ⟨q.frame.F.root, .pending⟩ x) :
    let y := r.2.key a.signer
    let sp := Family.params (Reads.atCut r y j)
    ∃ c i k, EmittedAt r c i ∧ c.slot = s ∧ k ≤ j ∧
      r.2.cutTime k < Goldilocks.AC.freeze sp (sp.slot q.time) ∧
      ∃ B ∈ (Reads.atCut r y k).node.fg.tree, B.root = c.target.root ∧ B.slot ≤ s ∧
        eraseBlock B ∈ q.frame.tree ∧ Extends q.frame x c.target := by
  intro y sp
  obtain ⟨w, n, p, _, ht, hw, hsel⟩ := originBy_iff.mp hx
  obtain ⟨_, i, _, c, _, hc, _, hcs, hxc⟩ := hsel.sleepy_supporter sleepy svc hw ht
  have hv := sleepy.1.1
  have hjb := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon
    (j + 1) (head_cast_sends hv hq hqa).1.2.1
  obtain ⟨k, hkj, hkf, B, hBk, hBr, hBs, hBq, hxc'⟩ :=
    emitted_line_early_cut sleepy.1 svc hc (hcs ▸ hs) hxc hq hqa hy hjb hF
  exact ⟨c, i, k, hc, hcs, hkj, hkf, B, hBk, hBr, hcs ▸ hBs, hBq, hxc'⟩

/-- A row whose entry is not below the origin comes from a selection above both.
Its supporting cast is strictly before the destination cast. -/
theorem origin_row_source (clean : CleanRun r)
    {j i : Nat} {x : Node} (hg : RunExtends r ⟨ep.genesisRoot, .pending⟩ x)
    (hEv : ∀ c, EventWithin r j c → CompatibleNodes r x c) (hij : i < j)
    {v : V} {t : Time} {o : (Model.protoOf (epbsFamily ep) r.1).Object}
    (hs : r.2.SendsAt v i t) (ho : o ∈ r.2.releasesAt i)
    {att : Goldilocks.FG.Att (Fintype.card V)} (hm : o.msg = .data (.fg att))
    (hh : r.2.point.HonestAt v (evtTime r i))
    (supporter : ∀ {w n p s z}, n ≤ i → r.2.point.HonestAt w (evtTime r n) →
      SlottedConfirmation r w n p s z →
      ∃ b k, EmittedAt r b k ∧ k ≤ n ∧ b.slot = s ∧ RunExtends r z b.target)
    (hn : ¬ RunExtends r ⟨att.T, .pending⟩ x) :
    ∃ c w n p s b k, n ≤ i ∧ r.2.point.HonestAt w (evtTime r n) ∧
      SlottedConfirmation r w n p s c ∧ EmittedAt r b k ∧ b.slot = s ∧ k ≤ i ∧
      RunExtends r x c ∧ RunExtends r ⟨att.T, .pending⟩ c ∧ RunExtends r c b.target := by
  rcases attestation_source_at_honest_release clean hs ho hm hh with hg' | ⟨c, hc, hEc⟩
  · exact (hn (runExtends_trans hg' hg)).elim
  obtain ⟨w, n, p, hni, hw, hc⟩ := hc
  have hxc : RunExtends r x c := by
    rcases hEv c ⟨w, n, p, by omega, hw, hc⟩ with hl | hr
    · exact hl
    · exact (hn (runExtends_trans hEc hr)).elim
  obtain ⟨s, hc⟩ := confirmedEvent_iff_exists_slot.mp hc
  obtain ⟨b, k, hb, hkn, hbs, hcb⟩ := supporter (Nat.lt_succ_iff.mp hni) hw hc
  exact ⟨c, w, n, p, s, b, k, by omega, hw, hc, hb, hbs, by omega, hxc, hEc, hcb⟩

/-- A row released strictly before the destination's deadline either uses an older
supporting cast or uses a current-slot cast at slot start. -/
theorem row_cast_before_deadline (hv : (epbsSystem ep V).Valid r)
    {i k s : Nat} {b : HeadVote (Fintype.card V)} (hb : EmittedAt r b k) (hki : k ≤ i)
    {v : V} {t : Time} {o : (Model.protoOf (epbsFamily ep) r.1).Object}
    (hs : r.2.SendsAt v i t) (ho : o ∈ r.2.releasesAt i)
    {att : Goldilocks.FG.Att (Fintype.card V)} (hm : o.msg = .data (.fg att))
    (ht : t < 4 * r.1.ΔAC * s + r.1.ΔAC) :
    b.slot < s ∨ b.slot = s ∧ evtTime r k = 4 * r.1.ΔAC * s := by
  by_cases hlt : b.slot < s
  · exact Or.inl hlt
  obtain ⟨he, _, _, _, _⟩ := FGProjection.RunCuts.released_fg_attest r.2 hs ho hm
  have hi := (List.getElem?_eq_some_iff.mp he).1
  have hti : evtTime r i = t := by simp only [evtTime, Model.Run.cutTime, he]; rfl
  have hkt := (Family.evtTime_le_evtTime hv hki hi).trans_eq hti
  have hlo := (emittedAt_time hv hb).1
  change 4 * r.1.ΔAC * b.slot ≤ evtTime r k at hlo
  have hmono (k l : Nat) (hkl : k ≤ l) : 4 * r.1.ΔAC * k ≤ 4 * r.1.ΔAC * l :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hkl) (by linarith [r.1.ΔAC_pos])
  have hEq : b.slot = s := by
    by_contra hne
    have hgap := hmono (s + 1) b.slot (by omega)
    push_cast at hgap
    linarith [r.1.ΔAC_pos]
  rw [hEq] at hlo
  have hts := fg_release_time_eq_slot_start hs ho hm (hlo.trans hkt) ht
  exact Or.inr ⟨hEq, le_antisymm (hkt.trans_eq hts) hlo⟩

open Classical in
/-- A row's same-slot confirmation before the HEAD deadline has a supporter
that remains honest through that deadline, not just through the confirmation. -/
private theorem row_optimistic_supporter_through_cast (hv : (epbsSystem ep V).Valid r)
    (budget : OptimisticCommitteeBudget r)
    {w : V} {n p s : Nat} {c : Node} (hc : SlottedConfirmation r w n p s c)
    (hw : r.2.point.HonestAt w (evtTime r n)) {d : Time} (hnd : evtTime r n ≤ d)
    (hh : d ≤ r.2.horizon) (hd : d ≤ 4 * r.1.ΔAC * s + r.1.ΔAC) :
    ∃ b k, k ≤ n ∧ EmittedAt r b k ∧ b.slot = s ∧ RunExtends r c b.target ∧
      r.2.point.HonestAt (r.2.key b.signer) d := by
  obtain ⟨e, he, ℓ, hℓ, hreg | hopt⟩ := slottedConfirmation_iff.mp hc
  · obtain ⟨Q, hQ, hk, hQs, _⟩ := hreg
    have hQr : Q ∈ Reads.talliesAt r w n :=
      (mem_talliesAt_iff hv).mpr ⟨p, e, he, tallyDelta_eq e ▸ hQ⟩
    obtain ⟨_, _, _, hQt, A, hA, _⟩ := Family.regular_event hv w hQr hk
    have ht := (AC.regTally_iff.mp hA).1
    change Q.time = 4 * r.1.ΔAC * (Q.slot + 1 : Nat) + 2 * r.1.ΔAC at ht
    rw [hQs] at ht
    push_cast at ht
    linarith [r.1.ΔAC_pos]
  obtain ⟨hsOpt, U, hU, hsel⟩ := hopt
  obtain ⟨Q, hQ, _, hk, hQF, hQt, hQs, hQh, _, _⟩ := optimistic_quorum_at_call hv he hℓ hU hsel
  let sp := Family.params (Reads.atCut r w n)
  have hconf : Compat.Confirms sp Q c := by
    apply Compat.confirms_iff.mpr
    refine Or.inr ⟨hk, AC.joined sp U (evtTime r n),
      AC.veto sp U (eraseFrame ℓ.frame) (evtTime r n), ?_⟩
    rw [hQh, hQF, hQt, hQs]
    exact hsel
  have hslot := hQs.trans hsOpt.symm
  have hcard := (show r.2.ExecutionValid from hv).selValid (.c1 s)
  change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at hcard
  have hne := Finset.card_pos.mp (hcard ▸ lt_min ep.headSeats_pos (Fintype.card_pos_iff.mpr ⟨w⟩))
  have hlo := (slottedConfirmation_time hv hc).1.trans hnd
  have hbudget := optimisticCommitteeBudget_iff.mp budget
    s d hlo hh (by linarith [r.1.ΔAC_pos]) hne
  obtain ⟨hm, hS⟩ := optimistic_quorum (r := r) hk hconf
  obtain ⟨b, k, hkn, hb, hbs, hcb, _, hhon⟩ :=
    optimistic_supporter_emitted hv hc.event_lt_length hw hQ hk hnd
      (hslot ▸ hbudget) hm hS
  exact ⟨b, k, hkn, hb, hbs.trans hslot, hcb, hhon⟩

/-- A start-of-slot supporting cast before the row's attest tick targets its own proposal. -/
theorem row_slotStart_proposal (hv : (epbsSystem ep V).Valid r)
    {i k : Nat} {b : HeadVote (Fintype.card V)} (hb : EmittedAt r b k) (hki : k ≤ i)
    (hs : 0 < b.slot) (ht : evtTime r k = 4 * r.1.ΔAC * b.slot)
    {v : V} (hi : r.2.events[i]? = some (.tick v (4 * r.1.ΔAC * b.slot))) :
    ∃ B ∈ (Reads.atCut r (r.2.key b.signer) (k + 1)).node.fg.tree,
      B.root = b.target.root ∧ B.slot = b.slot ∧ Proposed ep r k B ∧ B.proposer = b.signer := by
  have hTick := head_at_slot_start_before_attest_tick hv hb ht hki hi
  obtain ⟨q, hq, hqb, _⟩ := emittedAt_iff.mp hb
  obtain ⟨C, hC, hCr, hCs⟩ := early_cast_target_slot hv hq hqb (by
    rw [← (head_cast_sends hv hq hqb).2.1, ht]
    exact lt_add_of_pos_right _ r.1.ΔAC_pos)
  obtain ⟨st, _, _, hf, _, hhi, _, _, _⟩ := Family.castStore_in_cut hq hqb
  rw [hf] at hC
  obtain ⟨B, hB, rfl⟩ := hC
  obtain ⟨hPr, hBp⟩ := slotStart_block_own hv hs hTick (hhi hB.1) hCs
  exact ⟨B, hhi hB.1, hCr, hCs, hPr, hBp.trans (r.2.key.symm_apply_apply _)⟩

/-- An early destination cast contains the honest same-slot proposal named by the
row's supporting HEAD. The current-slot carrier therefore needs no early stamp. -/
theorem early_sameSlot_row_carrier (clean : CleanRun r) {v : V} {j k : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a b : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hy : r.2.point.HonestAt v (evtTime r j))
    (ht : q.time < 4 * r.1.ΔAC * a.slot + r.1.ΔAC) (hs : 0 < a.slot)
    {B : Beacon (Fintype.card V)} (hB : Proposed ep r k B)
    (hBr : B.root = b.target.root) (hBs : B.slot = a.slot)
    (hBh : r.2.point.HonestAt (r.2.key B.proposer) q.time)
    {x z : Node} (hFx : RunExtends r ⟨q.frame.F.root, .pending⟩ x)
    (hxb : RunExtends r x b.target) (hzb : RunExtends r z b.target) :
    ∃ C ∈ q.frame.tree, C.slot = a.slot ∧ Extends q.frame x ⟨C.root, b.target.status⟩ ∧
      RunExtends r z ⟨C.root, b.target.status⟩ := by
  have hv := clean.1
  have hj := (head_cast_sends hv hq ha).1.2.1
  obtain ⟨C, hC, _, hCs⟩ := early_cast_target_slot hv hq ha ht
  have heq : a.slot = (a.slot - 1) + 1 := by omega
  have hBC := slot_succ_tree_unique r hv (hBs.trans heq) hB hq ha hBh C hC (hCs.trans heq)
  have hCr : C.root = b.target.root :=
    (congrArg (fun D : Beacon (Fintype.card V) => D.root) hBC).trans hBr
  have hCq : ∃ C ∈ q.frame.tree, C.root = b.target.root := ⟨C, hC, hCr⟩
  have hx := castFrame_mem_between clean hq ha hy hFx hxb hCq
  have hEq : (⟨C.root, b.target.status⟩ : Node) = b.target := by rw [hCr]
  refine ⟨C, hC, hCs, ?_, ?_⟩ <;> rw [hEq]
  · exact castFrame_extends_of_run clean hj hy hq ha hx hCq hxb
  · exact hzb

/-- Bounded service transports a slot-start carrier strictly before a deadline cast. -/
theorem slotStart_carrier_before_deadline (hv : (epbsSystem ep V).Valid r)
    {stop : Time} (svc : ACServiceBefore r stop) {v w : V} {j i : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hy : r.2.point.HonestAt v (evtTime r j))
    (ht : evtTime r j = 4 * r.1.ΔAC * a.slot + r.1.ΔAC)
    (hjb : evtTime r j ≤ stop)
    (hi : i ≤ r.2.events.length) (hw : r.2.point.HonestAt w (r.2.cutTime i))
    {B : Beacon (Fintype.card V)} (hB : B ∈ (Reads.atCut r w i).node.fg.tree)
    (hBi : r.2.cutTime i ≤ 4 * r.1.ΔAC * a.slot)
    (hF : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F B) :
    B ∈ (Reads.atCut r v j).node.fg.tree := by
  obtain ⟨⟨-, hj, e, he, -⟩, -⟩ := head_cast_sends hv hq ha
  have hpl := List.length_pos_of_mem he
  rcases Family.tree_first w hB with h0 | ⟨k, hk, hnew, hheld⟩
  · exact Family.fg_blocks_mono hv v (Nat.zero_le _) h0
  obtain ⟨haccept, -⟩ := Family.new_block hv w hnew hheld
  have hkh := hk.trans_le hi
  have hki := cutTime_le hv (Nat.succ_le_of_lt hk) hi
  have hk0 : 0 ≤ evtTime r k := cutTime_le hv (Nat.zero_le _) hkh
  have hkw : r.2.point.HonestAt w (evtTime r k) := fun hf => hw (r.2.point.faultyAt_mono hki hf)
  have hprev : (4 * r.1.ΔAC * (a.slot - 1 : Nat) : Time) ≤ 4 * r.1.ΔAC * a.slot :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le a.slot 1)
      (by linarith [r.1.ΔAC_pos])
  have hd (m) (hm : m ≤ j) : deadline r v m (evtTime r k) r.1.ΔAC ≤ evtTime r j := by
    rw [ht]
    have hkT : evtTime r k ≤ 4 * r.1.ΔAC * a.slot := hki.trans hBi
    exact (Family.deadline_le (fun l hl hR => (head_cast_restarts hv hq ha l
      (hl.trans hm) hR).trans hprev)).trans (add_le_add_left (max_le hkT le_rfl) _)
  obtain ⟨m, p', e', hm, he', hc, htm⟩ := svc.relay w k B hkw haccept hk0 v j 0 hy hpl
    ((hd j le_rfl).trans hjb) (hd j le_rfl) hF
  have hmj : m ≤ j := by rcases hm with h | ⟨h, -⟩ <;> omega
  have hlt : m < j := lt_of_le_of_ne hmj (by rintro rfl; exact (htm.trans_le (hd m le_rfl)).false)
  exact Family.fg_blocks_mono hv v (Nat.succ_le_of_lt hlt)
    (Family.accept_tree hv ⟨hlt.trans hj, e', List.mem_of_getElem? he', hc⟩)

open Family FGProjection.RunCuts in
/-- The deadline cast is the tick even without a Healthy hypothesis: the emitting
cast already bounds its own preceding restarts. -/
theorem sleepy_deadline_cast_is_tick (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hs : 0 < a.slot)
    (hj : evtTime r j = 4 * r.1.ΔAC * a.slot + r.1.ΔAC) :
    r.2.events[j]? = some (.tick v (4 * r.1.ΔAC * a.slot + r.1.ΔAC)) := by
  let T : Time := 4 * r.1.ΔAC * a.slot + r.1.ΔAC
  have hslot (L : Family.Local ep (Model.pubOf r.1)) : (params L).slot T = a.slot := by
    refine ProtocolBlocks.slot_of_mem _ a.slot ?_ ?_
    · change 4 * r.1.ΔAC * (a.slot : Int) ≤ T
      dsimp [T]; linarith [r.1.ΔAC_pos]
    · change T < 4 * r.1.ΔAC * ((a.slot + 1 : Nat) : Int)
      dsimp [T]; linarith [r.1.ΔAC_pos]
  obtain ⟨⟨e, he, l, hl, em, hem, hm⟩, -⟩ := mem_talliesAt hv hq ha
  obtain ⟨t, htick | ⟨o, hdel⟩⟩ := sends_iff.mp (sends_of_entry he (fun h => h.head a
    (headEntry_iff.mpr ⟨l, hl, Or.inr ⟨em, hem, hm⟩⟩)))
  · have ht : evtTime r j = t := by simp only [evtTime, Model.Run.cutTime, htick, Model.Event.time]
    rwa [ht.symm.trans hj] at htick
  have ht : evtTime r j = t := by simp only [evtTime, Model.Run.cutTime, hdel, Model.Event.time]
  subst t
  rw [hj] at hdel
  have hmem := List.mem_of_getElem? hdel
  have hT := hv.in_horizon _ hmem
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp
    (hv.tick_total v T hT.1 hT.2 (hv.honest_only _ hmem) (hv.deliver_awake _ _ _ hmem))
  have keyLe {i l : Nat} {A B} (hi : r.2.events[i]? = some A) (hl : r.2.events[l]? = some B)
      (hil : i < l) : Model.Event.keyLe A B := by
    have h1 := (List.getElem?_eq_some_iff.mp hi).1
    have h2 := (List.getElem?_eq_some_iff.mp hl).1
    rw [← (List.getElem?_eq_some_iff.mp hi).2, ← (List.getElem?_eq_some_iff.mp hl).2]
    exact List.pairwise_iff_getElem.mp hv.sorted i l h1 h2 hil
  have hkj : k < j := by
    rcases lt_trichotomy k j with h | rfl | h
    · exact h
    · rw [hk] at hdel; cases hdel
    · rcases keyLe hdel hk h with h | ⟨-, h⟩
      · exact (lt_irrefl _ h).elim
      · exact (by decide : ¬ (2 : Nat) ≤ 1) h |>.elim
  have hGuard := voted_at_deadline hv hk (by
    rw [show (a.slot : Int) - 1 = ((a.slot - 1 : Nat) : Int) by omega]
    rcases restartTime_atCut (r := r) v k with h | ⟨i, hik, t, hi, h⟩
    · rw [h]; exact bot_le
    · rw [h]; apply WithBot.coe_le_coe.mpr
      have hti : evtTime r i = t := by simp only [evtTime, Model.Run.cutTime, hi, Model.Event.time]
      exact hti.symm.trans_le
        (head_cast_restarts hv hq ha i (by omega) (atCut_succ_restart v hi).2.1))
  let Q : Family.Local ep (Model.pubOf r.1) → Prop := fun L => (a.slot : Int) ≤ L.node.ac.voted
  have qStep (ok : Wire.Object (Fintype.card V) → Prop) : NodeStepOn ok (fun τ => τ = T) Q := by
    have acStep (L : Family.Local ep (Model.pubOf r.1))
        (nd : Goldilocks.NodeState (epbsAC (params L)))
        (c : (epbsAC (params L)).Call) (hc : c ≠ .restart) (h : (a.slot : Int) ≤ nd.ac.voted) :
        (a.slot : Int) ≤ (Goldilocks.Node.acCall L.key nd T c).1.ac.voted := by
      change (a.slot : Int) ≤ ((epbsAC (params L)).step L.key nd.ac _ T c).1.voted
      rcases Compat.step_voted (sp := params L) nd.ac (Goldilocks.Node.frame nd) T L.key c hc
        with he | he <;> rw [he]
      · exact h
      · rw [hslot L]
    refine ⟨fun L U _ _ h _ he => ?_, fun L U _ _ h _ _ hac => ?_,
      fun L m _ _ h ht _ => ?_, fun L B _ _ h ht _ => ?_, fun _ _ _ _ h _ => h,
      fun L t _ _ h ht => ?_⟩
    all_goals dsimp only [Q] at h ⊢
    · rw [he]; exact h
    · obtain ⟨_, _, _, _, _, ha⟩ := hac
      rw [ha]; exact h
    · rw [ht]; exact acStep L L.node (.message m) nofun h
    · rw [ht]
      rcases Compat.onBlock_ac L.key L.node T B with he | ⟨fg, he⟩
      · rw [he]; exact h
      · rw [he]; exact acStep L {L.node with fg := fg} (.block B) nofun h
    · rw [ht]; exact acStep L L.node .tick nofun h
  have hpres : ∀ i, k + 1 ≤ i → i ≤ j → Q (Reads.atCut r v i) := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro hki hij
      by_cases heq : i = k
      · subst i; exact hGuard.ge
      have hki' : k < i := by omega
      refine Family.nodeStepOn_succ_exact r hv (qStep _) v i ?_ ?_
        (ih (by omega) (by omega))
      · intro ev hev _
        exact le_antisymm ((keyLe hev hdel (by omega)).elim le_of_lt (fun h => h.1.le))
          ((keyLe hk hev hki').elim le_of_lt (fun h => h.1.le))
      · intro w hw
        have hwt : w = T := le_antisymm ((keyLe hw hdel (by omega)).elim le_of_lt (fun h => h.1.le))
          ((keyLe hk hw hki').elim le_of_lt (fun h => h.1.le))
        rcases keyLe hk hw hki' with h | ⟨-, h⟩
        · exact (not_lt_of_ge hwt.le) h
        · exact (by decide : ¬ (1 : Nat) ≤ 0) h
  obtain ⟨A, hCast, hlo, hhi, -⟩ := walkInput_of_head_cast_fresh r hv hq ha
  obtain ⟨-, -, hsl, -, -, -, -, -, -, -, -, -, -, -, -, -, hne, -, -⟩ := hCast
  rw [← hsl] at hhi hne
  exact (hne (le_antisymm hhi ((hpres j (by omega) le_rfl).trans hlo))).elim

/-- A row in the emitting frame was released strictly before the HEAD deadline,
including when the emitting event itself is at that deadline. -/
theorem cast_row_released_before_deadline (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {d : Time} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) (hs : 0 < a.slot)
    (hjd : evtTime r j ≤ d)
    {Y : Beacon (Fintype.card V)} (hY : Y ∈ (Reads.atCut r v (j + 1)).node.fg.tree)
    {att : Goldilocks.FG.Att (Fintype.card V)} (hatt : att ∈ Y.fgPayload)
    (hh : r.2.point.HonestAt (r.2.key att.val) d) :
    ∃ i < j, ∃ t o, t < 4 * r.1.ΔAC * a.slot + r.1.ΔAC ∧
      r.2.SendsAt (r.2.key att.val) i t ∧ o ∈ r.2.releasesAt i ∧ o.msg = .data (.fg att) := by
  obtain ⟨⟨-, hj, -⟩, -, -, hd⟩ := head_cast_sends hv hq ha
  rcases hd.lt_or_eq with he | he
  · obtain ⟨i, hij, t, o, hsend, ho, hm⟩ := held_att_released_before_of_cut hv
      (Fintype.card_pos_iff.mpr ⟨v⟩) (Nat.succ_le_of_lt hj) hY hatt
      (fun hf => hh (r.2.point.faultyAt_mono hjd hf))
    obtain ⟨hi, -, -, -, _⟩ := FGProjection.RunCuts.released_fg_attest r.2 hsend ho hm
    have ht : evtTime r i = t := by simp only [evtTime, Model.Run.cutTime, hi, Model.Event.time]
    exact ⟨i, hij, t, o, (ht.symm.trans_le (Family.evtTime_le_evtTime hv hij.le hj)).trans_lt he,
      hsend, ho, hm⟩
  · exact held_row_released_before_deadline_tick hv (sleepy_deadline_cast_is_tick hv hq ha hs he)
      (he.symm.trans_le hjd) hY hatt hh

/-- At a deadline cast, the supporting HEAD's slot-start target is a common
current-slot carrier of the origin and the row entry. -/
theorem deadline_sameSlot_row_carrier (clean : CleanRun r)
    {stop : Time} (svc : ACServiceBefore r stop)
    {v : V} {j k : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a b : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hy : r.2.point.HonestAt v (evtTime r j))
    (ht : evtTime r j = 4 * r.1.ΔAC * a.slot + r.1.ΔAC)
    (hjb : evtTime r j ≤ stop)
    (hb : EmittedAt r b k) (hbs : b.slot = a.slot) (hkt : evtTime r k = 4 * r.1.ΔAC * a.slot)
    {x z : Node} (hFx : RunExtends r ⟨q.frame.F.root, .pending⟩ x)
    (hxb : RunExtends r x b.target) (hzb : RunExtends r z b.target) :
    ∃ C ∈ q.frame.tree, C.slot = a.slot ∧ Extends q.frame x ⟨C.root, b.target.status⟩ ∧
      RunExtends r z ⟨C.root, b.target.status⟩ := by
  have hv := clean.1
  have hj := (head_cast_sends hv hq ha).1.2.1
  have hk := emittedAt_lt_length hv hb
  obtain ⟨p, hp, hpb, hHon⟩ := emittedAt_iff.mp hb
  have hHon' := (head_cast_sends hv hp hpb).2.1.symm ▸ hHon
  obtain ⟨D, hD, hDr, hDs⟩ := early_cast_target_slot hv hp hpb (by
    rw [← (head_cast_sends hv hp hpb).2.1, hbs, hkt]
    exact lt_add_of_pos_right _ r.1.ΔAC_pos)
  obtain ⟨st', _, _, hf', _, hhi', _, _, _⟩ := Family.castStore_in_cut hp hpb
  rw [hf'] at hD
  obtain ⟨B, hB, rfl⟩ := hD
  have hHeld := hhi' hB.1
  have hBh := honestBlocks_of_cut hv ⟨hk, hHon'⟩ hHeld
  have hinj := (heldBlocks_coherent hv clean.2).1.mono honestBlocks_subset_held
  have hFcut := (Goldilocks.Store.cache_invariants _ _ _ _
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v j)).1).1
  have hy₀ : r.2.point.HonestAt v (r.2.cutTime j) := fun hf =>
    hy (r.2.point.faultyAt_mono (cutTime_le hv (Nat.le_succ j) hj) hf)
  have hPre := (castFrame_root_above_cut clean hj hy hq ha).trans (hFx.trans hxb)
  obtain ⟨G, _, hpath⟩ := runExtends_iff.mp hPre
  obtain ⟨D, hD, hDroot, hFD⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G, ∅⟩) hinj
    (store_subset_honestBlocks hv hj.le hy₀ hFcut) hpath
  have hAnc : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F B :=
    hinj hD hBh (hDroot.trans hDr.symm) ▸ hFD
  obtain ⟨st, hr, _, hf, hlo, hhi, _, _, _⟩ := Family.castStore_in_cut hq ha
  have hBs := hlo (slotStart_carrier_before_deadline hv svc hq ha hy ht hjb
    (Nat.succ_le_of_lt hk) hHon' hHeld hkt.le hAnc)
  have hsub := hhi.trans (store_subset_honestBlocks hv (Nat.succ_le_of_lt hj) hy)
  have hFst := (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  have hF := hFx.trans hxb
  rw [hf] at hF
  obtain ⟨G', _, hpath'⟩ := runExtends_iff.mp hF
  obtain ⟨E, hE, hEr, hFE⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G', ∅⟩) hinj (hsub hFst) hpath'
  have hFB := reachable_anc_of_honest_anc hinj hr hsub (hinj hE hBh (hEr.trans hDr.symm) ▸ hFE) hBs
  have hBq : eraseBlock B ∈ q.frame.tree := hf ▸ ⟨B, ⟨hBs, hFB⟩, rfl⟩
  have hBqr : ∃ C ∈ q.frame.tree, C.root = b.target.root := ⟨eraseBlock B, hBq, hDr⟩
  have hx := castFrame_mem_between clean hq ha hy hFx hxb hBqr
  have hEq : (⟨(eraseBlock B).root, b.target.status⟩ : Node) = b.target := by rw [hDr]
  exact ⟨eraseBlock B, hBq, hDs.trans hbs,
    hEq.symm ▸ castFrame_extends_of_run clean hj hy hq ha hx hBqr hxb,
    hEq.symm ▸ hzb⟩

/-- An older cast above the row and origin gives an actual pre-freeze common carrier. -/
theorem older_row_carrier (clean : CleanRun r) {stop : Time} (svc : ACServiceBefore r stop)
    {a b : HeadVote (Fintype.card V)} {j k : Nat} {x z : Node}
    (hb : EmittedAt r b k) (hs : b.slot < a.slot)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j))
    (hjb : evtTime r j ≤ stop)
    (hF : RunExtends r ⟨q.frame.F.root, .pending⟩ x)
    (hxb : RunExtends r x b.target) (hzb : RunExtends r z b.target)
    {A : State (Fintype.card V)}
    (hKeep : ∀ e ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) :
    let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
    ∃ B ∈ q.frame.tree, Extends q.frame x ⟨B.root, b.target.status⟩ ∧
      RunExtends r z ⟨B.root, b.target.status⟩ ∧
      ∀ D ∈ q.frame.tree, q.frame.Anc D B →
        A.targetStamp ⟨D.root, .pending⟩ < Goldilocks.AC.ETime.of
          (Goldilocks.AC.freeze sp (sp.slot q.time)) := by
  intro sp
  have hv := clean.1
  have hj := (head_cast_sends hv hq hqa).1.2.1
  obtain ⟨l, hlj, hlf, B, hBk, hBr, _, hBq, hxb'⟩ :=
    emitted_line_early_cut clean svc hb hs hxb hq hqa hy hjb hF
  have eNode : (⟨B.root, b.target.status⟩ : Node) = b.target := by rw [hBr]
  refine ⟨eraseBlock B, hBq, ?_, ?_, ?_⟩
  · change Extends q.frame x (⟨B.root, b.target.status⟩ : Node)
    rwa [eNode]
  · change RunExtends r z (⟨B.root, b.target.status⟩ : Node)
    rw [eNode]
    exact hzb
  · intro D hD hDB
    obtain ⟨_, _, hline⟩ := castFrame_line hv hq hqa
    obtain ⟨E, hE, hEr⟩ := hline hlj hBk hBq rfl D hD hDB
    rw [← hEr]
    exact cast_pending_stamp_of_early_cut hv hj hlj hE hlf hKeep

/-- A released row not already below the origin names a common carrier in the
cast frame. Older carriers are early stamped; same-slot carriers are current proposals. -/
theorem origin_row_cast_carrier (clean : CleanRun r) {stop d : Time}
    (svc : ACServiceBefore r stop) (budget : OptimisticCommitteeBudget r)
    {a : HeadVote (Fintype.card V)} {j : Nat} {x : Node} (hs : 0 < a.slot)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (ha : q.emittedHead = some a) (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j))
    (hjb : evtTime r j ≤ stop) (hjd : evtTime r j ≤ d)
    (hg : RunExtends r ⟨ep.genesisRoot, .pending⟩ x)
    (hEv : ∀ c, EventWithin r j c → CompatibleNodes r x c)
    (supporter : ∀ {w n p s z}, n < j → r.2.point.HonestAt w (evtTime r n) →
      SlottedConfirmation r w n p s z →
      ∃ b k, EmittedAt r b k ∧ k ≤ n ∧ b.slot = s ∧ RunExtends r z b.target)
    (hF : RunExtends r ⟨q.frame.F.root, .pending⟩ x)
    {Y : Beacon (Fintype.card V)} (hY : Y ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree)
    {att : Goldilocks.FG.Att (Fintype.card V)} (hatt : att ∈ Y.fgPayload)
    (hh : r.2.point.HonestAt (r.2.key att.val) d)
    (hn : ¬ RunExtends r ⟨att.T, .pending⟩ x) {A : State (Fintype.card V)}
    (hKeep : ∀ e ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) :
    let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
    ∃ B ∈ q.frame.tree, ∃ st, Extends q.frame x ⟨B.root, st⟩ ∧
      RunExtends r ⟨att.T, .pending⟩ ⟨B.root, st⟩ ∧
      ((∀ D ∈ q.frame.tree, q.frame.Anc D B →
        A.targetStamp ⟨D.root, .pending⟩ < Goldilocks.AC.ETime.of
          (Goldilocks.AC.freeze sp (sp.slot q.time))) ∨ B.slot = a.slot) := by
  intro sp
  have hv := clean.1
  obtain ⟨⟨_, hj, _⟩, ht, _, hd⟩ := head_cast_sends hv hq ha
  have hhor := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon
    (j + 1) hj
  obtain ⟨i, hij, t, o, htd, hsend, ho, hm⟩ :=
    cast_row_released_before_deadline hv hq ha hs hjd hY hatt hh
  have hiHon : r.2.point.HonestAt (r.2.key att.val) (evtTime r i) :=
    fun hf => hh (r.2.point.faultyAt_mono ((Family.evtTime_le_evtTime hv hij.le hj).trans hjd) hf)
  obtain ⟨c, w, n, p, s, b, k, hni, hw, hc, hb, hbs, hki, hxc, hzc, hcb⟩ :=
    origin_row_source clean hg hEv hij hsend ho hm hiHon
      (fun hni => supporter (hni.trans_lt hij)) hn
  rcases row_cast_before_deadline hv hb hki hsend ho hm htd with hold | ⟨heq, _⟩
  · obtain ⟨B, hB, hxb, hzb, hstamp⟩ :=
      older_row_carrier clean svc hb hold hq ha hy hjb hF (hxc.trans hcb) (hzc.trans hcb) hKeep
    exact ⟨B, hB, b.target.status, hxb, hzb, Or.inl hstamp⟩
  have hc' : SlottedConfirmation r w n p a.slot c := (hbs.symm.trans heq) ▸ hc
  have hnj := Family.evtTime_le_evtTime hv (hni.trans hij.le) hj
  obtain ⟨d, l, hln, hde, hds, hcd, hdh⟩ :=
    row_optimistic_supporter_through_cast hv budget hc' hw hnj hhor hd
  rcases row_cast_before_deadline hv hde (hln.trans hni) hsend ho hm htd with hlt | ⟨_, hlt⟩
  · exact (Nat.not_lt_of_ge hds.ge hlt).elim
  rcases hd.lt_or_eq with he | he
  · obtain ⟨hi, _, _, _, _⟩ := FGProjection.RunCuts.released_fg_attest r.2 hsend ho hm
    have hti : evtTime r i = t := by simp only [evtTime, Model.Run.cutTime, hi, Model.Event.time]
    have hli := Family.evtTime_le_evtTime hv (hln.trans hni) (hij.trans hj)
    have hstart := fg_release_time_eq_slot_start hsend ho hm
      (hlt.symm.trans_le (hli.trans_eq hti)) htd
    obtain ⟨B, _, hBr, hBs, hPr, hBp⟩ := row_slotStart_proposal hv hde (hln.trans hni)
      (hds.symm ▸ hs) (hds.symm ▸ hlt) (v := r.2.key att.val) (by rwa [hds, ← hstart])
    have hBh : r.2.point.HonestAt (r.2.key B.proposer) q.time := hBp.symm ▸ (ht ▸ hdh)
    obtain ⟨C, hC, hCs, hxb, hzb⟩ :=
      early_sameSlot_row_carrier clean hq ha hy (ht ▸ he) hs hPr hBr (hBs.trans hds) hBh hF
        (hxc.trans hcd) (hzc.trans hcd)
    exact ⟨C, hC, d.target.status, hxb, hzb, Or.inr hCs⟩
  · obtain ⟨C, hC, hCs, hxb, hzb⟩ :=
      deadline_sameSlot_row_carrier clean svc hq ha hy he hjb hde hds hlt hF
        (hxc.trans hcd) (hzc.trans hcd)
    exact ⟨C, hC, d.target.status, hxb, hzb, Or.inr hCs⟩

/-- Every pending beacon on the origin's line survives the cast's freeze filter.
This gives membership in the voter set, not viability in that set. -/
theorem origin_pending_line_before_freeze (sleepy : SleepyRun r)
    (svc : ACServiceBefore r r.2.horizon) {a : HeadVote (Fintype.card V)} {j s : Nat} {x : Node}
    (hx : OriginBy r r.2.horizon s x) (hs : s < a.slot)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j))
    (hF : RunExtends r ⟨q.frame.F.root, .pending⟩ x) {A : State (Fintype.card V)}
    (hKeep : ∀ e ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) :
    let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
    ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .pending⟩ x →
      A.targetStamp ⟨B.root, .pending⟩ < Goldilocks.AC.ETime.of
        (Goldilocks.AC.freeze sp (sp.slot q.time)) := by
  intro sp B hB hBx
  have hv := sleepy.1.1
  obtain ⟨c, _, k, _, _, hkj, hkf, C, hC, hCr, _, hCq, hxc⟩ :=
    origin_supporter_early_cut sleepy svc hx hs hq hqa hy hF
  obtain ⟨_, _, _, _, _, _, hinj, _⟩ := walkInput_of_head_cast_lower r hv hq hqa
  obtain ⟨D, hD, hDr, hBD⟩ := anc_of_extends hinj hB (hBx.trans hxc)
  have hEq : D = eraseBlock C := hinj hD hCq (hDr.trans hCr.symm)
  obtain ⟨_, _, hline⟩ := castFrame_line hv hq hqa
  obtain ⟨E, hE, hEr⟩ := hline hkj hC hCq rfl B hB (hEq ▸ hBD)
  rw [← hEr]
  exact cast_pending_stamp_of_early_cut hv (head_cast_sends hv hq hqa).1.2.1 hkj hE hkf hKeep

/-- Freeze-restricted viability along the origin, with a viable descendant
whose branch is consistent with the exact refined status at the origin. -/
private theorem origin_restricted_viability (clean : CleanRun r)
    {stop d : Time} (svc : ACServiceBefore r stop)
    {a c : HeadVote (Fintype.card V)} {j i : Nat} {x : Node}
    (hc : EmittedAt r c i) (hs : c.slot < a.slot) (hxc : RunExtends r x c.target)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (ha : q.emittedHead = some a) (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j))
    (hjb : evtTime r j ≤ stop)
    (hF : RunExtends r ⟨q.frame.F.root, .pending⟩ x)
    (hFault : r.2.point.faultCount d < (2 * Fintype.card V + 2) / 3)
    {A : State (Fintype.card V)}
    (hKeep : ∀ e ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) :
    let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
    (∀ Y ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree,
      ∀ att ∈ Y.fgPayload, r.2.point.HonestAt (r.2.key att.val) d →
      ¬ RunExtends r ⟨att.T, .pending⟩ x →
      ∃ B ∈ q.frame.tree, ∃ st, Extends q.frame x ⟨B.root, st⟩ ∧
        RunExtends r ⟨att.T, .pending⟩ ⟨B.root, st⟩ ∧
        ((∀ D ∈ q.frame.tree, q.frame.Anc D B →
          A.targetStamp ⟨D.root, .pending⟩ < Goldilocks.AC.ETime.of
            (Goldilocks.AC.freeze sp (sp.slot q.time))) ∨ B.slot = a.slot)) →
    let S := voterSet sp A q.frame q.time
    ∃ P ∈ q.frame.tree, P.root = x.root ∧
      (∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .pending⟩ x → B ∈ q.frame.viableTree S) ∧
      ∃ W ∈ S, W ∈ q.frame.viableHeads ∧
        (W = P ∨ Extends q.frame x ⟨W.root, .pending⟩ ∧
          ∀ D ∈ q.frame.tree, q.frame.Anc D W → D ∈ S) := by
  intro sp row S
  have hv := clean.1
  have hj := (head_cast_sends hv hq ha).1.2.1
  have ha₀ : 0 < a.slot := by omega
  have hslot := (cast_times hv hq ha ha₀).1
  obtain ⟨st, hr, hbt, hf, _, hhi, _, _, _⟩ := Family.castStore_in_cut hq ha
  have hRoot := hf ▸ AC.erase_injOn hr
  have hBound : BoundTree q.frame.tree := hf ▸
    boundTree_erase (boundTree_iff.mpr fun Y hY X hX he =>
      boundTree_iff.mp hbt Y hY.1 X hX.1 he)
  have hsub := hhi.trans (store_subset_honestBlocks hv (Nat.succ_le_of_lt hj) hy)
  have hinj := (heldBlocks_coherent hv clean.2).1.mono honestBlocks_subset_held
  have ancestry {B C : Beacon (Fintype.card V)} (hB : B ∈ st.tree) (hC : C ∈ st.tree)
      {u v : Node} (hu : B.root = u.root) (hv' : C.root = v.root)
      (h : RunExtends r u v) : st.Anc B C := by
    obtain ⟨G, _, h⟩ := runExtends_iff.mp h
    have he : u = ⟨B.root, u.status⟩ := by cases u; simp_all only
    rw [he] at h
    obtain ⟨D, hD, hDr, hBD⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G, ∅⟩) hinj (hsub hB) h
    exact reachable_anc_of_honest_anc hinj hr hsub (hinj hD (hsub hC) (hDr.trans hv'.symm) ▸ hBD) hC
  obtain ⟨k, hkj, hkf, C, hC, hCr, _, hCq, hLineC⟩ :=
    emitted_line_early_cut clean svc hc hs hxc hq ha hy hjb hF
  obtain ⟨PP, hPP, hPr⟩ := root_of_extends_left ⟨eraseBlock C, hCq, hCr⟩ hLineC
  rw [hf] at hPP
  obtain ⟨P, ⟨hP, hFP⟩, rfl⟩ := hPP
  have hPq : eraseBlock P ∈ q.frame.tree := hf ▸ ⟨P, ⟨hP, hFP⟩, rfl⟩
  have hPx : Extends q.frame ⟨(eraseBlock P).root, .pending⟩ x := by
    by_cases h : x.status = .pending
    · have he : x = ⟨(eraseBlock P).root, .pending⟩ := by cases x; simp_all only
      rw [he]
    · exact .single ⟨eraseBlock P, hPq, rfl, Or.inl ⟨rfl, hPr.symm, h⟩⟩
  have hLine B (hB : B ∈ st.tree) (hFB : st.Anc st.F B) (hBP : st.Anc B P) : eraseBlock B ∈ S := by
    have hBq : eraseBlock B ∈ q.frame.tree := hf ▸ ⟨B, ⟨hB, hFB⟩, rfl⟩
    have hPath := extends_pending_of_anc_bound hBound
      (hf ▸ anc_erase (Φ := st.toFrame) (Goldilocks.Anc.restrict hFB hBP))
    obtain ⟨D, hD, hDr, hBD⟩ := anc_of_extends hRoot hBq ((hPath.trans hPx).trans hLineC)
    have hEq : D = eraseBlock C := hRoot hD hCq (hDr.trans hCr.symm)
    obtain ⟨_, _, hline⟩ := castFrame_line hv hq ha
    obtain ⟨E, hE, hEr⟩ := hline hkj hC hCq rfl (eraseBlock B) hBq (hEq ▸ hBD)
    have hstamp := hEr ▸ cast_pending_stamp_of_early_cut hv hj hkj hE hkf hKeep
    exact voterSet_iff.mpr ⟨hBq, Or.inl hstamp⟩
  let good := fun W : Beacon (Fintype.card V) =>
    W = P ∨ Extends q.frame x ⟨(eraseBlock W).root, .pending⟩ ∧
      ∀ D ∈ q.frame.tree, q.frame.Anc D (eraseBlock W) → D ∈ S
  obtain ⟨W, _, hWS, hgW, _, hWv, hV⟩ := restricted_viable_line hFault hr hf
    hP hFP (good := good) (Or.inl rfl) hLine (by
      intro Y hY att hatt hh _ E hE hEr hEP
      have hn : ¬ RunExtends r ⟨att.T, .pending⟩ x := fun h =>
        hEP (ancestry hE hP hEr hPr h)
      obtain ⟨BB, hBB, _, hxB, hEB, hstamp⟩ := row Y (hhi hY) att hatt hh hn
      have hBq := hBB
      rw [hf] at hBB
      obtain ⟨B, ⟨hB, _⟩, rfl⟩ := hBB
      have hBv := runExtends_of_tally hv hj hy hq hxB
      have hLineB D (hD : D ∈ q.frame.tree) (hDB : q.frame.Anc D (eraseBlock B)) : D ∈ S :=
        voterSet_iff.mpr ⟨hD, hstamp.imp (fun h => h D hD hDB)
          (fun h => ⟨_, hBq, h.trans hslot.symm, hDB⟩)⟩
      exact ⟨B, hB, hLineB _ hBq .refl, by
        by_cases h : B = P
        · exact Or.inl h
        · refine Or.inr ⟨extends_pending_of_root hxB ?_, hLineB⟩
          intro e
          exact h ((Goldilocks.Store.accepted_tree _ _ _ _ hr).2.1.1 hB hP (e.symm.trans hPr.symm)),
        ancestry hP hB hPr rfl hBv, ancestry hE hB hEr rfl hEB⟩)
  refine ⟨eraseBlock P, hPq, hPr, ?_, eraseBlock W, hWS, hWv, hgW.imp_left (congrArg eraseBlock)⟩
  intro B hB hBx
  obtain ⟨P', hP', hP'r, hBP⟩ := anc_of_extends hRoot hB hBx
  have he := hRoot hP' hPq (hP'r.trans hPr.symm)
  have hB' := hB
  rw [hf] at hB'
  obtain ⟨D, ⟨_, hFD⟩, rfl⟩ := hB'
  have hFD' := anc_erase (Φ := st.toFrame) (Goldilocks.Anc.restrict .refl hFD)
  exact hV _ hB (hf ▸ hFD') (he ▸ hBP)

open Classical in
/-- Restricted viability supplies the domain's beacon and status-binding child obligations.
Only the envelope and sample conditions for FULL nodes remain. -/
theorem origin_domain_of_full_checks (clean : CleanRun r)
    {stop d : Time} (svc : ACServiceBefore r stop)
    {a c : HeadVote (Fintype.card V)} {j i : Nat} {x : Node}
    (hc : EmittedAt r c i) (hs : c.slot < a.slot) (hxc : RunExtends r x c.target)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (ha : q.emittedHead = some a) (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j))
    (hjb : evtTime r j ≤ stop)
    (hF : RunExtends r ⟨q.frame.F.root, .pending⟩ x)
    (hFault : r.2.point.faultCount d < (2 * Fintype.card V + 2) / 3)
    {A : State (Fintype.card V)}
    (hKeep : ∀ e ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) :
    let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
    (∀ Y ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree,
      ∀ att ∈ Y.fgPayload, r.2.point.HonestAt (r.2.key att.val) d →
      ¬ RunExtends r ⟨att.T, .pending⟩ x →
      ∃ B ∈ q.frame.tree, ∃ st, Extends q.frame x ⟨B.root, st⟩ ∧
        RunExtends r ⟨att.T, .pending⟩ ⟨B.root, st⟩ ∧
        ((∀ D ∈ q.frame.tree, q.frame.Anc D B →
          A.targetStamp ⟨D.root, .pending⟩ < Goldilocks.AC.ETime.of
            (Goldilocks.AC.freeze sp (sp.slot q.time))) ∨ B.slot = a.slot)) →
    WalkInput sp q false A →
    (∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ x →
      ReadyPayload B A.holds A.sampled id ∧
      (A.targetStamp ⟨B.root, .full⟩ < Goldilocks.AC.ETime.of
        (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
        ∃ C ∈ q.frame.tree, C.slot = sp.slot q.time ∧
          Extends q.frame ⟨B.root, .full⟩ ⟨C.root, .pending⟩) ∧
      AC.freshFullReady sp A q.frame (sp.slot q.time) ⟨B.root, .full⟩) →
    ∀ aq dq, q.walkDomain = some (aq, dq) → ∀ z, Extends q.frame z x → dq z := by
  intro sp row hA hFull aq dq hqd
  obtain ⟨P, hP, hPr, hV, W, hWS, hWv, hgood⟩ :=
    origin_restricted_viability clean svc hc hs hxc hq ha hy hjb hF hFault hKeep row
  obtain ⟨st, hr, _, hf, _, _, _, _, _⟩ := Family.castStore_in_cut hq ha
  have hRoot := hf ▸ AC.erase_injOn hr
  have hWm := (voterSet_iff.mp hWS).1
  have hPp : Extends q.frame ⟨P.root, .pending⟩ x := by
    by_cases h : x.status = .pending
    · have he : x = ⟨P.root, .pending⟩ := by cases x; simp_all only
      rw [he]
    · exact .single ⟨P, hP, rfl, Or.inl ⟨rfl, hPr.symm, h⟩⟩
  have hne : q.frame.viableTree (voterSet sp A q.frame q.time) ≠ ∅ := by
    intro he
    exact Set.notMem_empty P (he ▸ hV P hP hPp)
  have hSet : voterDomainSet sp A q.frame q.time = voterSet sp A q.frame q.time := by
    exact voterDomainSet_eq.trans (ite_eq_right hne)
  have hAnc {B : Beacon (Fintype.card V)} (hB : B ∈ q.frame.tree) : q.frame.Anc q.frame.F B := by
    rw [hf] at hB ⊢
    obtain ⟨D, ⟨_, hFD⟩, rfl⟩ := hB
    exact anc_erase (Φ := st.toFrame) (Goldilocks.Anc.restrict .refl hFD)
  have hTop (hn : x.status ≠ .pending) (B : Beacon (Fintype.card V)) (hB : B ∈ q.frame.tree)
      (hBr : B.root = x.root) : B ∈ q.frame.viableHeads ∨
        ∃ C ∈ q.frame.viableTree (voterDomainSet sp A q.frame q.time), ChildBinds B C x.status := by
    have hBP : B = P := hRoot hB hP (hBr.trans hPr.symm)
    subst B
    rcases hgood with hWP | ⟨hpath, hline⟩
    · exact Or.inl (hWP ▸ hWv)
    rcases hpath.cases_head with he | ⟨z, he, hz⟩
    · exact (hn (congrArg Node.status he)).elim
    obtain ⟨B, hB, hBr, hsplit | ⟨hzp, C, hC, hCr, hb⟩⟩ := he
    · exact (hn hsplit.1).elim
    obtain rfl : B = P := hRoot hB hP (hBr.trans hPr.symm)
    have hz' : z = ⟨C.root, .pending⟩ := by cases z; simp_all only
    obtain ⟨D, hD, hDr, hCD⟩ := anc_of_extends hRoot hC (hz' ▸ hz)
    have hCW : q.frame.Anc C W := (hRoot hD hWm hDr) ▸ hCD
    exact Or.inr ⟨C, hSet.symm ▸ ⟨hline C hC hCW, hAnc hC, W, hWS, hWv, hCW⟩, hb⟩
  refine dq_on_line hA hqd hRoot ⟨P, hP, hPr⟩ (fun B hB hb => hSet.symm ▸ hV B hB hb)
    (fun B hB hb => (hFull B hB hb).1) hTop ?_ ?_
  · intro y hy hfull
    obtain ⟨B, hB, hBr⟩ := root_of_extends_left ⟨P, hP, hPr⟩ hy
    have he : y = ⟨B.root, .full⟩ := by cases y; simp_all only
    exact he.symm ▸ Or.inr (hFull B hB (he ▸ hy)).2.1
  · intro y hy C hC hCs he
    subst y
    exact (hFull C hC hy).2.2 C hC hCs rfl

/-- A FULL node strictly below the early supporter's beacon has its sample in the
caster's input before the deadline. The only possible exception is the supporter's
own root, where accepting the target needed no sample of its own payload. -/
theorem origin_full_ready_of_distinct_root (sleepy : SleepyRun r)
    {v : V} {j k : Nat} {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) (hqa : q.emittedHead = some a)
    (ha : 0 < a.slot) (hkj : k ≤ j) {B : Beacon (Fintype.card V)}
    (hBk : B ∈ (Reads.atCut r v k).node.fg.tree) (hB : eraseBlock B ∈ q.frame.tree)
    (hkf : let sp := Family.params (Reads.atCut r v j)
      r.2.cutTime k < Goldilocks.AC.freeze sp (sp.slot q.time))
    {A : State (Fintype.card V)}
    (hEnv : ∀ e ∈ (Reads.atCut r v j).node.ac.envelopes, e ∈ A.envelopes)
    (hObs : ∀ e ∈ (Reads.atCut r v j).node.ac.observations, e ∈ A.observations)
    {z : Node} (hBr : B.root = z.root) {C : Beacon (Fintype.card V)} (hC : C ∈ q.frame.tree)
    (hCr : C.root ≠ B.root) (hCz : Extends q.frame ⟨C.root, .full⟩ z) :
    let sp := Family.params (Reads.atCut r v j)
    ReadyPayload C A.holds (fun p => ∃ u < sp.ts (sp.slot q.time) + sp.Δ,
      (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id := by
  have hv := sleepy.1.1
  obtain ⟨_, _, _, _, _, _, hRoot, _⟩ := walkInput_of_head_cast_lower r hv hq hqa
  have hPath : Extends q.frame ⟨C.root, .full⟩ ⟨B.root, .pending⟩ := by
    have hne : C ≠ eraseBlock B := fun h => hCr (by rw [h]; rfl)
    obtain ⟨D, hD, hDr, hCD⟩ := anc_of_extends hRoot hC hCz
    have hDB : D = eraseBlock B := hRoot hD hB (hDr.trans hBr.symm)
    subst D
    obtain ⟨_, _, hBound, hfr, _, _, _, _, _⟩ := Family.castStore_in_cut hq hqa
    have hBound' : BoundTree q.frame.tree := by
      rw [hfr]
      exact boundTree_erase (boundTree_iff.mpr fun Y hY X hX hy =>
        boundTree_iff.mp hBound Y hY.1 X hX.1 hy)
    have hCoh : Goldilocks.Coherent q.frame.tree := ⟨hRoot, fun U hU W hW hp => by
      obtain ⟨_, hbind⟩ := boundTree_iff.mp hBound' W hW U hU hp
      exact hbind.2.1⟩
    exact (extends_split_at_pending hRoot hCoh hCz hC rfl hCD hne hB hBr .refl).1
  have hj := (head_cast_sends hv hq hqa).1.2.1
  obtain ⟨-, -, P, u, τ, hP, hu, -, hτ, hτle⟩ := full_line_observations hv hj hkj hq hBk
    hEnv hObs hC hPath
  exact ⟨P, ⟨u, hu⟩, hP, τ, hτle.trans_lt (hkf.trans (cast_times hv hq hqa ha).2.2), hτ⟩

open Classical in
/-- The origin's honest supporting cast supplies all three strict pre-freeze receipts
for every FULL node on the exact origin line. -/
theorem origin_full_receipts (clean : CleanRun r)
    {avail : PayloadId → Time → Prop} (hS : SampleService r avail) (hSS : SampleSound r avail)
    {stop : Time} (svc : ACServiceBefore r stop)
    {a c : HeadVote (Fintype.card V)} {j i : Nat} {x : Node}
    (hc : EmittedAt r c i) (hs : c.slot < a.slot) (hxc : RunExtends r x c.target)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (ha : q.emittedHead = some a) (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j))
    (hjb : evtTime r j ≤ stop)
    (hF : RunExtends r ⟨q.frame.F.root, .pending⟩ x) {A : State (Fintype.card V)}
    (hKeep : ∀ e ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks)
    (hEnv : ∀ e ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.envelopes, e ∈ A.envelopes)
    (hObs : ∀ e ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.observations, e ∈ A.observations) :
    let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
    let f := Goldilocks.AC.freeze sp (sp.slot q.time)
    ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ x →
      (∃ w < f, (B, w) ∈ A.blocks) ∧
      ∃ (P : Envelope (Fintype.card V)) (u τ : Time), P.Binds B id ∧
        (P, u) ∈ A.envelopes ∧ u < f ∧
        (⟨P.slot, P.root, P.payload⟩, τ) ∈ A.observations ∧ τ < f := by
  intro sp f B hB hBx
  have hv := clean.1
  have hj := (head_cast_sends hv hq ha).1.2.1
  obtain ⟨k, hkj, hkf, C, hC, hCr, _, hCq, hLine⟩ :=
    emitted_line_early_cut clean svc hc hs hxc hq ha hy hjb hF
  have hBc := hBx.trans hLine
  have hentry {D : Beacon (Fintype.card V)}
      (hD : D ∈ (Reads.atCut r (r.2.key a.signer) k).node.fg.tree) :
      ∃ w < f, (eraseBlock D, w) ∈ A.blocks := by
    obtain ⟨w, hwt, hw⟩ := block_entry_of_early_cut hv hj hkj hD
    refine ⟨w, hwt.trans_lt hkf, ?_⟩
    rcases hKeep _ hw with h | h
    · exact h
    · exact h
  by_cases he : B.root = C.root
  · obtain ⟨st, hr, _, hfr, hlo, hhi, _, _, _⟩ := Family.castStore_in_cut hq ha
    have hRoot := hfr ▸ AC.erase_injOn hr
    have hBC : B = eraseBlock C := hRoot hB hCq he
    subst B
    have hCh := store_subset_honestBlocks hv (Nat.succ_le_of_lt hj) hy
      (hhi (hlo (Family.fg_blocks_mono hv _ hkj hC)))
    obtain ⟨P, hP, ⟨u, hut, hu⟩, τ, hτt, hτ⟩ := earlier_full_receipts_before_freeze
      clean hS hSS svc hq ha hy hjb hc hs hCh (runExtends_of_tally hv hj hy hq hBc) hEnv hObs
    exact ⟨hentry hC, P, u, τ, hP, hu, hut, hτ, hτt⟩
  · have hp : Extends q.frame ⟨B.root, .full⟩ ⟨C.root, .pending⟩ := by
      have h := extends_pending_of_root hBc (he ∘ (·.trans hCr.symm))
      simpa only [← hCr] using h
    obtain ⟨_, ⟨D, hD, rfl⟩, P, u, τ, hb, hu, hut, hτ, hτt⟩ :=
      full_line_observations hv hj hkj hq hC hEnv hObs hB hp
    exact ⟨hentry hD, P, u, τ, hb, hu, hut.trans_lt hkf, hτ, hτt.trans_lt hkf⟩

/-- Above the origin, the older-slot induction supplies the line of every honest predecessor
ballot. Service makes those ballots countable in the successor's actual voter view. -/
theorem older_origin_view_certificate (sleepy : SleepyRun r) (svc : ACServiceBefore r r.2.horizon)
    {a : HeadVote (Fintype.card V)} {j s : Nat} {x : Node} (votes : VotesBefore r j)
    (hx : OriginBy r r.2.horizon s x) (hs : s < a.slot - 1)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j))
    (hF : RunExtends r ⟨q.frame.F.root, .pending⟩ x) :
    ∃ H ⊆ q.heads.participants, q.heads.participants.card < 2 * H.card ∧
      ∀ k ∈ H, ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧
        Extends q.frame x c.target ∧ ∀ b ∈ q.heads.held, b.signer = k → b = c := by
  have hv := sleepy.1.1
  obtain ⟨hsend, htime, _, _⟩ := head_cast_sends hv hq hqa
  have ha := emittedAt_iff.mpr ⟨q, hq, hqa, htime.symm ▸ hy⟩
  have hFj := castFrame_root_above_cut sleepy.1 hsend.2.1 hy hq hqa
  have hsel := (show r.2.ExecutionValid from hv).selValid (.c1 (a.slot - 1))
  change (r.2.sel (.c1 (a.slot - 1))).card = min ep.headSeats (Fintype.card V) at hsel
  have hne : (r.2.sel (.c1 (a.slot - 1))).Nonempty := Finset.card_pos.mp (by
    rw [hsel]
    exact lt_min ep.headSeats_pos (Fintype.card_pos_iff.mpr ⟨r.2.key a.signer⟩))
  have onLine {c i} (hc : EmittedAt r c i) (hcs : c.slot = a.slot - 1) :
      RunExtends r x c.target :=
    predecessor_extends_of_votesBefore hv votes hx ha hc (by omega) (by omega)
  have hjh : evtTime r j ≤ r.2.horizon :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon
      (j + 1) hsend.2.1
  have target {c i} (hc : EmittedAt r c i) (hcs : c.slot = a.slot - 1) :=
    cast_predecessor_target_stamp sleepy.1 svc hq hqa hy hjh hc (by omega)
      (runExtends_trans hF (onLine hc hcs)) hFj
  have hslot : a.slot = (a.slot - 1) + 1 := by omega
  obtain ⟨_, _, hlo, _⟩ := head_cast_sends hv hq hqa
  have hsH : 4 * r.1.ΔAC * (a.slot - 1 : Nat) + r.1.ΔAC ≤ r.2.horizon := by
    rw [hslot] at hlo
    push_cast at hlo
    linarith [r.1.ΔAC_pos]
  apply nextSlot_view_certificate hv svc hslot hq hqa (htime.symm ▸ hy) hjh
    (fun hseats hheld _ => nextSlot_participant_margin sleepy hsH hne hseats hheld)
  · intro c i hc hcs _
    obtain ⟨B, hB, hBr, _⟩ := target hc hcs
    have hb : ∃ B ∈ q.frame.tree, B.root = c.target.root := ⟨B, hB, hBr⟩
    have hxΦ := castFrame_mem_between sleepy.1 hq hqa hy hF (onLine hc hcs) hb
    exact castFrame_extends_of_run sleepy.1 hsend.2.1 hy hq hqa hxΦ hb (onLine hc hcs)
  · intro _ _ W hblocks p e ℓ he hℓ hfr hjoin hrow henv c i hc hcs _
    obtain ⟨B, hB, hBr, hBs, hpending, u, hu, hb⟩ := target hc hcs
    have hbW := hblocks hb
    refine ⟨⟨B, hB, hBr, hBs, hpending⟩, ⟨B, u, hbW, hBr, hu⟩, fun hfull => ?_⟩
    obtain ⟨P, v, hP, hv, hbind⟩ := cast_predecessor_envelope_stamp sleepy.1 svc hq hqa ha hjh hc
      (by omega) hfull he hℓ hfr hjoin (tallyDelta_eq e ▸ hrow) hB hBr
    exact ⟨P, v, B, u, henv hP, hv, hbW, hBr, hbind⟩

/-- Resolve a unique supporter using its exact frozen ballot receipt and the
target receipts retained by the same voter-view replay. -/
theorem nextSlot_support_of_receipts (hv : (epbsSystem ep V).Valid r)
    {stop : Time} (svc : ACServiceBefore r stop) {w : V} {i j : Nat}
    {Q q : Tally (Fintype.card V)} {a c : HeadVote (Fintype.card V)}
    (hQ : Q ∈ Reads.talliesAt r w i) (hi : i < r.2.events.length)
    (hw : r.2.point.HonestAt w (evtTime r i)) (hk : Q.kind = .regular ∨ Q.kind = .optimistic)
    (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j) (hqa : q.emittedHead = some a)
    (hy : r.2.point.HonestAt (r.2.key a.signer) q.time) (hs : a.slot = Q.slot + 1)
    (hjb : evtTime r j ≤ stop)
    (hc : c ∈ Q.heads.support) (uniq : ∀ d ∈ q.heads.held, d.signer = c.signer → d = c)
    (root : ∃ B ∈ q.frame.tree, B.root = c.target.root ∧ B.slot ≤ c.slot ∧
      (B.slot = c.slot → c.target.status = .pending))
    (receipts : let y := r.2.key a.signer
      let sp := Family.params (Reads.atCut r y j)
      let freeze := Goldilocks.AC.freeze sp (sp.slot q.time)
      ∀ (p : Nat) (e : LogEntry sp) (ℓ : Goldilocks.ACLabel (epbsAC sp)),
        (eventLog r y j)[p]? = some e → e.cut = .ac ℓ → q.frame = eraseFrame ℓ.frame →
        AC.joined sp e.acPre (evtTime r j) → q ∈ tallyDelta e →
        ∃ B u, (B, u) ∈ (Reads.atCut r y j).node.ac.blocks ∧
          B.root = c.target.root ∧ u < freeze ∧
          (c.target.status = .full →
            ∃ P t, (P, t) ∈ e.acPre.envelopes ∧ t < freeze ∧ P.Binds B id)) :
    c ∈ q.heads.support := by
  obtain ⟨W, hview, hslot, ⟨_, hVote, hBlocks, p, e, ℓ, he, hcut, hframe, hj, hq', hEnv⟩ |
    ⟨b, hb, d, hd, hbd, hbk, hdk, _, _⟩⟩ :=
    supporter_receipt_at_nextSlot hv svc hQ hi hw hk hq hqa hy hs hjb hc
  · have ⟨ha, _, _⟩ := cast_times hv hq hqa (by omega)
    obtain ⟨B, u, hB, hBr, hu, hFull⟩ := receipts p e ℓ he hcut hframe hj hq'
    rw [hview]
    refine (AC.views_mem_of_pool (by omega) hslot hVote root ⟨B, u, hBlocks hB, hBr, hu⟩ ?_).2
    intro hf
    obtain ⟨P, t, hP, ht, hBind⟩ := hFull hf
    exact ⟨P, t, B, u, hEnv hP, ht, hBlocks hB, hBr, hBind⟩
  · exact (hbd ((uniq b hb hbk).trans (uniq d hd hdk).symm)).elim

/-- Neither relay identifies held names with support. With resolution and ancestry
for the unique scoring names, the two relays transfer the exact regular majority. -/
theorem regular_origin_view_certificate (hv : (epbsSystem ep V).Valid r)
    {stop : Time} (svc : ACServiceBefore r stop) {w : V} {i j s : Nat} {x : Node}
    {Q q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hread : RegularRead r w i Q s x) (hs : a.slot = s + 1)
    (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j) (hqa : q.emittedHead = some a)
    (hy : r.2.point.HonestAt (r.2.key a.signer) q.time)
    (hib : evtTime r i ≤ stop) (hjb : evtTime r j ≤ stop)
    (resolve : ∀ c ∈ Q.heads.support, Extends Q.frame x c.target →
      (∀ d ∈ q.heads.held, d.signer = c.signer → d = c) →
      c ∈ q.heads.support ∧ Extends q.frame x c.target) :
    ∃ H ⊆ q.heads.participants, q.heads.participants.card < 2 * H.card ∧
      ∀ k ∈ H, ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧
        Extends q.frame x c.target ∧ ∀ d ∈ q.heads.held, d.signer = k → d = c := by
  obtain ⟨hi, hw, hQ, hk, hQs, hconf⟩ := regularRead_iff.mp hread
  have hs' : a.slot = Q.slot + 1 := hQs.symm ▸ hs
  have hscore := (Confirmation.deepest_spec hconf).1.2
  obtain ⟨H, hmaj, hcover⟩ := regularMajority_successor_cover Q.heads q.heads
    (Extends Q.frame x) (Extends q.frame x)
    (fun c => supporter_relay_to_nextSlot hv svc hQ hi hw (Or.inl hk) hq hqa hy hs' hjb)
    (fun c => nextSlot_held_relay_to_regular hv svc hQ hw hk hq hqa hy hs' hib) resolve hscore
  exact ⟨H, fun k hk => by
    obtain ⟨c, hc, hck, _⟩ := hcover k hk
    exact Finset.mem_image.mpr ⟨c, hc, hck⟩, hmaj, hcover⟩

/-- Resolve a scoring ballot's target from the honest reader's early receipts. -/
private theorem nextSlot_resolve_support (clean : CleanRun r)
    {stop : Time} (svc : ACServiceBefore r stop) {w : V} {i k₀ j : Nat} {x : Node}
    {Q q : Tally (Fintype.card V)} {a c : HeadVote (Fintype.card V)}
    (hQ : Q ∈ Reads.talliesAt r w i) (hi : i < r.2.events.length)
    (hw : r.2.point.HonestAt w (evtTime r i)) (hk : Q.kind = .regular ∨ Q.kind = .optimistic)
    (hs : a.slot = Q.slot + 1)
    (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j) (hqa : q.emittedHead = some a)
    (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j))
    (hjb : evtTime r j ≤ stop)
    (hF : RunExtends r ⟨q.frame.F.root, .pending⟩ x)
    (hc : c ∈ Q.heads.support) (hxc : Extends Q.frame x c.target)
    (uniq : ∀ d ∈ q.heads.held, d.signer = c.signer → d = c)
    (hk₀ : k₀ ≤ i + 1) {B : Beacon (Fintype.card V)}
    (hB : B ∈ (Reads.atCut r w k₀).node.fg.tree) (hBr : B.root = c.target.root)
    (hBs : B.slot ≤ c.slot) (hPending : B.slot = c.slot → c.target.status = .pending)
    {u : Time} (hu : u < 4 * r.1.ΔAC * Q.slot + 2 * r.1.ΔAC)
    (hEntry : (eraseBlock B, u) ∈ (Reads.atCut r w k₀).node.ac.blocks)
    (hFull : c.target.status = .full → ∃ P v, (P, v) ∈ (Reads.atCut r w k₀).node.ac.envelopes ∧
      v < 4 * r.1.ΔAC * Q.slot + 2 * r.1.ΔAC ∧ P.Binds (eraseBlock B) id) :
    c ∈ q.heads.support ∧ Extends q.frame x c.target := by
  let y := r.2.key a.signer
  let s := Q.slot
  have hv := clean.1
  have hnc := clean.2
  have hinj := (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hkH := hk₀.trans (Nat.succ_le_of_lt hi)
  obtain ⟨hSend, ht, _, _⟩ := head_cast_sends hv hq hqa
  have hj := hSend.2.1
  have hyq := ht.symm ▸ hy
  have ha := emittedAt_iff.mpr ⟨q, hq, hqa, hyq⟩
  obtain ⟨_, hfreeze, _⟩ := cast_times hv hq hqa (by omega)
  rw [hs, Nat.add_sub_cancel] at hfreeze
  obtain ⟨_, _, _, _, _, p, e, ℓ, he, hℓ, hfr, _, _, _⟩ := nextSlot_voter_pool hv svc hq hqa hyq
  have hreplay := acCall_frame_eq_replay he hℓ
  let st := fgBeforeCall r y j p
  have hr := reachable_fgBeforeCall (r := r) y j p
  have hFmem := (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  have hFr : st.F.root = q.frame.F.root := by
    rw [hfr, hreplay]
    rfl
  have hsub := fgBeforeCall_honestBlocks hv (p := p) hj hy
  have hFh := hsub hFmem
  have hBh := store_subset_honestBlocks hv hi hw (Family.fg_blocks_mono hv w hk₀ hB)
  have hxc' := runExtends_of_tally hv hi hw hQ hxc
  obtain ⟨G, _, hpath⟩ := runExtends_iff.mp (runExtends_trans hF hxc')
  rw [← hFr] at hpath
  obtain ⟨D, hD, hDr, hFD⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G, ∅⟩) hinj hFh hpath
  have hFB : Goldilocks.Anc (HonestBlocks r) st.F B :=
    (hinj hD hBh (hDr.trans hBr.symm)) ▸ hFD
  have hEarly : ∃ k ≤ j, B ∈ (Reads.atCut r y k).node.fg.tree ∧
      r.2.cutTime k < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
    by_cases hGenesis : B.root = ep.genesisRoot
    · have hacc := Goldilocks.Store.accepted_tree _ _ _ _
        (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y 0)).1
      have hB0 := hacc.2.2.1
      have hEq := (heldBlocks_coherent hv hnc).1
        (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, k₀, hB⟩)
        (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨y, 0, hB0⟩) hGenesis
      exact ⟨0, Nat.zero_le _, hEq.symm ▸ hB0, by
        change 0 < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC
        have hs0 : 0 ≤ (s : Time) := by exact_mod_cast Nat.zero_le s
        have hΔ := r.1.ΔAC_pos
        linarith [mul_nonneg (show 0 ≤ 4 * r.1.ΔAC by linarith) hs0]⟩
    obtain ⟨k, hki, hAccept, hku⟩ := stamp_of_block_entry hv hnc hB hGenesis hEntry
    have hkt : evtTime r k ≤ evtTime r i := laws.cutTime_mono (k + 1) (i + 1) (by omega) hi
    have hk0 : 0 ≤ evtTime r k := laws.cutTime_mono 0 (k + 1) (by omega) (hki.trans_le hkH)
    exact nextSlot_block_receipt_of_early_accept hv svc ha hs hjb hAccept
      (fun hf => hw (r.2.faultyAt_mono hkt hf)) hk0 (hku ▸ hu)
      (List.getElem?_eq_some_iff.mp he).1 hFB
  obtain ⟨k, hkj, hBk, hkf⟩ := hEarly
  have hBst := (fgBeforeCall_tree_bounds (r := r) y j p).1 (Family.fg_blocks_mono hv y hkj hBk)
  have hNative : B ∈ ℓ.frame.tree := by
    rw [hreplay]
    exact ⟨hBst, reachable_anc_of_honest_anc hinj (v := y) (j := j + 1) hr hsub hFB hBst⟩
  have hCast : eraseBlock B ∈ q.frame.tree := hfr ▸ ⟨B, hNative, rfl⟩
  have htarget : ∃ C ∈ q.frame.tree, C.root = c.target.root := ⟨eraseBlock B, hCast, hBr⟩
  have hxCast := castFrame_mem_between clean hq hqa hy hF hxc' htarget
  refine ⟨nextSlot_support_of_receipts hv svc hQ hi hw hk hq hqa hyq hs hjb
    hc uniq ⟨eraseBlock B, hCast, hBr, hBs, hPending⟩ ?_,
    castFrame_extends_of_run clean hj hy hq hqa hxCast htarget hxc'⟩
  dsimp only
  intro p' e' ℓ' he' hℓ' hfr' hjoin hrow
  obtain ⟨t, htk, hBt⟩ := block_entry_of_early_cut hv hj hkj hBk
  refine ⟨eraseBlock B, t, hBt, hBr, hfreeze.symm ▸ htk.trans_lt hkf, fun hf => ?_⟩
  obtain ⟨P, v, hPv, hvEarly, hBind⟩ := hFull hf
  have hB' := hCast
  rw [hfr'] at hB'
  obtain ⟨B', hB', hErase⟩ := hB'
  have hBind' : P.Binds B' id := by
    have h : P.Binds (eraseBlock B') id := hErase.symm ▸ hBind
    exact h
  have huse : Consumes e' (evtTime r j) (.envelope P) :=
    ⟨ℓ', hℓ', hjoin, Or.inl (List.ne_nil_of_mem (tallyDelta_eq e' ▸ hrow)), B', hB', hBind'⟩
  have hwCut : r.2.point.HonestAt w (r.2.cutTime k₀) :=
    fun hf => hw (r.2.faultyAt_mono (laws.cutTime_mono k₀ (i + 1) hk₀ hi) hf)
  obtain ⟨v', hv', hPv'⟩ :=
    nextSlot_envelope_receipt_of_early_pool hv svc hkH hwCut ha hs hjb hPv hvEarly he' hℓ' huse
  exact ⟨P, v', hPv', hfreeze.symm ▸ hv', hBind⟩

/-- A regular origin transfers its strict majority to the actual successor cast.
The origin targets can be older blocks, and the reader need not be their signer. -/
theorem regular_origin_view_certificate_of_run (clean : CleanRun r)
    {stop : Time} (svc : ACServiceBefore r stop) {w : V} {i j s : Nat} {x : Node}
    {Q q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hread : RegularRead r w i Q s x) (hs : a.slot = s + 1)
    (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j) (hqa : q.emittedHead = some a)
    (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j))
    (hib : evtTime r i ≤ stop) (hjb : evtTime r j ≤ stop)
    (hF : RunExtends r ⟨q.frame.F.root, .pending⟩ x) :
    ∃ H ⊆ q.heads.participants, q.heads.participants.card < 2 * H.card ∧
      ∀ k ∈ H, ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧
        Extends q.frame x c.target ∧ ∀ d ∈ q.heads.held, d.signer = k → d = c := by
  have hv := clean.1
  obtain ⟨hi, hw, hQ, hk, hQs, _⟩ := regularRead_iff.mp hread
  have hyq := (head_cast_sends hv hq hqa).2.1.symm ▸ hy
  apply regular_origin_view_certificate hv svc hread hs hq hqa hyq hib hjb
  intro c hc hx huniq
  have early : c ∈ ((eraseState (Reads.atCut r w i).node.ac).headView
        (eraseFrame (Goldilocks.Node.frame (Reads.atCut r w i).node)) Q.slot
        (.of (4 * r.1.ΔAC * Q.slot + 2 * r.1.ΔAC))).support := by
    obtain ⟨_, _, _, _, _, _, rfl⟩ := regularTally_native (y := w) (i := i)
      ((mem_talliesAt_iff hv).trans (by simp only [tallyDelta_eq]))
      (fun {e} he {ℓ} hℓ => eventLog_ac_step r hv he hℓ) hQ hk
    exact hc
  obtain ⟨B, hB, hBr, hBs, hP, ⟨u, hu, he⟩, hf⟩ :=
    regularSupport_early_receipts hv clean.2 early
  exact nextSlot_resolve_support clean svc hQ hi hw (Or.inl hk) (hQs.symm ▸ hs) hq hqa hy hjb hF
    hc hx huniq (Nat.le_succ i) hB hBr hBs hP hu he hf

open Classical in
/-- The predecessor committee bounds both the participants and the equivocating
participants of the actual successor view. The budget is at the later lookahead,
not the optimistic reader's own time. -/
theorem nextSlot_view_committee_bounds (hv : (epbsSystem ep V).Valid r)
    {stop : Time} (svc : ACServiceBefore r stop)
    {a : HeadVote (Fintype.card V)} {j s : Nat} (hs : a.slot = s + 1)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hy : r.2.point.HonestAt (r.2.key a.signer) q.time)
    (budget : 4 * r.1.ΔAC * s + r.1.ΔAC ≤ r.2.horizon → (r.2.sel (.c1 s)).Nonempty →
      2 * ((r.2.sel (.c1 s)).filter fun k => ¬ r.2.point.HonestAt (r.2.key k)
        (min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon)).card <
          min (Fintype.card V) ep.headSeats) :
    q.heads.participants.card ≤ min (Fintype.card V) ep.headSeats ∧
    2 * (q.heads.participants.filter fun k =>
      1 < (q.heads.held.filter fun b => b.signer = k).card).card <
        min (Fintype.card V) ep.headSeats := by
  obtain ⟨hSend, _, hlo, hhi⟩ := head_cast_sends hv hq hqa
  have hj := hSend.2.1
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hhor : evtTime r j ≤ r.2.horizon := laws.cutTime_le_horizon (j + 1) hj
  rw [hs] at hlo hhi
  push_cast at hlo hhi
  have hΔ := r.1.ΔAC_pos
  let d := min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon
  have hjd : evtTime r j ≤ d := le_min (by linarith) hhor
  have hsH : 4 * r.1.ΔAC * s + r.1.ΔAC ≤ r.2.horizon := by linarith
  have hsel := (show r.2.ExecutionValid from hv).selValid (.c1 s)
  change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at hsel
  rw [min_comm] at hsel
  have hne : (r.2.sel (.c1 s)).Nonempty := Finset.card_pos.mp (hsel ▸
    lt_min (Fintype.card_pos_iff.mpr ⟨r.2.key a.signer⟩) ep.headSeats_pos)
  obtain ⟨W, hview, hW, _⟩ := nextSlot_voter_pool hv svc hq hqa hy
  obtain ⟨hslot, _, _⟩ := cast_times hv hq hqa (by omega)
  rw [hs] at hslot
  have hsub : q.heads.participants ⊆ r.2.sel (.c1 s) := by
    intro k hk
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
    rw [hview] at hb
    obtain ⟨hbs, hcnt⟩ := AC.views_held_counts hb
    rw [hslot, Nat.add_sub_cancel] at hbs
    have seat {c : HeadVote (Fintype.card V)} (hc : c ∈ W.heads.map Prod.fst) :
        c.signer ∈ r.2.sel (.c1 c.slot) := by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
      exact (Compat.seated_iff.mp (Compat.seated_atCut hv _ (j + 1))).2 z (hW hz)
    rcases hcnt with hm | ⟨c, hc, _, _, _, hcs, _, hck, _⟩
    · exact hbs ▸ seat hm
    · exact hck ▸ (hcs.trans hbs) ▸ seat hc
  refine ⟨(Finset.card_le_card hsub).trans_eq hsel, ?_⟩
  have hBad : (q.heads.participants.filter fun k =>
      1 < (q.heads.held.filter fun b => b.signer = k).card) ⊆
      (r.2.sel (.c1 s)).filter (fun k => ¬ r.2.point.HonestAt (r.2.key k) d) := by
    intro k hk
    obtain ⟨hp, hEq⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨hsub hp, fun hh => ?_⟩
    obtain ⟨b, hb, c, hc, hne⟩ := Finset.one_lt_card.mp hEq
    obtain ⟨hb, hbk⟩ := Finset.mem_filter.mp hb
    obtain ⟨hc, hck⟩ := Finset.mem_filter.mp hc
    rw [hview] at hb hc
    obtain ⟨hbs, hb⟩ := AC.views_held_counts hb
    obtain ⟨hcs, hc⟩ := AC.views_held_counts hc
    have hw : r.2.point.HonestAt (r.2.key k) (evtTime r j) :=
      fun hf => hh (r.2.point.faultyAt_mono hjd hf)
    obtain ⟨_, _, m, _, hm⟩ := nextSlot_counted_head hv hj hW (hbk ▸ hw) hb
    obtain ⟨_, _, n, _, hn⟩ := nextSlot_counted_head hv hj hW (hck ▸ hw) hc
    exact hne (honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) b c m n hm hn
      (hbk.trans hck.symm) (hbs.trans hcs.symm))
  exact (Nat.mul_le_mul_left 2 (Finset.card_le_card hBad)).trans_lt
    (budget hsH hne)

open Classical in
/-- The optimistic quorum transfers to the next cast as supported ballots or
explicit equivocators; the latter count against the lookahead fault budget. -/
theorem optimistic_origin_view_certificate (clean : CleanRun r)
    {stop : Time} (svc : ACServiceBefore r stop) {w : V} {i j : Nat} {x : Node}
    {Q q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hQ : Q ∈ Reads.talliesAt r w i) (hi : i < r.2.events.length)
    (hw : r.2.point.HonestAt w (evtTime r i)) (hk : Q.kind = .optimistic)
    (hconf : Compat.Confirms (Family.params (Reads.atCut r w i)) Q x)
    (hs : a.slot = Q.slot + 1)
    (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j) (hqa : q.emittedHead = some a)
    (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j))
    (hjb : evtTime r j ≤ stop)
    (budget : 4 * r.1.ΔAC * Q.slot + r.1.ΔAC ≤ r.2.horizon → (r.2.sel (.c1 Q.slot)).Nonempty →
      2 * ((r.2.sel (.c1 Q.slot)).filter fun k => ¬ r.2.point.HonestAt (r.2.key k)
        (min (4 * r.1.ΔAC * Q.slot + 6 * r.1.ΔAC) r.2.horizon)).card <
          min (Fintype.card V) ep.headSeats)
    (hF : RunExtends r ⟨q.frame.F.root, .pending⟩ x) :
    let C := min (Fintype.card V) ep.headSeats
    let T := optimisticSupporters Q x
    3 * C ≤ 4 * (T.image Ballot.signer).card ∧ q.heads.participants.card ≤ C ∧
    2 * (q.heads.participants.filter fun k =>
      1 < (q.heads.held.filter fun b => b.signer = k).card).card < C ∧
    ∀ c ∈ T, c.signer ∈ q.heads.participants ∧
      ((c ∈ q.heads.held ∧ c ∈ q.heads.support ∧ Extends q.frame x c.target) ∨
        1 < (q.heads.held.filter fun b => b.signer = c.signer).card) := by
  intro C T
  have hv := clean.1
  have hyq := (head_cast_sends hv hq hqa).2.1.symm ▸ hy
  obtain ⟨hQuorum, hSupp⟩ := optimistic_quorum hk hconf
  obtain ⟨hPart, hEquiv⟩ := nextSlot_view_committee_bounds hv svc hs hq hqa hyq budget
  refine ⟨hQuorum, hPart, hEquiv, fun c hc => ?_⟩
  obtain ⟨hcQ, hxc⟩ := hSupp c hc
  obtain ⟨_, _, _, ⟨hHeld, _⟩ | ⟨b, hb, d, hd, hbd, hbk, hdk, _, _⟩⟩ :=
    supporter_receipt_at_nextSlot hv svc hQ hi hw (Or.inr hk) hq hqa hyq hs hjb hcQ
  · refine ⟨Finset.mem_image.mpr ⟨c, hHeld, rfl⟩, ?_⟩
    by_cases uniq : ∀ b ∈ q.heads.held, b.signer = c.signer → b = c
    · refine Or.inl ⟨hHeld, ?_⟩
      obtain ⟨ht, hTree⟩ := tally_frame_retained r.2 hv w i hi Q hQ
      obtain ⟨-, hreadEarly, _⟩ := AC.optTally_iff.mp (Family.optimistic_event hv w hQ hk)
      have hEarly : evtTime r i < 4 * r.1.ΔAC * Q.slot + 2 * r.1.ΔAC := by
        change r.2.cutTime (i + 1) < _
        rw [← ht]
        exact hreadEarly
      obtain ⟨⟨D, hD, hDr, hDs, hPend⟩, -, hFull⟩ :=
        (optReceipts_iff _ _ _).mp (optimistic_tally_receipts r hv hQ) hk c hcQ
      obtain ⟨B, hB, rfl⟩ := hTree hD
      obtain ⟨u, hEntry, hu⟩ := Family.stored_block_entry hv w hi le_rfl hB
      refine nextSlot_resolve_support clean svc hQ hi hw (Or.inr hk) hs hq hqa hy hjb hF
        hcQ hxc uniq le_rfl hB hDr hDs hPend (hu.trans_lt hEarly) hEntry (fun hf => ?_)
      obtain ⟨P, v, hPv, B', t, hB't, hB'r, hBind⟩ := hFull hf
      obtain ⟨k, hki, hkv, _⟩ := envelope_receipt_cut r.2 hv w (Nat.succ_le_of_lt hi) hPv
      have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
      have hkt : r.2.cutTime k ≤ evtTime r i := laws.cutTime_mono k (i + 1) hki hi
      change r.2.cutTime k = v at hkv
      have hvEarly : v < 4 * r.1.ΔAC * Q.slot + 2 * r.1.ΔAC := hkv ▸ hkt.trans_lt hEarly
      refine ⟨P, v, hPv, hvEarly, ?_⟩
      have hcorr := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r w (i + 1))).2.1
      have hinj := (Goldilocks.Store.accepted_tree _ _ _ _
        (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w (i + 1))).1).2.1.1
      rcases hB't with hB't | hB't
      · obtain ⟨E, hE, rfl⟩ := hcorr _ _ hB't
        obtain rfl : E = B := hinj hE hB (hB'r.trans hDr.symm)
        exact hBind
      · obtain ⟨E, hE, he⟩ := hcorr _ _ hB't
        have hEr := congrArg Goldilocks.Block.root he
        obtain rfl : E = B := hinj hE hB (hEr.trans (hB'r.trans hDr.symm))
        have h : P.Binds (eraseBlock B') id := hBind
        exact he.symm ▸ h
    · push Not at uniq
      obtain ⟨b, hb, hbk, hbc⟩ := uniq
      exact Or.inr (Finset.one_lt_card.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hbk⟩,
        c, Finset.mem_filter.mpr ⟨hHeld, rfl⟩, hbc⟩)
  · exact ⟨Finset.mem_image.mpr ⟨b, hb, hbk⟩, Or.inr (Finset.one_lt_card.mpr
      ⟨b, Finset.mem_filter.mpr ⟨hb, hbk⟩, d, Finset.mem_filter.mpr ⟨hd, hdk⟩, hbd⟩)⟩

open Classical in
/-- The strict-cut induction and either kind of first successor furnish the
same wildcard cover for the walk's refined choices. -/
theorem origin_view_cover (clean : CleanRun r) {stop : Time} (svc : ACServiceBefore r stop)
    {a : HeadVote (Fintype.card V)} {j s : Nat} {x : Node}
    (hx : OriginBy r stop s x) (hs : s < a.slot)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j))
    (hjb : evtTime r j ≤ stop) (hF : RunExtends r ⟨q.frame.F.root, .pending⟩ x)
    (older : s < a.slot - 1 →
      ∃ H ⊆ q.heads.participants, q.heads.participants.card < 2 * H.card ∧
        ∀ k ∈ H, ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧
          Extends q.frame x c.target ∧ ∀ d ∈ q.heads.held, d.signer = k → d = c)
    (budget : 4 * r.1.ΔAC * s + r.1.ΔAC ≤ r.2.horizon → (r.2.sel (.c1 s)).Nonempty →
      2 * ((r.2.sel (.c1 s)).filter fun k => ¬ r.2.point.HonestAt (r.2.key k)
        (min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon)).card <
          min (Fintype.card V) ep.headSeats) :
    ∃ S : Finset (Fin (Fintype.card V)),
      (∀ k ∈ S, k ∈ q.heads.participants ∧
        (1 < (q.heads.held.filter fun b => b.signer = k).card ∨
          ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧ Extends q.frame x c.target)) ∧
      (q.heads.participants.filter fun k => k ∉ S ∨
        1 < (q.heads.held.filter fun b => b.signer = k).card).card < S.card := by
  have hv := clean.1
  have uniqueCover (H : Finset (Fin (Fintype.card V))) (hsub : H ⊆ q.heads.participants)
      (hmaj : q.heads.participants.card < 2 * H.card)
      (hH : ∀ k ∈ H, ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧
        Extends q.frame x c.target ∧ ∀ d ∈ q.heads.held, d.signer = k → d = c) :
      (∀ k ∈ H, k ∈ q.heads.participants ∧
        (1 < (q.heads.held.filter fun b => b.signer = k).card ∨
          ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧ Extends q.frame x c.target)) ∧
      (q.heads.participants.filter fun k => k ∉ H ∨
        1 < (q.heads.held.filter fun b => b.signer = k).card).card < H.card := by
    refine ⟨fun k hk => ⟨hsub hk, Or.inr ?_⟩, count_of_unique _ _ _ hsub ?_ hmaj⟩
    · obtain ⟨c, hc, hck, hsup, hxc, _⟩ := hH k hk
      exact ⟨c, hc, hck, hsup, hxc⟩
    · intro k hk he
      obtain ⟨c, _, _, _, _, uniq⟩ := hH k hk
      exact (not_lt_of_ge (signer_filter_card_le_one _ k c uniq)) he
  rcases Nat.lt_or_ge s (a.slot - 1) with hold | hadj
  · obtain ⟨H, hsub, hmaj, hH⟩ := older hold
    exact ⟨H, uniqueCover H hsub hmaj hH⟩
  have hslot : a.slot = s + 1 := by omega
  obtain ⟨w, i, p, hi, hib, hw, hsel⟩ := originBy_iff.mp hx
  obtain ⟨e, he, ℓ, hℓ, hreg | hopt⟩ := slottedConfirmation_iff.mp hsel
  · obtain ⟨Q, hQ, hk, hQs, hconf⟩ := hreg
    have hQr := (mem_talliesAt_iff hv).mpr ⟨p, e, he, tallyDelta_eq e ▸ hQ⟩
    have hread : RegularRead r w i Q s x :=
      regularRead_iff.mpr ⟨hi, hw, hQr, hk, hQs, hQs ▸ hconf⟩
    obtain ⟨H, hsub, hmaj, hH⟩ :=
      regular_origin_view_certificate_of_run clean svc hread hslot hq hqa hy hib hjb hF
    exact ⟨H, uniqueCover H hsub hmaj hH⟩
  obtain ⟨hsOpt, U, hU, hsel⟩ := hopt
  obtain ⟨Q, hQ, _, hk, hQF, hQt, hQs, hQh, _, _⟩ := optimistic_quorum_at_call hv he hℓ hU hsel
  have hconf : Compat.Confirms (Family.params (Reads.atCut r w i)) Q x := by
    apply Compat.confirms_iff.mpr
    let sp := Family.params (Reads.atCut r w i)
    refine Or.inr ⟨hk, AC.joined sp U (evtTime r i),
      AC.veto sp U (eraseFrame ℓ.frame) (evtTime r i), ?_⟩
    rw [hQh, hQF, hQt, hQs]
    exact hsel
  obtain ⟨hquorum, hpart, heq, hcover⟩ :=
    optimistic_origin_view_certificate clean svc hQ hi hw hk hconf
      ((hQs.trans hsOpt.symm).symm ▸ hslot) hq hqa hy hjb
      ((hQs.trans hsOpt.symm).symm ▸ budget) hF
  let S := (optimisticSupporters Q x).image Ballot.signer
  have hsub : S ⊆ q.heads.participants := by
    intro k hk
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hk
    exact (hcover c hc).1
  refine ⟨S, ?_, ?_⟩
  · intro k hk
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hp, ⟨hh, hs, hx⟩ | he⟩ := hcover c hc
    · exact ⟨hp, Or.inr ⟨c, hh, rfl, hs, hx⟩⟩
    · exact ⟨hp, Or.inl he⟩
  have bad_sub : (q.heads.participants.filter fun k => k ∉ S ∨
      1 < (q.heads.held.filter fun b => b.signer = k).card) ⊆
      (q.heads.participants \ S) ∪ q.heads.participants.filter (fun k =>
        1 < (q.heads.held.filter fun b => b.signer = k).card) := by
    intro k hk
    obtain ⟨hp, hn | he⟩ := Finset.mem_filter.mp hk
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp, hn⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, he⟩)
  have hbad := (Finset.card_le_card bad_sub).trans (Finset.card_union_le ..)
  have hsum := Finset.card_sdiff_add_card_eq_card hsub
  change 3 * min (Fintype.card V) ep.headSeats ≤ 4 * S.card at hquorum
  omega

private theorem supported_target_slot {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {c : HeadVote sp.n} (hc : c ∈ (AC.views sp A Φ t false).support) :
    ∃ C ∈ Φ.tree, C.root = c.target.root ∧ C.slot ≤ c.slot ∧
      (C.slot = c.slot → c.target.status = .pending) := by
  classical
  have merged (s : Nat) (ds : List (Declaration sp.n Node)) (d : Declaration sp.n Node)
      (hd : c ∈ d.support → A.headStamp Φ c < ⊤)
      (hc : c ∈ (d.merge s ds A.heads.counts (fun v => A.headStamp Φ v < ⊤)).support) :
      A.headStamp Φ c < ⊤ := by
    induction ds generalizing d with
    | nil => exact hd hc
    | cons d' ds ih =>
      apply ih _ _ hc
      intro h
      simp only [Finset.mem_union, Finset.mem_filter] at h
      rcases h with h | h
      · exact hd h
      · exact h.2
  by_cases h0 : sp.slot t = 0
  · simp [AC.views, h0] at hc
  simp only [AC.views, h0, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte] at hc
  have hr := merged _ _ _ (fun h => by
    simp only [State.headView, Pool.read, Finset.mem_filter] at h
    exact h.2.trans_le le_top) hc
  unfold State.headStamp at hr
  split at hr
  · assumption
  · exact (lt_irrefl _ hr).elim

open Classical in
/-- The strict ballot margin carries the actual emitting walk through `x` once the
freeze-restricted domain retains its line and `tryHead` can sample its FULL ancestors. -/
theorem cast_above_origin_of_domain (clean : CleanRun r)
    {a : HeadVote (Fintype.card V)} {j : Nat} {x : Node}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j))
    (cover : ∃ S : Finset (Fin (Fintype.card V)),
      (∀ k ∈ S, k ∈ q.heads.participants ∧
        (1 < (q.heads.held.filter fun b => b.signer = k).card ∨
          ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧ Extends q.frame x c.target)) ∧
      (q.heads.participants.filter fun k => k ∉ S ∨
        1 < (q.heads.held.filter fun b => b.signer = k).card).card < S.card)
    {A : State (Fintype.card V)}
    (hA : WalkInput (Family.params (Reads.atCut r (r.2.key a.signer) j)) q false A)
    (hem : ∃ self e, e ∈ (AC.tryHead (Family.params (Reads.atCut r (r.2.key a.signer) j))
      A q.frame q.time self).2 ∧ e.msg = .head a)
    (hl : ∀ l ∈ A.locks, CompatibleNodes r x l.target)
    (hDom : ∀ aq dq, q.walkDomain = some (aq, dq) →
      ∀ z, Extends q.frame z x → dq z)
    (hReady : let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
      ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ x →
        ReadyPayload C A.holds (fun p => ∃ u < sp.ts (sp.slot q.time) + sp.Δ,
          (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id) : RunExtends r x a.target := by
  have hv := clean.1
  have hj := (head_cast_sends hv hq hqa).1.2.1
  obtain ⟨aq, dq, hqd⟩ := recorded_domain_exists hA
  obtain ⟨st, hr, hbt, hf, _, _, _, _, _⟩ := Family.castStore_in_cut hq hqa
  obtain ⟨_, _, _, hslot, _, _, hRoot, _, _, _, _, _, _, _⟩ :=
    walkInput_of_head_cast_lower r hv hq hqa
  have ht : q.frame.tree.Finite := hf ▸ AC.erase_finite hr
  have hFm : q.frame.F ∈ q.frame.tree := hf ▸ AC.erase_F_mem hr
  obtain ⟨S, hS, hBad⟩ := cover
  have hsub : S ⊆ q.heads.participants := fun k hk => (hS k hk).1
  have hex : ∃ c ∈ q.heads.held, c ∈ q.heads.support ∧ Extends q.frame x c.target := by
    by_contra! h
    have hle : S ⊆ q.heads.participants.filter (fun k => k ∉ S ∨
        1 < (q.heads.held.filter fun c => c.signer = k).card) := by
      intro k hk
      refine Finset.mem_filter.mpr ⟨hsub hk, Or.inr ?_⟩
      rcases (hS k hk).2 with he | ⟨c, hc, _, hsup, hxc⟩
      · exact he
      · exact (h c hc hsup hxc).elim
    exact (not_lt_of_ge (Finset.card_le_card hle)) hBad
  obtain ⟨c, hc, hsup, hxc⟩ := hex
  obtain ⟨hcs, _⟩ := AC.views_held_counts ((walk_head_eq hA hqd).1 ▸ hc)
  obtain ⟨C, hC, hCr, hCs, hCp⟩ := supported_target_slot ((walk_head_eq hA hqd).1 ▸ hsup)
  obtain ⟨B, hB, hBr⟩ := root_of_extends_left ⟨C, hC, hCr⟩ hxc
  have hxroot : ∃ B ∈ q.frame.tree, B.root = x.root := ⟨B, hB, hBr⟩
  have hFx : Extends q.frame ⟨q.frame.F.root, .pending⟩ x :=
    hf ▸ AC.erase_anchored hbt _ (hf ▸ hxroot)
  have hcmp := walk_anchor_comparable hA hqd hRoot hFx fun l hm _ hL =>
    (hl l hm).imp (castFrame_extends_of_run clean hj hy hq hqa hxroot hL)
      (castFrame_extends_of_run clean hj hy hq hqa hL hxroot)
  have old {D : Beacon (Fintype.card V)} (hD : D ∈ q.frame.tree) {z : Node}
      (hDr : D.root = z.root) (hz : z.status ≠ .pending) (hzx : Extends q.frame z x) :
      D.slot + 2 ≤ a.slot := by
    rcases root_or_slot_lt hRoot (hzx.trans hxc) hD hDr with ⟨he, hp | he'⟩ | ⟨E, hE, hEr, hDE⟩
    · exact (hz hp).elim
    · have hDC := hRoot hD hC (hDr.trans (he.symm.trans hCr.symm))
      subst D
      have hlt : C.slot < c.slot := lt_of_le_of_ne hCs fun heq => hz (he'.symm ▸ hCp heq)
      omega
    · have hEC := hRoot hE hC (hEr.trans hCr.symm)
      subst E
      omega
  let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
  have hH : Extends q.frame x (AC.walk sp A q.frame q.time false).2.1 := by
    rcases hcmp with hax | hxa
    · refine walk_through_of_cover hA hqd ht hRoot hB hBr.symm hax .refl S hS hBad ?_ ?_
      · intro B C st hB hC hBind _ hCx
        have hBC : Extends q.frame ⟨B.root, st⟩ ⟨C.root, .pending⟩ :=
          .single ⟨B, hB, rfl, Or.inr ⟨rfl, C, hC, rfl, hBind⟩⟩
        have hst : st ≠ .pending := fun h => by rw [h] at hBind; exact hBind.2.2
        exact ⟨hDom aq dq hqd _ hCx, hDom aq dq hqd _ (hBC.trans hCx),
          hslot ▸ old hB rfl hst (hBC.trans hCx)⟩
      · exact fun h => ⟨hDom aq dq hqd _ .refl, hslot ▸ old hB hBr h .refl⟩
    · have haq : ∃ B ∈ q.frame.tree, B.root = aq.root := by
        rw [walkInput_anchor hA hqd]
        exact AC.anchor_root (sp := sp) (Φ := q.frame) hFm
      obtain ⟨hB, hBr⟩ := AC.beacon_spec (sp := sp) haq
      rw [(walk_head_eq hA hqd).2.2]
      refine hxa.trans ?_
      have hw := headWalk_extends aq (sp.slot q.time) q.heads q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false) dq A.holds
        q.frame.tree.ncard _ aq.status hB
      have hEq : (⟨(AC.beacon sp q.frame aq).root, aq.status⟩ : Node) = aq := by rw [hBr]
      rw [hEq] at hw
      exact hw
  obtain ⟨self, e, he, hea⟩ := hem
  exact runExtends_of_tally hv hj hy hq (AC.tryHead_target_of_walk_le ht hRoot hFm
    hFx hH hReady self e he a hea)

/-- Isolate the unfinished branch of the causal cast step: the exact origin is above the
cast root, and the walk's locks are already compatible with it. -/
theorem sleepy_cast_step_of_above_root (sleepy : SleepyRun r) (svc : ACServiceBefore r r.2.horizon)
    (frames : AnchoredFrames r)
    (above : ∀ {y j s x q a}, VotesBefore r j → OriginBy r r.2.horizon s x → s < a.slot →
      r.2.point.HonestAt y (evtTime r j) → q ∈ Reads.talliesAt r y j → q.emittedHead = some a →
      RunExtends r ⟨q.frame.F.root, .pending⟩ x →
      (∀ c, EventWithin r j c → CompatibleNodes r x c) →
      (let L := (Reads.atCut r y j).node.ac
       let sp := Family.params (Reads.atCut r y j)
       ∃ A, WalkInput sp q false A ∧
        (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head a) ∧
        (∀ l ∈ A.locks, CompatibleNodes r x l.target) ∧
        (∀ e ∈ L.blocks, e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) ∧
        (∀ e ∈ L.envelopes, e ∈ A.envelopes) ∧ ∀ e ∈ L.observations, e ∈ A.observations) →
      RunExtends r x a.target) :
    ∀ j, VotesBefore r j → ∀ s x, OriginBy r r.2.horizon s x →
      ∀ y p a, HonestHeadAt r y j p a → s < a.slot → RunExtends r x a.target := by
  intro j votes s x hx y p a hha hs
  have hv := sleepy.1.1
  obtain ⟨hj, hy, _⟩ := honestHeadAt_iff.mp hha
  obtain ⟨q, hq, hqa, ht⟩ := tally_of_honestHeadAt hv hha
  have hkey := emitted_signer_key hv hq hqa
  have ha : EmittedAt r a j :=
    emittedAt_iff.mpr ⟨q, hkey.symm ▸ hq, hqa, hkey.symm ▸ (ht.symm ▸ hy)⟩
  have hEv c (hc : EventWithin r j c) : CompatibleNodes r x c :=
    compatible_of_origin_votesBefore sleepy svc votes hx
      (hx.supporter_before_later_cast sleepy svc ha hs) hc
  have hg := hx.genesis_le sleepy svc
  rcases cast_root_compatible_with_origin sleepy hj hy hq hqa hg hEv with h | h
  · exact cast_extends_below_root hv hj hy hq hqa h
  · have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
    have hcut : HonestCut r y j := ⟨hj.le, fun hf =>
      hy (r.2.point.faultyAt_mono (laws.cutTime_mono j (j + 1) (Nat.le_succ j) hj) hf)⟩
    have hInput := castLocks_compatible sleepy.1 hj hy hq hqa hg
      (locksAnchored r sleepy svc frames y j hcut) hEv
      (fun _ _ _ _ hQi hqi hlt hc => compatible_of_tally_at_cast sleepy svc votes hx hy
        hQi hqa hs hqi hlt hc)
    exact above votes hx hs hy hq hqa h hEv hInput

open Classical in
/-- Strict event-index induction: every honest later-slot cast carries the exact origin. -/
theorem sleepy_votesBefore (sleepy : SleepyRun r) (svc : ACServiceBefore r r.2.horizon)
    (frames : AnchoredFrames r) : ∀ j, VotesBefore r j := by
  apply votesBefore_of_cast_step sleepy svc
  intro j hvotes _
  apply sleepy_cast_step_of_above_root sleepy svc frames ?_ j hvotes
  intro y k s x q a hVotes hx hs hy hq ha hF hEv hInput
  have hv := sleepy.1.1
  have hkey := emitted_signer_key hv hq ha
  rw [← hkey] at hy hq hInput
  obtain ⟨A, hA, hem, hlocks, hKeep, hEnv, hObs⟩ := hInput
  have hjb := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon
    (k + 1) (head_cast_sends hv hq ha).1.2.1
  obtain ⟨w, n, p, _, ht, hw, hsel⟩ := originBy_iff.mp hx
  obtain ⟨_, _, _, c, _, hc, _, hcs, hxc⟩ := hsel.sleepy_supporter sleepy svc hw ht
  obtain ⟨avail, hS, hSS⟩ := sleepy.2.1
  have hRec := origin_full_receipts sleepy.1 hS hSS svc hc (hcs ▸ hs) hxc hq ha hy hjb hF
    hKeep hEnv hObs
  obtain ⟨st, hr, _, hfr, _, _, _, _, _⟩ := Family.castStore_in_cut hq ha
  have hRoot := hfr ▸ AC.erase_injOn hr
  have hCover := origin_view_cover sleepy.1 svc hx hs hq ha hy hjb hF
    (fun hold => older_origin_view_certificate sleepy svc hVotes hx hold hq ha hy hF)
    (sleepy_committee_faults sleepy s)
  have h0 := (cutTime_le hv (Nat.zero_le (k + 1)) (head_cast_sends hv hq ha).1.2.1).trans hjb
  have hhalf := sleepy_faults_half sleepy h0
  have hFault : r.2.point.faultCount r.2.horizon < (2 * Fintype.card V + 2) / 3 := by omega
  refine cast_above_origin_of_domain sleepy.1 hq ha hy hCover hA hem hlocks
    (origin_domain_of_full_checks sleepy.1 svc hc (hcs ▸ hs) hxc hq ha hy hjb hF hFault hKeep
      (fun Y hY att hatt hh hn =>
        origin_row_cast_carrier sleepy.1 svc (sleepy_optimistic_committee_budget sleepy) (by omega)
          hq ha hy hjb hjb (hx.genesis_le sleepy svc) hEv (by
            intro w n p s z hnk hw hz
            have hj := (head_cast_sends hv hq ha).1.2.1
            have ht := (Family.evtTime_le_evtTime hv hnk.le hj).trans hjb
            obtain ⟨_, i, _, b, _, hb, hin, hbs, hzb⟩ := hz.sleepy_supporter_index sleepy svc hw ht
            exact ⟨b, i, hb, hin, hbs, hzb⟩) hF hY hatt hh hn hKeep) hA ?_) ?_
  · intro B hB hBx
    obtain ⟨⟨w, hwt, hw⟩, P, u, τ, hP, hu, hut, hτ, hτt⟩ := hRec B hB hBx
    refine ⟨⟨P, ⟨u, hu⟩, hP, τ, hτ⟩, Or.inl ?_, ?_⟩
    · simp only [State.targetStamp, ↓reduceIte, max_lt_iff]
      exact ⟨stamp_lt_of_entry hw rfl hwt,
        stamp_lt_of_entry hu ⟨B, w, hw, rfl, hP⟩ hut⟩
    · intro D hD _ he
      have hDB := hRoot hD hB (congrArg Node.root he).symm
      subst D
      exact Or.inr ⟨⟨(B, w), hw, rfl, hwt⟩, (P, u), hu, hP, hut,
        (⟨P.slot, P.root, P.payload⟩, τ), hτ,
        (envelopePayload_eq P).symm.trans (payloadId_of_binds hP).symm, hτt⟩
  · intro sp B hB hBx
    obtain ⟨_, P, u, τ, hP, hu, _, hτ, hτt⟩ := hRec B hB hBx
    exact ⟨P, ⟨u, hu⟩, hP, τ, hτt.trans (cast_times hv hq ha (by omega)).2.2, hτ⟩

/-- Any two honest confirmation events already observed at a cut are compatible. -/
theorem sleepy_eventSafety (sleepy : SleepyRun r) (svc : ACServiceBefore r r.2.horizon)
    (frames : AnchoredFrames r) :
    ∀ i x y, i ≤ r.2.events.length →
      EventWithin r i x → EventWithin r i y → CompatibleNodes r x y :=
  fun i _ _ _ => eventSafety_of_votesBefore sleepy svc (sleepy_votesBefore sleepy svc frames i)

/-- Every later-slot honest HEAD extends the exact refined node selected by the earlier slot. -/
theorem headExtends : ∀ (r : (epbsSystem ep V).Run), SleepyRun r →
    ACServiceBefore r r.2.horizon → AnchoredFrames r →
    ∀ y i p s x, r.2.point.HonestAt y (evtTime r i) → SlottedConfirmation r y i p s x →
    ∀ w (j q : Nat) (e : LogEntry (Family.params (Reads.atCut r w j)))
      (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r w j))))
      (a : HeadVote (Fintype.card V)), r.2.point.HonestAt w (evtTime r j) →
      (eventLog r w j)[q]? = some e → e.cut = .ac ℓ → (∃ em ∈ ℓ.emits, em.msg = .head a) →
      s < a.slot → RunExtends r x a.target := by
  intro r sleepy svc frames y i p s x hy hconf w j q e ℓ a hw he hcut hem hslot
  have hi := hconf.event_lt_length
  have hj : j < r.2.events.length := by
    by_contra! h
    simp [eventLog, List.getElem?_eq_none h] at he
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r sleepy.1.1
  exact (sleepy_votesBefore sleepy svc frames (j + 1)).extends
    (originBy_iff.mpr ⟨y, i, p, hi, laws.cutTime_le_horizon (i + 1) hi, hy, hconf⟩)
    (Nat.lt_succ_self j)
    (honestHeadAt_iff.mpr ⟨hj, hw, e, he, ℓ, hcut, hem⟩) hslot

end Consensus.EpbsGoldilocks

end
