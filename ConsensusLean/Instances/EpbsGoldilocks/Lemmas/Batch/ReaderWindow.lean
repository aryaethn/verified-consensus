module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReaderOld
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.RestartBound
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastAnchor
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The reader's locks at its regular tick

R4 of conjunct 1 at the reader's run (`readerLocks_at_tick`): the window of slot `b.slot + 1` from
the first event at or after its start to the reader's regular tick at `ts(b.slot + 1) + 2Δ`, the
reader's deadline tick inside it, no restart there (Healthy, restarts by GST), the guard below
`b.slot + 1` before the window (`emitOnce_atCut`), the honest ballots on `b`'s line, and the
unlocking voter tally of slot `b.slot`, give `readerLocks_comparable_mid`. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- Before node `v`'s tick at `t`, all of its ticks and deliveries are before `t` (events at one
time are ordered restarts, ticks, deliveries, and the tick is unique). -/
theorem events_before_tick (hv : (epbsSystem ep V).Valid r) {v : V} {i : Nat} {t : Time}
    (he : r.2.events[i]? = some (Model.Event.tick v t)) :
    ∀ j < i, ∀ e, r.2.events[j]? = some e → e.node = v → e.phase ≠ 0 → e.time < t := by
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  intro j hj e hje hn hp
  change r.2.ExecutionValid at hv
  have hjl : j < r.2.events.length := hj.trans hil
  have hk := List.pairwise_iff_getElem.mp hv.sorted j i hjl hil hj
  have hj' : r.2.events[j] = e :=
    Option.some.inj ((List.getElem?_eq_getElem hjl).symm.trans hje)
  have hi' : r.2.events[i] = Model.Event.tick v t :=
    Option.some.inj ((List.getElem?_eq_getElem hil).symm.trans he)
  rw [hj', hi'] at hk
  rcases hk with hlt | ⟨heq, hph⟩
  · exact hlt
  · exfalso
    cases e with
    | restart w τ => exact hp rfl
    | deliver w o τ => simp [Model.Event.phase] at hph
    | tick w τ =>
      change w = v at hn
      change τ = t at heq
      subst hn heq
      exact (Nat.ne_of_lt hj) ((hv.nodup.getElem_inj_iff).mp (hj'.trans hi'.symm))

/-- **The reader's locks at its regular tick are on the candidate's line.** Under Healthy from
`g` with GST at or before `ts(b.slot)`, let the reader `v`, honest at its regular tick `jT` at
`ts(b.slot + 1) + 2Δ`, have its deadline tick `kD` at `ts(b.slot + 1) + Δ`, which raises its guard
to `b.slot + 1` (`voted_at_deadline`; restarts are by GST, `restartTime_le_gst`). Given that the
seated horizon-honest ballots of slots `b.slot` and `b.slot + 1` are above `⟨b, PENDING⟩`
(`hNext`, `nextSlotBallot_above`) and the unlock input of the reader's voter tallies of slot
`b.slot` (`hUnl`, `unlock_of_view`), every lock of the reader before its regular tick is
comparable with `⟨b, PENDING⟩`. -/
theorem readerLocks_at_tick (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g : Time} (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {b : Beacon (Fintype.card V)} (hbH : b ∈ HonestBlocks r) (hF : CommitteeHonestHalf r b.slot)
    (hgs : max g 0 ≤ 4 * r.1.ΔAC * (b.slot : Nat))
    {v : V} {kD jT : Nat}
    (hkD : r.2.events[kD]? = some (.tick v (4 * r.1.ΔAC * (b.slot + 1 : Nat) + r.1.ΔAC)))
    (hjT : r.2.events[jT]? = some (.tick v (4 * r.1.ΔAC * (b.slot + 1 : Nat) + 2 * r.1.ΔAC)))
    (hvT : r.2.point.HonestAt v (4 * r.1.ΔAC * (b.slot + 1 : Nat) + 2 * r.1.ΔAC))
    (hNext : ∀ a j, EmittedAt r a j → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      a.signer ∈ r.2.sel (.c1 a.slot) → b.slot ≤ a.slot → a.slot ≤ b.slot + 1 →
      RunExtends r ⟨b.root, .pending⟩ a.target)
    (hUnl : ∀ (q : Tally (Fintype.card V)) j', j' < kD + 1 → q ∈ Reads.talliesAt r v j' →
      q.kind = .voter → q.slot = b.slot →
      ∀ st : Goldilocks.Store (Family.params (Reads.atCut r v (kD + 1))).toParams
          (Header (Fintype.card V)),
        st.Reachable (epbsAC (Family.params (Reads.atCut r v (kD + 1)))).genesisPayload →
        BoundTree st.tree → q.frame = eraseFrame st.toFrame →
        st.tree ⊆ (Reads.atCut r v (kD + 1)).node.fg.tree →
        b ∈ st.tree ∧ st.Anc st.F b ∧ ∃ H : Finset (Fin (Fintype.card V)),
          (Family.params (Reads.atCut r v (kD + 1))).committeeSize ≤ 2 * H.card ∧
          ∀ k ∈ H, ∃ c ∈ q.heads.support, c ∈ q.heads.held ∧ c.signer = k ∧
            c.target = ⟨b.root, .pending⟩) :
    ∀ l ∈ (Reads.atCut r v jT).node.ac.locks, NodesComparable r ⟨b.root, .pending⟩ l.target := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  -- the deadline tick raises the guard to `b.slot + 1` (restarts are by GST)
  have hGuard : ((b.slot + 1 : Nat) : Int) ≤ (Reads.atCut r v (kD + 1)).node.ac.voted := by
    have hj : (Reads.atCut r v kD).node.ac.restartTime ≤
        ((4 * r.1.ΔAC * (((b.slot + 1 : Nat) : Int) - 1) : Time) : WithBot Time) := by
      refine (restartTime_le_gst hv hH v kD).trans (WithBot.coe_le_coe.mpr ?_)
      push_cast
      simpa using hgs
    exact (voted_at_deadline hv hkD hj).ge
  set Tm : Time := 4 * r.1.ΔAC * (b.slot + 1 : Nat) with hTm
  have hTm' : Tm = 4 * r.1.ΔAC * (b.slot : Int) + 4 * r.1.ΔAC := by
    rw [hTm]; push_cast; rw [mul_add, mul_one]
  have hkl : kD < r.2.events.length := (List.getElem?_eq_some_iff.mp hkD).1
  have hjl : jT < r.2.events.length := (List.getElem?_eq_some_iff.mp hjT).1
  have mono : ∀ a c, a ≤ c → c ≤ r.2.events.length → r.2.cutTime a ≤ r.2.cutTime c :=
    fun a c hac hc => ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      a c hac hc
  have hkt : r.2.cutTime (kD + 1) = Tm + r.1.ΔAC := by simp only [Model.Run.cutTime, hkD]; rfl
  have hjt : r.2.cutTime (jT + 1) = Tm + 2 * r.1.ΔAC := by
    simp only [Model.Run.cutTime, hjT]; rfl
  have hkj : kD < jT := by
    by_contra h
    have := mono (jT + 1) (kD + 1) (by omega) hkl
    rw [hkt, hjt] at this
    linarith
  -- the first event at or after the start of slot `b.slot + 1`
  have hex : ∃ k, Tm ≤ r.2.cutTime (k + 1) ∧ k < r.2.events.length :=
    ⟨kD, by rw [hkt]; linarith, hkl⟩
  classical
  set i0 := Nat.find hex with hi0
  have hi0k : i0 ≤ kD := Nat.find_min' hex ⟨by rw [hkt]; linarith, hkl⟩
  have hspec := Nat.find_spec hex
  have hcut0 : r.2.cutTime i0 < Tm := by
    by_cases h0 : i0 = 0
    · rw [h0]; change (0 : Time) < Tm; rw [hTm]; positivity
    · have hn := Nat.find_min hex (show i0 - 1 < i0 by omega)
      have he : i0 - 1 + 1 = i0 := by omega
      rw [he] at hn
      by_contra hc
      push Not at hc
      exact hn ⟨hc, by omega⟩
  have hafter : ∀ k, i0 ≤ k → k < r.2.events.length → Tm ≤ r.2.cutTime (k + 1) :=
    fun k hk hkl' => hspec.1.trans (mono (i0 + 1) (k + 1) (by omega) hkl')
  -- the window
  have hT : ∀ j < jT, ∀ e, r.2.events[j]? = some e → e.node = v → e.phase ≠ 0 →
      e.time < Tm + 2 * r.1.ΔAC := events_before_tick hv hjT
  have hnores : ∀ k, i0 ≤ k → k < jT → ∀ t, r.2.events[k]? ≠ some (.restart v t) := by
    intro k hk hkj' t he
    have h1 := hafter k hk (hkj'.trans hjl)
    have h2 : r.2.cutTime (k + 1) = t := by simp only [Model.Run.cutTime, he]; rfl
    have h3 := restart_event_le_gst_of_healthy hv hH (List.mem_of_getElem? he)
    have : (4 * r.1.ΔAC * (b.slot : Nat) : Time) < Tm := by rw [hTm']; linarith
    linarith
  have hwin : ∀ k, i0 ≤ k → k < (i0 + (kD + 1 - i0)) + (jT - (kD + 1)) →
      (∀ e, r.2.events[k]? = some e → e.node = v →
        4 * r.1.ΔAC * (b.slot + 1 : Nat) ≤ e.time ∧
          e.time < 4 * r.1.ΔAC * (b.slot + 1 : Nat) + 2 * r.1.ΔAC) ∧
      ∀ t, r.2.events[k]? ≠ some (.restart v t) := by
    intro k hk hk'
    have hkj' : k < jT := by omega
    refine ⟨fun e he hn => ⟨?_, ?_⟩, hnores k hk hkj'⟩
    · have := hafter k hk (hkj'.trans hjl)
      simpa only [Model.Run.cutTime, he] using this
    · refine hT k hkj' e he hn fun hp => ?_
      cases e with
      | restart w τ =>
        change w = v at hn
        subst hn
        exact hnores k hk hkj' τ he
      | tick w τ => simp [Model.Event.phase] at hp
      | deliver w o τ => simp [Model.Event.phase] at hp
  have hlo : (Reads.atCut r v i0).node.ac.voted < ((b.slot + 1 : Nat) : Int) := by
    have h := (Compat.emitOnce_iff.mp (emitOnce_atCut hv v i0 (by omega))).1
    have hs := Family.slot_le_of_lt (Reads.atCut r v i0) (c := b.slot) hcut0
    omega
  have e1 : i0 + (kD + 1 - i0) = kD + 1 := by omega
  have e2 : i0 + (kD + 1 - i0) + (jT - (kD + 1)) = jT := by omega
  have honest_le : ∀ c, c ≤ jT → r.2.point.HonestAt v (r.2.cutTime c) := fun c hc hf =>
    hvT (r.2.point.faultyAt_mono ((mono c (jT + 1) (by omega) hjl).trans hjt.le) hf)
  have hLine : ∀ a j, j < i0 + (kD + 1 - i0) + (jT - (kD + 1)) → EmittedAt r a j →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → a.signer ∈ r.2.sel (.c1 a.slot) →
      b.slot ≤ a.slot → NodesComparable r ⟨b.root, .pending⟩ a.target := by
    intro a j hj ha hah hs hb
    have hjT' : j < jT := by omega
    have hev : evtTime r j < 4 * r.1.ΔAC * (b.slot + 1 + 1 : Nat) := by
      have := Family.evtTime_le_evtTime hv hjT'.le hjl
      rw [Family.evtTime_of hjT] at this
      change evtTime r j ≤ Tm + 2 * r.1.ΔAC at this
      have h2 : 4 * r.1.ΔAC * ((b.slot + 1 + 1 : Nat) : Int) = Tm + 4 * r.1.ΔAC := by
        rw [hTm']; push_cast; rw [mul_add, mul_add, mul_one]
      rw [h2]
      linarith
    exact nodesComparable_iff.mpr (Or.inl (hNext a j ha hah hs hb (emittedAt_slot_le hv ha hev)))
  have hUnlock : ∀ (q : Tally (Fintype.card V)) j', j' < i0 + (kD + 1 - i0) →
      q ∈ Reads.talliesAt r v j' → q.kind = .voter → b.slot ≤ q.slot →
      ∀ st : Goldilocks.Store (Family.params (Reads.atCut r v (i0 + (kD + 1 - i0)))).toParams
          (Header (Fintype.card V)),
        st.Reachable
          (epbsAC (Family.params (Reads.atCut r v (i0 + (kD + 1 - i0))))).genesisPayload →
        BoundTree st.tree → q.frame = eraseFrame st.toFrame →
        st.tree ⊆ (Reads.atCut r v (i0 + (kD + 1 - i0))).node.fg.tree →
        b ∈ st.tree ∧ st.Anc st.F b ∧ ∃ H : Finset (Fin (Fintype.card V)),
          (Family.params (Reads.atCut r v (i0 + (kD + 1 - i0)))).committeeSize ≤ 2 * H.card ∧
          ∀ k ∈ H, ∃ c ∈ q.heads.support, c ∈ q.heads.held ∧ c.signer = k ∧
            c.target = ⟨b.root, .pending⟩ := by
    rw [e1]
    intro q j' hj' hq hk hqs
    obtain ⟨-, -, -, hqt, W, hVT, -⟩ := Family.voter_event hv v hq hk
    obtain ⟨-, hqsl, -⟩ := AC.voterTally_iff.mp hVT
    have hjk : evtTime r j' ≤ Tm + r.1.ΔAC := by
      have := Family.evtTime_le_evtTime hv (show j' ≤ kD by omega) hkl
      rwa [Family.evtTime_of hkD] at this
    have hsl := Family.slot_le_of_lt (Reads.atCut r v j') (c := b.slot + 1) (t := q.time)
      (by push_cast; linarith [hTm'])
    exact hUnl q j' hj' hq hk (by omega)
  have hvm : r.2.point.HonestAt v (r.2.cutTime (i0 + (kD + 1 - i0))) := by
    rw [e1]; exact honest_le (kD + 1) (by omega)
  have hvn : r.2.point.HonestAt v (r.2.cutTime (i0 + (kD + 1 - i0) + (jT - (kD + 1)))) := by
    rw [e2]; exact honest_le jT le_rfl
  have hT' : ∀ j < i0 + (kD + 1 - i0) + (jT - (kD + 1)), ∀ e, r.2.events[j]? = some e →
      e.node = v → e.phase ≠ 0 → e.time < 4 * r.1.ΔAC * (b.slot + 1 : Nat) + 2 * r.1.ΔAC := by
    rw [e2]; exact hT
  have hG : ((b.slot + 1 : Nat) : Int) ≤ (Reads.atCut r v (i0 + (kD + 1 - i0))).node.ac.voted := by
    rw [e1]; exact hGuard
  have hlen : i0 + (kD + 1 - i0) + (jT - (kD + 1)) ≤ r.2.events.length := by omega
  have key := readerLocks_comparable_mid hv hnc hF hbH hlen hvm hvn hT' hwin hlo hG hLine hUnlock
  rw [e2] at key
  exact key

/-- **The anchor of a reader's state is on the candidate's line.** At an honest cut `k` of `v`
whose store holds `b` above its finalized block, when every lock is comparable with
`⟨b, PENDING⟩` in the honest tree, the anchor of any AC state with the cut's locks (such as its
erasure) in the erased cut frame at any time is comparable with `⟨b, PENDING⟩` there
(`AC.anchor_comparable`, the locks carried into the frame by `comparable_into_frame`). -/
theorem readerAnchor_comparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {b : Beacon (Fintype.card V)} {v : V} {k : Nat}
    (hk : k ≤ r.2.events.length) (hvk : r.2.point.HonestAt v (r.2.cutTime k))
    (hbk : b ∈ (Reads.atCut r v k).node.fg.tree)
    (hbF : (Reads.atCut r v k).node.fg.Anc (Reads.atCut r v k).node.fg.F b)
    (hlocks : ∀ l ∈ (Reads.atCut r v k).node.ac.locks,
      NodesComparable r ⟨b.root, .pending⟩ l.target)
    (A : State (Fintype.card V)) (hA : A.locks = (Reads.atCut r v k).node.ac.locks) (t : Time) :
    let Φ := eraseFrame (Reads.atCut r v k).node.fg.toFrame
    Extends Φ ⟨b.root, .pending⟩ (AC.anchor (Family.params (Reads.atCut r v k)) A Φ t) ∨
      Extends Φ (AC.anchor (Family.params (Reads.atCut r v k)) A Φ t) ⟨b.root, .pending⟩ := by
  intro Φ
  obtain ⟨hr, hB, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r v k)
  have hsub := store_subset_honestBlocks hv hk hvk
  have hbΦ : ∃ B ∈ Φ.tree, B.root = (⟨b.root, .pending⟩ : Node).root :=
    ⟨eraseBlock b, ⟨b, ⟨hbk, hbF⟩, rfl⟩, rfl⟩
  refine AC.anchor_comparable (AC.erase_anchored hB _ hbΦ) fun l hl => ?_
  refine AC.live_comparable (AC.erase_injOn hr) (fun l₀ h₀ _ hr₀ => ?_) hl
  exact comparable_into_frame hv hnc hr hsub hbΦ hr₀ (hlocks l₀ (hA ▸ h₀))

end Consensus.EpbsGoldilocks

end
