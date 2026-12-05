module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.TickRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Votes
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The reader's regular update reads a strict honest majority

Under Sleepy, the slot's committee members ready at `t_m + Δ` and honest through the update
outnumber those compromised by then (`committee_bound`, the committee clause of `Sleepy` with
`θ = ½`). Every ready member's HEAD reaches the reader's update, every honest participant holds
one early vote, and every other participant is compromised; so the honest participants
outnumber the rest. Stock counterpart: `proposal_majority_at_update_from`
(`Goldilocks/Lemmas/Growing/Sleepy/Service/Adopt.lean:101`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

open Classical in
/-- **The committee clause of Sleepy at the HEAD duty of slot `m`.** The members ready then
and honest through the update outnumber the members compromised by the update. -/
theorem committee_bound (hrun : SleepyRun r) (y : V) (m : Nat)
    (hd : updateTime r m ≤ r.2.horizon) :
    let K := (r.2.sel (.c1 m)).map r.2.key.toEmbedding
    (K.filter fun v => v ∈ r.2.point.faultyAt (updateTime r m)).card <
      (K.filter fun v => r.2.point.Ready ((epbsSystem ep V).cDur (epbsContract ep) r) v
        (4 * r.1.ΔAC * m + r.1.ΔAC) ∧ r.2.point.HonestAt v (updateTime r m)).card := by
  classical
  intro K
  have hΔ := r.1.ΔAC_pos
  let t : Time := 4 * r.1.ΔAC * m + r.1.ΔAC
  have ht0 : 0 ≤ t := by positivity
  have hth : t ≤ r.2.horizon := by unfold updateTime at hd; linarith
  have hmod : t % (4 * r.1.ΔAC) = r.1.ΔAC := by
    change (4 * r.1.ΔAC * m + r.1.ΔAC) % (4 * r.1.ΔAC) = r.1.ΔAC
    rw [Int.add_comm, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt hΔ.le (by linarith)
  have hslot : (t / (4 * r.1.ΔAC)).toNat = m := by
    change ((4 * r.1.ΔAC * m + r.1.ΔAC) / (4 * r.1.ΔAC)).toNat = m
    rw [Int.add_comm, Int.add_mul_ediv_left _ _ (by positivity : (4 * r.1.ΔAC) ≠ 0),
      Int.ediv_eq_zero_of_lt hΔ.le (by linarith), zero_add]
    simp
  have hrole : (Model.protoOf (epbsFamily ep) r.1).participationRole t = some (.c1 m) := by
    change (if t % (4 * r.1.ΔAC) = r.1.ΔAC then some (Role.c1 (t / (4 * r.1.ΔAC)).toNat)
      else none) = _
    rw [ite_eq_left hmod, hslot]
    rfl
  have hK : (epbsProgress ep V).selected ((epbsSystem ep V).pt r).env ((epbsProgress ep V).ext r) t
      = K := by
    dsimp only [epbsProgress, Model.sysExternal]
    rw [show (Model.protoOf (epbsFamily ep) ((epbsSystem ep V).pt r).env).participationRole t =
      some (.c1 m) from hrole]
  have hne : K.Nonempty := by
    have hcard := hrun.1.1.selValid (Role.c1 m)
    change (r.2.sel (.c1 m)).card = min ep.headSeats (Fintype.card V) at hcard
    rw [Finset.map_nonempty, ← Finset.card_pos, hcard]
    exact lt_min ep.headSeats_pos (Fintype.card_pos_iff.mpr ⟨y⟩)
  have hc := hrun.2.2.2.2 t ht0 hth (hK.symm ▸ hne)
  simp only [le_refl, ↓reduceIte] at hc
  rw [hK] at hc
  have hla : ((epbsSystem ep V).pt r).lookAhead ((epbsSystem ep V).committeeAheadDur
      (epbsContract ep) r) t = updateTime r m := by
    change min (t + ((5 : Nat) : Time) * r.1.ΔAC) r.2.horizon = _
    rw [min_eq_left]
    · unfold updateTime; push_cast; linarith
    · unfold updateTime at hd; push_cast; linarith
  rw [hla] at hc
  have hR : (((epbsSystem ep V).pt r).retain (updateTime r m)).readyAt
      ((epbsSystem ep V).cDur (epbsContract ep) r) t ∩ K =
      K.filter fun v => r.2.point.Ready ((epbsSystem ep V).cDur (epbsContract ep) r) v t ∧
        r.2.point.HonestAt v (updateTime r m) := by
    ext v
    have hmem : ∀ (q : EnvPoint V) c t, v ∈ q.readyAt c t ↔ q.Ready c v t := by
      intro q c t
      unfold EnvPoint.readyAt
      simp
    rw [Finset.mem_inter, hmem, Finset.mem_filter]
    simp only [EnvPoint.Ready, EnvPoint.HonestAt, EnvPoint.retain]
    constructor
    · rintro ⟨⟨hh, haw⟩, hk⟩
      refine ⟨hk, ⟨fun hf => hh (r.2.faultyAt_mono ?_ hf), haw⟩, hh⟩
      unfold updateTime; linarith
    · rintro ⟨hk, ⟨-, haw⟩, hh⟩
      exact ⟨⟨hh, haw⟩, hk⟩
  have hF : (((epbsSystem ep V).pt r).retain (updateTime r m)).faultyAt t ∩ K =
      K.filter fun v => v ∈ r.2.point.faultyAt (updateTime r m) := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_filter, EnvPoint.retain]
    exact and_comm
  rw [hR, hF] at hc
  have hθ : (epbsContract ep).params.θ = 1 / 2 := rfl
  rw [hθ] at hc
  push_cast at hc
  have : ((K.filter fun v => v ∈ r.2.point.faultyAt (updateTime r m)).card : ℚ) <
      (K.filter fun v => r.2.point.Ready ((epbsSystem ep V).cDur (epbsContract ep) r) v t ∧
        r.2.point.HonestAt v (updateTime r m)).card := by linarith
  exact_mod_cast this

/-- `a` is the exact HEAD an honest node emitted in a logged AC call. -/
def HonestLogHead (r : (epbsSystem ep V).Run) (a : HeadVote (Fintype.card V)) : Prop :=
  ∃ (w : V) (j q : Nat) (e : LogEntry (Family.params (Reads.atCut r w j)))
    (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r w j)))),
    r.2.point.HonestAt w (evtTime r j) ∧ (eventLog r w j)[q]? = some e ∧ e.cut = .ac ℓ ∧
      ∃ em ∈ ℓ.emits, em.msg = .head a

theorem honestLogHead_iff {a : HeadVote (Fintype.card V)} : HonestLogHead r a ↔
    ∃ (w : V) (j q : Nat) (e : LogEntry (Family.params (Reads.atCut r w j)))
      (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r w j)))),
      r.2.point.HonestAt w (evtTime r j) ∧ (eventLog r w j)[q]? = some e ∧ e.cut = .ac ℓ ∧
        ∃ em ∈ ℓ.emits, em.msg = .head a := Iff.rfl

/-- **A HEAD emitted by an honest tally is an honest log emission.** -/
theorem honestLogHead_of_emitted (hv : (epbsSystem ep V).Valid r)
    {a : HeadVote (Fintype.card V)} {j : Nat} (h : EmittedAt r a j) : HonestLogHead r a := by
  obtain ⟨q, hq, hqa, hhon⟩ := emittedAt_iff.mp h
  obtain ⟨⟨e, he, ℓ, hℓ, em, hem, hm⟩, -⟩ := Family.mem_talliesAt hv hq hqa
  obtain ⟨e0, hev, het⟩ := cast_event r hv hq hqa
  obtain ⟨qi, hqi⟩ := List.mem_iff_getElem?.mp he
  refine honestLogHead_iff.mpr ⟨r.2.key a.signer, j, qi, e, ℓ, ?_, hqi, hℓ, em, hem, hm⟩
  rw [Family.evtTime_of hev, het]
  exact hhon

/-- `a` is recorded as emitted by an honest tally. -/
def HonestHead (r : (epbsSystem ep V).Run) (a : HeadVote (Fintype.card V)) : Prop :=
  ∃ j, EmittedAt r a j

theorem honestHead_iff {a : HeadVote (Fintype.card V)} : HonestHead r a ↔ ∃ j, EmittedAt r a j :=
  Iff.rfl

/-- A vote resolved before a finite cut has its target rooted in the frame. -/
theorem rooted_of_support {n : Nat} {A : State n} {Φ : Frame n} {s : Nat} {c : Time}
    {a : HeadVote n} (ha : a ∈ (A.headView Φ s (Goldilocks.AC.ETime.of c)).support) :
    ∃ B ∈ Φ.tree, B.root = a.target.root := by
  classical
  unfold State.headView Pool.read at ha
  have h := (Finset.mem_filter.mp ha).2
  unfold State.headStamp at h
  split at h
  · rename_i hB
    obtain ⟨B, hB, hr, -⟩ := hB
    exact ⟨B, hB, hr⟩
  · exact absurd h (not_lt.mpr le_top)

/-- **A ready node restarted only before its awake window.** -/
theorem ready_restart_event_le (hv : (epbsSystem ep V).Valid r) {y : V} {u : Time}
    (hy : ReadyRead ep r y u) {j : Nat} {w : Time} (hw : r.2.events[j]? = some (.restart y w))
    (hwu : w ≤ u) : w ≤ max 0 (u - 19 * r.1.ΔAC) := by
  have hc : (epbsSystem ep V).cDur (epbsContract ep) r = 19 * r.1.ΔAC := rfl
  obtain ⟨-, -, -, hawk⟩ := hy
  obtain ⟨-, -, hsl⟩ := hv.restart_at_wake y w (List.mem_of_getElem? hw)
  by_contra hgt
  push Not at hgt
  have h0 := (le_max_left 0 (u - 19 * r.1.ΔAC)).trans_lt hgt
  have h1 := (le_max_right 0 (u - 19 * r.1.ΔAC)).trans_lt hgt
  have h0' := Int.add_one_le_of_lt h0
  have hlo : max 0 (u - (epbsSystem ep V).cDur (epbsContract ep) r - 1) ≤ w - 1 := by
    rw [hc]; exact max_le (by linarith) (by linarith)
  have h2 : r.1.awake y (w - 1) = true := hawk (w - 1) hlo (by linarith)
  rw [h2] at hsl
  exact Bool.noConfusion hsl

theorem ready_restart_le (hv : (epbsSystem ep V).Valid r) {y : V} {u : Time}
    (hy : ReadyRead ep r y u) {j : Nat} (hR : RestartAt r y j) (hju : evtTime r j ≤ u) :
    evtTime r j ≤ max 0 (u - 19 * r.1.ΔAC) := by
  obtain ⟨w, hw⟩ := Family.restart_event hv hR
  rw [Family.evtTime_of hw] at hju ⊢
  exact ready_restart_event_le hv hy hw hju

/-- **A ready node's restart time at a cut not after its readiness is before its awake
window.** -/
theorem ready_restartTime (hv : (epbsSystem ep V).Valid r) {y : V} {u : Time}
    (hy : ReadyRead ep r y u) {k : Nat} (hk : k ≤ r.2.events.length) (hku : r.2.cutTime k ≤ u) :
    (Reads.atCut r y k).node.ac.restartTime ≤
      ((max 0 (u - 19 * r.1.ΔAC) : Time) : WithBot Time) := by
  rcases restartTime_atCut (r := r) y k with he | ⟨j, hj, w, hw, he⟩
  · rw [he]; exact bot_le
  rw [he, WithBot.coe_le_coe]
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hwk : w ≤ r.2.cutTime k := by
    have := hl.cutTime_mono (j + 1) k hj hk
    change r.2.cutTime (j + 1) ≤ _ at this
    simp only [Model.Run.cutTime, hw] at this
    exact this
  exact ready_restart_event_le hv hy hw (hwk.trans hku)

/-- **The reader's relay deadline at its update tick, for a send by `t_m + Δ`, is at most
`t_m + 2Δ`**: its restarts are before its awake window, hence before `t_m`. -/
theorem update_deadline_le (hv : (epbsSystem ep V).Valid r) {y : V} {k m : Nat} {u : Time}
    (hk : r.2.events[k]? = some (.tick y (updateTime r m))) (hy : ReadyRead ep r y u)
    (hdu : updateTime r m ≤ u) (hud : u < updateTime r m + 4 * r.1.ΔAC) {i : Nat} (hi : i ≤ k)
    {τ : Time} (hτ : τ ≤ 4 * r.1.ΔAC * m + r.1.ΔAC) :
    deadline r y i τ r.1.ΔAC ≤ 4 * r.1.ΔAC * m + 2 * r.1.ΔAC := by
  have hΔ := r.1.ΔAC_pos
  have hkl : k < r.2.events.length := (List.getElem?_eq_some_iff.mp hk).1
  have htk : evtTime r k = updateTime r m := by simp only [evtTime, Model.Run.cutTime, hk]; rfl
  have hm0 : (0 : Time) ≤ 4 * r.1.ΔAC * m := by positivity
  have hrst : ∀ i' ≤ i, RestartAt r y i' → evtTime r i' ≤ 4 * r.1.ΔAC * m := by
    intro i' hi' hR
    have hiu : evtTime r i' ≤ u := by
      have := Family.evtTime_le_evtTime hv (hi'.trans hi) hkl
      linarith
    have := ready_restart_le hv hy hR hiu
    have h2 : max 0 (u - 19 * r.1.ΔAC) ≤ 4 * r.1.ΔAC * m :=
      max_le hm0 (by unfold updateTime at hud; linarith)
    linarith
  have hd := Family.deadline_le (τ := τ) (δ := r.1.ΔAC) hrst
  have : max τ (4 * r.1.ΔAC * m) ≤ 4 * r.1.ΔAC * m + r.1.ΔAC := max_le hτ (by linarith)
  linarith

/-- **The target block of an honest slot-`m` HEAD above the reader's finalized root reaches the
reader before `t_m + 2Δ`.** The caster holds the target block after its cast; it accepted it
before (or it is genesis), and the relay brings it to the reader's update tick, where it is
stored and stamped (stock `honest_vote_at_update_from`, `Service/Batch.lean:107`). -/
theorem emitted_target_relayed (hrun : SleepyRun r) (hsvc : ACServiceBefore r r.2.horizon)
    {y : V} {k m : Nat} {u : Time}
    (hk : r.2.events[k]? = some (.tick y (updateTime r m))) (hy : ReadyRead ep r y u)
    (hdu : updateTime r m ≤ u) (hud : u < updateTime r m + 4 * r.1.ΔAC)
    (hjoin : AC.joined (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
      (updateTime r m))
    {a : HeadVote (Fintype.card V)} {j : Nat} (hE : EmittedAt r a j) (ham : a.slot = m)
    (hFt : RunExtends r ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ a.target) :
    ∃ T ∈ HonestBlocks r, T.root = a.target.root ∧ T ∈ (Reads.atCut r y k).node.fg.tree ∧
      ∃ t < 4 * r.1.ΔAC * m + 2 * r.1.ΔAC,
        (eraseBlock T, t) ∈ (Reads.atCut r y k).node.ac.blocks := by
  classical
  have hclean := hrun.1
  have hv := hclean.1
  have hΔ := r.1.ΔAC_pos
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hkl : k < r.2.events.length := (List.getElem?_eq_some_iff.mp hk).1
  have htk : evtTime r k = updateTime r m := by simp only [evtTime, Model.Run.cutTime, hk]; rfl
  have hm0 : (0 : Time) ≤ 4 * r.1.ΔAC * m := by positivity
  have hupd : 4 * r.1.ΔAC * m + 2 * r.1.ΔAC ≤ evtTime r k := by
    rw [htk]; unfold updateTime; linarith
  have hyk : r.2.point.HonestAt y (evtTime r k) := by
    rw [htk]; exact fun hf => hy.2.2.1 (r.2.faultyAt_mono hdu hf)
  have hcut : HonestCut r y k := by
    refine ⟨hkl.le, fun hf => hyk (r.2.faultyAt_mono ?_ hf)⟩
    exact hl.cutTime_mono k (k + 1) (Nat.le_succ k) hkl
  obtain ⟨q, hq, hqa, hhon⟩ := emittedAt_iff.mp hE
  obtain ⟨-, hjt, hlo, hhi⟩ := head_cast_sends hv hq hqa
  rw [ham] at hlo hhi
  obtain ⟨e0, he0, -⟩ := cast_event r hv hq hqa
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he0).1
  let x := r.2.key a.signer
  have hxj : r.2.point.HonestAt x (evtTime r j) := hjt ▸ hhon
  have hxcut : HonestCut r x (j + 1) := ⟨hjl, hxj⟩
  obtain ⟨T, hT, hTr⟩ := emitted_target_held hv hq hqa
  have hTH : T ∈ HonestBlocks r := honestBlocks_of_cut hv hxcut hT
  -- the reader's finalized block is below the target block among the honest blocks
  have hFmem : (Reads.atCut r y k).node.fg.F ∈ (Reads.atCut r y k).node.fg.tree := by
    obtain ⟨hr, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)
    exact (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  have hFH := honestBlocks_of_cut hv hcut hFmem
  have hAnc : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y k).node.fg.F T := by
    obtain ⟨C, -, hext⟩ := hFt
    obtain ⟨T', hT', hT'r, hanc⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, C, ∅⟩)
      (honestBlocks_root_inj hclean) hFH hext
    obtain rfl : T' = T := honestBlocks_root_inj hclean hT' hTH (hT'r.trans hTr.symm)
    exact hanc
  rcases Family.tree_first x hT with h0 | ⟨i, hi, hn, h1⟩
  · -- genesis: every node holds it from the start, stamped at time zero
    have h0' : T ∈ (Reads.atCut r y 0).node.fg.tree := h0
    obtain ⟨t, ht⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y 0)).1 T h0'
    have ht0 : t = 0 := by
      change (eraseBlock T, t) ∈ [((Family.params (Reads.atCut r y 0)).toParams.genesisBlock
        (epbsAC (Family.params (Reads.atCut r y 0))).genesisPayload, (0 : Time))] at ht
      exact (Prod.mk.inj (List.mem_singleton.mp ht)).2
    subst ht0
    refine ⟨T, hTH, hTr, store_tree_mono_le (Nat.zero_le k) hkl.le h0', 0, by linarith,
      Family.blocks_persist hv y (Nat.zero_le k) ht⟩
  obtain ⟨hacc, -⟩ := Family.new_block hv x hn h1
  have hij : evtTime r i ≤ evtTime r j := Family.evtTime_le_evtTime hv (by omega) hjl
  have hxi : r.2.point.HonestAt x (evtTime r i) := fun hf => hxj (r.2.faultyAt_mono hij hf)
  have hi0 : 0 ≤ evtTime r i := hl.cutTime_mono 0 (i + 1) (Nat.zero_le _)
    (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.le_of_lt_succ hi) hjl))
  have hτ : evtTime r i ≤ 4 * r.1.ΔAC * m + r.1.ΔAC := hij.trans hhi
  have hdk := update_deadline_le hv hk hy hdu hud le_rfl hτ
  obtain ⟨e, he, -⟩ := tick_consumes r hv hk hjoin
  have hlen : 0 < (eventLog r y k).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨k'', p'', e'', hearl, he'', hcut'', hlt⟩ := hsvc.relay x i T hxi hacc hi0 y k 0 hyk hlen
    (hdk.trans (hupd.trans (htk ▸ hdu.trans hy.2.1))) (hdk.trans hupd) hAnc
  have hk'' : k'' < k := by rcases hearl with h | ⟨-, h⟩ <;> omega
  have hAy : AcceptAt r y k'' T := ⟨by omega, e'', List.mem_of_getElem? he'', hcut''⟩
  have hTa := Family.accept_tree hv hAy
  obtain ⟨t, ht, htle⟩ := Family.stored_block_entry hv y (by omega) hk'' hTa
  exact ⟨T, hTH, hTr, store_tree_mono_le hk'' hkl.le hTa, t,
    lt_of_le_of_lt htle (hlt.trans_le (update_deadline_le hv hk hy hdu hud hk''.le hτ)), ht⟩

/-- **A store block of a node above its finalized root in the run is in its frame.** -/
theorem target_frame (hclean : CleanRun r) {y : V} {k : Nat} (hcut : HonestCut r y k)
    {x : Node} {T : Beacon (Fintype.card V)} (hTk : T ∈ (Reads.atCut r y k).node.fg.tree)
    (hTr : T.root = x.root)
    (hFx : RunExtends r ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ x) :
    T ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree := by
  have hz : ∃ Z ∈ (storeFrame r y k).tree, Z.root = x.root := by
    refine ⟨eraseBlock T, ?_, hTr⟩
    rw [storeFrame_tree]
    exact ⟨T, hTk, rfl⟩
  obtain ⟨hext, -⟩ := extends_store_of_run hclean hcut hz hFx
  obtain ⟨-, -, hFm, -, -⟩ := Family.frame_wellFormed_atCut r y k
  obtain ⟨-, Z, hZ, hZr⟩ := extends_frame_of_store hclean hcut ⟨_, hFm, rfl⟩ hext
  obtain ⟨Q, ⟨hQ, hFQ⟩, rfl⟩ := hZ
  obtain ⟨hr, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)
  have hinj := (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.1.1
  have hQT : Q = T := hinj hQ hTk (show Q.root = T.root from hZr.trans hTr.symm)
  subst hQT
  exact ⟨hTk, hFQ⟩

/-- **The envelope of an honest FULL slot-`m` target reaches the reader before `t_m + 2Δ`.**
The caster held an envelope binding the target block when it cast (`AC.FullReady`); some node
admitted it, and the reader's update tick consumes envelopes binding a block of its frame. -/
theorem emitted_envelope_relayed (hrun : SleepyRun r) (hsvc : ACServiceBefore r r.2.horizon)
    {y : V} {k m : Nat} {u : Time}
    (hk : r.2.events[k]? = some (.tick y (updateTime r m))) (hy : ReadyRead ep r y u)
    (hdu : updateTime r m ≤ u) (hud : u < updateTime r m + 4 * r.1.ΔAC)
    (hjoin : AC.joined (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
      (updateTime r m))
    {a : HeadVote (Fintype.card V)} {j : Nat} (hE : EmittedAt r a j) (ham : a.slot = m)
    (hfull : a.target.status = .full) {T : Beacon (Fintype.card V)} (hTH : T ∈ HonestBlocks r)
    (hTr : T.root = a.target.root)
    (hTΦ : T ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree) :
    ∃ P p, (P, p) ∈ (Reads.atCut r y k).node.ac.envelopes ∧
      p < 4 * r.1.ΔAC * m + 2 * r.1.ΔAC ∧ P.Binds T id := by
  classical
  have hclean := hrun.1
  have hv := hclean.1
  have hΔ := r.1.ΔAC_pos
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hkl : k < r.2.events.length := (List.getElem?_eq_some_iff.mp hk).1
  have htk : evtTime r k = updateTime r m := by simp only [evtTime, Model.Run.cutTime, hk]; rfl
  have hupd : 4 * r.1.ΔAC * m + 2 * r.1.ΔAC ≤ evtTime r k := by
    rw [htk]; unfold updateTime; linarith
  have hyk : r.2.point.HonestAt y (evtTime r k) := by
    rw [htk]; exact fun hf => hy.2.2.1 (r.2.faultyAt_mono hdu hf)
  obtain ⟨q, hq, hqa, hhon⟩ := emittedAt_iff.mp hE
  obtain ⟨-, hjt, -, hhi⟩ := head_cast_sends hv hq hqa
  rw [ham] at hhi
  obtain ⟨e0, he0, -⟩ := cast_event r hv hq hqa
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he0).1
  let x := r.2.key a.signer
  have hxj : r.2.point.HonestAt x (evtTime r j) := hjt ▸ hhon
  have hxcut : HonestCut r x (j + 1) := ⟨hjl, hxj⟩
  -- the caster's envelope binds the target block
  obtain ⟨-, -, hfr, -⟩ := Family.mem_talliesAt hv hq hqa
  obtain ⟨B', hB', hB'r, P, hP, hPb⟩ :=
    AC.fullReady_iff.mp hfr (cast_frame_F_mem r hv hq hqa) hfull
  obtain ⟨D, hD, rfl⟩ := (tally_frame_retained r.2 hv x j hjl q hq).2 hB'
  have hD' := store_honest_erased hv hxcut hD
  have hDT : eraseBlock D = T := honestBlocks_root_inj hclean hD'.1 hTH (hB'r.trans hTr.symm)
  rw [hDT] at hPb
  obtain ⟨i, hi, hs⟩ := Family.envelope_admitted hv x hP
  have hij : evtTime r i ≤ evtTime r j := Family.evtTime_le_evtTime hv (by omega) hjl
  have hxi : r.2.point.HonestAt x (evtTime r i) := fun hf => hxj (r.2.faultyAt_mono hij hf)
  have hi0 : 0 ≤ evtTime r i := hl.cutTime_mono 0 (i + 1) (Nat.zero_le _)
    (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.le_of_lt_succ hi) hjl))
  have hτ : evtTime r i ≤ 4 * r.1.ΔAC * m + r.1.ΔAC := hij.trans hhi
  have hdk := update_deadline_le hv hk hy hdu hud le_rfl hτ
  obtain ⟨e, he, -, henv, -, hcons⟩ := tick_consumes r hv hk hjoin
  obtain ⟨ℓ, hℓ, -⟩ := hcons P ⟨T, hTΦ, hPb⟩
  obtain ⟨use, huse, k', p', e', hearl, -, -, -, hKeep⟩ :=
    hsvc.message x i (.envelope P) hxi hs hi0 y k 0 e ℓ hyk he hℓ
      (hdk.trans (hupd.trans (htk ▸ hdu.trans hy.2.1))) (hdk.trans hupd)
  have hue : use = e := Option.some.inj (huse.symm.trans he)
  subst use
  have hk'k : k' ≤ k := by rcases hearl with h | ⟨h, -⟩ <;> omega
  obtain ⟨t, ht, hPt⟩ := hKeep (hcons P ⟨T, hTΦ, hPb⟩)
  rw [henv] at hPt
  exact ⟨P, t, hPt, ht.trans_le (update_deadline_le hv hk hy hdu hud hk'k hτ), hPb⟩

/-- **An honest slot-`m` HEAD is in the reader's pool, stamped before `t_m + 2Δ`.** The cast is
in `[t_m, t_m + Δ]`; the reader's update tick consumes slot-`m` HEADs (`tick_consumes`) and
its relay deadline is at most `t_m + 2Δ`, so the service retains the ballot; a second ballot
of the same honest signer and slot would be the same emission (stock `honest_batch_at_update`,
`Service/Batch.lean:64`). -/
theorem emitted_stamped (hrun : SleepyRun r) (hsvc : ACServiceBefore r r.2.horizon)
    {y : V} {k m : Nat} {u : Time}
    (hk : r.2.events[k]? = some (.tick y (updateTime r m))) (hy : ReadyRead ep r y u)
    (hdu : updateTime r m ≤ u) (hud : u < updateTime r m + 4 * r.1.ΔAC)
    (hjoin : AC.joined (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
      (updateTime r m))
    {a : HeadVote (Fintype.card V)} {j : Nat} (hE : EmittedAt r a j) (ham : a.slot = m)
    (hhd : r.2.point.HonestAt (r.2.key a.signer) (updateTime r m)) :
    ∃ t < 4 * r.1.ΔAC * m + 2 * r.1.ΔAC, (a, t) ∈ (Reads.atCut r y k).node.ac.heads := by
  classical
  have hv := hrun.1.1
  have hΔ := r.1.ΔAC_pos
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hkl : k < r.2.events.length := (List.getElem?_eq_some_iff.mp hk).1
  have htk : evtTime r k = updateTime r m := by simp only [evtTime, Model.Run.cutTime, hk]; rfl
  have hck : r.2.cutTime k ≤ updateTime r m := by
    rw [← htk]; exact hl.cutTime_mono k (k + 1) (Nat.le_succ k) hkl
  obtain ⟨q, hq, hqa, hhon⟩ := emittedAt_iff.mp hE
  obtain ⟨hsend, hjt, hlo, hhi⟩ := head_cast_sends hv hq hqa
  rw [ham] at hlo hhi
  have hm0 : (0 : Time) ≤ 4 * r.1.ΔAC * m := by positivity
  obtain ⟨e, he0, hheads, -, hcons, -⟩ := tick_consumes r hv hk hjoin
  obtain ⟨ℓ, hℓ, -⟩ := hcons a ham
  have hyk : r.2.point.HonestAt y (evtTime r k) := by
    rw [htk]; exact fun hf => hy.2.2.1 (r.2.faultyAt_mono hdu hf)
  have hdl : ∀ i ≤ k, deadline r y i (evtTime r j) r.1.ΔAC ≤ 4 * r.1.ΔAC * m + 2 * r.1.ΔAC :=
    fun i hi => update_deadline_le hv hk hy hdu hud hi hhi
  have hupd : 4 * r.1.ΔAC * m + 2 * r.1.ΔAC ≤ evtTime r k := by
    rw [htk]; unfold updateTime; linarith
  obtain ⟨use, huse, k', p', e', hearl, -, -, -, hKeep⟩ :=
    hsvc.message (r.2.key a.signer) j (.head a) (hjt ▸ hhon) hsend (hm0.trans hlo) y k 0 e ℓ
      hyk he0 hℓ ((hdl k le_rfl).trans (hupd.trans (htk ▸ hdu.trans hy.2.1)))
      ((hdl k le_rfl).trans hupd)
  have hue : use = e := Option.some.inj (huse.symm.trans he0)
  subst use
  have hk'k : k' ≤ k := by rcases hearl with h | ⟨h, -⟩ <;> omega
  have hc := hKeep (hcons a ham)
  change Pool.counts (e.acPre.heads.filter fun b => decide
    (b.2 < deadline r y k' (evtTime r j) r.1.ΔAC)) a at hc
  rw [hheads] at hc
  -- a pool ballot of the honest signer is an emission
  have emitted : ∀ b t, (b, t) ∈ (Reads.atCut r y k).node.ac.heads → b.signer = a.signer →
      ∃ j', EmittedAt r b j' := by
    intro b t hb hs
    obtain ⟨j', -, hj'⟩ := pool_ballot_emitted hv hkl.le hb
      (fun hf => hhd (r.2.faultyAt_mono hck (hs ▸ hf)))
    exact ⟨j', hj'⟩
  have once := honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv)
  rcases hc with h | ⟨b, hb, c, hc, hne, hbs, hcs, hbk, hck'⟩
  · obtain ⟨⟨a', t⟩, ht, rfl⟩ := List.mem_map.mp h
    obtain ⟨hmem, hlt⟩ := List.mem_filter.mp ht
    exact ⟨t, lt_of_lt_of_le (of_decide_eq_true hlt) (hdl k' hk'k), hmem⟩
  · exfalso
    obtain ⟨⟨b', tb⟩, hbm, rfl⟩ := List.mem_map.mp hb
    obtain ⟨⟨c', tc⟩, hcm, rfl⟩ := List.mem_map.mp hc
    obtain ⟨jb, hjb⟩ := emitted b' tb (List.mem_filter.mp hbm).1 hbk
    obtain ⟨jc, hjc⟩ := emitted c' tc (List.mem_filter.mp hcm).1 hck'
    exact hne (once b' c' jb jc hjb hjc (hbk.trans hck'.symm) (hbs.trans hcs.symm))

section Leaves

variable (r)

/-- The reader's view at its update tick. -/
noncomputable abbrev updateView (y : V) (k m : Nat) :=
  (eraseState (Reads.atCut r y k).node.ac).headView
    (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)) m ⊤

/-- The reader's early-resolved view at its update tick. -/
noncomputable abbrev updateEarly (y : V) (k m : Nat) :=
  (eraseState (Reads.atCut r y k).node.ac).headView
    (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)) m
      (Goldilocks.AC.ETime.of ((Family.params (Reads.atCut r y k)).ts m +
        2 * (Family.params (Reads.atCut r y k)).Δ))

/-- **An honest HEAD's target block is of its slot or earlier, and PENDING in its own slot**:
the walk keeps a block of the current slot PENDING (`chooseStatus`), and an honest frame holds
no block of a later slot. -/
theorem emitted_target_slot (hclean : CleanRun r) {a : HeadVote (Fintype.card V)}
    {j : Nat} (hE : EmittedAt r a j) {T : Beacon (Fintype.card V)} (hTH : T ∈ HonestBlocks r)
    (hTr : T.root = a.target.root) :
    T.slot ≤ a.slot ∧ (T.slot = a.slot → a.target.status = .pending) := by
  have hv := hclean.1
  obtain ⟨T', hT', hT'r, hsl⟩ := emitted_target_slot_le hv hE
  obtain ⟨q, hq, hqa, hhon⟩ := emittedAt_iff.mp hE
  obtain ⟨-, hjt, -, -⟩ := head_cast_sends hv hq hqa
  obtain ⟨e0, he0, -⟩ := cast_event r hv hq hqa
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he0).1
  have hxj : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) := hjt ▸ hhon
  have hxcut : HonestCut r (r.2.key a.signer) (j + 1) := ⟨hjl, hxj⟩
  obtain rfl : T' = T := honestBlocks_root_inj hclean (honestBlocks_of_cut hv hxcut hT') hTH
    (hT'r.trans hTr.symm)
  exact ⟨hsl, emitted_target_pending hv hE hT' hT'r⟩

/-- **An honest slot-`m` HEAD above the reader's finalized root is in its early view**: the
ballot, its target block and, for a FULL target, the envelope reach the reader before
`t_m + 2Δ`, and the target is in the reader's frame (stock `honest_vote_at_update_from`,
`Service/Batch.lean:107`). -/
theorem emitted_early (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) {y : V} {k m : Nat} {u : Time}
    (hk : r.2.events[k]? = some (.tick y (updateTime r m))) (hy : ReadyRead ep r y u)
    (hdu : updateTime r m ≤ u) (hud : u < updateTime r m + 4 * r.1.ΔAC)
    (hjoin : AC.joined (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
      (updateTime r m))
    {a : HeadVote (Fintype.card V)} {j : Nat} (hE : EmittedAt r a j) (ham : a.slot = m)
    (hhd : r.2.point.HonestAt (r.2.key a.signer) (updateTime r m))
    (hFt : RunExtends r ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ a.target) :
    a ∈ (updateEarly r y k m).support := by
  have hclean := hrun.1
  have hv := hclean.1
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hkl : k < r.2.events.length := (List.getElem?_eq_some_iff.mp hk).1
  have hcut : HonestCut r y k := by
    refine ⟨hkl.le, fun hf => hy.2.2.1 (r.2.faultyAt_mono ?_ hf)⟩
    have h1 := hl.cutTime_mono k (k + 1) (Nat.le_succ k) hkl
    have h2 : r.2.cutTime (k + 1) = updateTime r m := by
      simp only [Model.Run.cutTime, hk]; rfl
    exact h1.trans (h2.le.trans hdu)
  obtain ⟨T, hTH, hTr, hTk, t, ht, hTb⟩ :=
    emitted_target_relayed hrun hsvc hk hy hdu hud hjoin hE ham hFt
  have hTΦ := target_frame hclean hcut hTk hTr hFt
  have hTe : eraseBlock T = T := (store_honest_erased hv hcut hTk).2
  obtain ⟨hsl, hpend⟩ := emitted_target_slot r hclean hE hTH hTr
  obtain ⟨t', ht', hmem⟩ := emitted_stamped hrun hsvc hk hy hdu hud hjoin hE ham hhd
  have hblk : (T, t) ∈ (eraseState (Reads.atCut r y k).node.ac).blocks := by
    have := List.mem_map_of_mem (f := Prod.map eraseBlock id) hTb
    change (eraseBlock (eraseBlock T), t) ∈ _ at this
    rw [hTe, hTe] at this
    exact this
  refine honest_votes_in_early_view ham ⟨t', ht', hmem⟩
    ⟨T, hTe ▸ ⟨T, hTΦ, rfl⟩, hTr, hsl, hpend⟩ ⟨T, t, hblk, hTr, ht⟩ fun hf => ?_
  obtain ⟨P, p, hP, hp, hPb⟩ :=
    emitted_envelope_relayed hrun hsvc hk hy hdu hud hjoin hE ham hf hTH hTr hTΦ
  exact ⟨P, p, T, t, hP, hp, hblk, hTr, hPb⟩

/-- **Every participant honest at the update holds one early vote, an honest emission.** -/
theorem honest_participant_vote (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) {y : V} {k m : Nat} {u : Time}
    (hk : r.2.events[k]? = some (.tick y (updateTime r m))) (hy : ReadyRead ep r y u)
    (hdu : updateTime r m ≤ u) (hud : u < updateTime r m + 4 * r.1.ΔAC)
    (hjoin : AC.joined (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
      (updateTime r m))
    (hFt : ∀ a, HonestHead r a → a.slot = m →
      RunExtends r ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ a.target) :
    ∀ k' ∈ (updateView r y k m).participants, r.2.point.HonestAt (r.2.key k') (updateTime r m) →
      ∃ a ∈ (updateView r y k m).held, a.signer = k' ∧ a.slot = m ∧
        a ∈ (updateEarly r y k m).support ∧
        (∀ a' ∈ (updateView r y k m).held, a'.signer = k' → a' = a) ∧ HonestHead r a := by
  classical
  have hv := hrun.1.1
  have hkl : k < r.2.events.length := (List.getElem?_eq_some_iff.mp hk).1
  have hck : r.2.cutTime k ≤ updateTime r m := by
    have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
    have h1 := hl.cutTime_mono k (k + 1) (Nat.le_succ k) hkl
    have h2 : r.2.cutTime (k + 1) = updateTime r m := by simp only [Model.Run.cutTime, hk]; rfl
    exact h1.trans h2.le
  -- a held ballot of an honest signer is a pool entry of slot `m`, emitted honestly
  have held : ∀ a ∈ (updateView r y k m).held,
      r.2.point.HonestAt (r.2.key a.signer) (updateTime r m) →
      a.slot = m ∧ ∃ j, EmittedAt r a j := by
    intro a ha hh
    change a ∈ ((eraseState (Reads.atCut r y k).node.ac).heads.read m ⊤ _).held at ha
    unfold Pool.read at ha
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at ha
    obtain ⟨⟨a', u'⟩, ⟨he, hs, -⟩, rfl⟩ := ha
    obtain ⟨j, -, hj⟩ := pool_ballot_emitted hv hkl.le he
      (fun hf => hh (r.2.faultyAt_mono hck hf))
    exact ⟨hs, j, hj⟩
  intro k' hk' hhon
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk'
  obtain ⟨ham, j, hj⟩ := held a ha hhon
  have hH : HonestHead r a := ⟨j, hj⟩
  refine ⟨a, ha, rfl, ham, emitted_early r hrun hsvc hk hy hdu hud hjoin hj ham hhon
    (hFt a hH ham), fun a' ha' hs => ?_, hH⟩
  obtain ⟨ham', j', hj'⟩ := held a' ha' (hs ▸ hhon)
  exact (honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv)) a' a j' j hj' hj hs
    (ham'.trans ham.symm)

/-- **A committee member ready at the HEAD duty casts a recorded HEAD of the slot.** -/
theorem ready_seat_casts (hv : (epbsSystem ep V).Valid r) {m : Nat} {k' : Fin (Fintype.card V)}
    (hk' : k' ∈ r.2.sel (.c1 m))
    (hrd : r.2.point.Ready ((epbsSystem ep V).cDur (epbsContract ep) r) (r.2.key k')
      (4 * r.1.ΔAC * m + r.1.ΔAC))
    (hTh : 4 * r.1.ΔAC * m + r.1.ΔAC ≤ r.2.horizon) :
    ∃ (a : HeadVote (Fintype.card V)) (j : Nat), EmittedAt r a j ∧ a.signer = k' ∧
      a.slot = m := by
  have hΔ := r.1.ΔAC_pos
  let v := r.2.key k'
  let T : Time := 4 * r.1.ΔAC * m + r.1.ΔAC
  have hT0 : 0 ≤ T := by positivity
  have hrT : ReadyRead ep r v T := ⟨hT0, hTh, hrd⟩
  have hhon : r.2.point.HonestAt v T := hrd.1
  have hawake : r.1.awake v T = true := hrd.2 T (max_le hT0 (by
    change T - 19 * r.1.ΔAC - 1 ≤ T; linarith)) le_rfl
  obtain ⟨kt, hkt⟩ := List.mem_iff_getElem?.mp (hv.tick_total v T hT0 hTh hhon hawake)
  have hkv : r.2.ownKey v = k' := r.2.key.symm_apply_apply k'
  have hktl : kt < r.2.events.length := (List.getElem?_eq_some_iff.mp hkt).1
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hc := hl.cutTime_mono kt (kt + 1) (Nat.le_succ kt) hktl
  have hct : r.2.cutTime (kt + 1) = T := by simp only [Model.Run.cutTime, hkt]; rfl
  have hjoinT : (Reads.atCut r v kt).node.ac.restartTime ≤
      ((4 * r.1.ΔAC * ((m : Int) - 1) : Time) : WithBot Time) := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm1
    · -- slot 0: restarts are at positive times, and the node is awake on `[0, Δ]`
      rcases restartTime_atCut (r := r) v kt with he | ⟨j, hj, w, hw, he⟩
      · rw [he]; exact bot_le
      exfalso
      have hw0 := (hv.restart_at_wake v w (List.mem_of_getElem? hw)).1
      have hwk : w ≤ r.2.cutTime kt := by
        have := hl.cutTime_mono (j + 1) kt hj hktl.le
        change r.2.cutTime (j + 1) ≤ _ at this
        simp only [Model.Run.cutTime, hw] at this
        exact this
      have := ready_restart_event_le hv hrT hw (hwk.trans (hc.trans hct.le))
      have h2 : max 0 (T - 19 * r.1.ΔAC) ≤ 0 :=
        max_le le_rfl (by change 4 * r.1.ΔAC * (m : Int) + r.1.ΔAC - 19 * r.1.ΔAC ≤ 0
                          rw [hm0]; push_cast; linarith)
      linarith
    refine (ready_restartTime hv hrT hktl.le (hc.trans hct.le)).trans (WithBot.coe_le_coe.mpr ?_)
    have hm1' : (1 : Int) ≤ m := by exact_mod_cast hm1
    refine max_le (by nlinarith) ?_
    change 4 * r.1.ΔAC * m + r.1.ΔAC - 19 * r.1.ΔAC ≤ 4 * r.1.ΔAC * ((m : Int) - 1)
    linarith
  obtain ⟨a, j, -, hE, hsg, ham⟩ := seat_casts_by_deadline hv hkt (hkv ▸ hk') hjoinT hhon
  rw [hkv] at hsg
  exact ⟨a, j, hE, hsg, ham⟩

/-- **Every committee member ready at the HEAD duty and honest through the update
participates in the reader's view.** -/
theorem ready_seat_participates (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) {y : V} {k m : Nat} {u : Time}
    (hk : r.2.events[k]? = some (.tick y (updateTime r m))) (hy : ReadyRead ep r y u)
    (hdu : updateTime r m ≤ u) (hud : u < updateTime r m + 4 * r.1.ΔAC)
    (hjoin : AC.joined (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
      (updateTime r m)) :
    ∀ k' ∈ r.2.sel (.c1 m),
      r.2.point.Ready ((epbsSystem ep V).cDur (epbsContract ep) r) (r.2.key k')
        (4 * r.1.ΔAC * m + r.1.ΔAC) → r.2.point.HonestAt (r.2.key k') (updateTime r m) →
      k' ∈ (updateView r y k m).participants := by
  classical
  intro k' hk' hrd hhd
  have hv := hrun.1.1
  have hΔ := r.1.ΔAC_pos
  have hTh : 4 * r.1.ΔAC * m + r.1.ΔAC ≤ r.2.horizon := by
    refine le_trans ?_ (hdu.trans hy.2.1)
    unfold updateTime; linarith
  obtain ⟨a, j, hE, hsg, ham⟩ := ready_seat_casts r hv hk' hrd hTh
  obtain ⟨t, ht, hmem⟩ := emitted_stamped hrun hsvc hk hy hdu hud hjoin hE ham (hsg ▸ hhd)
  refine Finset.mem_image.mpr ⟨a, ?_, hsg⟩
  change a ∈ ((eraseState (Reads.atCut r y k).node.ac).heads.read m ⊤ _).held
  unfold Pool.read
  refine (@List.mem_dedup _ (@instDecidableEqBallot _ Node
    (fun a b => Classical.propDecidable (a = b))) _ _).mpr ?_
  exact List.mem_map.mpr ⟨(a, t), List.mem_filter.mpr ⟨hmem,
    decide_eq_true ⟨ham, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)⟩⟩, rfl⟩

/-- **The reader's participants are committee seats.** -/
theorem participants_seats (hrun : SleepyRun r) {y : V} {k m : Nat} :
    (updateView r y k m).participants ⊆ r.2.sel (.c1 m) := by
  classical
  intro k' hk'
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk'
  change a ∈ ((eraseState (Reads.atCut r y k).node.ac).heads.read m ⊤ _).held at ha
  unfold Pool.read at ha
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at ha
  obtain ⟨⟨a', u⟩, ⟨he, hs, -⟩, rfl⟩ := ha
  have := (Compat.seated_iff.mp (Compat.seated_atCut hrun.1.1 y k)).2 (a', u) he
  rwa [hs] at this

end Leaves

/-- **The update reads a strict honest majority above `b`.** Every honest HEAD of slot `m`
extends the PENDING node `b`; the reader is ready within four delays after its update. Then a
node `x` above `b` (`b` itself, or the reader's finalized root when `b` is below it) is a
candidate with an early, unique vote from each signer of a set `H` that outnumbers the other
participants. -/
theorem reader_batch (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) {y : V} {k m : Nat} {u : Time}
    (hk : r.2.events[k]? = some (.tick y (updateTime r m))) (hy : ReadyRead ep r y u)
    (hdu : updateTime r m ≤ u) (hud : u < updateTime r m + 4 * r.1.ΔAC)
    (hjoin : AC.joined (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
      (updateTime r m)) {b : Node}
    (hb : b.status = .pending)
    (hFb : RunExtends r ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ b)
    (hheads : ∀ a, HonestHead r a → a.slot = m → RunExtends r b a.target) :
    let L := Reads.atCut r y k
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    ∃ x H, Confirmation.Candidate Φ m x ∧ RunExtends r b x ∧
      (∀ k ∈ H, ∃ a ∈ (A.headView Φ m ⊤).held, a.signer = k ∧
        a ∈ (A.headView Φ m (Goldilocks.AC.ETime.of
          ((Family.params L).ts m + 2 * (Family.params L).Δ))).support ∧ Extends Φ x a.target ∧
        ∀ a' ∈ (A.headView Φ m ⊤).held, a'.signer = k → a' = a) ∧
      ((A.headView Φ m ⊤).participants \ H).card < H.card := by
  classical
  intro L A Φ
  have hv := hrun.1.1
  let d := updateTime r m
  have hdh : d ≤ r.2.horizon := hdu.trans hy.2.1
  let D := updateView r y k m
  let H := D.participants.filter fun k' => r.2.point.HonestAt (r.2.key k') d
  have hvote := honest_participant_vote r hrun hsvc hk hy hdu hud hjoin
    fun a ha ham => RunExtends.trans hFb (hheads a ha ham)
  have hready := ready_seat_participates r hrun hsvc hk hy hdu hud hjoin
  have hseats := participants_seats r hrun (y := y) (k := k) (m := m)
  -- counting
  let K := (r.2.sel (.c1 m)).map r.2.key.toEmbedding
  have hcount : (K.filter fun v => v ∈ r.2.point.faultyAt d).card <
      (K.filter fun v => r.2.point.Ready ((epbsSystem ep V).cDur (epbsContract ep) r) v
        (4 * r.1.ΔAC * m + r.1.ΔAC) ∧ r.2.point.HonestAt v d).card :=
    committee_bound hrun y m hdh
  have hO : (D.participants \ H).card ≤
      (K.filter fun v => v ∈ r.2.point.faultyAt d).card := by
    refine (Finset.card_map r.2.key.toEmbedding).symm.le.trans (Finset.card_le_card ?_)
    intro v hv'
    obtain ⟨k', hk', rfl⟩ := Finset.mem_map.mp hv'
    obtain ⟨hp, hnH⟩ := Finset.mem_sdiff.mp hk'
    refine Finset.mem_filter.mpr ⟨Finset.mem_map_of_mem _ (hseats hp), ?_⟩
    by_contra hf
    exact hnH (Finset.mem_filter.mpr ⟨hp, hf⟩)
  have hI : (K.filter fun v => r.2.point.Ready ((epbsSystem ep V).cDur (epbsContract ep) r) v
      (4 * r.1.ΔAC * m + r.1.ΔAC) ∧ r.2.point.HonestAt v d).card ≤ H.card := by
    refine (Finset.card_le_card ?_).trans (Finset.card_map r.2.key.toEmbedding (s := H)).le
    intro v hv'
    obtain ⟨hvK, hrd, hhd⟩ := Finset.mem_filter.mp hv'
    obtain ⟨k', hk', rfl⟩ := Finset.mem_map.mp hvK
    exact Finset.mem_map_of_mem _ (Finset.mem_filter.mpr ⟨hready k' hk' hrd hhd, hhd⟩)
  have hMaj : (D.participants \ H).card < H.card := by omega
  -- an honest vote fixes the line
  have hHne : H.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨k0, hk0⟩ := hHne
  obtain ⟨a0, -, -, ha0m, ha0s, -, ha0h⟩ :=
    hvote k0 (Finset.mem_filter.mp hk0).1 (Finset.mem_filter.mp hk0).2
  have hcut : HonestCut r y k := by
    have hkl : k < r.2.events.length := (List.getElem?_eq_some_iff.mp hk).1
    refine ⟨hkl.le, fun hf => hy.2.2.1 (r.2.faultyAt_mono ?_ hf)⟩
    have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
    have h1 := hl.cutTime_mono k (k + 1) (Nat.le_succ k) hkl
    have h2 : r.2.cutTime (k + 1) = d := by simp only [Model.Run.cutTime, hk]; rfl
    exact h1.trans (h2.le.trans hdu)
  obtain ⟨hT, hR, hFm, hanch, -⟩ := Family.frame_wellFormed_atCut r y k
  have hrootF : ∀ B ∈ Φ.tree, Φ.Anc Φ.F B := by
    rintro _ ⟨C, ⟨hC, hFC⟩, rfl⟩
    exact anc_erase (Φ := (Reads.atCut r y k).node.fg.toFrame) (Goldilocks.Anc.restrict .refl hFC)
  have hclean := hrun.1
  have hhon := frame_honest hv hcut
  have hFh : Φ.F ∈ HonestBlocks r := hhon _ hFm
  have hlift : ∀ {x z : Node}, Extends Φ x z → RunExtends r x z := fun h =>
    ⟨Φ.F, hFh, extends_mono (Ψ := ⟨HonestBlocks r, Φ.F, ∅⟩) hhon h⟩
  have hΦS : ∀ X ∈ Φ.tree, X ∈ (storeFrame r y k).tree := by
    rintro _ ⟨Q, hQ, rfl⟩
    rw [storeFrame_tree]
    exact ⟨Q, hQ.1, rfl⟩
  let f : Node := ⟨Φ.F.root, .pending⟩
  have hFroot : ∃ X ∈ Φ.tree, X.root = f.root := ⟨Φ.F, hFm, rfl⟩
  -- the common finish, for a rooted candidate below every honest HEAD of the slot
  have finish : ∀ x : Node, Confirmation.Candidate Φ m x → RunExtends r b x →
      (∃ X ∈ Φ.tree, X.root = x.root) →
      (∀ a ∈ (updateEarly r y k m).support, HonestHead r a → a.slot = m →
        RunExtends r x a.target) →
      ∃ x H, Confirmation.Candidate Φ m x ∧ RunExtends r b x ∧
        (∀ k ∈ H, ∃ a ∈ (A.headView Φ m ⊤).held, a.signer = k ∧
          a ∈ (A.headView Φ m (Goldilocks.AC.ETime.of
            ((Family.params L).ts m + 2 * (Family.params L).Δ))).support ∧ Extends Φ x a.target ∧
          ∀ a' ∈ (A.headView Φ m ⊤).held, a'.signer = k → a' = a) ∧
        ((A.headView Φ m ⊤).participants \ H).card < H.card := by
    intro x hcand hbx hxr hxa
    refine ⟨x, H, hcand, hbx, fun k' hk' => ?_, hMaj⟩
    obtain ⟨a, ha, hsg, ham, has, hu, hah⟩ :=
      hvote k' (Finset.mem_filter.mp hk').1 (Finset.mem_filter.mp hk').2
    obtain ⟨Bt, hBt, hBtr⟩ := rooted_of_support has
    exact ⟨a, ha, hsg, has,
      extends_frame_of_run hclean hcut hxr ⟨Bt, hBt, hBtr⟩ (hxa a has hah ham), hu⟩
  obtain ⟨B0, hB0, hB0r⟩ := rooted_of_support ha0s
  obtain ⟨-, X, hX, hXr⟩ := extends_store_of_run hclean hcut ⟨B0, hΦS _ hB0, hB0r⟩
    (hheads a0 ha0h ha0m)
  obtain ⟨hfb', -⟩ := extends_store_of_run hclean hcut ⟨X, hX, hXr⟩ hFb
  obtain ⟨-, Z, hZ, hZr⟩ := extends_frame_of_store hclean hcut hFroot hfb'
  exact finish b ⟨Z, hZ, hrootF _ hZ, hZr, Or.inl hb⟩ ⟨Φ.F, hFh, .refl⟩ ⟨Z, hZ, hZr⟩
    (fun a _ hah ham => hheads a hah ham)

end Consensus.EpbsGoldilocks

end
