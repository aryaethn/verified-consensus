module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SameSlotCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.RecordLockSeedProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ReselectCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadHeadCoverProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadDomainProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadClock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadCoverage
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LiveStable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ArmedLock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticWriteLock

/-! # A same-slot FULL record before the slot's support cutoff

The pre-cutoff case of `SameSlotFullCover`: the reader's clock at the read cut is before
`ts(s) + 2Δ`. The record `c = ⟨X, FULL⟩` was selected optimistically before the reader held its
payload sample, so the selection's lock may have been clipped below `c`. At the first call whose
received state makes `c` ready (a message call: no other call adds envelopes or samples), the
optimistic step selects again at or above `c` and pushes a fast lock of the slot, which the HEAD
attempt keeps since `c` is now in the walk domain; later calls keep it (adv6 §43a). -/

public section

namespace Consensus.EpbsGoldilocks

namespace AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams}

private theorem optimistic_observations (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (optimistic sp A Φ t).observations = A.observations := by
  classical
  unfold optimistic record
  dsimp only
  split <;> split_ifs <;> rfl

private theorem tryHead_observations (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (i : Fin sp.n) : (tryHead sp A Φ t i).1.observations = A.observations := by
  unfold tryHead
  dsimp -zeta only
  generalize hw : walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.observations = A.observations := by
    rw [← show (walk sp A Φ t false).1.observations = A.observations from rfl, hw]
  extract_lets
  split
  · rfl
  split
  · rfl
  split
  · exact hU
  exact (optimistic_observations ..).trans hU

private theorem tick_observations (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    (tick sp A Φ t i).1.observations = A.observations := by
  unfold tick
  dsimp only
  split
  · rfl
  split
  · exact tryHead_observations ..
  split
  · have hU : (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)).observations =
        A.observations := by
      split
      · rfl
      · unfold regular record
        dsimp only
        split <;> (try split_ifs) <;> rfl
    generalize (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)) = U at hU
    split <;> exact hU
  · rfl

/-- **Only a message call adds envelopes or samples**: the call's payload pools are those of its
received state for a message, and of its erased pre-state otherwise. -/
theorem step_payload (self : Fin sp.n) (A : State sp.n) (Ψ : Frame sp.n) (t : Time)
    (c : (epbsAC sp).Call) :
    let P := ((epbsAC sp).step self A Ψ t c).1
    let U := match c with
      | .message m => receive sp (eraseState A) t m
      | _ => eraseState A
    P.envelopes = U.envelopes ∧ P.observations = U.observations := by
  classical
  cases c with
  | tick =>
    exact ⟨tick_envelopes sp (eraseState A) (eraseFrame Ψ) t self,
      tick_observations (eraseState A) (eraseFrame Ψ) t self⟩
  | proposal =>
    change (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1.envelopes = _ ∧
      (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1.observations = _
    unfold AC.proposal
    dsimp only
    split <;> exact ⟨rfl, rfl⟩
  | toFG => exact ⟨rfl, rfl⟩
  | message m =>
    exact ⟨(tryHead_envelopes ..).trans (optimistic_envelopes ..),
      (tryHead_observations ..).trans (optimistic_observations ..)⟩
  | block B =>
    refine ⟨(tryHead_envelopes ..).trans ((optimistic_envelopes ..).trans ?_),
      (tryHead_observations ..).trans ((optimistic_observations ..).trans ?_)⟩ <;>
      (dsimp only; split <;> rfl)
  | restart => exact ⟨rfl, rfl⟩

/-- **A selection at or above a domain node leaves a fast lock at or above it**: an inbound
optimistic step selecting `y` above `a` pushes a fast lock of the slot on `y`, and the HEAD
attempt that follows keeps it at or above `a` when `a` is in the walk domain. -/
theorem inbound_select_lock (self : Fin sp.n) {A : State sp.n} {Ψ : Frame sp.n} {t : Time}
    (c : (epbsAC sp).Call) (U : State sp.n) {a y : Node}
    (hstep : ((epbsAC sp).step self A Ψ t c).1 =
      (tryHead sp (optimistic sp U (eraseFrame Ψ) t) (eraseFrame Ψ) t self).1)
    (hTree : (eraseFrame Ψ).tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) (eraseFrame Ψ).tree)
    (hF : (eraseFrame Ψ).F ∈ (eraseFrame Ψ).tree)
    (hFa : Extends (eraseFrame Ψ) ⟨(eraseFrame Ψ).F.root, .pending⟩ a)
    (hdom : domain sp U (eraseFrame Ψ) (eraseFrame Ψ).tree a)
    (hsel : Confirmation.optimisticSelect sp (eraseFrame Ψ) t (joined sp U t)
      (veto sp U (eraseFrame Ψ) t) (U.headView (eraseFrame Ψ) (sp.slot t) ⊤) = some y)
    (hay : Extends (eraseFrame Ψ) a y) :
    ∃ l ∈ ((epbsAC sp).step self A Ψ t c).1.locks, l.fast = true ∧ l.slot = sp.slot t ∧
      sp.slot t + 2 ≤ l.expiry ∧ Extends (eraseFrame Ψ) a l.target := by
  obtain ⟨l₁, hl₁, hy, hf, hs, he⟩ := lockP_optimistic_of_select
    (P := fun l => l.target = y ∧ l.fast = true ∧ l.slot = sp.slot t ∧ sp.slot t + 2 ≤ l.expiry)
    hsel fun e he => ⟨rfl, rfl, rfl, he⟩
  have hdom₁ : domain sp (optimistic sp U (eraseFrame Ψ) t) (eraseFrame Ψ)
      (eraseFrame Ψ).tree a := by
    obtain ⟨hh, hsm⟩ := optimistic_holds (Φ := eraseFrame Ψ) (t := t) U
    unfold domain at hdom ⊢
    rw [hh, hsm]
    exact hdom
  obtain ⟨x, hax, hx⟩ := tryHead_keeps_armed_lock (t := t) hTree hRoot hF hFa hdom₁ hl₁
    (by omega) (hy ▸ hay) (fun h => absurd h (by omega)) self
  rw [hstep]
  exact ⟨{l₁ with target := x}, hx, hf, hs, he, hax⟩

end AC

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The payload pools along an event's log**: the first entry starts from the cut's pools, each
entry starts from the previous entry's result, and the next cut ends with the last result. -/
theorem eventLog_payload_chain (y : V) (j : Nat) :
    (∀ e, (eventLog r y j)[0]? = some e →
      e.acPre.envelopes = (Reads.atCut r y j).node.ac.envelopes ∧
      e.acPre.observations = (Reads.atCut r y j).node.ac.observations) ∧
    (∀ p e e', (eventLog r y j)[p]? = some e → (eventLog r y j)[p + 1]? = some e' →
      e'.acPre.envelopes = e.acPost.envelopes ∧ e'.acPre.observations = e.acPost.observations) ∧
    ((eventLog r y j).length = 0 →
      (Reads.atCut r y (j + 1)).node.ac.envelopes = (Reads.atCut r y j).node.ac.envelopes ∧
      (Reads.atCut r y (j + 1)).node.ac.observations =
        (Reads.atCut r y j).node.ac.observations) ∧
    (∀ p e, (eventLog r y j)[p]? = some e → (eventLog r y j).length = p + 1 →
      (Reads.atCut r y (j + 1)).node.ac.envelopes = e.acPost.envelopes ∧
      (Reads.atCut r y (j + 1)).node.ac.observations = e.acPost.observations) := by
  obtain ⟨hend, hall⟩ := eventLog_payload_forward (r := r) y j
    (P := fun k env obs => (k = 0 → env = (Reads.atCut r y j).node.ac.envelopes ∧
        obs = (Reads.atCut r y j).node.ac.observations) ∧
      ∀ p e, k = p + 1 → (eventLog r y j)[p]? = some e →
        env = e.acPost.envelopes ∧ obs = e.acPost.observations)
    ⟨fun _ => ⟨rfl, rfl⟩, fun p _ h => by omega⟩
    (fun p e he _ => ⟨fun h => by omega, fun p' e' hp he' => by
      obtain rfl : p = p' := by omega
      rw [he] at he'
      cases he'
      exact ⟨rfl, rfl⟩⟩)
  refine ⟨fun e he => (hall 0 e he).1 rfl, fun p e e' he he' => (hall (p + 1) e' he').2 p e rfl he,
    fun h0 => hend.1 h0, fun p e he hl => hend.2 p e hl he⟩

private theorem root_of_erase_root' {n : Nat} {Φ : Frame n} {x : Node}
    (h : ∃ B ∈ (eraseFrame Φ).tree, B.root = x.root) : ∃ B ∈ Φ.tree, B.root = x.root := by
  obtain ⟨_, ⟨B, hB, rfl⟩, hr⟩ := h
  exact ⟨B, hB, hr⟩

open Classical in
/-- **The pre-cutoff lock, given the re-selection at the first ready call.** In the setting of
`SameSlotFullCover` with the record `x = c = ⟨X, FULL⟩`: every state of the reader from the
selection on in which `c` is ready holds a fast lock of slot `s`, expiring no earlier than
`s + 2`, above `c`. The selection's own call pushes it (`inbound_select_lock`, or the emitted
HEAD's optimistic step); a later call first making `c` ready is a message call
(`AC.step_payload`) whose selection `hre` re-pushes it; every other call keeps it
(`armed_lock_call`, the domain from `readDomainAlong_of_sleepy_ready`). -/
theorem preCutoff_lock_of_reselect (hrun : SleepyRun r) (hfr : AnchoredFrames r)
    (hsafe : ∀ i x y, i ≤ r.2.events.length → EventWithin r i x → EventWithin r i y →
      CompatibleNodes r x y)
    {y : V} {i k : Nat} (hik : i ≤ k) (hi : ReadyCut r y i) (hk : ReadyCut r y k)
    {j₀ q s : Nat} (hj₀ : j₀ < i)
    (hS : SlottedConfirmation r y j₀ q s (Reads.atCut r y i).node.ac.latestConfirmed)
    (hx : confirmedReadAtCut r y i = (Reads.atCut r y i).node.ac.latestConfirmed)
    (hsl : (Family.params (Reads.atCut r y k)).slot (Reads.atCut r y k).time ≤ s + 1)
    (hcall_s : ∀ (j p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))), j₀ ≤ j → j < k →
      (eventLog r y j)[p]? = some e → (Family.params (Reads.atCut r y j)).slot (evtTime r j) = s)
    (hF : ¬ RunExtends r (confirmedReadAtCut r y i)
      ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩)
    {X : Beacon (Fintype.card V)} (hXH : X ∈ HonestBlocks r)
    (hXr : X.root = (confirmedReadAtCut r y i).root)
    (hXk : ReadyPayload X (Reads.atCut r y k).node.ac.holds (Reads.atCut r y k).node.ac.sampled id)
    (hsel₀ : ∀ e ℓ, (eventLog r y j₀)[q]? = some e → e.cut = .ac ℓ →
      ∃ U, OptimisticInput e ℓ (evtTime r j₀) U ∧
        Confirmation.optimisticSelect (Family.params (Reads.atCut r y j₀)) (eraseFrame ℓ.frame)
          (evtTime r j₀) (AC.joined (Family.params (Reads.atCut r y j₀)) U (evtTime r j₀))
          (AC.veto (Family.params (Reads.atCut r y j₀)) U (eraseFrame ℓ.frame) (evtTime r j₀))
          (U.headView (eraseFrame ℓ.frame)
            ((Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀)) ⊤) =
          some (confirmedReadAtCut r y i) ∧
        s = (Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀))
    (hre : ∀ (j p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))) ℓ m, j₀ ≤ j → j < k →
      (j = j₀ → q < p) → (eventLog r y j)[p]? = some e → e.cut = .ac ℓ → ℓ.call = .message m →
      let sp := Family.params (Reads.atCut r y j)
      let U := AC.receive sp (eraseState e.acPre) (evtTime r j) m
      ¬ ReadyPayload X (eraseState e.acPre).holds (eraseState e.acPre).sampled id →
      ReadyPayload X U.holds U.sampled id →
      ∃ y', Confirmation.optimisticSelect sp (eraseFrame ℓ.frame) (evtTime r j)
          (AC.joined sp U (evtTime r j)) (AC.veto sp U (eraseFrame ℓ.frame) (evtTime r j))
          (U.headView (eraseFrame ℓ.frame) (sp.slot (evtTime r j)) ⊤) = some y' ∧
        Extends (eraseFrame ℓ.frame) (confirmedReadAtCut r y i) y') :
    ∃ l ∈ (Reads.atCut r y k).node.ac.locks, l.fast = true ∧ l.slot = s ∧ s + 2 ≤ l.expiry ∧
      RunExtends r (confirmedReadAtCut r y i) l.target := by
  classical
  have hclean := hrun.1
  have hv := hclean.1
  have hnc := hclean.2
  have hck : HonestCut r y k := ⟨hk.1, hk.2.1⟩
  have hjk : j₀ < k := lt_of_lt_of_le hj₀ hik
  have hnf : ∀ j, j ≤ k →
      ¬ RunExtends r (confirmedReadAtCut r y i) ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ :=
    fun j hj h => hF (floor_coverage_mono hclean hj hck h)
  have hxcR : RunExtends r (confirmedReadAtCut r y i) (Reads.atCut r y i).node.ac.latestConfirmed :=
    by rw [← hx]; exact ⟨X, hXH, .refl⟩
  have hinjH : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  -- readiness of the record's block in a call frame
  have rdyB : ∀ (j p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))) ℓ, j < k →
      (eventLog r y j)[p]? = some e → e.cut = .ac ℓ → ∀ A' : State (Fintype.card V),
      ReadyPayload X A'.holds A'.sampled id → ∀ B ∈ (eraseFrame ℓ.frame).tree,
      B.root = (confirmedReadAtCut r y i).root → ReadyPayload B A'.holds A'.sampled id := by
    intro j p e ℓ hjk' he hc A' hA B hB hBr
    rw [acCall_frame_eq_replay he hc] at hB
    obtain ⟨X', ⟨hX', -⟩, rfl⟩ := hB
    have hj1 : HonestCut r y (j + 1) := honestCut_of_le hv (by omega) hck
    have hX'H := store_subset_honestBlocks hv hj1.1 hj1.2 ((fgBeforeCall_tree_bounds y j p).2 hX')
    obtain rfl : X' = X := hinjH hX'H hXH (hBr.trans hXr.symm)
    exact hA
  -- the walk domain at a call
  have hdomAt : ∀ (j p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))) ℓ, j₀ ≤ j → j < k →
      (j = j₀ → q ≤ p) → (eventLog r y j)[p]? = some e → e.cut = .ac ℓ →
      ∀ A' : State (Fintype.card V), AC.GrowsPayload (eraseState e.acPre) A' →
      ReadyPayload X A'.holds A'.sampled id →
      Extends (eraseFrame ℓ.frame) ⟨(eraseFrame ℓ.frame).F.root, .pending⟩
        (confirmedReadAtCut r y i) ∧
      AC.domain (Family.params (Reads.atCut r y j)) A' (eraseFrame ℓ.frame)
        (eraseFrame ℓ.frame).tree (confirmedReadAtCut r y i) :=
    fun j p e ℓ h1 h2 h3 he hc A' hA' hR =>
      readDomainAlong_of_sleepy_ready hrun hfr hsafe y i k hik hi hk j₀ q s hj₀ hS hxcR j h1 h2
        (hnf (j + 1) (by omega)) p e he h3 ℓ hc A' hA'
        (fun _ _ => rdyB j p e ℓ h2 he hc A' hR)
  -- a call frame's ancestry, in the run
  have toRun : ∀ (j p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))) ℓ, j < k →
      (eventLog r y j)[p]? = some e → e.cut = .ac ℓ → ∀ w,
      Extends (eraseFrame ℓ.frame) (confirmedReadAtCut r y i) w →
      RunExtends r (confirmedReadAtCut r y i) w := by
    intro j p e ℓ hjk' he hc w hxw
    rw [acCall_frame_eq_replay he hc] at hxw
    have hj1 : HonestCut r y (j + 1) := honestCut_of_le hv (by omega) hck
    have hr := reachable_fgBeforeCall (r := r) y j p
    have hsub : (fgBeforeCall r y j p).tree ⊆ HonestBlocks r := fun _ h =>
      store_subset_honestBlocks hv hj1.1 hj1.2 ((fgBeforeCall_tree_bounds y j p).2 h)
    have hFr := (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
    exact ⟨_, hsub hFr, extends_of_erase (Ψ := (fgBeforeCall r y j p).toFrame)
      (fun _ h => hsub h.1) hxw⟩
  -- the reader's call slots are at most `s + 1`
  have hcallSlot : ∀ (j p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))), j < k →
      (eventLog r y j)[p]? = some e →
      (Family.params (Reads.atCut r y j)).slot (evtTime r j) ≤ s + 1 := by
    intro j p e hjk' he
    obtain ⟨ev, hev, hn⟩ := eventLog_node he
    have hle' := clock_ge_of_event hv hev hn hjk'
    rw [← Family.evtTime_of hev] at hle'
    have h0 : (0 : Time) ≤ evtTime r j := evtTime_nonneg hv j
    exact (ProtocolBlocks.slot_mono (Family.params (Reads.atCut r y j)) h0 hle').trans hsl
  let ok (ls : List Lock) : Prop := ∃ l ∈ ls, l.fast = true ∧ l.slot = s ∧ s + 2 ≤ l.expiry ∧
    RunExtends r (confirmedReadAtCut r y i) l.target
  -- an inbound selection at or above the record leaves the lock
  have inbound : ∀ (j p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))) ℓ, j₀ ≤ j →
      j < k → (j = j₀ → q ≤ p) → (eventLog r y j)[p]? = some e → e.cut = .ac ℓ →
      ∀ U y', AC.GrowsPayload (eraseState e.acPre) U → ReadyPayload X U.holds U.sampled id →
      (∀ self, ((epbsAC (Family.params (Reads.atCut r y j))).step self e.acPre ℓ.frame
        (evtTime r j) ℓ.call).1 = (AC.tryHead (Family.params (Reads.atCut r y j))
          (AC.optimistic (Family.params (Reads.atCut r y j)) U (eraseFrame ℓ.frame) (evtTime r j))
          (eraseFrame ℓ.frame) (evtTime r j) self).1) →
      Confirmation.optimisticSelect (Family.params (Reads.atCut r y j)) (eraseFrame ℓ.frame)
          (evtTime r j) (AC.joined (Family.params (Reads.atCut r y j)) U (evtTime r j))
          (AC.veto (Family.params (Reads.atCut r y j)) U (eraseFrame ℓ.frame) (evtTime r j))
          (U.headView (eraseFrame ℓ.frame)
            ((Family.params (Reads.atCut r y j)).slot (evtTime r j)) ⊤) = some y' →
      Extends (eraseFrame ℓ.frame) (confirmedReadAtCut r y i) y' →
      (Family.params (Reads.atCut r y j)).slot (evtTime r j) = s → ok e.acPost.locks := by
    intro j p e ℓ h1 h2 h3 he hc U y' hU hR hst hsel hxy hs
    obtain ⟨self, hstep⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hc
    obtain ⟨hFa, hD⟩ := hdomAt j p e ℓ h1 h2 h3 he hc U hU hR
    have hframe := acCall_frame_eq_replay he hc
    have hr := reachable_fgBeforeCall (r := r) y j p
    obtain ⟨l, hl, hf, hls, hle, hxl⟩ := AC.inbound_select_lock self ℓ.call U (hst self)
      (hframe ▸ AC.erase_finite hr) (hframe ▸ AC.erase_injOn hr) (hframe ▸ AC.erase_F_mem hr)
      hFa hD hsel hxy
    rw [hstep] at hl
    exact ⟨l, hl, hf, hls.trans hs, hs ▸ hle, toRun j p e ℓ h2 he hc _ hxl⟩
  -- a call with the record ready before it keeps the lock
  have keep : ∀ (j p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))) ℓ, j₀ ≤ j → j < k →
      (j = j₀ → q ≤ p) → (eventLog r y j)[p]? = some e → e.cut = .ac ℓ →
      ReadyPayload X (eraseState e.acPre).holds (eraseState e.acPre).sampled id →
      ok e.acPre.locks → ok e.acPost.locks := by
    intro j p e ℓ h1 h2 h3 he hc hR ⟨l, hl, hf, hs, hex, hxl⟩
    have hj1 : HonestCut r y (j + 1) := honestCut_of_le hv (by omega) hck
    obtain ⟨self, hstep⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hc
    obtain ⟨hFa, hD⟩ := hdomAt j p e ℓ h1 h2 h3 he hc _ (AC.GrowsPayload.refl _) hR
    have hframe := acCall_frame_eq_replay he hc
    have hr := reachable_fgBeforeCall (r := r) y j p
    have hsub : (fgBeforeCall r y j p).tree ⊆ HonestBlocks r := fun _ h =>
      store_subset_honestBlocks hv hj1.1 hj1.2 ((fgBeforeCall_tree_bounds y j p).2 h)
    have hzS := entry_lock_held hv y j p e he _ hl
    have hxS : ∃ X ∈ (fgBeforeCall r y j p).toFrame.tree,
        X.root = (confirmedReadAtCut r y i).root := by
      have := root_of_extends ⟨_, hframe ▸ AC.erase_F_mem hr, rfl⟩ hFa
      rw [hframe] at this
      exact root_of_erase_root' this
    have hal : Extends (eraseFrame ℓ.frame) (confirmedReadAtCut r y i) l.target := by
      rw [hframe]
      exact runExtends_to_frame_of_held hv hnc hr hsub hxS hzS hxl
    have hslot := hcallSlot j p e h2 he
    obtain ⟨w, hxw, hw⟩ := armed_lock_call (l := l) (t := evtTime r j) self ℓ.call
      (hframe ▸ AC.erase_finite hr) (hframe ▸ AC.erase_injOn hr) (hframe ▸ AC.erase_F_mem hr)
      hFa hD hl (by omega) hal (by omega)
    rw [hstep] at hw
    exact ⟨_, hw, hf, hs, hex, toRun j p e ℓ h2 he hc w hxw⟩
  have rdyEq : ∀ {A B : State (Fintype.card V)}, B.envelopes = A.envelopes →
      B.observations = A.observations → ReadyPayload X A.holds A.sampled id →
      ReadyPayload X B.holds B.sampled id := fun henv hobs h =>
    readyPayload_mono h (fun _ hx => henv ▸ hx) (fun _ hx => hobs ▸ hx)
  -- the selection's own call
  have selCall : ∀ (e : LogEntry (Family.params (Reads.atCut r y j₀))) ℓ,
      (eventLog r y j₀)[q]? = some e → e.cut = .ac ℓ →
      ReadyPayload X e.acPost.holds e.acPost.sampled id → ok e.acPost.locks := by
    intro e ℓ he hc hR
    obtain ⟨U, hU, hsel, hs⟩ := hsel₀ e ℓ he hc
    obtain ⟨self, hstep⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hc
    have hpay := AC.step_payload self e.acPre ℓ.frame (evtTime r j₀) ℓ.call
    rw [hstep] at hpay
    rcases hU with ⟨h, hh, b, hb, rfl⟩ | ⟨m, hm, rfl⟩ | ⟨B, hB, rfl⟩
    · -- the selection of the emitted HEAD's optimistic step: its lock is in the result
      have ht : evtTime r j₀ < (Family.params (Reads.atCut r y j₀)).ts
          ((Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀)) +
          2 * (Family.params (Reads.atCut r y j₀)).Δ := by
        have h' := hsel
        unfold Confirmation.optimisticSelect at h'
        dsimp only at h'
        split at h'
        · rename_i hg; exact hg.2.2
        · cases h'
      have hpost := AC.step_head_emit (A := e.acPre) (Ψ := ℓ.frame) self ht ℓ.call h
        (by rw [hstep]; exact hh)
      rw [hstep] at hpost
      obtain ⟨l, hl, hy, hf, hls, hle⟩ := AC.lockP_optimistic_of_select
        (P := fun l => l.target = confirmedReadAtCut r y i ∧ l.fast = true ∧
          l.slot = (Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀) ∧
          (Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀) + 2 ≤ l.expiry)
        hsel fun ex hex => ⟨rfl, rfl, rfl, hex⟩
      rw [← hpost] at hl
      exact ⟨l, hl, hf, hls.trans hs.symm, hs ▸ hle, hy ▸ ⟨X, hXH, .refl⟩⟩
    · rw [hm] at hpay
      exact inbound j₀ q e ℓ le_rfl hjk (fun _ => le_rfl) he hc _ _
        (AC.receive_growsPayload m) (rdyEq hpay.1.symm hpay.2.symm hR)
        (fun self' => by rw [hm]; rfl) hsel .refl hs.symm
    · rw [hB] at hpay
      refine inbound j₀ q e ℓ le_rfl hjk (fun _ => le_rfl) he hc _ _ ?_ ?_
        (fun self' => by rw [hB]; rfl) hsel .refl hs.symm
      · split <;> exact AC.growsPayload_iff.mpr ⟨fun _ h => h, fun _ h => h⟩
      · refine rdyEq ?_ ?_ hR
        · split <;> exact hpay.1.symm
        · split <;> exact hpay.2.symm
  -- a later call first making the record ready re-pushes the lock
  have readyCall : ∀ (j p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))) ℓ, j₀ ≤ j →
      j < k → (j = j₀ → q < p) → (eventLog r y j)[p]? = some e → e.cut = .ac ℓ →
      ¬ ReadyPayload X (eraseState e.acPre).holds (eraseState e.acPre).sampled id →
      ReadyPayload X e.acPost.holds e.acPost.sampled id → ok e.acPost.locks := by
    intro j p e ℓ h1 h2 h3 he hc hnR hR
    obtain ⟨self, hstep⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hc
    have hpay := AC.step_payload self e.acPre ℓ.frame (evtTime r j) ℓ.call
    rw [hstep] at hpay
    cases hcall : ℓ.call with
    | message m =>
      rw [hcall] at hpay
      have hRU := rdyEq hpay.1.symm hpay.2.symm hR
      obtain ⟨y', hsel, hxy⟩ := hre j p e ℓ m h1 h2 h3 he hc hcall hnR hRU
      exact inbound j p e ℓ h1 h2 (fun h => (h3 h).le) he hc _ y' (AC.receive_growsPayload m)
        hRU (fun self' => by rw [hcall]; rfl) hsel hxy (hcall_s j p e h1 h2 he)
    | tick => rw [hcall] at hpay; exact absurd (rdyEq hpay.1.symm hpay.2.symm hR) hnR
    | proposal => rw [hcall] at hpay; exact absurd (rdyEq hpay.1.symm hpay.2.symm hR) hnR
    | toFG => rw [hcall] at hpay; exact absurd (rdyEq hpay.1.symm hpay.2.symm hR) hnR
    | block B => rw [hcall] at hpay; exact absurd (rdyEq hpay.1.symm hpay.2.symm hR) hnR
    | restart => rw [hcall] at hpay; exact absurd (rdyEq hpay.1.symm hpay.2.symm hR) hnR
  -- one event of the reader
  have event : ∀ j, j₀ ≤ j → j < k →
      (j ≠ j₀ → ReadyPayload X (Reads.atCut r y j).node.ac.holds
        (Reads.atCut r y j).node.ac.sampled id → ok (Reads.atCut r y j).node.ac.locks) →
      ReadyPayload X (Reads.atCut r y (j + 1)).node.ac.holds
        (Reads.atCut r y (j + 1)).node.ac.sampled id →
      ok (Reads.atCut r y (j + 1)).node.ac.locks := by
    intro j h1 h2 hbase hR1
    obtain ⟨c0, cstep, cempty, cend⟩ := eventLog_payload_chain (r := r) y j
    obtain ⟨hend, -⟩ := eventLog_locks_forward (r := r) (y := y) (j := j)
      (P := fun p ls => (j = j₀ → q < p) →
        ((∀ e, (eventLog r y j)[p]? = some e →
          ReadyPayload X (eraseState e.acPre).holds (eraseState e.acPre).sampled id) ∧
        ((eventLog r y j)[p]? = none → ReadyPayload X (Reads.atCut r y (j + 1)).node.ac.holds
          (Reads.atCut r y (j + 1)).node.ac.sampled id)) → ok ls)
      (by
        intro hq hRI
        by_cases hj : j = j₀
        · exact absurd (hq hj) (Nat.not_lt_zero _)
        apply hbase hj
        cases h0 : (eventLog r y j)[0]? with
        | some e => exact rdyEq (c0 e h0).1.symm (c0 e h0).2.symm (hRI.1 e h0)
        | none =>
          have hlen : (eventLog r y j).length = 0 := List.getElem?_eq_none_iff.mp h0 |>.antisymm
            (Nat.zero_le _)
          exact rdyEq (cempty hlen).1.symm (cempty hlen).2.symm (hRI.2 h0))
      (by
        intro p e he hP hq hRI'
        have hRpost : ReadyPayload X e.acPost.holds e.acPost.sampled id := by
          cases h' : (eventLog r y j)[p + 1]? with
          | some e' =>
            exact rdyEq (cstep p e e' he h').1.symm (cstep p e e' he h').2.symm (hRI'.1 e' h')
          | none =>
            have hlen : (eventLog r y j).length = p + 1 := by
              have := (List.getElem?_eq_some_iff.mp he).1
              have := List.getElem?_eq_none_iff.mp h'
              omega
            exact rdyEq (cend p e he hlen).1.symm (cend p e he hlen).2.symm (hRI'.2 h')
        cases hc : e.cut with
        | fg f =>
          have hpq : j = j₀ → q < p := by
            intro hj
            subst hj
            rcases Nat.lt_or_ge q p with h | h
            · exact h
            obtain rfl : p = q := by have := hq rfl; omega
            obtain ⟨e₀, he₀, ℓ₀, hℓ₀, -⟩ := slottedConfirmation_iff.mp hS
            rw [he₀] at he
            cases he
            rw [hℓ₀] at hc
            cases hc
          have hlocks := eventLog_fg_locks (List.mem_of_getElem? he) hc
          have hfp := entry_fg_payload y (List.mem_of_getElem? he) hc
          rw [hlocks]
          exact hP hpq ⟨fun e' he' => by
            rw [he] at he'
            cases he'
            exact rdyEq hfp.1.symm hfp.2.symm hRpost, fun h => by rw [he] at h; cases h⟩
        | ac ℓ =>
          by_cases hsq : j = j₀ ∧ p = q
          · obtain ⟨rfl, rfl⟩ := hsq
            exact selCall e ℓ he hc hRpost
          have hpq : j = j₀ → q < p := fun hj => by
            have := hq hj
            have : p ≠ q := fun h => hsq ⟨hj, h⟩
            omega
          by_cases hRpre : ReadyPayload X (eraseState e.acPre).holds (eraseState e.acPre).sampled id
          · exact keep j p e ℓ h1 h2 (fun h => (hpq h).le) he hc hRpre
              (hP hpq ⟨fun e' he' => by rw [he] at he'; cases he'; exact hRpre,
                fun h => by rw [he] at h; cases h⟩)
          · exact readyCall j p e ℓ h1 h2 hpq he hc hRpre hRpost)
    refine hend ?_ ⟨fun e he => by simp at he, fun _ => hR1⟩
    intro hj
    subst hj
    obtain ⟨e₀, he₀, -⟩ := slottedConfirmation_iff.mp hS
    exact (List.getElem?_eq_some_iff.mp he₀).1
  -- along the reader's events to the read cut
  have claim : ∀ n, j₀ + 1 + n ≤ k → ReadyPayload X (Reads.atCut r y (j₀ + 1 + n)).node.ac.holds
      (Reads.atCut r y (j₀ + 1 + n)).node.ac.sampled id →
      ok (Reads.atCut r y (j₀ + 1 + n)).node.ac.locks := by
    intro n
    induction n with
    | zero => intro hn hR; exact event j₀ le_rfl (by omega) (fun h => absurd rfl h) hR
    | succ n ih =>
      intro hn hR
      rw [show j₀ + 1 + (n + 1) = j₀ + 1 + n + 1 by omega] at hR ⊢
      exact event (j₀ + 1 + n) (by omega) (by omega) (fun _ hR' => ih (by omega) hR') hR
  have h := claim (k - (j₀ + 1)) (by omega)
  rw [show j₀ + 1 + (k - (j₀ + 1)) = k by omega] at h
  exact h hXk

open Classical in
/-- **The pre-cutoff case of `SameSlotFullCover`, given the re-selection**: before the slot's
support cutoff, the same-slot FULL record is covered by its lock (`preCutoff_lock_of_reselect`).
The record was selected optimistically (a regular selection is in the next slot), every call of
the reader from the selection to the read cut is in slot `s`, and the record's payload, ready at
`i` (the read's head walk passes `⟨X, FULL⟩`), stays ready. -/
theorem sameSlotFull_cover_before_cutoff_of_reselect (hrun : SleepyRun r) (hfr : AnchoredFrames r)
    (hsafe : ∀ i x y, i ≤ r.2.events.length → EventWithin r i x → EventWithin r i y →
      CompatibleNodes r x y)
    {y : V} {i k : Nat} (hik : i ≤ k) (hi : ReadyCut r y i) (hk : ReadyCut r y k)
    {j₀ q s : Nat} (hj₀ : j₀ < i)
    (hS : SlottedConfirmation r y j₀ q s (Reads.atCut r y i).node.ac.latestConfirmed)
    (hopt : s = (Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀))
    (hx : confirmedReadAtCut r y i = (Reads.atCut r y i).node.ac.latestConfirmed)
    (hfull : (confirmedReadAtCut r y i).status = .full)
    (hF : ¬ RunExtends r (confirmedReadAtCut r y i)
      ⟨(Goldilocks.Node.frame (Reads.atCut r y k).node).F.root, .pending⟩)
    (hpre : (Reads.atCut r y k).time < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC)
    (hre : ∀ {X : Beacon (Fintype.card V)}, ∀ (j p : Nat)
      (e : LogEntry (Family.params (Reads.atCut r y j))) ℓ m, j₀ ≤ j → j < k →
      (j = j₀ → q < p) → (eventLog r y j)[p]? = some e → e.cut = .ac ℓ → ℓ.call = .message m →
      X ∈ HonestBlocks r → X.root = (confirmedReadAtCut r y i).root →
      let sp := Family.params (Reads.atCut r y j)
      let U := AC.receive sp (eraseState e.acPre) (evtTime r j) m
      ¬ ReadyPayload X (eraseState e.acPre).holds (eraseState e.acPre).sampled id →
      ReadyPayload X U.holds U.sampled id →
      ∃ y', Confirmation.optimisticSelect sp (eraseFrame ℓ.frame) (evtTime r j)
          (AC.joined sp U (evtTime r j)) (AC.veto sp U (eraseFrame ℓ.frame) (evtTime r j))
          (U.headView (eraseFrame ℓ.frame) (sp.slot (evtTime r j)) ⊤) = some y' ∧
        Extends (eraseFrame ℓ.frame) (confirmedReadAtCut r y i) y') :
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    ∃ l₀ : Lock, l₀ ∈ L.node.ac.locks ∧ (Family.params L).slot L.time ≤ l₀.expiry ∧
      (∃ C ∈ Φ.tree, C.root = l₀.target.root) ∧ Extends Φ (confirmedReadAtCut r y i) l₀.target := by
  intro L Φ
  have hclean := hrun.1
  have hv := hclean.1
  have hnc := hclean.2
  have hΔ := r.1.ΔAC_pos
  have hci : HonestCut r y i := ⟨hi.1, hi.2.1⟩
  have hck : HonestCut r y k := ⟨hk.1, hk.2.1⟩
  have hFk : ¬ RunExtends r (confirmedReadAtCut r y i)
      ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ := hF
  have hFi : ¬ RunExtends r (confirmedReadAtCut r y i)
      ⟨(Goldilocks.Node.frame (Reads.atCut r y i).node).F.root, .pending⟩ :=
    fun h => hFk (floor_coverage_mono hclean hik hck h)
  -- the record's payload is ready at `i`, hence at `k`
  obtain ⟨X, hXv, hXr, hcase⟩ :=
    readDomainAt_iff.mp (readDomainAt_of_sleepy hrun hfr hsafe) y i i le_rfl hi hi hFi
  have hXi : ReadyPayload X (Reads.atCut r y i).node.ac.holds
      (Reads.atCut r y i).node.ac.sampled id := by
    rcases hcase with hp | ⟨hr, -⟩
    · rw [hfull] at hp; cases hp
    · exact hr hfull
  have hXH : X ∈ HonestBlocks r :=
    store_subset_honestBlocks hv hci.1 hci.2 (Goldilocks.Frame.viableTree_subset hXv).1
  have hXk : ReadyPayload X (Reads.atCut r y k).node.ac.holds
      (Reads.atCut r y k).node.ac.sampled id :=
    readyPayload_mono hXi (fun e he => envelope_mono r.2 hv y hik hk.1 he)
      (fun o ho => samples_mono r.2 y hik ho)
  -- the reader's calls are in slot `s`
  have hs0 : (0 : Time) ≤ evtTime r j₀ := evtTime_nonneg hv j₀
  have hcall_s : ∀ (j p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))), j₀ ≤ j →
      j < k → (eventLog r y j)[p]? = some e →
      (Family.params (Reads.atCut r y j)).slot (evtTime r j) = s := by
    intro j p e h1 h2 he
    have hjl : j < r.2.events.length := lt_of_lt_of_le h2 hk.1
    have hle := Family.evtTime_le_evtTime hv h1 hjl
    have hlo := ProtocolBlocks.slot_mono (Family.params (Reads.atCut r y j)) hs0 hle
    obtain ⟨ev, hev, hn⟩ := eventLog_node he
    have hjt : evtTime r j ≤ (Reads.atCut r y k).time := by
      have := clock_ge_of_event hv hev hn h2
      rwa [← Family.evtTime_of hev] at this
    have hj0 : (0 : Time) ≤ evtTime r j := evtTime_nonneg hv j
    have hhi : ¬ ((s : Int) + 1 ≤ (Family.params (Reads.atCut r y j)).slot (evtTime r j)) :=
      fun h => by
        have := (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y j)) hj0
          ((s : Int) + 1)).mpr h
        change 4 * r.1.ΔAC * ((s : Int) + 1) ≤ _ at this
        linarith
    have : (Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀) =
        (Family.params (Reads.atCut r y j)).slot (evtTime r j₀) := rfl
    omega
  -- the selection's own call
  have hsel₀ : ∀ e ℓ, (eventLog r y j₀)[q]? = some e → e.cut = .ac ℓ →
      ∃ U, OptimisticInput e ℓ (evtTime r j₀) U ∧
        Confirmation.optimisticSelect (Family.params (Reads.atCut r y j₀)) (eraseFrame ℓ.frame)
          (evtTime r j₀) (AC.joined (Family.params (Reads.atCut r y j₀)) U (evtTime r j₀))
          (AC.veto (Family.params (Reads.atCut r y j₀)) U (eraseFrame ℓ.frame) (evtTime r j₀))
          (U.headView (eraseFrame ℓ.frame)
            ((Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀)) ⊤) =
          some (confirmedReadAtCut r y i) ∧
        s = (Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀) := by
    intro e ℓ he hc
    obtain ⟨e', he', ℓ', hℓ', hreg | ⟨-, U, hU, hsel⟩⟩ := slottedConfirmation_iff.mp hS
    · exfalso
      obtain ⟨qt, hqt, hkd, hqs, -⟩ := hreg
      obtain ⟨htq, hrt⟩ := regular_time_at_call hv he' hℓ' hqt hkd
      have heq := htq.symm.trans (AC.regTally_iff.mp hrt).1
      change evtTime r j₀ = 4 * r.1.ΔAC * (qt.slot + 1 : Nat) + 2 * r.1.ΔAC at heq
      have := (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y j₀)) hs0
        ((s : Int) + 1)).mp (by
          change 4 * r.1.ΔAC * ((s : Int) + 1) ≤ _
          rw [heq, hqs]; push_cast; linarith)
      omega
    rw [he] at he'
    cases he'
    rw [hc] at hℓ'
    cases hℓ'
    exact ⟨U, hU, hx ▸ hsel, hopt⟩
  have hsl : (Family.params (Reads.atCut r y k)).slot (Reads.atCut r y k).time ≤ s + 1 := by
    by_contra hn
    have hk0 : (0 : Time) ≤ (Reads.atCut r y k).time :=
      le_trans hs0 (by
        obtain ⟨e₀, he₀, -⟩ := slottedConfirmation_iff.mp hS
        obtain ⟨ev, hev, hn⟩ := eventLog_node he₀
        have := clock_ge_of_event hv hev hn (lt_of_lt_of_le hj₀ hik)
        rwa [← Family.evtTime_of hev] at this)
    have := (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y k)) hk0
      ((s : Int) + 1)).mpr (by omega)
    change 4 * r.1.ΔAC * ((s : Int) + 1) ≤ _ at this
    linarith
  obtain ⟨l, hl, -, hls, hle, hxl⟩ := preCutoff_lock_of_reselect hrun hfr hsafe hik hi hk hj₀ hS
    hx hsl hcall_s hFk hXH hXr hXk hsel₀
    fun j p e ℓ m h1 h2 h3 he hc hcall => hre j p e ℓ m h1 h2 h3 he hc hcall hXH hXr
  -- the lock at the read cut, in the read frame
  have hreach := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1
  have hsubk : (Reads.atCut r y k).node.fg.tree ⊆ HonestBlocks r :=
    fun _ h => store_subset_honestBlocks hv hck.1 hck.2 h
  have hzS := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).2.2.1 _ hl
  obtain ⟨B, hB, hBr, -⟩ := readDomainAt_iff.mp (readDomainAt_of_sleepy hrun hfr hsafe)
    y i k hik hi hk hF
  have hxΦ : ∃ X ∈ Φ.tree, X.root = (confirmedReadAtCut r y i).root :=
    ⟨B, Goldilocks.Frame.viableTree_subset hB, hBr⟩
  have hext : Extends Φ (confirmedReadAtCut r y i) l.target :=
    extends_raw_of_erase (runExtends_to_frame_of_held hv hnc hreach hsubk hxΦ hzS hxl)
  exact ⟨l, hl, hsl.trans (by omega), root_of_extends hxΦ hext, hext⟩

open Classical in
/-- **The pre-cutoff case of `SameSlotFullCover`**: a same-slot FULL record that is itself the
earlier read, read before the slot's support cutoff (`L.time < ts(s) + 2Δ`), is covered at the
read cut by its lock. The re-selection at the first call making the record ready is
`reselect_of_select`: the reader stays honest and joined (no restart since the selection: a
restart after `ts(s)` would leave the reader's clock past `ts(s) + 2Δ` at the ready cut), the
call is in slot `s` before its cutoff, the record's beacon is in the call frame, and fewer than
half of the committee is compromised (`committee_half_at`). -/
theorem sameSlotFull_cover_before_cutoff (hrun : SleepyRun r) (hfr : AnchoredFrames r)
    (hsafe : ∀ i x y, i ≤ r.2.events.length → EventWithin r i x → EventWithin r i y →
      CompatibleNodes r x y)
    {y : V} {i k : Nat} (hik : i ≤ k) (hi : ReadyCut r y i) (hk : ReadyCut r y k)
    {j₀ q s : Nat} (hj₀ : j₀ < i)
    (hS : SlottedConfirmation r y j₀ q s (Reads.atCut r y i).node.ac.latestConfirmed)
    (hopt : s = (Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀))
    (hx : confirmedReadAtCut r y i = (Reads.atCut r y i).node.ac.latestConfirmed)
    (hfull : (confirmedReadAtCut r y i).status = .full)
    (_hsl : (Family.params (Reads.atCut r y k)).slot (Reads.atCut r y k).time ≤ s + 1)
    (hF : ¬ RunExtends r (confirmedReadAtCut r y i)
      ⟨(Goldilocks.Node.frame (Reads.atCut r y k).node).F.root, .pending⟩)
    (hpre : (Reads.atCut r y k).time < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC) :
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    (∃ l₀ : Lock, l₀ ∈ L.node.ac.locks ∧ (Family.params L).slot L.time ≤ l₀.expiry ∧
      (∃ C ∈ Φ.tree, C.root = l₀.target.root) ∧
      Extends Φ (confirmedReadAtCut r y i) l₀.target) ∨
    ReadWildcardCover r y k (confirmedReadAtCut r y i) := by
  intro L Φ
  refine Or.inl (sameSlotFull_cover_before_cutoff_of_reselect hrun hfr hsafe hik hi hk hj₀ hS
    hopt hx hfull hF hpre ?_)
  intro X j p e ℓ m h1 h2 h3 he hc hcall hXH hXr _ _ hnR hRU
  have hclean := hrun.1
  have hv := hclean.1
  have hnc := hclean.2
  have hΔ := r.1.ΔAC_pos
  have hck : HonestCut r y k := ⟨hk.1, hk.2.1⟩
  have hj1 : HonestCut r y (j + 1) := honestCut_of_le hv (by omega) hck
  have hjk₀ : j₀ < k := lt_of_lt_of_le hj₀ hik
  have hFk : ¬ RunExtends r (confirmedReadAtCut r y i)
      ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ := hF
  have hs0 : (0 : Time) ≤ evtTime r j₀ := evtTime_nonneg hv j₀
  have hlo₀ : 4 * r.1.ΔAC * (s : Int) ≤ evtTime r j₀ := by
    have := (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y j₀)) hs0
      (s : Int)).mpr (by rw [hopt])
    exact this
  -- the call's time and slot
  obtain ⟨ev, hev, hn⟩ := eventLog_node he
  have hjt : evtTime r j ≤ (Reads.atCut r y k).time := by
    have := clock_ge_of_event hv hev hn h2
    rwa [← Family.evtTime_of hev] at this
  have hjl : j < r.2.events.length := lt_of_lt_of_le h2 hk.1
  have hj0 : (0 : Time) ≤ evtTime r j := evtTime_nonneg hv j
  have hslot : (Family.params (Reads.atCut r y j)).slot (evtTime r j) =
      (Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀) := by
    have hle := Family.evtTime_le_evtTime hv h1 hjl
    have hlo := ProtocolBlocks.slot_mono (Family.params (Reads.atCut r y j)) hs0 hle
    have hhi : ¬ ((s : Int) + 1 ≤ (Family.params (Reads.atCut r y j)).slot (evtTime r j)) :=
      fun h => by
        have := (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y j)) hj0
          ((s : Int) + 1)).mpr h
        change 4 * r.1.ΔAC * ((s : Int) + 1) ≤ _ at this
        linarith
    have : (Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀) =
        (Family.params (Reads.atCut r y j)).slot (evtTime r j₀) := rfl
    omega
  have htime : evtTime r j < (Family.params (Reads.atCut r y j)).ts
      ((Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀)) +
        2 * (Family.params (Reads.atCut r y j)).Δ := by
    rw [← hopt]
    change evtTime r j < 4 * r.1.ΔAC * (s : Int) + 2 * r.1.ΔAC
    linarith
  -- no restart since the selection
  have hnores : ∀ j', j₀ < j' → j' ≤ j → ∀ t, r.2.events[j']? ≠ some (.restart y t) := by
    intro j' hj' hj'j w hw
    have law := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
    have hwt : evtTime r j' = w := Family.evtTime_of hw
    have hj'l : j' < r.2.events.length := (List.getElem?_eq_some_iff.mp hw).1
    have hwk : w ≤ r.2.cutTime k := by
      rw [← hwt]; exact law.cutTime_mono (j' + 1) k (by omega) hk.1
    have hready : ReadyRead ep r y (r.2.cutTime k) :=
      ⟨law.cutTime_zero ▸ law.cutTime_mono 0 k (Nat.zero_le _) hk.1,
        law.cutTime_le_horizon k hk.1, hk.2⟩
    have hrew := ready_restart_event_le hv hready hw hwk
    have hw0 : 0 < w := (hv.restart_at_wake y w (List.mem_of_getElem? hw)).1
    have hwlo : 4 * r.1.ΔAC * (s : Int) ≤ w := by
      rw [← hwt]; exact hlo₀.trans (Family.evtTime_le_evtTime hv hj'.le hj'l)
    -- a tick just before the ready cut, while awake, puts the reader's clock past the cutoff
    have hcut : w + 19 * r.1.ΔAC ≤ r.2.cutTime k := by
      have := le_max_iff.mp hrew
      rcases this with h | h
      · exact absurd h (not_le.mpr hw0)
      · linarith
    let t : Time := r.2.cutTime k - 1
    have hw1 : (1 : Time) ≤ w := hw0
    have hΔ1 : (1 : Time) ≤ r.1.ΔAC := hΔ
    have ht0 : 0 ≤ t := by change 0 ≤ r.2.cutTime k - 1; linarith
    have htH : t ≤ r.2.horizon :=
      (Int.sub_le_self _ (by decide)).trans (law.cutTime_le_horizon k hk.1)
    have hyt : y ∉ r.2.point.faultyAt t := fun hf =>
      hk.2.1 (r.2.point.faultyAt_mono (by change r.2.cutTime k - 1 ≤ _; linarith) hf)
    have haw : r.1.awake y t = true := hk.2.2 t (by
      change max 0 (r.2.cutTime k - (epbsSystem ep V).cDur (epbsContract ep) r - 1) ≤
        r.2.cutTime k - 1
      have hc : (epbsSystem ep V).cDur (epbsContract ep) r = 19 * r.1.ΔAC := rfl
      rw [hc]
      exact max_le (by linarith) (by linarith)) (by change r.2.cutTime k - 1 ≤ _; linarith)
    obtain ⟨g, hg⟩ := List.mem_iff_getElem?.mp (hv.tick_total y t ht0 htH hyt haw)
    have hgt : evtTime r g = t := Family.evtTime_of hg
    have hgk : g < k := by
      by_contra hgk
      have := law.cutTime_mono k (g + 1) (by omega) (List.getElem?_eq_some_iff.mp hg).1
      change r.2.cutTime k ≤ evtTime r g at this
      rw [hgt] at this
      change r.2.cutTime k ≤ r.2.cutTime k - 1 at this
      linarith
    have hclk := clock_ge_of_event hv hg rfl hgk
    change r.2.cutTime k - 1 ≤ (Reads.atCut r y k).time at hclk
    linarith
  -- the record's beacon in the call frame
  have hnf : ¬ RunExtends r (confirmedReadAtCut r y i)
      ⟨(Reads.atCut r y (j + 1)).node.fg.F.root, .pending⟩ :=
    fun h => hFk (floor_coverage_mono hclean (by omega) hck h)
  have hxcR : RunExtends r (confirmedReadAtCut r y i) (Reads.atCut r y i).node.ac.latestConfirmed :=
    by rw [← hx]; exact ⟨X, hXH, .refl⟩
  have hinjH : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  have hG : ∃ B ∈ (eraseFrame ℓ.frame).tree, B.root = (confirmedReadAtCut r y i).root := by
    have hd := readDomainAlong_of_sleepy_ready hrun hfr hsafe y i k hik hi hk j₀ q s hj₀ hS hxcR
      j h1 h2 hnf p e he (fun h => (h3 h).le) ℓ hc _ (AC.receive_growsPayload m)
      (fun _ _ B hB hBr => by
        rw [acCall_frame_eq_replay he hc] at hB
        obtain ⟨X', ⟨hX', -⟩, rfl⟩ := hB
        have hX'H := store_subset_honestBlocks hv hj1.1 hj1.2
          ((fgBeforeCall_tree_bounds y j p).2 hX')
        obtain rfl : X' = X := hinjH hX'H hXH (hBr.trans hXr.symm)
        exact hRU)
    have hr := reachable_fgBeforeCall (r := r) y j p
    exact root_of_extends ⟨_, acCall_frame_eq_replay he hc ▸ AC.erase_F_mem hr, rfl⟩ hd.1
  -- the selection's own call
  obtain ⟨e₀, he₀, ℓ₀, hℓ₀, hreg | ⟨-, U₀, hU₀, hsel₀⟩⟩ := slottedConfirmation_iff.mp hS
  · exfalso
    obtain ⟨qt, hqt, hkd, hqs, -⟩ := hreg
    obtain ⟨htq, hrt⟩ := regular_time_at_call hv he₀ hℓ₀ hqt hkd
    have heq := htq.symm.trans (AC.regTally_iff.mp hrt).1
    change evtTime r j₀ = 4 * r.1.ΔAC * (qt.slot + 1 : Nat) + 2 * r.1.ΔAC at heq
    have := (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y j₀)) hs0
      ((s : Int) + 1)).mp (by
        change 4 * r.1.ΔAC * ((s : Int) + 1) ≤ _
        rw [heq, hqs]; push_cast; linarith)
    omega
  -- the faults
  have hth₀ : evtTime r j₀ ≤ r.2.horizon :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon (j₀ + 1)
      (show j₀ < r.2.events.length by omega)
  let sp₀ := Family.params (Reads.atCut r y j₀)
  have hlo : 4 * r.1.ΔAC * ((sp₀.slot (evtTime r j₀) : Nat) : Int) ≤ evtTime r j₀ :=
    (ProtocolBlocks.ts_le_iff_le_slot sp₀ hs0 _).mpr le_rfl
  have hhi : evtTime r j₀ < 4 * r.1.ΔAC * ((sp₀.slot (evtTime r j₀) + 1 : Nat) : Int) := by
    by_contra hn
    have := (ProtocolBlocks.ts_le_iff_le_slot sp₀ hs0
      ((sp₀.slot (evtTime r j₀) + 1 : Nat) : Int)).mp
      (by change 4 * r.1.ΔAC * _ ≤ _; exact not_lt.mp hn)
    omega
  have hHalf := committee_half_at hrun y hs0 hlo hhi hth₀
  have hthj : evtTime r j ≤ r.2.horizon :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon (j + 1) hjl
  have hd : evtTime r j ≤ min (evtTime r j₀ + 5 * r.1.ΔAC) r.2.horizon :=
    le_min (by linarith) hthj
  have hcarry := reselect_of_select hv hnc he₀ hℓ₀ hU₀ hsel₀
    (x := confirmedReadAtCut r y i) (by rw [hx]) h1 h3 he hc hj1.2 hslot htime hnores hG hd hHalf
  exact (hcarry _ (Or.inr (Or.inl ⟨m, hcall, rfl⟩))).2

end Consensus.EpbsGoldilocks

end
