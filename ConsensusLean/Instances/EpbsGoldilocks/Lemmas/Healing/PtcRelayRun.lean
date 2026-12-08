module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayFrame
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The PTC relay between the proposer and a caster

`PtcFrame` lifted to event cuts: an event's new PTC entries are admitted by it and stamped at its
time (`ptc_admitted_event`), the pool invariant `PtcInv` (distinct ballots, slot bound, stamps
of earlier ticks or deliveries), persistence without restarts, and the relay of an admitted PTC
ballot to a later call of an honest node (`ptc_counts_of_send`): after the relay deadline the
ballot is pooled, or its signer has two pooled ballots of its slot.

Between the proposer's slot-start read at `ts(k+1)` and a caster's HEAD read at `ts(k+1) + Δ`
this gives the two fresh-PTC premises of `walk_eq_pending_of_proposer_comparisons`: a slot-`k`
PTC ballot the caster pooled before the freeze `ts(k) + 3Δ` counts for the proposer
(`frozenPtc_of_relay`), and every slot-`k` PTC ballot of the proposer's read counts for the
caster (`livePtc_of_relay`). -/

namespace Consensus.EpbsGoldilocks
namespace Family

open AC Model Wire

variable {ep : EpbsParams}

/-- `P0`'s PTC pool is kept, and every other entry is stamped `T`. -/
def PtcKept {p : Public} (P0 : Local ep p) (T : Time) (L : Local ep p) : Prop :=
  (∀ x ∈ P0.node.ac.ptc, x ∈ L.node.ac.ptc) ∧ ∀ x ∈ L.node.ac.ptc, x ∈ P0.node.ac.ptc ∨ x.2 = T

theorem ptcKept_iff {p : Public} {P0 L : Local ep p} {T : Time} :
    PtcKept P0 T L ↔
      (∀ x ∈ P0.node.ac.ptc, x ∈ L.node.ac.ptc) ∧
        ∀ x ∈ L.node.ac.ptc, x ∈ P0.node.ac.ptc ∨ x.2 = T := Iff.rfl

/-- **`PtcKept` lifts through node steps whose calls are at `T`.** -/
theorem ptcKept_step {p : Public} (P0 : Local ep p) (T : Time) (ok : Object p.n → Prop) :
    NodeStepOn ok (fun τ => τ = T) (PtcKept P0 T) := by
  have acStep : ∀ (L : Local ep p) (nd : Goldilocks.NodeState (epbsAC (params L))) (τ : Time)
      (c : (epbsAC (params L)).Call), c ≠ .restart → τ = T →
      PtcKept P0 T {L with node := nd} →
      PtcKept P0 T {L with node := (Goldilocks.Node.acCall L.key nd τ c).1} := by
    intro L nd τ c hc hτ hq
    obtain ⟨hg, hn⟩ := ptc_step (sp := params L) nd.ac (Goldilocks.Node.frame nd) τ L.key c hc
    refine ⟨fun x hx => hg x (hq.1 x hx), fun x hx => ?_⟩
    by_cases hx' : x ∈ nd.ac.ptc
    · exact hq.2 x hx'
    · exact Or.inr ((hn x hx hx').1.trans hτ)
  refine ⟨fun L U _ _ hq _ hn => ?_, fun L U _ _ hq _ _ hac => ?_,
    fun L m _ _ hq hG _ => acStep L L.node L.time (.message m) nofun hG hq,
    fun L B _ _ hq hG _ => ?_,
    fun L a _ _ hq _ => hq,
    fun L t _ _ hq hG => acStep L L.node t .tick nofun hG hq⟩
  · unfold PtcKept; rw [hn]; exact hq
  · obtain ⟨tal, dec, rcp, inp, blk, ha⟩ := hac
    unfold PtcKept; rw [ha]; exact hq
  · unfold Goldilocks.Node.onBlock
    split
    · exact hq
    split
    · exact hq
    rename_i fg' _
    exact acStep L {L.node with fg := fg'} L.time (.block B) nofun hG hq

/-- The freeze of slot `k + 1` is `ts(k) + 3Δ`. -/
theorem freeze_succ {p : Public} (L : Local ep p) (k : Nat) :
    Goldilocks.AC.freeze (params L) (k + 1) = 4 * p.ΔAC * k + 3 * p.ΔAC := by
  change 4 * p.ΔAC * (((k + 1 : Nat) : Int) - 1) + 3 * p.ΔAC = _
  push_cast
  ring

section Run

variable {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- A tick or delivery of `y` is a PTC frame at its time. -/
theorem PtcFrame.event (y : V) {i : Nat} {t : Time} (ht : 0 ≤ t)
    (he : r.2.events[i]? = some (.tick y t) ∨ ∃ o, r.2.events[i]? = some (.deliver y o t)) :
    PtcFrame t (Reads.atCut r y i) (Reads.atCut r y (i + 1)) (eventLog r y i) := by
  unfold Reads.atCut eventLog
  rcases he with he | ⟨o, he⟩
  · rw [r.2.stateBefore_succ he]
    simp only [he, Model.Run.step, Function.update_self, ite_true]
    rw [← CallLog.tickLog_state]
    exact PtcFrame.tick r.2 ht y _
  · rw [r.2.stateBefore_succ he]
    simp only [he, Model.Run.step, Function.update_self, ite_true]
    rw [← CallLog.deliverLog_state]
    exact PtcFrame.deliver r.2 ht y _ o

/-- A restart of `y` empties its PTC pool. -/
theorem atCut_succ_restart_ptc (y : V) {i : Nat} {w : Time}
    (he : r.2.events[i]? = some (.restart y w)) : (Reads.atCut r y (i + 1)).node.ac.ptc = [] := by
  unfold Reads.atCut
  rw [r.2.stateBefore_succ he]
  simp only [Model.Run.step]
  rw [Function.update_self]
  rfl

/-- A silent entry receives and emits no PTC ballot. -/
private theorem Silent.ptc {sp : Goldilocks.AC.ACParams} {e : LogEntry sp} (h : Silent e) (a) :
    ¬ PtcEntry a e := by
  intro hE
  obtain ⟨ℓ, hℓ, hcall | ⟨em, hem, -⟩⟩ := ptcEntry_iff.mp hE
  · exact (silent_iff.mp h ℓ hℓ).1 _ hcall
  · rw [(silent_iff.mp h ℓ hℓ).2] at hem; cases hem

/-- The new PTC entries of an event that is not a restart are stamped at its time. -/
private theorem ptc_stamp_event (hv : (epbsSystem ep V).Valid r) (y : V) (j : Nat)
    (hnr : ∀ t, r.2.events[j]? ≠ some (.restart y t))
    {x : PtcVote (Fintype.card V) × Time} (hx : x ∈ (Reads.atCut r y (j + 1)).node.ac.ptc)
    (hxn : x ∉ (Reads.atCut r y j).node.ac.ptc) : x.2 = evtTime r j := by
  have h := Family.nodeStepOn_succ_exact r hv
    (ptcKept_step (Reads.atCut r y j) (evtTime r j) _) y j
    (fun e he _ => (evtTime_of he).symm) hnr ⟨fun _ h => h, fun _ h => Or.inl h⟩
  exact (h.2 x hx).resolve_left hxn

/-- The PTC pool invariant of node `y` at cut `i`: distinct ballots, stamps from `0` with slots
at most their stamps', each stamp at most the time of a tick or delivery of `y` before the cut. -/
def PtcInv (r : (epbsSystem ep V).Run) (y : V) (i : Nat) : Prop :=
  PtcNodup (Reads.atCut r y i).node.ac ∧ PtcSlotOk (Reads.atCut r y i) ∧
    ∀ x ∈ (Reads.atCut r y i).node.ac.ptc, ∃ e < i, Sends r y e ∧ x.2 ≤ evtTime r e

theorem ptcInv_iff {r : (epbsSystem ep V).Run} {y : V} {i : Nat} :
    PtcInv r y i ↔ PtcNodup (Reads.atCut r y i).node.ac ∧ PtcSlotOk (Reads.atCut r y i) ∧
      ∀ x ∈ (Reads.atCut r y i).node.ac.ptc, ∃ e < i, Sends r y e ∧ x.2 ≤ evtTime r e := Iff.rfl

/-- The node's clock before event `i` is in `[0, evtTime i]`. -/
private theorem timeOk_atCut (hv : (epbsSystem ep V).Valid r) (y : V) {i : Nat}
    (hi : i < r.2.events.length) : TimeOk (evtTime r i) (Reads.atCut r y i) :=
  let hb := poolBound_iff.mp (poolBound_atCut hv y hi (poolInv hv y i))
  timeOk_iff.mpr ⟨hb.1, hb.2.1⟩

/-- **The PTC pool invariant at every cut.** -/
theorem ptcInv (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat) : PtcInv r y i := by
  induction i with
  | zero =>
    refine ⟨ptcNodup_iff.mpr ?_, ptcSlotOk_iff.mpr (fun x hx => by cases hx),
      fun x hx => by cases hx⟩
    change ([] : List (PtcVote (Fintype.card V) × Time)).map Prod.fst |>.Nodup
    exact List.nodup_nil
  | succ i ih =>
    by_cases hs : Sends r y i
    · obtain ⟨t, he⟩ := sends_iff.mp hs
      have hi : i < r.2.events.length := by
        rcases he with he | ⟨o, he⟩ <;> exact (List.getElem?_eq_some_iff.mp he).1
      have ht : evtTime r i = t := by
        rcases he with he | ⟨o, he⟩ <;> exact evtTime_of he
      have ht0 : 0 ≤ t := ht ▸ (timeOk_iff.mp (timeOk_atCut hv y hi)).1.trans
        (timeOk_iff.mp (timeOk_atCut hv y hi)).2
      have hF := PtcFrame.event y ht0 he
      have hb := timeOk_atCut hv y hi
      rw [ht] at hb
      refine ⟨hF.pnodup ih.1, hF.pslot hb ih.2.1, fun x hx => ?_⟩
      by_cases hxi : x ∈ (Reads.atCut r y i).node.ac.ptc
      · obtain ⟨e, he', hs'⟩ := ih.2.2 x hxi
        exact ⟨e, by omega, hs'⟩
      · have hnr : ∀ t', r.2.events[i]? ≠ some (.restart y t') := by
          intro t' h
          rcases he with he | ⟨o, he⟩ <;> rw [he] at h <;> cases h
        exact ⟨i, Nat.lt_succ_self i, sends_iff.mpr ⟨t, he⟩,
          (ptc_stamp_event hv y i hnr hx hxi).le⟩
    · cases hev : r.2.events[i]? with
      | none =>
        obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := i) (fun ev h => by simp [hev] at h)
        unfold PtcInv
        rw [h1]
        exact ⟨ih.1, ih.2.1, fun x hx => (ih.2.2 x hx).imp fun e h => ⟨by omega, h.2⟩⟩
      | some ev =>
        by_cases hn : ev.node = y
        · cases ev with
          | tick w t =>
            have hn' : w = y := hn
            rw [hn'] at hev
            exact absurd (sends_iff.mpr ⟨t, Or.inl hev⟩) hs
          | deliver w o t =>
            have hn' : w = y := hn
            rw [hn'] at hev
            exact absurd (sends_iff.mpr ⟨t, Or.inr ⟨o, hev⟩⟩) hs
          | restart w t =>
            have hn' : w = y := hn
            rw [hn'] at hev
            have h0 := atCut_succ_restart_ptc (r := r) y hev
            unfold PtcInv
            refine ⟨ptcNodup_iff.mpr ?_, ptcSlotOk_iff.mpr fun x hx => ?_, fun x hx => ?_⟩
            · rw [h0]; exact List.nodup_nil
            · rw [h0] at hx; cases hx
            · rw [h0] at hx; cases hx
        · obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := i)
            (fun ev' h => by rw [hev] at h; cases h; exact hn)
          unfold PtcInv
          rw [h1]
          exact ⟨ih.1, ih.2.1, fun x hx => (ih.2.2 x hx).imp fun e h => ⟨by omega, h.2⟩⟩

/-- **An event's new PTC entries are admitted by it, stamped at its time.** -/
theorem ptc_admitted_event (hv : (epbsSystem ep V).Valid r) (y : V) (j : Nat)
    {x : PtcVote (Fintype.card V) × Time} (hx : x ∈ (Reads.atCut r y (j + 1)).node.ac.ptc)
    (hxn : x ∉ (Reads.atCut r y j).node.ac.ptc) :
    SendOrAdmitAt r y j (.ptc x.1) ∧ x.2 = evtTime r j := by
  cases hev : r.2.events[j]? with
  | none =>
    obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := j) (fun ev h => by simp [hev] at h)
    rw [h1] at hx; exact absurd hx hxn
  | some ev =>
    have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
    have ht0 : 0 ≤ ev.time := (hv.in_horizon ev (List.mem_of_getElem? hev)).1
    by_cases hn : ev.node = y
    · cases ev with
      | restart w t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        rw [atCut_succ_restart_ptc (r := r) y hev] at hx; cases hx
      | tick w t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        obtain ⟨e, he, hE⟩ := (PtcFrame.event (t := t) y ht0 (Or.inl hev)).padmit x hx hxn
        obtain ⟨ℓ, hℓ, hE⟩ := ptcAdmit_iff.mp hE
        refine ⟨⟨trivial, hjl, e, he, ℓ, hℓ, hE⟩, ptc_stamp_event hv y j (fun t' h => ?_) hx hxn⟩
        rw [hev] at h; cases h
      | deliver w o t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        obtain ⟨e, he, hE⟩ :=
          (PtcFrame.event (t := t) y ht0 (Or.inr ⟨o, hev⟩)).padmit x hx hxn
        obtain ⟨ℓ, hℓ, hE⟩ := ptcAdmit_iff.mp hE
        refine ⟨⟨trivial, hjl, e, he, ℓ, hℓ, hE⟩, ptc_stamp_event hv y j (fun t' h => ?_) hx hxn⟩
        rw [hev] at h; cases h
    · obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := j)
        (fun ev' h => by rw [hev] at h; cases h; exact hn)
      rw [h1] at hx; exact absurd hx hxn

/-- **A pooled PTC ballot was sent or admitted by the node at an earlier event, at its stamp.** -/
theorem pool_ptc_admitted (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {a : PtcVote (Fintype.card V)} {u : Time} (h : (a, u) ∈ (Reads.atCut r y i).node.ac.ptc) :
    ∃ j < i, SendOrAdmitAt r y j (.ptc a) ∧ evtTime r j = u := by
  induction i with
  | zero => cases h
  | succ i ih =>
    by_cases hi : (a, u) ∈ (Reads.atCut r y i).node.ac.ptc
    · obtain ⟨j, hj, hs⟩ := ih hi
      exact ⟨j, by omega, hs⟩
    · obtain ⟨hs, hu⟩ := ptc_admitted_event hv y i h hi
      exact ⟨i, by omega, hs, hu.symm⟩

/-- With no restart of `y` in `[j₀, k)`, `y`'s PTC pool only grows from cut `j₀` to cut `k`. -/
theorem ptc_persist (hv : (epbsSystem ep V).Valid r) (y : V) {j₀ k : Nat}
    (hjk : j₀ ≤ k) (hno : ∀ j, j₀ ≤ j → j < k → ∀ w, r.2.events[j]? ≠ some (.restart y w)) :
    ∀ x ∈ (Reads.atCut r y j₀).node.ac.ptc, x ∈ (Reads.atCut r y k).node.ac.ptc := by
  induction k, hjk using Nat.le_induction with
  | base => exact fun x hx => hx
  | succ j hj ih =>
    intro x hx
    have hx' := ih (fun j' h1 h2 => hno j' h1 (by omega)) x hx
    cases hev : r.2.events[j]? with
    | none =>
      obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := j) (fun ev h => by simp [hev] at h)
      rw [h1]; exact hx'
    | some ev =>
      have ht0 : 0 ≤ ev.time := (hv.in_horizon ev (List.mem_of_getElem? hev)).1
      by_cases hn : ev.node = y
      · cases ev with
        | tick w t =>
          have hn' : w = y := hn
          rw [hn'] at hev
          exact (PtcFrame.event (t := t) y ht0 (Or.inl hev)).pgrow x hx'
        | deliver w o t =>
          have hn' : w = y := hn
          rw [hn'] at hev
          exact (PtcFrame.event (t := t) y ht0 (Or.inr ⟨o, hev⟩)).pgrow x hx'
        | restart w t =>
          have hn' : w = y := hn
          rw [hn'] at hev
          exact absurd hev (hno j hj (Nat.lt_succ_self j) t)
      · obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := j)
          (fun ev' h => by rw [hev] at h; cases h; exact hn)
        rw [h1]; exact hx'

/-- **The PTC relay.** A PTC ballot `a` sent or admitted by an honest node at event `i` counts for
an honest node `y` at a call `k` at or after the relay deadline from `max (evtTime i) g`, before
the slot `a.slot + 2`, when `y` restarts only up to the start of `a`'s slot: the relay row
pools it at an event before `k` (or `y` already pooled it, or capped its signer), and no restart
removes it after the slot start. -/
theorem ptc_counts_of_send (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {x : V} {i : Nat} {a : PtcVote (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hs : SendOrAdmitAt r x i (.ptc a))
    {y : V} {k : Nat} (hy : r.2.point.HonestAt y (evtTime r k)) (hc : IsCall r y k)
    (hz : evtTime r k ≤ z) (hd : deadline r y k (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r k)
    (hk2 : evtTime r k < 4 * r.1.ΔAC * (a.slot + 2 : Nat))
    (hrs : ∀ j ≤ k, RestartAt r y j → evtTime r j ≤ 4 * r.1.ΔAC * a.slot) :
    (Reads.atCut r y k).node.ac.ptc.counts a := by
  have hkl : k < r.2.events.length := hc.1
  obtain ⟨k', hk'k, hcase, hlt⟩ := hnet.message x i (.ptc a) hx hs y k hy hc hz hd
  have hk'lt : k' < k := by
    rcases Nat.lt_or_eq_of_le hk'k with h | rfl
    · exact h
    · exact absurd (hlt.trans_le hd) (lt_irrefl _)
  have hdm := deadline_mono (y := y) hv hk'k (max (evtTime r i) g) r.1.ΔAC
  have hk'l : k' < r.2.events.length := by omega
  have hslot_le : ∀ t, 0 ≤ t → t ≤ evtTime r k →
      (params (Reads.atCut r y k')).slot t ≤ a.slot + 1 := by
    intro t ht0 htk
    by_contra hcon
    have h1 := (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r y k')) ht0
      ((a.slot : Int) + 2)).2 (by omega)
    have h2 : (4 * r.1.ΔAC * ((a.slot : Int) + 2) : Int) ≤ t := h1
    have h3 : ((a.slot + 2 : Nat) : Int) = (a.slot : Int) + 2 := by push_cast; ring
    rw [h3] at hk2
    linarith
  -- the ballot counts at a cut `j₀ ∈ [k', k]`
  obtain ⟨j₀, hk'j₀, hj₀k, hcnt⟩ : ∃ j₀, k' ≤ j₀ ∧ j₀ ≤ k ∧
      (Reads.atCut r y j₀).node.ac.ptc.counts a := by
    rcases hcase with ⟨ℓ, ⟨-, e, he, hecut⟩, hℓ⟩ | ⟨u, hu⟩
    · have hE : PtcEntry a e := ptcEntry_iff.mpr ⟨ℓ, hecut, hℓ⟩
      obtain ⟨t, hev⟩ := sends_iff.mp (sends_of_entry he fun hS => Silent.ptc hS a hE)
      have ht : evtTime r k' = t := by
        rcases hev with hev | ⟨o, hev⟩ <;> exact evtTime_of hev
      have hb := timeOk_atCut hv y hk'l
      rw [ht] at hb
      have ht0 : 0 ≤ t := (timeOk_iff.mp hb).1.trans (timeOk_iff.mp hb).2
      have hwin := hslot_le t ht0 (ht ▸ evtTime_le_evtTime hv hk'k hkl)
      exact ⟨k' + 1, by omega, hk'lt,
        (PtcFrame.event y ht0 hev).phit hb (ptcInv hv y k').1 a hwin e he hE⟩
    · exact ⟨k', le_rfl, hk'k, Or.inl (List.mem_map.mpr ⟨_, hu, rfl⟩)⟩
  -- a ballot of `a`'s slot pooled at `j₀`, stamped by a tick or delivery of `y` before `j₀`
  obtain ⟨x₀, hx₀, hx₀s⟩ : ∃ x₀ ∈ (Reads.atCut r y j₀).node.ac.ptc, x₀.1.slot = a.slot := by
    rcases hcnt with hm | ⟨a₁, hm₁, -, -, -, h₁, -⟩
    · obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hm
      exact ⟨x₀, hx₀, rfl⟩
    · obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hm₁
      exact ⟨x₀, hx₀, h₁⟩
  have hP₀ := ptcInv_iff.mp (ptcInv hv y j₀)
  obtain ⟨hx₀n, hx₀l⟩ := ptcSlotOk_iff.mp hP₀.2.1 x₀ hx₀
  obtain ⟨e, hej, hse', hxe⟩ := hP₀.2.2 x₀ hx₀
  obtain ⟨te, hse⟩ := sends_iff.mp hse'
  have hSx : (4 * r.1.ΔAC * a.slot : Int) ≤ x₀.2 :=
    (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r y j₀)) hx₀n a.slot).2
      (by rw [← hx₀s]; exact_mod_cast hx₀l)
  -- so `y` did not restart in `[j₀, k)`
  have hno : ∀ j, j₀ ≤ j → j < k → ∀ w, r.2.events[j]? ≠ some (.restart y w) := by
    intro j h1 h2 w hj
    have hjt := hrs j h2.le (atCut_succ_restart (r := r) y hj).2.1
    have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hj).1
    have hel : e < j := lt_of_lt_of_le hej h1
    have hk := List.pairwise_iff_getElem.mp hv.sorted e j (by omega) hjl hel
    have hej' := (List.getElem?_eq_some_iff.mp hj).2
    have hee : ∃ ev, r.2.events[e]? = some ev ∧ ev.phase ≠ 0 := by
      rcases hse with h | ⟨o, h⟩
      · exact ⟨_, h, by simp [Event.phase]⟩
      · exact ⟨_, h, by simp [Event.phase]⟩
    obtain ⟨ev, hev, hph⟩ := hee
    rw [(List.getElem?_eq_some_iff.mp hev).2, hej'] at hk
    have hte : evtTime r e = ev.time := evtTime_of hev
    have htj : evtTime r j = w := evtTime_of hj
    rw [hte] at hxe
    rw [htj] at hjt
    rcases hk with hk | ⟨hk, hk'⟩
    · change ev.time < w at hk
      linarith
    · simp [Event.phase] at hk'
      exact hph hk'
  exact counts_mono hcnt (ptc_persist hv y hj₀k hno)

/-- The proposer's read is the state after the tick duty of its tick at `t`. -/
private theorem proposalRead_eq_tickPre (v : V) (i : Nat) (t : Time) :
    proposalRead ep r i v t = (tickPre r v i t [.tick t]).1.st := by
  rw [tickPre_eq]
  rw (config := {transparency := .default}) [r.2.runDuties_cons]
  rfl

/-- **The proposer's read keeps the cut's PTC pool.** -/
theorem ptc_sub_proposalRead (v : V) (i : Nat) {t : Time} (ht : 0 ≤ t) :
    ∀ x ∈ (Reads.atCut r v i).node.ac.ptc, x ∈ (proposalRead ep r i v t).node.ac.ptc := by
  have h := (PtcFrame.dutyStep (t := t) r.2 v ⟨(protoOf (epbsFamily ep) r.1).clock
      (r.2.stateBefore i v).st t (mempool r.2.inbox v t), (r.2.stateBefore i v).seen⟩ (.tick t)
    fun u hu => by rcases hu with h | h <;> cases h; exact ⟨ht, le_rfl⟩).pgrow
  rw [CallLog.dutyStepLog_state] at h
  exact h

/-- **The proposer's read is kept by the rest of its tick.** -/
theorem proposalRead_sub_ptc (hv : (epbsSystem ep V).Valid r) {v : V} {i : Nat} {t : Time}
    (he : r.2.events[i]? = some (.tick v t)) :
    ∀ x ∈ (proposalRead ep r i v t).node.ac.ptc, x ∈ (Reads.atCut r v (i + 1)).node.ac.ptc := by
  have hw := hv.tick_awake v t (List.mem_of_getElem? he)
  obtain ⟨post, hds⟩ : ∃ post, (protoOf (epbsFamily ep) r.1).duties t = [.tick t] ++ post :=
    ⟨_, rfl⟩
  rw [proposalRead_eq_tickPre]
  exact (Family.nodeStepOn_tickPost r
    (ptcKept_step (tickPre r v i t [.tick t]).1.st t _) v he hw rfl hds
    ⟨fun _ h => h, fun _ h => Or.inl h⟩).1

/-- **The caster's frozen PTC ballots reach the proposer's read.** A slot-`k` PTC ballot that an
honest caster `y` pooled (at the cut after its event `j`) with a stamp before the freeze
`ts(k) + 3Δ` counts in the proposer's read at its tick `i` at `ts(k+1)`, after the GST `g`
(at most the freeze) when the proposer restarts only up to `ts(k)`. -/
theorem frozenPtc_of_relay (hv : (epbsSystem ep V).Valid r) {g zH : Time}
    (hnet : NetService r g zH) {k : Nat} {y : V} {j : Nat} (hjl : j < r.2.events.length)
    (hy : r.2.point.HonestAt y (evtTime r j)) {A : State (Fintype.card V)}
    (hpost : A.ptc ⊆ (Reads.atCut r y (j + 1)).node.ac.ptc)
    {v : V} {i : Nat} (hi : r.2.events[i]? = some (.tick v (4 * r.1.ΔAC * (k + 1 : Nat))))
    (hvH : r.2.point.HonestAt v (4 * r.1.ΔAC * (k + 1 : Nat)))
    (hzH : 4 * r.1.ΔAC * (k + 1 : Nat) ≤ zH) (hg : g ≤ 4 * r.1.ΔAC * k + 3 * r.1.ΔAC)
    (hrs : ∀ e ≤ i, RestartAt r v e → evtTime r e ≤ 4 * r.1.ΔAC * k) :
    ∀ w t, (w, t) ∈ A.ptc → w.slot = k → t < 4 * r.1.ΔAC * k + 3 * r.1.ΔAC →
      (proposalRead ep r i v (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac.ptc.counts w := by
  intro w t hw hwk ht
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨e, hej, hs, het⟩ := pool_ptc_admitted hv (hpost hw)
  have hei : evtTime r e ≤ evtTime r j := evtTime_le_evtTime hv (by omega) hjl
  have hye : r.2.point.HonestAt y (evtTime r e) :=
    fun hf => hy (r.2.point.faultyAt_mono hei hf)
  have hit : evtTime r i = 4 * r.1.ΔAC * (k + 1 : Nat) := evtTime_of hi
  have hcast : ((k + 1 : Nat) : Time) = (k : Time) + 1 := by push_cast; ring
  have hdl := deadline_le (r := r) (y := v) (k := i) (τ := max (evtTime r e) g) (δ := r.1.ΔAC)
    (S := 4 * r.1.ΔAC * k) hrs
  have hk0 : (0 : Time) ≤ 4 * r.1.ΔAC * k := by positivity
  have hcnt := ptc_counts_of_send hv hnet hye hs (y := v) (k := i) (by rw [hit]; exact hvH)
    (Family.tick_isCall hv hi) (by rw [hit]; exact hzH)
    (by
      refine hdl.trans ?_
      rw [hit, hcast]
      have : max (max (evtTime r e) g) (4 * r.1.ΔAC * k) ≤ 4 * r.1.ΔAC * k + 3 * r.1.ΔAC :=
        max_le (max_le (by rw [het]; exact ht.le) hg) (by linarith)
      linarith)
    (by
      rw [hit, hwk]
      have h1 : ((k + 2 : Nat) : Time) = (k : Time) + 2 := by push_cast; ring
      rw [h1, hcast]
      nlinarith)
    (fun e he hR => hwk ▸ hrs e he hR)
  have hi0 : (0 : Time) ≤ 4 * r.1.ΔAC * (k + 1 : Nat) := by positivity
  exact counts_mono hcnt (ptc_sub_proposalRead v i hi0)

/-- **The proposer's PTC ballots reach the caster.** Every slot-`k` PTC ballot of an honest
proposer's read at its tick `i` at `ts(k+1)` counts for an honest caster `y` at the cut before its
tick `j` at `ts(k+1) + Δ`, after the GST `g` (at most `ts(k+1)`) when the caster restarts only up
to `ts(k)`; so it counts in every state that keeps that cut's pool. -/
theorem livePtc_of_relay (hv : (epbsSystem ep V).Valid r) {g zH : Time}
    (hnet : NetService r g zH) {k : Nat} {v : V} {i : Nat}
    (hi : r.2.events[i]? = some (.tick v (4 * r.1.ΔAC * (k + 1 : Nat))))
    (hvH : r.2.point.HonestAt v (4 * r.1.ΔAC * (k + 1 : Nat))) {y : V} {j : Nat}
    (hj : r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * (k + 1 : Nat) + r.1.ΔAC)))
    (hyH : r.2.point.HonestAt y (4 * r.1.ΔAC * (k + 1 : Nat) + r.1.ΔAC))
    (hzH : 4 * r.1.ΔAC * (k + 1 : Nat) + r.1.ΔAC ≤ zH) (hg : g ≤ 4 * r.1.ΔAC * (k + 1 : Nat))
    (hrs : ∀ e ≤ j, RestartAt r y e → evtTime r e ≤ 4 * r.1.ΔAC * k)
    {A : State (Fintype.card V)} (hpre : (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc) :
    ∀ w t, (w, t) ∈ (proposalRead ep r i v (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac.ptc →
      w.slot = k → A.ptc.counts w := by
  intro w t hw hwk
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨e, hei, hs, het⟩ := pool_ptc_admitted hv (proposalRead_sub_ptc hv hi _ hw)
  have hit : evtTime r i = 4 * r.1.ΔAC * (k + 1 : Nat) := evtTime_of hi
  have hjt : evtTime r j = 4 * r.1.ΔAC * (k + 1 : Nat) + r.1.ΔAC := evtTime_of hj
  have hle : evtTime r e ≤ evtTime r i := evtTime_le_evtTime hv (by omega) hil
  have hve : r.2.point.HonestAt v (evtTime r e) :=
    fun hf => hvH (r.2.point.faultyAt_mono (hit ▸ hle) hf)
  have hcast : ((k + 1 : Nat) : Time) = (k : Time) + 1 := by push_cast; ring
  have hdl := deadline_le (r := r) (y := y) (k := j) (τ := max (evtTime r e) g) (δ := r.1.ΔAC)
    (S := 4 * r.1.ΔAC * k) hrs
  have hk0 : (0 : Time) ≤ 4 * r.1.ΔAC * k := by positivity
  have hcnt := ptc_counts_of_send hv hnet hve hs (y := y) (k := j) (by rw [hjt]; exact hyH)
    (Family.tick_isCall hv hj) (by rw [hjt]; exact hzH)
    (by
      refine hdl.trans ?_
      rw [hjt]
      have : max (max (evtTime r e) g) (4 * r.1.ΔAC * k) ≤ 4 * r.1.ΔAC * (k + 1 : Nat) :=
        max_le (max_le (hle.trans hit.le) hg) (by rw [hcast]; linarith)
      linarith)
    (by
      rw [hjt, hwk]
      have h1 : ((k + 2 : Nat) : Time) = (k : Time) + 2 := by push_cast; ring
      rw [h1, hcast]
      nlinarith)
    (fun e he hR => hwk ▸ hrs e he hR)
  exact counts_mono hcnt fun x hx => hpre hx

/-- **The frozen-PTC premise of `walk_eq_pending_of_proposer_comparisons`**, in its shape: the
caster's pre-cast state `A` (kept into the cut after the cast event `j`) and the proposer's read
`P` at its tick `i` at `ts(k+1)`. -/
theorem frozenPtc_premise (hv : (epbsSystem ep V).Valid r) {g zH : Time}
    (hnet : NetService r g zH) {k : Nat} {y : V} {j : Nat} (hjl : j < r.2.events.length)
    (hy : r.2.point.HonestAt y (evtTime r j)) {A : State (Fintype.card V)}
    (hpost : A.ptc ⊆ (Reads.atCut r y (j + 1)).node.ac.ptc)
    {v : V} {i : Nat} (hi : r.2.events[i]? = some (.tick v (4 * r.1.ΔAC * (k + 1 : Nat))))
    (hvH : r.2.point.HonestAt v (4 * r.1.ΔAC * (k + 1 : Nat)))
    (hzH : 4 * r.1.ΔAC * (k + 1 : Nat) ≤ zH) (hg : g ≤ 4 * r.1.ΔAC * k + 3 * r.1.ΔAC)
    (hrs : ∀ e ≤ i, RestartAt r v e → evtTime r e ≤ 4 * r.1.ΔAC * k) :
    ∀ w t, (w, t) ∈ A.ptc → w.slot = k →
      t < Goldilocks.AC.freeze (params (Reads.atCut r y j)) (k + 1) →
      (eraseState (proposalRead ep r i v (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac).ptc.counts w :=
  fun w t hw hwk ht => frozenPtc_of_relay hv hnet hjl hy hpost hi hvH hzH hg hrs w t hw hwk
    (by rw [freeze_succ] at ht; exact ht)

/-- **The live-PTC premise of `walk_eq_pending_of_proposer_comparisons`**, in its shape, for a
pre-cast state `A` that keeps the caster's PTC pool at the cut before its tick `j` at
`ts(k+1) + Δ` (`walkInput_of_head_cast_ptc`). -/
theorem livePtc_premise (hv : (epbsSystem ep V).Valid r) {g zH : Time}
    (hnet : NetService r g zH) {k : Nat} {v : V} {i : Nat}
    (hi : r.2.events[i]? = some (.tick v (4 * r.1.ΔAC * (k + 1 : Nat))))
    (hvH : r.2.point.HonestAt v (4 * r.1.ΔAC * (k + 1 : Nat))) {y : V} {j : Nat}
    (hj : r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * (k + 1 : Nat) + r.1.ΔAC)))
    (hyH : r.2.point.HonestAt y (4 * r.1.ΔAC * (k + 1 : Nat) + r.1.ΔAC))
    (hzH : 4 * r.1.ΔAC * (k + 1 : Nat) + r.1.ΔAC ≤ zH) (hg : g ≤ 4 * r.1.ΔAC * (k + 1 : Nat))
    (hrs : ∀ e ≤ j, RestartAt r y e → evtTime r e ≤ 4 * r.1.ΔAC * k)
    {A : State (Fintype.card V)} (hpre : (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc) :
    ∀ w t, (w, t) ∈
      (eraseState (proposalRead ep r i v (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac).ptc →
      w.slot = k → A.ptc.counts w :=
  livePtc_of_relay hv hnet hi hvH hj hyH hzH hg hrs hpre

end Run

end Family

end Consensus.EpbsGoldilocks

end
