module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SelectionStableProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StateTrace
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticBase
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SeenCall
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun

/-! # An optimistic selection is carried to later events of the slot

Let the reader select `c` optimistically at entry `q` of its event `j₀`, with `x` below `c`. Up to
a later inbound call of the same slot before its support cutoff, with no restart in between, the
reader keeps the HEAD pool and receipts of the selection's input and holds every lock comparable
with `x`; so a later selection meets the selection's three-quarter support in a good signer and
extends `x`, and when the call's frame holds `x`'s beacon one exists (`reselect_of_select`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- The carried facts before an entry `q` of `y`'s event `j`: the pool and receipts of `U₀`, its
restart time, and, while the store's frame holds `x`'s beacon, every lock on `x`'s line. -/
def CarryInv (r : (epbsSystem ep V).Run) (y : V) (j q : Nat)
    (U₀ : State (Fintype.card V)) (x : Node)
    (A : State (Family.params (Reads.atCut r y j)).n) : Prop :=
  AC.Covers U₀ A ∧ A.restartTime = U₀.restartTime ∧
    ((∃ X ∈ (eraseFrame (fgBeforeCall r y j q).toFrame).tree, X.root = x.root) →
      AC.LocksOn (sp := Family.params (Reads.atCut r y j))
        (eraseFrame (fgBeforeCall r y j q).toFrame) A x)

theorem carryInv_iff {y : V} {j q : Nat} {U₀ : State (Fintype.card V)} {x : Node}
    {A : State (Family.params (Reads.atCut r y j)).n} : CarryInv r y j q U₀ x A ↔
      AC.Covers U₀ A ∧ A.restartTime = U₀.restartTime ∧
      ((∃ X ∈ (eraseFrame (fgBeforeCall r y j q).toFrame).tree, X.root = x.root) →
        AC.LocksOn (sp := Family.params (Reads.atCut r y j))
          (eraseFrame (fgBeforeCall r y j q).toFrame) A x) := Iff.rfl

/-- Every later selection of `y`'s event `j` from entry `p₀` on, read with the locks on `x`'s
line, the pool of `U₀` and only end-of-event ballots, extends `x`. -/
def SelectsAbove (r : (epbsSystem ep V).Run) (y : V) (j p₀ : Nat)
    (U₀ : State (Fintype.card V)) (x : Node) : Prop :=
  ∀ q, p₀ ≤ q → ∀ W : State (Family.params (Reads.atCut r y j)).n, AC.Covers U₀ W →
    (∀ z ∈ W.heads, z ∈ (Reads.atCut r y (j + 1)).node.ac.heads) →
    AC.LocksOn (sp := Family.params (Reads.atCut r y j))
      (eraseFrame (fgBeforeCall r y j q).toFrame) W x →
    (∃ X ∈ (eraseFrame (fgBeforeCall r y j q).toFrame).tree, X.root = x.root) →
    ∀ y', Confirmation.optimisticSelect (Family.params (Reads.atCut r y j))
      (eraseFrame (fgBeforeCall r y j q).toFrame) (evtTime r j)
      (AC.joined (Family.params (Reads.atCut r y j)) W (evtTime r j))
      (AC.veto (Family.params (Reads.atCut r y j)) W
        (eraseFrame (fgBeforeCall r y j q).toFrame) (evtTime r j))
      (W.headView (eraseFrame (fgBeforeCall r y j q).toFrame)
        ((Family.params (Reads.atCut r y j)).slot (evtTime r j)) ⊤) = some y' →
      Extends (eraseFrame (fgBeforeCall r y j q).toFrame) x y'

theorem selectsAbove_iff {y : V} {j p₀ : Nat} {U₀ : State (Fintype.card V)} {x : Node} :
    SelectsAbove r y j p₀ U₀ x ↔
    ∀ q, p₀ ≤ q → ∀ W : State (Family.params (Reads.atCut r y j)).n, AC.Covers U₀ W →
      (∀ z ∈ W.heads, z ∈ (Reads.atCut r y (j + 1)).node.ac.heads) →
      AC.LocksOn (sp := Family.params (Reads.atCut r y j))
        (eraseFrame (fgBeforeCall r y j q).toFrame) W x →
      (∃ X ∈ (eraseFrame (fgBeforeCall r y j q).toFrame).tree, X.root = x.root) →
      ∀ y', Confirmation.optimisticSelect (Family.params (Reads.atCut r y j))
        (eraseFrame (fgBeforeCall r y j q).toFrame) (evtTime r j)
        (AC.joined (Family.params (Reads.atCut r y j)) W (evtTime r j))
        (AC.veto (Family.params (Reads.atCut r y j)) W
          (eraseFrame (fgBeforeCall r y j q).toFrame) (evtTime r j))
        (W.headView (eraseFrame (fgBeforeCall r y j q).toFrame)
          ((Family.params (Reads.atCut r y j)).slot (evtTime r j)) ⊤) = some y' →
        Extends (eraseFrame (fgBeforeCall r y j q).toFrame) x y' := Iff.rfl

/-- **One AC entry keeps the locks on `x`'s line** when its selections extend `x`; so does every
emission's received state. -/
theorem entry_step_locks (hv : (epbsSystem ep V).Valid r) {y : V} {j p₀ q : Nat}
    {U₀ : State (Fintype.card V)} {x : Node} (hpq : p₀ ≤ q)
    {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : (eventLog r y j)[q]? = some e) (hc : e.cut = .ac ℓ) (hnr : ℓ.call ≠ .restart)
    (ht : evtTime r j < (Family.params (Reads.atCut r y j)).ts
      ((Family.params (Reads.atCut r y j)).slot (evtTime r j)) +
        2 * (Family.params (Reads.atCut r y j)).Δ)
    (hcore : SelectsAbove r y j p₀ U₀ x) (hcov : AC.Covers U₀ e.acPre)
    (hG : ∃ X ∈ (eraseFrame (fgBeforeCall r y j q).toFrame).tree, X.root = x.root)
    (hL : AC.LocksOn (sp := Family.params (Reads.atCut r y j))
      (eraseFrame (fgBeforeCall r y j q).toFrame) e.acPre x) :
    AC.LocksOn (sp := Family.params (Reads.atCut r y j))
        (eraseFrame (fgBeforeCall r y j q).toFrame) e.acPost x ∧
      ∀ h ∈ ℓ.emits, AC.LocksOn (sp := Family.params (Reads.atCut r y j))
        (eraseFrame (fgBeforeCall r y j q).toFrame)
        (AC.receive (Family.params (Reads.atCut r y j)) h.readPoint (evtTime r j) h.msg) x := by
  obtain ⟨self, hst⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hc
  rw [acCall_frame_eq_replay he hc] at hst
  have sc := AC.step_covers (A := e.acPre) (Ψ := (fgBeforeCall r y j q).toFrame) self ht
    ℓ.call hnr
  rw [hst] at sc
  have hcut := entry_heads_cut hv y (List.mem_of_getElem? he)
  obtain ⟨-, hb, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))
  have hbq : BoundTree (fgBeforeCall r y j q).tree :=
    boundTree_iff.mpr fun C hC P hP hp => boundTree_iff.mp hb C
      ((fgBeforeCall_tree_bounds y j q).2 hC) P ((fgBeforeCall_tree_bounds y j q).2 hP) hp
  have key := AC.locksOn_step (Ψ := (fgBeforeCall r y j q).toFrame)
    (AC.erase_injOn (reachable_fgBeforeCall y j q)) self ht ℓ.call (AC.erase_anchored hbq x hG)
    hL (fun U' hU' hL' y' hy => by
      have hc2 := sc.2.1 U' (AC.inboundInput_iff.mpr hU')
      exact hcore q hpq U' (hcov.trans hc2.1) (fun z hz => hcut z ((AC.covers_iff.mp hc2.2).1 z hz))
        hL' hG y' hy)
    (fun h hh b hb hL' y' hy => by
      rw [hst] at hh
      have hc2 := sc.2.2 h hh
      exact hcore q hpq _ (hcov.trans hc2.2.2.2.1)
        (fun z hz => hcut z ((AC.covers_iff.mp hc2.2.2.2.2).1 z hz)) hL' hG y' hy)
  rw [hst] at key
  exact key

/-- **The carried facts through one event.** From a start at entry `p₀` (the event's start when
`p₀ = 0`, else the previous entry's result), the carried facts hold before every later entry and
at the end of the event, when the event has no restart call, its time is before the support
cutoff, its selections from `p₀` on extend `x`, and `x`'s beacon is held from `p₀` on. -/
theorem event_carry (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {y : V} {j p₀ : Nat}
    {U₀ : State (Fintype.card V)} {x : Node} (hhon : r.2.point.HonestAt y (evtTime r j))
    (ht : evtTime r j < (Family.params (Reads.atCut r y j)).ts
      ((Family.params (Reads.atCut r y j)).slot (evtTime r j)) +
        2 * (Family.params (Reads.atCut r y j)).Δ)
    (hnr : ∀ e ∈ eventLog r y j, ∀ ℓ, e.cut = .ac ℓ → ℓ.call ≠ .restart)
    (hX : ∃ X₀ ∈ (fgBeforeCall r y j p₀).tree, X₀.root = x.root)
    (hcore : SelectsAbove r y j p₀ U₀ x)
    (h0 : p₀ = 0 → CarryInv r y j 0 U₀ x (Reads.atCut r y j).node.ac)
    (hstart : ∀ e, 0 < p₀ → (eventLog r y j)[p₀ - 1]? = some e →
      CarryInv r y j p₀ U₀ x e.acPost) :
    (∀ q e, p₀ ≤ q → (eventLog r y j)[q]? = some e → CarryInv r y j q U₀ x e.acPre) ∧
      (p₀ ≤ (eventLog r y j).length →
        CarryInv r y j (eventLog r y j).length U₀ x (Reads.atCut r y (j + 1)).node.ac) := by
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  -- the frame of a later store holds `x`'s beacon only if the earlier one does
  have hGback : ∀ {q : Nat}, p₀ ≤ q →
      (∃ X ∈ (eraseFrame (fgBeforeCall r y j (q + 1)).toFrame).tree, X.root = x.root) →
      ∃ X ∈ (eraseFrame (fgBeforeCall r y j q).toFrame).tree, X.root = x.root := by
    intro q hpq ⟨X', hX', hX'r⟩
    obtain ⟨X₀, hX₀, hX₀r⟩ := hX
    obtain ⟨hs, hF⟩ := fgBeforeCall_mono (r := r) y j (Nat.le_succ q)
    exact ⟨X', erase_frame_back (reachable_fgBeforeCall y j q)
      (reachable_fgBeforeCall y j (q + 1)) hs hF
      ⟨X₀, (fgBeforeCall_mono (r := r) y j hpq).1 hX₀, hX₀r⟩ hX' hX'r, hX'r⟩
  have transport : ∀ {q : Nat} {e : LogEntry (Family.params (Reads.atCut r y j))},
      (eventLog r y j)[q]? = some e →
      AC.LocksOn (sp := Family.params (Reads.atCut r y j))
        (eraseFrame (fgBeforeCall r y j q).toFrame) e.acPost x →
      (∃ X ∈ (eraseFrame (fgBeforeCall r y j (q + 1)).toFrame).tree, X.root = x.root) →
      AC.LocksOn (sp := Family.params (Reads.atCut r y j))
        (eraseFrame (fgBeforeCall r y j (q + 1)).toFrame) e.acPost x := by
    intro q e he' hL hG'
    have hal := lt_length_of_mem_eventLog (List.mem_of_getElem? he')
    obtain ⟨hs, hF⟩ := fgBeforeCall_mono (r := r) y j (Nat.le_succ q)
    exact locksOn_later hinj (reachable_fgBeforeCall y j q) (reachable_fgBeforeCall y j (q + 1))
      hs hF (fgBeforeCall_honestBlocks hv hal hhon) (entry_post_held hv y j he') hG' hL
  have hfold := eventLog_ac_forward (r := r) (y := y) (j := j)
    (P := fun q A => p₀ ≤ q → CarryInv r y j q U₀ x A) ?_ (fun h => h0 (Nat.le_zero.mp h)) ?_
  · exact ⟨fun q e hq he' => hfold.2 q e he' hq, fun h => hfold.1 h⟩
  · intro q A B hl _ hb hh hen hrt h hq
    obtain ⟨hc1, hc2, hc3⟩ := h hq
    refine ⟨AC.covers_iff.mpr ⟨fun z hz => hh ▸ (AC.covers_iff.mp hc1).1 z hz, fun z hz => ?_⟩,
      hrt ▸ hc2, fun hG => (hc3 hG).of_locks hl.symm⟩
    exact (targetStamp_congr hb hen z).symm.trans_lt ((AC.covers_iff.mp hc1).2 z hz)
  · intro q e he' hpre hle
    by_cases hq : p₀ ≤ q
    · obtain ⟨hcov, hrt, hL⟩ := hpre hq
      have hem := List.mem_of_getElem? he'
      cases hc' : e.cut with
      | fg f =>
        obtain ⟨hl, hh, hb', hen, hrt'⟩ := eventLog_fg_fields hem hc'
        refine ⟨AC.covers_iff.mpr ⟨fun z hz => hh ▸ (AC.covers_iff.mp hcov).1 z hz,
          fun z hz => ?_⟩, hrt'.trans hrt, fun hG' => transport he'
            ((hL (hGback hq hG')).of_locks hl) hG'⟩
        exact (targetStamp_congr hb' hen z).trans_lt ((AC.covers_iff.mp hcov).2 z hz)
      | ac ℓ' =>
        have hnr' := hnr e hem ℓ' hc'
        obtain ⟨self, hst⟩ := eventLog_ac_step r hv hem hc'
        rw [acCall_frame_eq_replay he' hc'] at hst
        have sc := AC.step_covers (A := e.acPre) (Ψ := (fgBeforeCall r y j q).toFrame) self ht
          ℓ'.call hnr'
        rw [hst] at sc
        have hrs := AC.step_restartTime self e.acPre (fgBeforeCall r y j q).toFrame (evtTime r j)
          ℓ'.call hnr'
        rw [hst] at hrs
        refine ⟨hcov.trans sc.1, hrs.trans hrt, fun hG' => transport he' ?_ hG'⟩
        exact (entry_step_locks hv hq he' hc' hnr' ht hcore hcov (hGback hq hG')
          (hL (hGback hq hG'))).1
    · have hq' : q + 1 = p₀ := by omega
      subst hq'
      exact hstart e (Nat.succ_pos q) (by simpa using he')

/-- The carried facts at the end of an event are those at the start of the next. -/
theorem carryInv_next {y : V} {j : Nat} {U₀ : State (Fintype.card V)} {x : Node}
    {A : State (Family.params (Reads.atCut r y j)).n}
    (h : CarryInv r y j (eventLog r y j).length U₀ x A) : CarryInv r y (j + 1) 0 U₀ x A := by
  have he : fgBeforeCall r y (j + 1) 0 = fgBeforeCall r y j (eventLog r y j).length :=
    (CallReplayFull y j).symm
  rw [carryInv_iff, he]
  exact h

/-- An event of `y` that is not a restart logs no restart call. -/
theorem eventLog_nores_of {y : V} {j : Nat}
    (hno : ∀ t, r.2.events[j]? ≠ some (.restart y t)) (hv : (epbsSystem ep V).Valid r) :
    ∀ e ∈ eventLog r y j, ∀ ℓ, e.cut = .ac ℓ → ℓ.call ≠ .restart := by
  intro e hem
  have other : (∀ ev, r.2.events[j]? = some ev → ev.node ≠ y) → False := fun h => by
    obtain ⟨-, h2⟩ := Family.atCut_succ_other (r := r) y (i := j) h
    rw [h2] at hem
    cases hem
  cases hev : r.2.events[j]? with
  | none => exact (other fun ev h => by simp [hev] at h).elim
  | some ev =>
    have hal : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
    have ht0 : 0 ≤ ev.time := by
      have := (hv.in_horizon _ (List.getElem_mem hal)).1
      rwa [(List.getElem?_eq_some_iff.mp hev).2] at this
    by_cases hn : ev.node = y
    · cases ev with
      | tick w t =>
        have hn' : w = y := hn
        subst hn'
        exact (Family.HeadFrame.event w ht0 (Or.inl hev)).nores e hem
      | deliver w o t =>
        have hn' : w = y := hn
        subst hn'
        exact (Family.HeadFrame.event w ht0 (Or.inr ⟨o, hev⟩)).nores e hem
      | restart w t =>
        have hn' : w = y := hn
        subst hn'
        exact (hno t hev).elim
    · exact (other fun ev' h => by rw [hev] at h; cases h; exact hn).elim

/-- A node's store only grows across cuts. -/
theorem atCut_tree_mono (y : V) {j j' : Nat} (h : j ≤ j') :
    (Reads.atCut r y j).node.fg.tree ⊆ (Reads.atCut r y j').node.fg.tree := by
  induction j', h using Nat.le_induction with
  | base => exact fun _ h => h
  | succ j' _ ih => exact ih.trans (store_grows_atCut_succ y)

private theorem params_slot_mono {p : Model.Public} (L : Family.Local ep p) {t u : Time}
    (h : t ≤ u) : (Family.params L).slot t ≤ (Family.params L).slot u := by
  change (Family.params L).toParams.slotOf t ≤ (Family.params L).toParams.slotOf u
  unfold Goldilocks.Params.slotOf
  exact Nat.findGreatest_mono (fun _ hs => hs.trans h) (Int.toNat_le_toNat h)

private theorem inboundInput_restartTime {sp : Goldilocks.AC.ACParams} {A U : State sp.n}
    {t : Time} {c : (epbsAC sp).Call} (h : AC.InboundInput A t c U) :
    U.restartTime = A.restartTime := by
  rcases AC.inboundInput_iff.mp h with ⟨m, -, rfl⟩ | ⟨B, -, rfl⟩
  · exact AC.receive_restartTime _ m
  · split <;> rfl

open Classical in
/-- **A later inbound call of the slot selects again above `x`.** Let `y`'s entry `q` of event
`j₀` select `c` optimistically from its input `U₀`, with `x` below `c` in the frame. At an AC
entry `p` of a later event `j` (or a later entry of `j₀`) of the same slot, before the slot's
support cutoff, with no restart of `y` in between, whose frame holds `x`'s beacon, every
optimistic input selects only above `x`, and selects, when `y` is honest at `j` and fewer than half
of the slot's seats are faulty at a time `d` after `j`. -/
theorem reselect_of_select (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {y : V} {j₀ q : Nat}
    {e₀ : LogEntry (Family.params (Reads.atCut r y j₀))}
    {ℓ₀ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j₀)))} {c x : Node}
    {U₀ : State (Family.params (Reads.atCut r y j₀)).n}
    (he₀ : (eventLog r y j₀)[q]? = some e₀) (hc₀ : e₀.cut = .ac ℓ₀)
    (hU₀ : OptimisticInput e₀ ℓ₀ (evtTime r j₀) U₀)
    (hsel₀ : Confirmation.optimisticSelect (Family.params (Reads.atCut r y j₀))
      (eraseFrame ℓ₀.frame) (evtTime r j₀)
      (AC.joined (Family.params (Reads.atCut r y j₀)) U₀ (evtTime r j₀))
      (AC.veto (Family.params (Reads.atCut r y j₀)) U₀ (eraseFrame ℓ₀.frame) (evtTime r j₀))
      (U₀.headView (eraseFrame ℓ₀.frame)
        ((Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀)) ⊤) = some c)
    (hxc : Extends (eraseFrame ℓ₀.frame) x c)
    {j p : Nat} {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (hj : j₀ ≤ j) (hqp : j = j₀ → q < p)
    (he : (eventLog r y j)[p]? = some e) (hc : e.cut = .ac ℓ)
    (hy : r.2.point.HonestAt y (evtTime r j))
    (hslot : (Family.params (Reads.atCut r y j)).slot (evtTime r j) =
      (Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀))
    (htime : evtTime r j < (Family.params (Reads.atCut r y j)).ts
      ((Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀)) +
        2 * (Family.params (Reads.atCut r y j)).Δ)
    (hnores : ∀ j', j₀ < j' → j' ≤ j → ∀ t, r.2.events[j']? ≠ some (.restart y t))
    (hG : ∃ X ∈ (eraseFrame ℓ.frame).tree, X.root = x.root)
    {d : Time} (hd : evtTime r j ≤ d)
    (hHalf : 2 * ((r.2.sel (.c1 ((Family.params (Reads.atCut r y j₀)).slot
      (evtTime r j₀)))).filter fun k => ¬ r.2.point.HonestAt (r.2.key k) d).card <
        min (Fintype.card V) ep.headSeats) :
    ∀ W, OptimisticInput e ℓ (evtTime r j) W →
      (∀ y', Confirmation.optimisticSelect (Family.params (Reads.atCut r y j))
        (eraseFrame ℓ.frame) (evtTime r j)
        (AC.joined (Family.params (Reads.atCut r y j)) W (evtTime r j))
        (AC.veto (Family.params (Reads.atCut r y j)) W (eraseFrame ℓ.frame) (evtTime r j))
        (W.headView (eraseFrame ℓ.frame)
          ((Family.params (Reads.atCut r y j)).slot (evtTime r j)) ⊤) = some y' →
        Extends (eraseFrame ℓ.frame) x y') ∧
      ∃ y', Confirmation.optimisticSelect (Family.params (Reads.atCut r y j))
        (eraseFrame ℓ.frame) (evtTime r j)
        (AC.joined (Family.params (Reads.atCut r y j)) W (evtTime r j))
        (AC.veto (Family.params (Reads.atCut r y j)) W (eraseFrame ℓ.frame) (evtTime r j))
        (W.headView (eraseFrame ℓ.frame)
          ((Family.params (Reads.atCut r y j)).slot (evtTime r j)) ⊤) = some y' ∧
        Extends (eraseFrame ℓ.frame) x y' := by
  classical
  have hem₀ := List.mem_of_getElem? he₀
  have hem := List.mem_of_getElem? he
  have hal : j < r.2.events.length := lt_length_of_mem_eventLog hem
  have hal₀ : j₀ < r.2.events.length := lt_of_le_of_lt hj hal
  have htle : ∀ {j'}, j' ≤ j → evtTime r j' ≤ evtTime r j := fun h =>
    cutTime_le hv (Nat.succ_le_succ h) hal
  have hhon : ∀ {j'}, j' ≤ j → r.2.point.HonestAt y (evtTime r j') := fun h =>
    honestAt_of_le (htle h) hy
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  -- the gate of the selection
  have hgate₀ : AC.joined (Family.params (Reads.atCut r y j₀)) U₀ (evtTime r j₀) ∧
      0 < (Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀) ∧
      evtTime r j₀ < (Family.params (Reads.atCut r y j₀)).ts
        ((Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀)) +
        2 * (Family.params (Reads.atCut r y j₀)).Δ := by
    unfold Confirmation.optimisticSelect at hsel₀
    dsimp only at hsel₀
    split at hsel₀
    · assumption
    · cases hsel₀
  -- every event in between is of the selection's slot and before the cutoff
  have hslot' : ∀ {j'}, j₀ ≤ j' → j' ≤ j →
      (Family.params (Reads.atCut r y j')).slot (evtTime r j') =
        (Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀) := by
    intro j' h₁ h₂
    have a := params_slot_mono (Reads.atCut r y j₀)
      (cutTime_le hv (Nat.succ_le_succ h₁) (lt_of_le_of_lt h₂ hal))
    have b := params_slot_mono (Reads.atCut r y j₀) (htle h₂)
    change _ ≤ (Family.params (Reads.atCut r y j')).slot (evtTime r j') at a
    change (Family.params (Reads.atCut r y j')).slot (evtTime r j') ≤ _ at b
    rw [hslot] at b
    exact le_antisymm b a
  have ht' : ∀ {j'}, j₀ ≤ j' → j' ≤ j →
      evtTime r j' < (Family.params (Reads.atCut r y j')).ts
        ((Family.params (Reads.atCut r y j')).slot (evtTime r j')) +
        2 * (Family.params (Reads.atCut r y j')).Δ := by
    intro j' h₁ h₂
    rw [hslot' h₁ h₂]
    exact lt_of_le_of_lt (htle h₂) htime
  obtain ⟨self₀, hst₀⟩ := eventLog_ac_step r hv hem₀ hc₀
  have hcall₀ : ℓ₀.call ≠ .restart := by
    intro h
    rcases hU₀ with ⟨h₁, hh₁, -⟩ | ⟨m, hm, -⟩ | ⟨B, hB, -⟩
    · rw [h] at hst₀
      have : ℓ₀.emits = [] := (congrArg Prod.snd hst₀).symm
      rw [this] at hh₁
      cases hh₁
    · rw [h] at hm; cases hm
    · rw [h] at hB; cases hB
  have hnores₀ := eventLog_nores hv he₀ hc₀ hcall₀
  have hΦ₀ := acCall_frame_eq_replay he₀ hc₀
  rw [hΦ₀] at hsel₀ hxc hst₀
  have hq₀ := Confirmation.actual_quorum_of_optimisticSelect hsel₀ hxc
  have hxp := AC.rooted_of_extends hxc (AC.select_rooted hsel₀)
  obtain ⟨_, ⟨X₀, ⟨hX₀, hFX₀⟩, rfl⟩, hX₀r⟩ := hxp
  -- the selection's store is below every later store
  have hst : ∀ {j' q'}, j₀ ≤ j' → (j' = j₀ → q ≤ q') →
      (fgBeforeCall r y j₀ q).tree ⊆ (fgBeforeCall r y j' q').tree := by
    intro j' q' h₁ h₂
    rcases h₁.lt_or_eq with h | rfl
    · exact ((fgBeforeCall_tree_bounds y j₀ q).2.trans (atCut_tree_mono y h)).trans
        (fgBeforeCall_tree_bounds y j' q').1
    · exact (fgBeforeCall_mono (r := r) y j₀ (h₂ rfl)).1
  -- the selection core at every later call
  have coreAt : ∀ {j'}, j₀ ≤ j' → j' ≤ j → ∀ {q'}, (j' = j₀ → q ≤ q') →
      ∀ W : State (Family.params (Reads.atCut r y j')).n, AC.Covers U₀ W →
      (∀ z ∈ W.heads, z ∈ (Reads.atCut r y (j' + 1)).node.ac.heads) →
      AC.LocksOn (sp := Family.params (Reads.atCut r y j'))
        (eraseFrame (fgBeforeCall r y j' q').toFrame) W x →
      (∃ X ∈ (eraseFrame (fgBeforeCall r y j' q').toFrame).tree, X.root = x.root) →
      let sp := Family.params (Reads.atCut r y j')
      let t := evtTime r j'
      let Φ := eraseFrame (fgBeforeCall r y j' q').toFrame
      (∀ y', Confirmation.optimisticSelect sp Φ t (AC.joined sp W t) (AC.veto sp W Φ t)
        (W.headView Φ (sp.slot t) ⊤) = some y' → Extends Φ x y') ∧
      (AC.joined sp W t ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ →
        ∃ y', Confirmation.optimisticSelect sp Φ t (AC.joined sp W t) (AC.veto sp W Φ t)
          (W.headView Φ (sp.slot t) ⊤) = some y' ∧ Extends Φ x y') := by
    intro j' h₁ h₂ q' h₃ W hcov hW hL hG'
    have hal' : j' < r.2.events.length := lt_of_le_of_lt h₂ hal
    obtain ⟨-, hb, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j' + 1))
    obtain ⟨X, hX, hXr⟩ := hG'
    have hq₀' := hq₀
    have hHalf' := hHalf
    rw [← hslot' h₁ h₂] at hq₀' hHalf'
    exact select_core_store hv hnc hal' (st₀ := fgBeforeCall r y j₀ q)
      (st := fgBeforeCall r y j' q') (reachable_fgBeforeCall y j₀ q)
      (reachable_fgBeforeCall y j' q') (fgBeforeCall_honestBlocks hv hal₀ (hhon hj))
      (fgBeforeCall_honestBlocks hv hal' (hhon h₂)) (hst h₁ h₃)
      (boundTree_iff.mpr fun C hC P hP hp => boundTree_iff.mp hb C
        ((fgBeforeCall_tree_bounds y j' q').2 hC) P ((fgBeforeCall_tree_bounds y j' q').2 hP) hp)
      hq₀' ⟨_, ⟨X₀, ⟨hX₀, hFX₀⟩, rfl⟩, hX₀r⟩
      (fun z hz => hW z ((AC.covers_iff.mp hcov).1 z hz)) ((htle h₂).trans hd) hHalf' hcov hW hL
      ⟨X, hX, erase_frame_anc hX, hXr⟩
  have oracle : ∀ {j'}, j₀ ≤ j' → j' ≤ j → ∀ {p₀}, (j' = j₀ → q ≤ p₀) →
      SelectsAbove r y j' p₀ U₀ x := by
    intro j' h₁ h₂ p₀ h₃
    exact selectsAbove_iff.mpr fun q' hq' W hcov hW hL hG' =>
      (coreAt h₁ h₂ (fun h => (h₃ h).trans hq') W hcov hW hL hG').1
  have hcut := entry_heads_cut hv y hem₀
  -- the selection's own entry puts every lock on the line
  have sc₀ := AC.step_covers (A := e₀.acPre) (Ψ := (fgBeforeCall r y j₀ q).toFrame) self₀
    hgate₀.2.2 ℓ₀.call hcall₀
  rw [hst₀] at sc₀
  have hrp := reachable_fgBeforeCall (r := r) y j₀ q
  obtain ⟨-, hb₁, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j₀ + 1))
  have hbp : BoundTree (fgBeforeCall r y j₀ q).tree :=
    boundTree_iff.mpr fun C hC P hP hp => boundTree_iff.mp hb₁ C
      ((fgBeforeCall_tree_bounds y j₀ q).2 hC) P ((fgBeforeCall_tree_bounds y j₀ q).2 hP) hp
  have hxq : ∃ X ∈ (eraseFrame (fgBeforeCall r y j₀ q).toFrame).tree, X.root = x.root :=
    ⟨_, ⟨X₀, ⟨hX₀, hFX₀⟩, rfl⟩, hX₀r⟩
  have hTreeP := AC.erase_finite hrp
  have hRootP := AC.erase_injOn hrp
  have hFxP := AC.erase_anchored hbp x hxq
  have inputs := AC.step_inputs_chain (A := e₀.acPre) (Ψ := (fgBeforeCall r y j₀ q).toFrame)
    hTreeP hRootP (AC.erase_anchored hbp) (entry_lockChain hv y j₀ q e₀ he₀).2 self₀ hgate₀.2.2
    ℓ₀.call
  rw [hst₀] at inputs
  have hUchain : AC.LockChain (eraseFrame (fgBeforeCall r y j₀ q).toFrame) U₀ := by
    rcases hU₀ with ⟨h₁, hh₁, -, -, rfl⟩ | hin
    · exact inputs.2 h₁ hh₁
    · exact inputs.1 U₀ (AC.inboundInput_iff.mpr hin)
  have hLopt := AC.locksOn_optimistic_select hTreeP hRootP hUchain hsel₀ hxc
  have hcore₀ := oracle le_rfl hj (p₀ := q) (fun _ => le_rfl)
  have hbase : AC.Covers U₀ e₀.acPost ∧ e₀.acPost.restartTime = U₀.restartTime ∧
      AC.LocksOn (sp := Family.params (Reads.atCut r y j₀))
        (eraseFrame (fgBeforeCall r y j₀ q).toFrame) e₀.acPost x := by
    have hrs := AC.step_restartTime self₀ e₀.acPre (fgBeforeCall r y j₀ q).toFrame
      (evtTime r j₀) ℓ₀.call hcall₀
    rw [hst₀] at hrs
    have inb : AC.tryHead _ (AC.optimistic _ U₀ (eraseFrame (fgBeforeCall r y j₀ q).toFrame)
        (evtTime r j₀)) (eraseFrame (fgBeforeCall r y j₀ q).toFrame) (evtTime r j₀) self₀ =
        (e₀.acPost, ℓ₀.emits) →
        AC.LocksOn (sp := Family.params (Reads.atCut r y j₀))
          (eraseFrame (fgBeforeCall r y j₀ q).toFrame) e₀.acPost x := by
      intro hT
      have hemits : ∀ h ∈ (AC.tryHead _ (AC.optimistic _ U₀
          (eraseFrame (fgBeforeCall r y j₀ q).toFrame) (evtTime r j₀))
          (eraseFrame (fgBeforeCall r y j₀ q).toFrame) (evtTime r j₀) self₀).2, h ∈ ℓ₀.emits := by
        rw [hT]; exact fun h hh => hh
      have lt := AC.locksOn_tryHead hRootP self₀ hFxP hLopt fun h hh b hb hL' y' hy' =>
        hcore₀ q le_rfl _
          ((AC.covers_optimistic U₀).1.trans (AC.tryHead_emit_facts self₀ hh).2.2.2.1)
          (fun z hz => hcut z ((AC.covers_iff.mp (sc₀.2.2 h (hemits h hh)).2.2.2.2).1 z hz))
          hL' hxq y' hy'
      exact cast (congrArg (fun z => AC.LocksOn (eraseFrame (fgBeforeCall r y j₀ q).toFrame) z x)
        (congrArg Prod.fst hT)) lt.1
    rcases hU₀ with ⟨h₀, hh₀, -, -, rfl⟩ | ⟨m, hm, hUe⟩ | ⟨B, hB, hUe⟩
    · have he1 := AC.step_head_emit (A := e₀.acPre) (Ψ := (fgBeforeCall r y j₀ q).toFrame) self₀
        hgate₀.2.2 ℓ₀.call
      rw [hst₀] at he1
      dsimp only at he1
      refine ⟨(sc₀.2.2 h₀ hh₀).2.2.2.2, ?_, (he1 h₀ hh₀) ▸ hLopt⟩
      rw [he1 h₀ hh₀, AC.optimistic_restartTime]
    · have hin : AC.InboundInput e₀.acPre (evtTime r j₀) ℓ₀.call U₀ :=
        AC.inboundInput_iff.mpr (Or.inl ⟨m, hm, hUe⟩)
      refine ⟨(sc₀.2.1 U₀ hin).2, hrs.trans (inboundInput_restartTime hin).symm, inb ?_⟩
      rw [hm] at hst₀
      rw [hUe]
      exact hst₀
    · have hin : AC.InboundInput e₀.acPre (evtTime r j₀) ℓ₀.call U₀ :=
        AC.inboundInput_iff.mpr (Or.inr ⟨B, hB, hUe⟩)
      refine ⟨(sc₀.2.1 U₀ hin).2, hrs.trans (inboundInput_restartTime hin).symm, inb ?_⟩
      rw [hB] at hst₀
      rw [hUe]
      exact hst₀
  -- carried to the next entry, through the selection's event and the later events
  have hlen₀ : q < (eventLog r y j₀).length := (List.getElem?_eq_some_iff.mp he₀).1
  have hstart₀ : CarryInv r y j₀ (q + 1) U₀ x e₀.acPost := by
    refine ⟨hbase.1, hbase.2.1, fun hG' => ?_⟩
    obtain ⟨hs, hF⟩ := fgBeforeCall_mono (r := r) y j₀ (Nat.le_succ q)
    exact locksOn_later hinj hrp (reachable_fgBeforeCall y j₀ (q + 1)) hs hF
      (fgBeforeCall_honestBlocks hv hal₀ (hhon hj)) (entry_post_held hv y j₀ he₀) hG' hbase.2.2
  have hc0 := event_carry hv hnc (p₀ := q + 1) (hhon hj) (ht' le_rfl hj) hnores₀
    ⟨X₀, (fgBeforeCall_mono (r := r) y j₀ (Nat.le_succ q)).1 hX₀, hX₀r⟩
    (oracle le_rfl hj (fun _ => Nat.le_succ q)) (fun h => absurd h (Nat.succ_ne_zero q))
    (fun e' _ he' => by
      rw [Nat.add_sub_cancel] at he'
      rw [he₀] at he'
      cases he'
      exact hstart₀)
  have hcuts : ∀ j', j₀ + 1 ≤ j' → j' ≤ j →
      CarryInv r y j' 0 U₀ x (Reads.atCut r y j').node.ac := by
    intro j' h₁
    induction j', h₁ using Nat.le_induction with
    | base => exact fun _ => carryInv_next (hc0.2 hlen₀)
    | succ j' hj' ih =>
      intro h₂
      have hal' : j' < r.2.events.length := by omega
      exact carryInv_next ((event_carry hv hnc (p₀ := 0) (hhon (by omega))
        (ht' (by omega) (by omega)) (eventLog_nores_of (hnores j' (by omega) (by omega)) hv)
        ⟨X₀, (hst (q' := 0) (by omega) (fun h => by omega)) hX₀, hX₀r⟩
        (oracle (by omega) (by omega) (fun h => by omega)) (fun _ => ih (by omega))
        (fun _ h => absurd h (Nat.lt_irrefl 0))).2 (Nat.zero_le _))
  have hpre : CarryInv r y j p U₀ x e.acPre := by
    rcases hj.lt_or_eq with hlt | rfl
    · exact (event_carry hv hnc (p₀ := 0) hy (ht' hj le_rfl)
        (eventLog_nores_of (hnores j hlt le_rfl) hv)
        ⟨X₀, (hst (q' := 0) hj (fun h => by omega)) hX₀, hX₀r⟩
        (oracle hj le_rfl (fun h => by omega)) (fun _ => hcuts j hlt le_rfl)
        (fun _ h => absurd h (Nat.lt_irrefl 0))).1 p e (Nat.zero_le _) he
    · exact hc0.1 p e (hqp rfl) he
  -- the target call
  obtain ⟨hcov, hrt, hL⟩ := hpre
  obtain ⟨self, hst⟩ := eventLog_ac_step r hv hem hc
  have hΦ := acCall_frame_eq_replay he hc
  rw [hΦ] at hst hG ⊢
  have hnr : ℓ.call ≠ .restart := by
    rcases hj.lt_or_eq with hlt | rfl
    · exact eventLog_nores_of (hnores j hlt le_rfl) hv e hem ℓ hc
    · exact hnores₀ e hem ℓ hc
  have sc := AC.step_covers (A := e.acPre) (Ψ := (fgBeforeCall r y j p).toFrame) self
    (ht' hj le_rfl) ℓ.call hnr
  rw [hst] at sc
  have hcutj := entry_heads_cut hv y hem
  have hqp' : j = j₀ → q ≤ p := fun h => (hqp h).le
  have joinW : ∀ W : State (Family.params (Reads.atCut r y j)).n,
      W.restartTime = U₀.restartTime →
      AC.joined (Family.params (Reads.atCut r y j)) W (evtTime r j) := by
    intro W hW
    have h := hgate₀.1
    unfold AC.joined at h ⊢
    rw [hW, hslot]
    exact h
  have gate : ∀ W : State (Family.params (Reads.atCut r y j)).n,
      AC.joined (Family.params (Reads.atCut r y j)) W (evtTime r j) →
      AC.joined (Family.params (Reads.atCut r y j)) W (evtTime r j) ∧
        0 < (Family.params (Reads.atCut r y j)).slot (evtTime r j) ∧
        evtTime r j < (Family.params (Reads.atCut r y j)).ts
          ((Family.params (Reads.atCut r y j)).slot (evtTime r j)) +
          2 * (Family.params (Reads.atCut r y j)).Δ :=
    fun W hW => ⟨hW, hslot ▸ hgate₀.2.1, ht' hj le_rfl⟩
  intro W hW
  rcases hW with ⟨h₁, hh₁, b, hb, rfl⟩ | hin
  · have hc2 := sc.2.2 h₁ hh₁
    have hLW := (entry_step_locks hv (p₀ := p) le_rfl he hc hnr (ht' hj le_rfl)
      (oracle hj le_rfl hqp') hcov hG (hL hG)).2 h₁ hh₁
    have key := coreAt hj le_rfl hqp' _ (hcov.trans hc2.2.2.2.1)
      (fun z hz => hcutj z ((AC.covers_iff.mp hc2.2.2.2.2).1 z hz)) hLW hG
    exact ⟨key.1, key.2 (gate _ hc2.2.2.1)⟩
  · have hin' : AC.InboundInput e.acPre (evtTime r j) ℓ.call W := AC.inboundInput_iff.mpr hin
    have hc2 := sc.2.1 W hin'
    have key := coreAt hj le_rfl hqp' W (hcov.trans hc2.1)
      (fun z hz => hcutj z ((AC.covers_iff.mp hc2.2).1 z hz))
      ((hL hG).of_locks (AC.inboundInput_locks hin')) hG
    exact ⟨key.1, key.2 (gate _ (joinW W ((inboundInput_restartTime hin').trans hrt)))⟩

end Consensus.EpbsGoldilocks

end
