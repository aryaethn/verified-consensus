module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.WalkViews
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Carry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

/-! # Slow-lock provenance and the first successor

The regular read counts a seat only if it holds a single ballot from that seat. If the
successor view's held names relay back to the reader (as themselves or equivocations),
that seat cannot equivocate in the successor view either. This matters because a wildcard
scores for the competing branch too: preserving just the score for the majority branch
does not suffice. -/

public section

namespace Consensus.EpbsGoldilocks

open Classical in
/-- A regular call either retains an old slow lock through `live`, or writes one whose
target is below each successful saved result in the open confirmation window. -/
theorem AC.slow_regular_saved {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {s : Nat} {l : Lock}
    (hl : l ∈ (regular sp A Φ t s).locks) (hf : l.fast = false) :
    l ∈ A.locks ∨ l ∈ live sp A Φ t ∨ l.slot = s ∧ l.expiry = s + sp.k ∧
      ∀ j : Int, (s : Int) - sp.k < j → j < s →
        ∃ w, A.saved j = some w ∧ Extends Φ l.target w := by
  unfold regular at hl
  dsimp only at hl
  split at hl
  · exact Or.inl hl
  rcases List.mem_append.mp hl with hl | hl
  · rcases List.mem_append.mp hl with hl | hl
    · simp only [Option.mem_toList, Option.map_eq_some_iff] at hl
      obtain ⟨_, _, rfl⟩ := hl
      cases hf
    · simp only [Option.mem_toList, Option.map_eq_some_iff] at hl
      obtain ⟨y, hy, rfl⟩ := hl
      refine Or.inr (Or.inr ⟨rfl, rfl, fun j h₁ h₂ => ?_⟩)
      have h := (Confirmation.deepest_spec hy).1.2 j h₁ h₂
      rw [Function.update_of_ne (ne_of_lt h₂)] at h
      exact h
  · exact Or.inr (Or.inl hl)

open Classical in
/-- A regular update records its saved confirmation in the same tally it appends,
including when the veto prevents it updating `latestConfirmed`. -/
private theorem AC.regular_saved_tally {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (s : Nat) :
    let q : Tally sp.n := ⟨.regular, Φ, t, s, { A.headView Φ s ⊤ with support :=
      (A.headView Φ s (.of (sp.ts s + 2 * sp.Δ))).support }, none, none, none⟩
    (regular sp A Φ t s).saved = Function.update A.saved (s : Int)
      (Confirmation.getConfirmation q.frame q.slot q.heads) := by
  unfold regular
  dsimp only
  split
  · rfl
  · simp only [record]
    split_ifs <;> rfl

private theorem AC.optimistic_saved_eq {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) : (optimistic sp A Φ t).saved = A.saved := by
  classical
  unfold optimistic
  dsimp only
  generalize hU : (if joined sp A t ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ then
    {A with tallies := ⟨.optimistic, Φ, t, sp.slot t, A.headView Φ (sp.slot t) ⊤,
      none, none, none⟩ :: A.tallies} else A) = U
  have h : U.saved = A.saved := by rw [← hU]; split <;> rfl
  split
  · exact h
  · unfold record
    split <;> exact h

private theorem AC.receive_saved_eq {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (t : Time) (m : Message sp.n) : (receive sp A t m).saved = A.saved := by
  cases m <;> simp only [receive] <;> try (split <;> rfl)

private theorem AC.tryHead_saved_eq {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) : (tryHead sp A Φ t self).1.saved = A.saved := by
  unfold tryHead
  dsimp only
  split_ifs
  all_goals first | rfl | (rw [optimistic_saved_eq, receive_saved_eq]; rfl)

/-- At the first successor, every older lock still live is in the slow writer's
saved window, provided its expiry is at most its label plus `k`. -/
theorem firstSuccessor_olderLock_in_window {k s : Nat} {l : Lock}
    (hl : l.slot < s) (hLive : s + 1 ≤ l.expiry) (hExpiry : l.expiry ≤ l.slot + k) :
    (s : Int) - k < l.slot ∧ (l.slot : Int) < s := by omega

open Family in
/-- A nonempty saved row of positive label has a unique earlier gate. The preservation input
is `saved_eq_between_cuts` from the saved-row timing layer. Unlike awake-window gate existence,
this implication only needs the presence of the saved row. -/
theorem savedRead_gate_of_some {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {v : V} {s n : Nat}
    {x : Node} (hs : 0 < s) (hn : n ≤ r.2.events.length)
    (hPreserve : ∀ a b, a ≤ b → b ≤ r.2.events.length →
      (∀ i, a ≤ i → i < b → ∀ t, r.2.events[i]? = some (.tick v t) →
        let sp := params (Reads.atCut r v i)
        t = sp.ts (sp.slot t) + 2 * sp.Δ → ↑(sp.slot t - 1) ≠ (s : Int)) →
      (Reads.atCut r v b).node.ac.saved s = (Reads.atCut r v a).node.ac.saved s)
    (hx : (Reads.atCut r v n).node.ac.saved s = some x) :
    ∃ i < n, r.2.events[i]? = some (.tick v (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)) ∧
      (Reads.atCut r v (i + 1)).node.ac.saved s = some x := by
  have phase {i : Nat} {t : Time}
      (ht : t = (params (Reads.atCut r v i)).ts ((params (Reads.atCut r v i)).slot t) +
        2 * (params (Reads.atCut r v i)).Δ)
      (he : ↑((params (Reads.atCut r v i)).slot t - 1) = (s : Int)) :
      t = 4 * r.1.ΔAC * s + 6 * r.1.ΔAC := by
    have h : (params (Reads.atCut r v i)).slot t = s + 1 := by
      have h' : (params (Reads.atCut r v i)).slot t - 1 = s := by exact_mod_cast he
      omega
    rw [h] at ht
    change t = 4 * r.1.ΔAC * ↑(s + 1 : Nat) + 2 * r.1.ΔAC at ht
    rw [ht]
    push_cast
    ring
  classical
  by_cases hex : ∃ i < n, r.2.events[i]? = some (.tick v (4 * r.1.ΔAC * s + 6 * r.1.ΔAC))
  · obtain ⟨i, hi, he⟩ := hex
    refine ⟨i, hi, he, ?_⟩
    rw [← hPreserve (i + 1) n hi hn ?_]
    · exact hx
    · intro j hij _ t hj _ ht hslot
      rw [phase ht hslot] at hj
      obtain ⟨hil, hie⟩ := List.getElem?_eq_some_iff.mp he
      obtain ⟨hjl, hje⟩ := List.getElem?_eq_some_iff.mp hj
      have := (List.Nodup.getElem_inj_iff hv.nodup (hi := hil) (hj := hjl)).mp (hie.trans hje.symm)
      omega
  · have hInit := hPreserve 0 n (Nat.zero_le n) hn (by
      intro i _ hi t he sp ht hslot
      exact hex ⟨i, hi, phase ht hslot ▸ he⟩)
    rw [hInit] at hx
    cases hx

open Family in
/-- Turn a saved row at its writing gate into an honest regular read. The exact tally
membership comes from `regularTally_mem_talliesAt`; the cut's saved row comes from the
first-call saved-row equation. The latter is about `saved`, not `latestConfirmed`. -/
theorem regularRead_of_saved_gate {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} {v : V} {i s : Nat} {t : Time} {x : Node}
    (hi : i < r.2.events.length) (hv : r.2.point.HonestAt v (r.2.cutTime (i + 1)))
    (hx : (Reads.atCut r v (i + 1)).node.ac.saved s = some x)
    (hGate : let L := Reads.atCut r v i
      let sp := params L
      let A := eraseState L.node.ac
      let Φ := eraseFrame (Goldilocks.Node.frame L.node)
      (Reads.atCut r v (i + 1)).node.ac.saved s = (AC.regular sp A Φ t s).saved s)
    (hTally : let L := Reads.atCut r v i
      let sp := params L
      let A := eraseState L.node.ac
      let Φ := eraseFrame (Goldilocks.Node.frame L.node)
      (⟨.regular, Φ, t, s, { A.headView Φ s ⊤ with support :=
        (A.headView Φ s (.of (sp.ts s + 2 * sp.Δ))).support }, none, none, none⟩ : Tally sp.n)
        ∈ Reads.talliesAt r v i) :
    ∃ q, RegularRead r v i q s x := by
  let L := Reads.atCut r v i
  let A := eraseState L.node.ac
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  let sp := params L
  let q : Tally sp.n := ⟨.regular, Φ, t, s, { A.headView Φ s ⊤ with support :=
    (A.headView Φ s (.of (sp.ts s + 2 * sp.Δ))).support }, none, none, none⟩
  refine ⟨q, regularRead_iff.mpr ⟨hi, hv, hTally, rfl, rfl, ?_⟩⟩
  change _ = (AC.regular sp A Φ t s).saved s at hGate
  rwa [hGate, AC.regular_saved_tally, Function.update_self] at hx

/-- A slow source lies below the confirmation of its honest regular writer. An optimistic
write cannot account for it, even if its target has since moved to an ancestor. -/
theorem slowSource_regularRead {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {σ : Nat} {l : Lock} {n : Nat} (hl : SourceLock r σ l n) (hf : l.fast = false) :
    ∃ v j q x, j < n ∧ RegularRead r v j q l.slot x ∧ RunExtends r l.target x := by
  obtain ⟨v, j, q, x, hw, hopt⟩ := sourceLock_writer hv hl
  obtain ⟨hjn, hj, hvj, hq, hslot, -, hconf, hx⟩ := writtenBy_iff.mp hw
  rcases Compat.confirms_iff.mp hconf with ⟨hreg, hget⟩ | ⟨hkind, -⟩
  · exact ⟨v, j, q, x, hjn, regularRead_iff.mpr ⟨hj, hvj, hq, hreg, hslot, hslot ▸ hget⟩, hx⟩
  · exact (Bool.false_ne_true (hf.symm.trans (hopt hkind))).elim

/-- A slow source held by the service horizon was written by that horizon, even though
its first successor may have cast before the write. -/
theorem slowSource_regularRead_by {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {σ : Nat} {l : Lock} {n : Nat} {z : Time} (hl : SourceLock r σ l n)
    (hnz : r.2.cutTime n ≤ z) (hf : l.fast = false) :
    ∃ v j q x, r.2.cutTime (j + 1) ≤ z ∧ RegularRead r v j q l.slot x ∧
      RunExtends r l.target x := by
  have hn : n ≤ r.2.events.length := by
    rcases sourceLock_iff.mp hl with hj | ⟨hn, -⟩
    · rcases jointLock_iff.mp hj with hh | ⟨_, j, _, _, _, heq, he, _, _, _, _, _, _⟩
      · exact (honestFastLock_iff.mp hh).1
      · exact heq ▸ (List.getElem?_eq_some_iff.mp he).1
    · exact hn
  obtain ⟨v, j, q, x, hj, hq, hx⟩ := slowSource_regularRead hv hl hf
  exact ⟨v, j, q, x, (cutTime_le hv (by omega) hn).trans hnz, hq, hx⟩

/-- Compare an older lock against a slow source through the source writer's saved result.
The saved result need not have written a lock, and the other lock's writer may be optimistic. -/
theorem olderLock_comparable_of_savedRead {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    {l : Lock} {n i j : Nat} {v w : V} {q p : Tally (Fintype.card V)} {x y b : Node}
    (hl : WrittenBy r l n v i q x) (hRead : RegularRead r w j p l.slot y)
    (hb : RunExtends r b y) (hg : g ≤ 4 * r.1.ΔAC * l.slot)
    (hz : 4 * r.1.ΔAC * l.slot + 3 * r.1.ΔAC ≤ z) : NodesComparable r b l.target := by
  obtain ⟨-, hi, hvi, hq, hqs, -, hc, hlx⟩ := writtenBy_iff.mp hl
  rcases Compat.confirms_iff.mp hc with ⟨hk, hconf⟩ | ⟨hk, _⟩
  · have hRead' : RegularRead r v i q l.slot x :=
      regularRead_iff.mpr ⟨hi, hvi, hq, hk, hqs, hqs ▸ hconf⟩
    rcases nodesComparable_iff.mp
      (regularReads_comparable_of_relayed hv hnc (regularRelayed_of_netService hv hnet)
        hRead hRead' hg hz) with h | h
    · exact nodesComparable_of_common hv hnc (runExtends_trans hb h) hlx
    · exact nodesComparable_of_common hv hnc hb (runExtends_trans hlx h)
  · obtain ⟨hj, hwj, hp', hk', hps, hy⟩ := regularRead_iff.mp hRead
    obtain ⟨-, -, -, -, _, hReg, -, hPool, -, -⟩ := Family.regular_event hv w hp' hk'
    obtain ⟨-, -, -, hSupport, hHeld, -⟩ := AC.regTally_iff.mp hReg
    have hPooled : ReadPooled r w j p := readPooled_iff.mpr fun a ha => by
      rcases Finset.mem_union.mp ha with ha | ha
      · obtain ⟨t, ht, hs⟩ := hHeld a ha
        exact ⟨hs, t, hPool _ ht⟩
      · obtain ⟨t, -, ht, hs⟩ := hSupport a ha
        exact ⟨hs, t, hPool _ ht⟩
    let l' : Lock := ⟨b, l.slot, false, l.slot⟩
    have hWrite : WrittenBy r l' (j + 1) w j p y := writtenBy_iff.mpr
      ⟨Nat.lt_succ_self j, hj, hwj, hp', hps, hPooled,
        Compat.confirms_iff.mpr (Or.inl ⟨hk', hps.symm ▸ hy⟩), hb⟩
    rcases nodesComparable_iff.mp (optimistic_regular_comparable hv hnc
      (optimisticRelayed_of_netService hv hnet) hl hWrite hk hk' rfl hg hz) with h | h
    · exact nodesComparable_iff.mpr (Or.inr h)
    · exact nodesComparable_iff.mpr (Or.inl h)

open Family Model in
/-- A ballot pooled by an honest successor by its cast reaches a bounded regular read as
itself or a capped equivocation. The ordinary freeze relay does not cover these late names. -/
theorem regularRead_holds_of_admitted_by_successor {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {g z : Time} (hnet : NetService r g z) {w v : V} {i j : Nat}
    {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)} {x : Node}
    (hR : RegularRead r v j q a.slot x) (hjz : evtTime r j ≤ z)
    (hg : g ≤ 4 * r.1.ΔAC * a.slot)
    (hrs : ∀ k ≤ j, RestartAt r v k → evtTime r k ≤ 4 * r.1.ΔAC * a.slot)
    (hi : r.2.point.HonestAt w (evtTime r i)) (hs : SendOrAdmitAt r w i (.head a))
    (ht : evtTime r i ≤ 4 * r.1.ΔAC * a.slot + 5 * r.1.ΔAC) :
    HoldsOrEquivocates q.heads a := by
  obtain ⟨-, hj, hq, hk, hslot, -⟩ := regularRead_iff.mp hR
  obtain ⟨hjl, hjcall, -, hqt, A, hreg, hpool, -, -, -⟩ := regular_event hv v hq hk
  obtain ⟨hqtime, -, hheld, -⟩ := AC.regTally_iff.mp hreg
  have hΔ := r.1.ΔAC_pos
  have h6 : 4 * r.1.ΔAC * a.slot + 6 * r.1.ΔAC ≤ evtTime r j := by
    rw [hslot] at hqtime
    change q.time = 4 * r.1.ΔAC * ((a.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC at hqtime
    push_cast at hqtime
    linarith
  have hdl {k : Nat} (hkj : k ≤ j) :
      deadline r v k (max (evtTime r i) g) r.1.ΔAC ≤ 4 * r.1.ΔAC * a.slot + 6 * r.1.ΔAC := by
    have h := deadline_le (r := r) (y := v) (k := k) (τ := max (evtTime r i) g)
      (δ := r.1.ΔAC) (fun k' hk' hr => hrs k' (hk'.trans hkj) hr)
    have hmax : max (max (evtTime r i) g) (4 * r.1.ΔAC * a.slot) ≤
        4 * r.1.ΔAC * a.slot + 5 * r.1.ΔAC := max_le (max_le ht (by linarith)) (by linarith)
    linarith
  obtain ⟨k, hkj, hcase, hkt⟩ := hnet.message w i (.head a) hi hs v j hj ⟨hjl, hjcall⟩ hjz
    ((hdl le_rfl).trans h6)
  have hk6 := hkt.trans_le (hdl hkj)
  have hkj' : k < j := lt_of_le_of_ne hkj fun h => (not_lt_of_ge h6) (h ▸ hk6)
  have hkl : k < r.2.events.length := hkj'.trans hjl
  obtain ⟨k₀, hk₀, hin⟩ : ∃ k₀ ≤ j, AC.HeadIn a (evtTime r k) (Reads.atCut r v k₀).node.ac := by
    rcases hcase with ⟨ℓ, ⟨-, e, he, hecut⟩, hℓ⟩ | ⟨u, hu⟩
    · have hentry := headEntry_iff.mpr ⟨ℓ, hecut, hℓ⟩
      have hsend : Sends r v k := by
        generalize hev' : r.2.events[k] = ev
        have hev : r.2.events[k]? = some ev :=
          (List.getElem?_eq_getElem hkl).trans (congrArg some hev')
        have hn : ev.node = v := by
          by_contra hn
          rw [(atCut_succ_other (r := r) v (i := k) (fun ev' h => by
            rw [hev] at h; cases h; exact hn)).2] at he
          cases he
        cases ev with
        | tick w t =>
          have hw : w = v := hn
          exact sends_iff.mpr ⟨t, Or.inl (hw ▸ hev)⟩
        | deliver w o t =>
          have hw : w = v := hn
          exact sends_iff.mpr ⟨t, Or.inr ⟨o, hw ▸ hev⟩⟩
        | restart w t =>
          have hw : w = v := hn
          exact (((atCut_succ_restart (r := r) v (hw ▸ hev)).2.2 e he).head a hentry).elim
      obtain ⟨t, hev⟩ := sends_iff.mp hsend
      have htt : evtTime r k = t := by rcases hev with h | ⟨o, h⟩ <;> exact evtTime_of h
      have ht0 : 0 ≤ t := htt ▸ (evtTime_of (List.getElem?_eq_getElem hkl)).symm ▸
        (hv.in_horizon _ (List.getElem_mem hkl)).1
      have hp := poolInv hv v k
      have hb := poolBound_atCut hv v hkl hp
      rw [htt] at hb
      have hw : (params (Reads.atCut r v k)).slot t ≤ a.slot + 1 := by
        by_contra h
        have hle := (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r v k)) ht0
          ((a.slot : Int) + 2)).2 (by omega)
        change 4 * r.1.ΔAC * ((a.slot : Int) + 2) ≤ t at hle
        rw [htt] at hk6
        linarith
      exact ⟨k + 1, hkj', htt ▸ (HeadFrame.event v ht0 hev).hit hb (poolInv_iff.mp hp).1 a hw e he
        hentry⟩
    · obtain ⟨e, he, -, hte⟩ := (poolInv_iff.mp (poolInv hv v k)).2.2 _ hu
      have h := hte.trans (evtTime_le_evtTime hv he.le hkl)
      exact ⟨k, hkj, AC.headIn_iff.mpr (Or.inl ⟨u, h, hu⟩)⟩
  have pool_to_read {c : HeadVote (Fintype.card V)} {t : Time}
      (hc : (c, t) ∈ (Reads.atCut r v k₀).node.ac.heads) (hcs : c.slot = a.slot) :
      c ∈ q.heads.held := by
    refine hheld c t (hpool _ (heads_persist hv v hk₀ ?_ _ hc)) (hcs.trans hslot.symm)
    intro m hkm hm u he
    obtain ⟨ht0, hts⟩ := slotOk_iff.mp (poolInv_iff.mp (poolInv hv v k₀)).2.1 _ hc
    have hlo := (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r v k₀)) ht0 c.slot).2
      (by exact_mod_cast hts)
    change 4 * r.1.ΔAC * c.slot ≤ t at hlo
    rw [hcs] at hlo
    obtain ⟨e, he₀, hsend, hte⟩ := (poolInv_iff.mp (poolInv hv v k₀)).2.2 _ hc
    have hel : e < m := he₀.trans_le hkm
    have hml := hm.trans hjl
    have htu := hrs m hm.le (atCut_succ_restart (r := r) v he).2.1
    obtain ⟨ev, hev, hphase⟩ : ∃ ev, r.2.events[e]? = some ev ∧ ev.phase ≠ 0 := by
      obtain ⟨t', h⟩ := sends_iff.mp hsend
      rcases h with h | ⟨o, h⟩ <;> exact ⟨_, h, by simp [Event.phase]⟩
    have horder := List.pairwise_iff_getElem.mp hv.sorted e m (hel.trans hml) hml hel
    rw [(List.getElem?_eq_some_iff.mp hev).2, (List.getElem?_eq_some_iff.mp he).2] at horder
    rw [evtTime_of hev] at hte
    rw [evtTime_of he] at htu
    rcases horder with h | ⟨-, h⟩
    · change ev.time < u at h
      exact (not_lt_of_ge (hlo.trans hte)) (h.trans_le htu)
    · simp [Event.phase] at h
      exact hphase h
  apply holdsOrEquivocates_iff.mpr
  rcases AC.headIn_iff.mp hin with ⟨t, -, ht⟩ |
    ⟨c, d, hcd, hca, hda, hck, hdk, hcs, hds, ⟨u, -, hu⟩, t, -, ht⟩
  · exact Or.inl (pool_to_read ht rfl)
  · exact Or.inr ⟨c, pool_to_read hu hcs, d, pool_to_read ht hds, hcd, hca, hda, hck, hdk, hcs, hds⟩

open Family Model in
/-- Reverse relay for any successor-view name backed by the voter's pool. A declaration can
name an absent ballot backed by two signatures; both backing signatures relay instead. -/
theorem regularRead_holds_of_successor_counts {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {g z : Time} (hnet : NetService r g z) {w v : V} {i j : Nat}
    {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)} {x : Node}
    (hR : RegularRead r v j q a.slot x) (hjz : evtTime r j ≤ z)
    (hg : g ≤ 4 * r.1.ΔAC * a.slot)
    (hrs : ∀ k ≤ j, RestartAt r v k → evtTime r k ≤ 4 * r.1.ΔAC * a.slot)
    (hil : i < r.2.events.length) (hi : r.2.point.HonestAt w (evtTime r i))
    (ht : evtTime r i ≤ 4 * r.1.ΔAC * a.slot + 5 * r.1.ΔAC)
    (ha : (Reads.atCut r w (i + 1)).node.ac.heads.counts a) : HoldsOrEquivocates q.heads a := by
  have relay {b : HeadVote (Fintype.card V)} (hbs : b.slot = a.slot)
      (hb : b ∈ (Reads.atCut r w (i + 1)).node.ac.heads.map Prod.fst) :
      HoldsOrEquivocates q.heads b := by
    obtain ⟨⟨c, t⟩, hpool, rfl⟩ := List.mem_map.mp hb
    obtain ⟨e, hei, he, het⟩ := pool_head_admitted hv hpool
    have htime := evtTime_le_evtTime hv (Nat.lt_succ_iff.mp hei) hil
    exact regularRead_holds_of_admitted_by_successor hv hnet (hbs ▸ hR) hjz (hbs ▸ hg) (hbs ▸ hrs)
      (fun hf => hi (r.2.point.faultyAt_mono htime hf)) he (hbs ▸ htime.trans ht)
  rcases ha with ha | ⟨b, hb, c, hc, hbc, hbs, hcs, hbk, hck⟩
  · exact relay rfl ha
  apply holdsOrEquivocates_iff.mpr
  by_cases h : a ∈ q.heads.held
  · exact Or.inl h
  right
  rcases holdsOrEquivocates_iff.mp (relay hbs hb) with hb' |
    ⟨d, hd, e, he, hde, -, -, hdk, hek, hds, hes⟩
  · rcases holdsOrEquivocates_iff.mp (relay hcs hc) with hc' |
      ⟨d, hd, e, he, hde, -, -, hdk, hek, hds, hes⟩
    · exact ⟨b, hb', c, hc', hbc, fun he => h (he ▸ hb'), fun he => h (he ▸ hc'),
        hbk, hck, hbs, hcs⟩
    · exact ⟨d, hd, e, he, hde, fun he => h (he ▸ hd), fun eq => h (eq ▸ he), hdk.trans hck,
        hek.trans hck, hds.trans hcs, hes.trans hcs⟩
  · exact ⟨d, hd, e, he, hde, fun he => h (he ▸ hd), fun eq => h (eq ▸ he), hdk.trans hbk,
      hek.trans hbk, hds.trans hbs, hes.trans hbs⟩

open Family Model in
/-- Reverse relay for the first successor in a drained run. Only the pool-backing fact
for the cast view is needed, not the stronger claim that its held names were frozen. -/
theorem regularRead_holds_of_successor {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {g aR z : Time} {u : Nat} (hD : DrainedAt ep r g aR u z)
    {v : V} {i j : Nat} {q : Tally (Fintype.card V)} {a b : HeadVote (Fintype.card V)} {x : Node}
    (hR : RegularRead r v j q a.slot x) (hjz : evtTime r j ≤ z)
    (hg : g ≤ 4 * r.1.ΔAC * a.slot) (hb : EmittedAt r b i) (hbs : b.slot = a.slot + 1)
    (ha : (Reads.atCut r (r.2.key b.signer) (i + 1)).node.ac.heads.counts a) :
    HoldsOrEquivocates q.heads a := by
  obtain ⟨qb, hqb, heb, hhon⟩ := emittedAt_iff.mp hb
  obtain ⟨-, htime, -, -⟩ := head_cast_sends hv hqb heb
  have hi : r.2.point.HonestAt (r.2.key b.signer) (evtTime r i) := htime.symm ▸ hhon
  have hjl := (regularRead_iff.mp hR).1
  have hΔ := r.1.ΔAC_pos
  have ht := (emittedAt_time hv hb).2
  change evtTime r i ≤ _ at ht
  rw [hbs] at ht
  push_cast at ht
  apply regularRead_holds_of_successor_counts hv hD.2.2.2.1.1 hR hjz hg _
    (emittedAt_lt_length hv hb) hi (by linarith) ha
  intro k hkj hk
  have hle := evtTime_le_evtTime hv hkj hjl
  have hh : r.2.point.HonestAt v (evtTime r k) :=
    fun hf => (regularRead_iff.mp hR).2.1 (r.2.point.faultyAt_mono hle hf)
  obtain ⟨-, -, -, -, -, hrestart⟩ := hD.2.2.2.1
  have hr := hrestart v k hh hk (hle.trans hjz)
  exact hr.trans (max_le hg (by positivity))

open Family in
/-- Reverse relay for the actual merged view of a first-successor cast. -/
theorem regularRead_holds_castView {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {g aR z : Time} {u : Nat} (hD : DrainedAt ep r g aR u z)
    {v : V} {i j s : Nat} {q w : Tally (Fintype.card V)} {b : HeadVote (Fintype.card V)}
    {x : Node} {A : State (Fintype.card V)}
    (hR : RegularRead r v j q s x) (hjz : evtTime r j ≤ z)
    (hg : g ≤ 4 * r.1.ΔAC * s) (hb : EmittedAt r b i) (hbs : b.slot = s + 1)
    (has : b.slot = (params (Reads.atCut r (r.2.key b.signer) i)).slot w.time)
    (hsub : A.heads ⊆ (Reads.atCut r (r.2.key b.signer) (i + 1)).node.ac.heads) :
    ∀ a ∈ (AC.views (params (Reads.atCut r (r.2.key b.signer) i)) A w.frame w.time false).held,
      HoldsOrEquivocates q.heads a := by
  intro a ha
  obtain ⟨haSlot, haPool⟩ := AC.views_held_counts ha
  rw [← has, hbs, Nat.add_sub_cancel] at haSlot
  have hmap : A.heads.map Prod.fst ⊆
      (Reads.atCut r (r.2.key b.signer) (i + 1)).node.ac.heads.map Prod.fst :=
    List.map_subset _ hsub
  apply regularRead_holds_of_successor hv hD (haSlot.symm ▸ hR) hjz (haSlot.symm ▸ hg) hb
    (haSlot.symm ▸ hbs)
  rcases haPool with h | ⟨c, hc, d, hd, rest⟩
  · exact Or.inl (hmap h)
  · exact Or.inr ⟨c, hmap hc, d, hmap hd, rest⟩

/-- The slot preceding a clean slow source's slot starts after GST. The first reset
signature must be after the reset cut: before then its height would be in the snapshot. -/
theorem slowSource_prevSlot_after_gst {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} {g aR z : Time} {u σ : Nat}
    (hD : DrainedAt ep r g aR u z) (hσ : (aR / (4 * r.1.ΔAC)).toNat + ep.k + 5 ≤ σ)
    {l : Lock} {n : Nat} (hl : SourceLock r σ l n) :
    1 ≤ l.slot ∧ g ≤ 4 * r.1.ΔAC * (l.slot - 1 : Nat) := by
  obtain ⟨v, j, a, hv, hs, hh, hj⟩ := hD.2.2.2.1.2.1.1
  have ha : resetCut r g < aR := by
    by_contra! h
    have ht : evtTime r j ≤ resetCut r g := hj ▸ h
    have hv' : r.2.point.HonestAt v (resetCut r g) := by
      rwa [max_eq_left ht] at hv
    have := signed_height_le_at_resetCut hv' hs ht
    omega
  let d := 4 * r.1.ΔAC
  have hd : 0 < d := Int.mul_pos (by decide) r.1.ΔAC_pos
  have hcut : d * ((g / d).toNat + 3 : Nat) ≤ aR := (resetCut_eq g).symm.trans_le ha.le
  have hfloor : (g / d).toNat + 3 ≤ (aR / d).toNat := by
    have h : ((g / d).toNat + 3 : Nat) ≤ (aR / d : Int) := by
      apply (Int.le_ediv_iff_mul_le hd).2
      rwa [mul_comm]
    exact_mod_cast Int.toNat_le_toNat h
  change (aR / d).toNat + ep.k + 5 ≤ σ at hσ
  have hls := hl.slot_ge
  refine ⟨by omega, (g_le_floor g d hd).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hd.le
  exact_mod_cast (show (g / d).toNat + 3 ≤ l.slot - 1 by omega)

open Family Model in
/-- A regular supporter, regardless of its signer, reaches the first successor's
frozen pool as itself or as a capped equivocation. Target resolution is separate. -/
theorem regularRead_pool_before_successor {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {g z : Time} (hnet : NetService r g z) {w : V} {i j : Nat} {s : Nat}
    {R : Tally (Fintype.card V)} {a b : HeadVote (Fintype.card V)} {x : Node}
    (hR : RegularRead r w i R s x) (hg : g ≤ 4 * r.1.ΔAC * s)
    (hb : EmittedAt r b j) (hbs : b.slot = s + 1) (hjz : r.2.cutTime (j + 1) ≤ z)
    (ha : a ∈ R.heads.support) :
    let F := 4 * r.1.ΔAC * s + 3 * r.1.ΔAC
    let H := (Reads.atCut r (r.2.key b.signer) j).node.ac.heads
    a.slot = s ∧ ((∃ u < F, (a, u) ∈ H) ∨ ∃ a₁ a₂ : HeadVote (Fintype.card V),
      a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧ a₁.signer = a.signer ∧ a₂.signer = a.signer ∧
      a₁.slot = s ∧ a₂.slot = s ∧ (∃ u < F, (a₁, u) ∈ H) ∧ ∃ u < F, (a₂, u) ∈ H) := by
  intro F H
  obtain ⟨hil, hi, hq, hk, hqs, -⟩ := regularRead_iff.mp hR
  obtain ⟨-, -, -, -, A, hReg, -, hPool, -, -⟩ := regular_event hv w hq hk
  obtain ⟨u, hu, hau, has⟩ := (AC.regTally_iff.mp hReg).2.2.2.1 a ha
  rw [hqs] at hu has
  obtain ⟨e, he, hsend, heu⟩ := pool_head_admitted hv (hPool _ hau)
  have hw : r.2.point.HonestAt w (evtTime r e) :=
    fun hf => hi (r.2.point.faultyAt_mono (evtTime_le_evtTime hv (by omega) hil) hf)
  obtain ⟨Q, hQ, hQb, hHon⟩ := emittedAt_iff.mp hb
  obtain ⟨⟨-, hjl, c, hc, -⟩, ht, hlow, -⟩ := head_cast_sends hv hQ hQb
  have hCall : IsCall r (r.2.key b.signer) j := ⟨hjl, List.ne_nil_of_mem hc⟩
  have hrs := head_cast_restarts hv hQ hQb
  have hprev : b.slot - 1 = a.slot := by omega
  rw [hprev] at hrs
  have hΔ := r.1.ΔAC_pos
  have hEarly : max (evtTime r e) g < 4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC := by
    rw [has, heu]
    exact max_lt hu (by linarith)
  have hdead := deadline_le (r := r) (y := r.2.key b.signer) (k := j)
    (τ := max (evtTime r e) g) (δ := r.1.ΔAC) hrs
  have hFreeze : 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC ≤ evtTime r j := by
    rw [hbs] at hlow
    push_cast at hlow
    rw [has]
    linarith
  obtain h | ⟨a₁, a₂, h12, h1, h2, hk1, hk2, hs1, hs2, hu1, hu2⟩ :=
    head_held_before_freeze_of_max hv hnet hw hsend hEarly (ht ▸ hHon) hCall hjz
      (by have := max_lt hEarly (show 4 * r.1.ΔAC * a.slot < _ by linarith); linarith)
      hFreeze hrs
  · exact ⟨has, Or.inl (by simpa only [has, F, H] using h)⟩
  · exact ⟨has, Or.inr ⟨a₁, a₂, h12, h1, h2, hk1, hk2, hs1.trans has, hs2.trans has,
      by simpa only [has, F, H] using hu1, by simpa only [has, F, H] using hu2⟩⟩

open Classical Goldilocks.AC in
/-- Frozen pool entries survive the declaration merge even without target evidence. -/
private theorem AC.views_held_of_frozen {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n}
    {t u : Time} {a : HeadVote sp.n} (hs0 : sp.slot t ≠ 0) (hs : a.slot = sp.slot t - 1)
    (hu : u < freeze sp (sp.slot t)) (ha : (a, u) ∈ A.heads) :
    a ∈ (views sp A Φ t false).held := by
  have h : a ∈ (A.headView Φ (sp.slot t - 1) (ETime.of (freeze sp (sp.slot t)))).held := by
    unfold State.headView Pool.read
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
    exact ⟨(a, u), ⟨ha, decide_eq_true ⟨hs,
      WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr hu)⟩⟩, rfl⟩
  unfold views
  simp only [hs0, ↓reduceIte, Bool.false_eq_true]
  exact (merge_base _ _ _ _ _).1 h

open Family in
/-- All supporters of the regular read are held or represented by a conflicting pair
in the actual merged successor view. Resolution is not needed to count held names. -/
theorem regularRead_relayed_to_castView {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {g z : Time} (hnet : NetService r g z) {w : V} {i j s : Nat}
    {R Q : Tally (Fintype.card V)} {b : HeadVote (Fintype.card V)} {x : Node}
    {A : State (Fintype.card V)} (hR : RegularRead r w i R s x) (hg : g ≤ 4 * r.1.ΔAC * s)
    (hb : EmittedAt r b j) (hbs : b.slot = s + 1) (hjz : r.2.cutTime (j + 1) ≤ z)
    (hslot : b.slot = (params (Reads.atCut r (r.2.key b.signer) j)).slot Q.time)
    (hPool : (Reads.atCut r (r.2.key b.signer) j).node.ac.heads ⊆ A.heads) :
    ∀ a ∈ R.heads.support, HoldsOrEquivocates
      (AC.views (params (Reads.atCut r (r.2.key b.signer) j)) A Q.frame Q.time false) a := by
  let sp := params (Reads.atCut r (r.2.key b.signer) j)
  have hs : sp.slot Q.time = s + 1 := hslot.symm.trans hbs
  have hF : Goldilocks.AC.freeze sp (sp.slot Q.time) = 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
    rw [hs]
    unfold Goldilocks.AC.freeze
    rw [show ((s + 1 : Nat) : Int) - 1 = s by omega]
    rfl
  have held {a : HeadVote (Fintype.card V)} (ha : a.slot = s)
      (h : ∃ t < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC,
        (a, t) ∈ (Reads.atCut r (r.2.key b.signer) j).node.ac.heads) :
      a ∈ (AC.views sp A Q.frame Q.time false).held := by
    obtain ⟨t, ht, h⟩ := h
    apply AC.views_held_of_frozen (u := t) (hs0 := hs ▸ Nat.succ_ne_zero s)
    · rw [hs, Nat.add_sub_cancel]; exact ha
    · rw [hF]; exact ht
    · exact hPool h
  intro a ha
  obtain ⟨hsa, h | ⟨a₁, a₂, h12, h1, h2, hk1, hk2, hs1, hs2, hu1, hu2⟩⟩ :=
    regularRead_pool_before_successor hv hnet hR hg hb hbs hjz ha
  · exact holdsOrEquivocates_iff.mpr (Or.inl (held hsa h))
  · exact holdsOrEquivocates_iff.mpr (Or.inr ⟨a₁, held hs1 hu1, a₂, held hs2 hu2,
      h12, h1, h2, hk1, hk2, hs1.trans hsa.symm, hs2.trans hsa.symm⟩)

open Goldilocks.AC in
/-- The exact frozen read supplies the receipts used to resolve a target. This converse to
`honest_votes_in_early_view` does not assume the signer of the supported name is honest. -/
theorem AC.early_support_receipts {n : Nat} {A : State n} {Φ : Frame n} {s : Nat} {c : Time}
    {a : HeadVote n} (ha : a ∈ (A.headView Φ s (ETime.of c)).support) :
    (∃ B ∈ Φ.tree, B.root = a.target.root ∧ B.slot ≤ a.slot ∧
      (B.slot = a.slot → a.target.status = .pending)) ∧
    (∃ B u, (B, u) ∈ A.blocks ∧ B.root = a.target.root ∧ u < c) ∧
    (a.target.status = .full → ∃ E u, (E, u) ∈ A.envelopes ∧ u < c ∧
      ∃ B w, (B, w) ∈ A.blocks ∧ B.root = a.target.root ∧ E.Binds B id) := by
  classical
  have stamp_receipt {α : Type} {entries : List (α × Time)} {ok : α → Prop}
      (h : State.stamp entries ok < ETime.of c) : ∃ e ∈ entries, ok e.1 ∧ e.2 < c := by
    suffices ∀ acc, entries.foldl (fun u e => if ok e.1 then min u (ETime.of e.2) else u) acc <
        ETime.of c → acc < ETime.of c ∨ ∃ e ∈ entries, ok e.1 ∧ e.2 < c by
      exact (this ⊤ h).resolve_left not_top_lt
    clear h
    intro acc
    induction entries generalizing acc with
    | nil => exact fun h => Or.inl h
    | cons e es ih =>
      rw [List.foldl_cons]
      intro h
      rcases ih _ h with h | ⟨f, hf, hOk, hfC⟩
      · split at h
        · rename_i hOk
          rcases min_lt_iff.mp h with h | h
          · exact Or.inl h
          · exact Or.inr ⟨e, List.mem_cons_self, hOk,
              WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp h)⟩
        · exact Or.inl h
      · exact Or.inr ⟨f, List.mem_cons_of_mem _ hf, hOk, hfC⟩
  have h : A.headStamp Φ a < ETime.of c := by
    unfold State.headView Pool.read at ha
    exact (Finset.mem_filter.mp ha).2
  unfold State.headStamp State.targetStamp at h
  split at h
  · rename_i hRoot
    refine ⟨hRoot, ?_, ?_⟩
    · have hB : State.stamp A.blocks (fun B => B.root = a.target.root) < ETime.of c := by
        split at h
        · exact (max_lt_iff.mp h).1
        · exact h
      obtain ⟨⟨B, u⟩, hB, hBr, hu⟩ := stamp_receipt hB
      exact ⟨B, u, hB, hBr, hu⟩
    · intro hf
      rw [ite_eq_left hf] at h
      obtain ⟨⟨E, u⟩, hE, hBind, hu⟩ := stamp_receipt (max_lt_iff.mp h).2
      exact ⟨E, u, hE, hu, hBind⟩
  · exact (not_top_lt h).elim

open Family in
/-- Relay an early target envelope from the honest regular reader, not necessarily from
the signer of the ballot it resolves. The actual successor cast is after the freeze. -/
theorem regularRead_envelope_before_successor {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {g z : Time} (hnet : NetService r g z) {w : V} {i j s : Nat}
    {R : Tally (Fintype.card V)} {b : HeadVote (Fintype.card V)} {x : Node}
    (hR : RegularRead r w i R s x) (hg : g ≤ 4 * r.1.ΔAC * s)
    (hb : EmittedAt r b j) (hbs : b.slot = s + 1) (hjz : r.2.cutTime (j + 1) ≤ z)
    {P : Envelope (Fintype.card V)} {u : Time}
    (hP : (P, u) ∈ (Reads.atCut r w i).node.ac.envelopes)
    (hu : u < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC) :
    ∃ t < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC,
      (P, t) ∈ (Reads.atCut r (r.2.key b.signer) j).node.ac.envelopes := by
  obtain ⟨hil, hi, -⟩ := regularRead_iff.mp hR
  obtain ⟨m, hm, hmu, hmP⟩ := envelope_receipt_cut r.2 hv w hil.le hP
  obtain ⟨e, he, heP⟩ := envelope_admitted hv w ⟨u, hmP⟩
  have heu : evtTime r e ≤ u :=
    (cutTime_le hv (Nat.succ_le_of_lt he) (hm.trans hil.le)).trans_eq hmu
  have hHon : r.2.point.HonestAt w (evtTime r e) :=
    fun hf => hi (r.2.point.faultyAt_mono (evtTime_le_evtTime hv (by omega) hil) hf)
  obtain ⟨Q, hQ, hQb, hQh⟩ := emittedAt_iff.mp hb
  obtain ⟨⟨-, hjl, c, hc, -⟩, ht, hlow, -⟩ := head_cast_sends hv hQ hQb
  have hCall : IsCall r (r.2.key b.signer) j := ⟨hjl, List.ne_nil_of_mem hc⟩
  have hrs := head_cast_restarts hv hQ hQb
  rw [hbs, Nat.add_sub_cancel] at hrs
  have hΔ := r.1.ΔAC_pos
  have hD := deadline_le (r := r) (y := r.2.key b.signer) (k := j)
    (τ := max (evtTime r e) g) (δ := r.1.ΔAC) hrs
  have hEarly : max (max (evtTime r e) g) (4 * r.1.ΔAC * s) <
      4 * r.1.ΔAC * s + 2 * r.1.ΔAC :=
    max_lt (max_lt (heu.trans_lt hu) (by linarith)) (by linarith)
  rw [hbs] at hlow
  push_cast at hlow
  exact envelope_held_before_of_max hv hnet hHon heP (ht ▸ hQh) hCall hjz
    (by linarith) (by linarith)

open Family in
/-- Relay an early acceptance by the honest regular reader to the successor cast. The
acceptance can precede GST: network service then starts at GST, still before freeze. -/
theorem regularRead_block_before_successor {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {g z : Time} (hnet : NetService r g z) {w : V} {i j s : Nat}
    {R : Tally (Fintype.card V)} {b : HeadVote (Fintype.card V)} {x : Node}
    (hR : RegularRead r w i R s x) (hg : g ≤ 4 * r.1.ΔAC * s)
    (hb : EmittedAt r b j) (hbs : b.slot = s + 1) (hjz : r.2.cutTime (j + 1) ≤ z)
    {B : Beacon (Fintype.card V)} {e : Nat} (he : e < i) (hB : AcceptAt r w e B)
    (hearly : evtTime r e < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC)
    (ha : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key b.signer) j).node.fg.F B) :
    (∃ k ≤ j, B ∈ (Reads.atCut r (r.2.key b.signer) k).node.fg.tree ∧
      r.2.cutTime k < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC) ∧
    ∃ t < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC,
      (eraseBlock B, t) ∈ (Reads.atCut r (r.2.key b.signer) j).node.ac.blocks := by
  obtain ⟨hil, hi, -⟩ := regularRead_iff.mp hR
  have hHon : r.2.point.HonestAt w (evtTime r e) :=
    fun hf => hi (r.2.point.faultyAt_mono (evtTime_le_evtTime hv he.le hil) hf)
  obtain ⟨Q, hQ, hQb, hQh⟩ := emittedAt_iff.mp hb
  obtain ⟨⟨-, hjl, c, hc, -⟩, ht, hlow, -⟩ := head_cast_sends hv hQ hQb
  have hCall : IsCall r (r.2.key b.signer) j := ⟨hjl, List.ne_nil_of_mem hc⟩
  have hrs := head_cast_restarts hv hQ hQb
  rw [hbs, Nat.add_sub_cancel] at hrs
  have hΔ := r.1.ΔAC_pos
  have hEarly : max (max (evtTime r e) g) (4 * r.1.ΔAC * s) + r.1.ΔAC <
      4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
    have := max_lt (max_lt hearly (show g < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC by linarith))
      (show 4 * r.1.ΔAC * s < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC by linarith)
    linarith
  rw [hbs] at hlow
  push_cast at hlow
  obtain ⟨k, hkj, hkB, hkt⟩ := hnet.block w e B hHon (Or.inl hB) _ j (ht ▸ hQh) hCall hjz
    ((deadline_le (r := r) hrs).trans (by linarith)) ha
  have hkt' : evtTime r k < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC :=
    hkt.trans_le ((deadline_le (r := r)
      (fun l hl hRst => hrs l (hl.trans hkj) hRst)).trans hEarly.le)
  have hk : k < j := lt_of_le_of_ne hkj fun h => by subst k; linarith
  obtain ⟨t, hB, htime⟩ := stored_block_entry hv _ hkB.1 hk (accept_tree hv hkB)
  exact ⟨⟨k + 1, hk, accept_tree hv hkB, hkt'⟩, t, htime.trans_lt hkt', hB⟩

open Family in
/-- The two target receipts and the ballot stamp survive the successor's actual walk.
Frame membership is separate: a block in the AC pool need not belong to the walk frame. -/
theorem regularRead_support_of_cast_receipts {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {j s : Nat}
    {Q : Tally (Fintype.card V)} {a b : HeadVote (Fintype.card V)}
    {A : State (Fintype.card V)}
    (hHeads : (Reads.atCut r (r.2.key b.signer) j).node.ac.heads ⊆ A.heads)
    (hBlocks : ∀ e ∈ (Reads.atCut r (r.2.key b.signer) j).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks)
    (hEnv : (Reads.atCut r (r.2.key b.signer) j).node.ac.envelopes ⊆ A.envelopes)
    (hKeyed : ∀ B t, (B, t) ∈ A.blocks → ∀ D ∈ Q.frame.tree, D.root = B.root → D = B)
    (hSlot : b.slot = (params (Reads.atCut r (r.2.key b.signer) j)).slot Q.time)
    (hbs : b.slot = s + 1) (has : a.slot = s)
    (hVote : ∃ t < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC,
      (a, t) ∈ (Reads.atCut r (r.2.key b.signer) j).node.ac.heads)
    {B : Beacon (Fintype.card V)} (hB : B ∈ Q.frame.tree) (hBr : B.root = a.target.root)
    (hBslot : B.slot ≤ a.slot) (hStatus : B.slot = a.slot → a.target.status = .pending)
    (hBlock : ∃ t < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC,
      (B, t) ∈ (Reads.atCut r (r.2.key b.signer) j).node.ac.blocks)
    (hFull : a.target.status = .full → ∃ P t,
      (P, t) ∈ (Reads.atCut r (r.2.key b.signer) j).node.ac.envelopes ∧
      t < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ∧ P.Binds B id) :
    let sp := params (Reads.atCut r (r.2.key b.signer) j)
    a ∈ (AC.views sp A Q.frame Q.time false).support := by
  intro sp
  have hs : sp.slot Q.time = s + 1 := hSlot.symm.trans hbs
  have hF : Goldilocks.AC.freeze sp (sp.slot Q.time) = 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
    rw [hs]
    unfold Goldilocks.AC.freeze
    rw [show ((s + 1 : Nat) : Int) - 1 = s by omega]
    rfl
  obtain ⟨t, ht, hBt⟩ := hBlock
  have hBtA : (B, t) ∈ A.blocks := by
    rcases hBlocks _ hBt with h | h
    · exact h
    · change (eraseBlock B, t) ∈ A.blocks at h
      have hEq : B = eraseBlock B := hKeyed _ _ h _ hB rfl
      rwa [← hEq] at h
  refine (AC.views_mem_of_pool (hs ▸ Nat.succ_ne_zero s) ?_ ?_ ⟨B, hB, hBr, hBslot, hStatus⟩
    ⟨B, t, hBtA, hBr, hF.symm ▸ ht⟩ ?_).2
  · rw [hs, Nat.add_sub_cancel]; exact has
  · obtain ⟨u, hu, ha⟩ := hVote
    exact ⟨u, hF.symm ▸ hu, hHeads ha⟩
  · intro hf
    obtain ⟨P, u, hP, hu, hPB⟩ := hFull hf
    exact ⟨P, u, B, t, hEnv hP, hF.symm ▸ hu, hBtA, hBr, hPB⟩

open Family in
/-- A relayed block held before the event lies in the actual cast frame if it is still
above the cast's finalized tip. The FG store retains blocks outside this frame. -/
theorem relayedBlock_mem_castFrame {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {v : V} {j : Nat}
    {Q : Tally (Fintype.card V)} (hQ : Q ∈ Reads.talliesAt r v j)
    {b : HeadVote (Fintype.card V)} (hb : Q.emittedHead = some b)
    {B : Beacon (Fintype.card V)} (hB : B ∈ (Reads.atCut r v j).node.fg.tree)
    (hAbove : ∀ F ∈ (Reads.atCut r v (j + 1)).node.fg.tree, F.root = Q.frame.F.root →
      (Reads.atCut r v (j + 1)).node.fg.Anc F B) :
    eraseBlock B ∈ Q.frame.tree := by
  obtain ⟨st, hr, -, hf, hlo, hhi, hanc, -⟩ := castStore_in_cut hQ hb
  have hF := (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  have hFB := hanc st.F hF B (hlo hB) (hAbove _ (hhi hF) (by rw [hf]; rfl))
  exact hf ▸ ⟨B, ⟨hlo hB, hFB⟩, rfl⟩

open Family in
/-- A refined path between cast-frame blocks transports from the honest run to the
cast. The cast store need not include all other descendants seen by the run. -/
theorem runExtends_in_cast {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {v : V} {j : Nat} {Q : Tally (Fintype.card V)}
    {a : HeadVote (Fintype.card V)} (hQ : Q ∈ Reads.talliesAt r v j) (hQa : Q.emittedHead = some a)
    (hj : j + 1 ≤ r.2.events.length) (hHon : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {x y : Node} (h : RunExtends r x y)
    (hx : ∃ X ∈ Q.frame.tree, X.root = x.root) (hy : ∃ Y ∈ Q.frame.tree, Y.root = y.root) :
    Extends Q.frame x y := by
  obtain ⟨st, hr, -, hf, -, hhi, hanc, -⟩ := castStore_in_cut hQ hQa
  rw [hf] at hx hy ⊢
  obtain ⟨_, ⟨X, hX, rfl⟩, hx⟩ := hx
  obtain ⟨_, ⟨Y, hY, rfl⟩, hy⟩ := hy
  obtain ⟨C, hC, hxy⟩ := runExtends_iff.mp h
  let Φ : Frame (Fintype.card V) := ⟨HonestBlocks r, C, ∅⟩
  have hcoh := heldBlocks_coherent hv hnc
  have hRoot : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) Φ.tree :=
    hcoh.1.mono honestBlocks_subset_held
  have hAnc {B D : Beacon (Fintype.card V)} (hD : D ∈ st.tree)
      (hB : B ∈ st.tree) (h : Goldilocks.Anc (HonestBlocks r) B D) : st.Anc B D :=
    hanc B hB D hD (store_anc_of_held_anc hcoh (h.mono honestBlocks_subset_held) (hhi hD))
  have hsubH := store_subset_honestBlocks hv hj hHon
  have hXH := hsubH (hhi hX.1)
  have hYH := hsubH (hhi hY.1)
  have hsub : {B ∈ Φ.tree | (Goldilocks.Anc (HonestBlocks r) X B) ∧
      Goldilocks.Anc (HonestBlocks r) B Y} ⊆ st.toFrame.tree := by
    intro Z hZ
    have hZY := store_anc_of_held_anc hcoh (hZ.2.2.mono honestBlocks_subset_held) (hhi hY.1)
    have hZst : Z ∈ st.tree := by
      have hpost := (AC.nodeChain_iff.mp (nodeChain_atCut r v (j + 1))).1
      have hz := Store.anc_of_sub hr hpost hhi hY.1 hZY
      by_cases he : Z = Y
      · exact he ▸ hY.1
      · exact (Goldilocks.Anc.mem hz he).1
    exact ⟨hZst, hX.2.trans (hAnc hZst hX.1 hZ.2.1)⟩
  have hbetween : ∀ Z ∈ Φ.tree, ∀ status, Extends Φ x ⟨Z.root, status⟩ →
      Extends Φ ⟨Z.root, status⟩ y → Z ∈ st.toFrame.tree := by
    intro Z hZ status hXZ hZY
    have hx' : x = ⟨X.root, x.status⟩ := by
      cases x
      simp only [Node.mk.injEq, and_true]
      exact hx.symm
    rw [hx'] at hXZ
    obtain ⟨Z', hZ', hZr, hXZ⟩ := anc_of_extends hRoot hXH hXZ
    obtain ⟨Y', hY', hYr, hZY⟩ := anc_of_extends hRoot hZ hZY
    have hZe := hRoot hZ' hZ hZr
    have hYe := hRoot hY' hYH (hYr.trans hy.symm)
    exact hsub ⟨hZ, hZe ▸ hXZ, hYe ▸ hZY⟩
  have erase {p q : Node} (h : Extends st.toFrame p q) : Extends (eraseFrame st.toFrame) p q := by
    induction h with
    | refl => exact .refl
    | tail _ he ih =>
      obtain ⟨B, hB, hBr, he | ⟨hp, D, hD, hDr, hBind⟩⟩ := he
      · exact ih.tail ⟨eraseBlock B, ⟨B, hB, rfl⟩, hBr, Or.inl he⟩
      · exact ih.tail ⟨eraseBlock B, ⟨B, hB, rfl⟩, hBr,
          Or.inr ⟨hp, eraseBlock D, ⟨D, hD, rfl⟩, hDr, hBind⟩⟩
  exact erase (extends_transport_between hbetween hxy)

open Family in
/-- A non-genesis early block receipt of the reader can be used at the successor cast.
`hStamp` is the AC block-entry provenance: the stamp is the accepting event's time. -/
theorem regularRead_relayed_block_in_cast {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {g z : Time} (hnet : NetService r g z) {w : V} {i j s : Nat}
    {R Q : Tally (Fintype.card V)} {b : HeadVote (Fintype.card V)} {x : Node}
    (hR : RegularRead r w i R s x) (hg : g ≤ 4 * r.1.ΔAC * s)
    (hb : EmittedAt r b j) (hbs : b.slot = s + 1) (hjz : r.2.cutTime (j + 1) ≤ z)
    (hQ : Q ∈ Reads.talliesAt r (r.2.key b.signer) j) (hQb : Q.emittedHead = some b)
    {B : Beacon (Fintype.card V)} {u : Time}
    (hEntry : (eraseBlock B, u) ∈ (Reads.atCut r w i).node.ac.blocks)
    (hu : u < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC)
    (hStamp : (eraseBlock B, u) ∈ (Reads.atCut r w i).node.ac.blocks →
      ∃ e < i, AcceptAt r w e B ∧ evtTime r e = u)
    (ha : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key b.signer) j).node.fg.F B)
    (hAbove : let L := Reads.atCut r (r.2.key b.signer) (j + 1)
      ∀ F ∈ L.node.fg.tree, F.root = Q.frame.F.root → L.node.fg.Anc F B) :
    eraseBlock B ∈ Q.frame.tree ∧
    (∃ k ≤ j, B ∈ (Reads.atCut r (r.2.key b.signer) k).node.fg.tree ∧
      r.2.cutTime k < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC) ∧
    ∃ t < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC,
      (eraseBlock B, t) ∈ (Reads.atCut r (r.2.key b.signer) j).node.ac.blocks := by
  obtain ⟨e, he, hAcc, ht⟩ := hStamp hEntry
  obtain ⟨⟨k, hkj, hBk, hkt⟩, hPool⟩ :=
    regularRead_block_before_successor hv hnet hR hg hb hbs hjz he hAcc (ht ▸ hu) ha
  exact ⟨relayedBlock_mem_castFrame hQ hQb (fg_blocks_mono hv _ hkj hBk) hAbove,
    ⟨k, hkj, hBk, hkt⟩, hPool⟩

open Family in
/-- The early block and envelope receipts of a regular supporter refer to the same
beacon. Resolve both in the reader's pre-cut store before transporting its line. -/
theorem regularSupport_early_receipts {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {w : V} {i s : Nat}
    {a : HeadVote (Fintype.card V)}
    (ha : let L := Reads.atCut r w i
      a ∈ ((eraseState L.node.ac).headView (eraseFrame (Goldilocks.Node.frame L.node)) s
        (.of (4 * r.1.ΔAC * s + 2 * r.1.ΔAC))).support) :
    let L := Reads.atCut r w i
    let c := 4 * r.1.ΔAC * s + 2 * r.1.ΔAC
    ∃ B ∈ L.node.fg.tree, B.root = a.target.root ∧ B.slot ≤ a.slot ∧
      (B.slot = a.slot → a.target.status = .pending) ∧
      (∃ u < c, (eraseBlock B, u) ∈ L.node.ac.blocks) ∧
      (a.target.status = .full → ∃ P u, (P, u) ∈ L.node.ac.envelopes ∧
        u < c ∧ P.Binds (eraseBlock B) id) := by
  intro L c
  obtain ⟨⟨D, hD, hDr, hDs, hDstatus⟩, ⟨E, u, hE, hEr, hu⟩, hFull⟩ :=
    AC.early_support_receipts ha
  obtain ⟨B, ⟨hB, -⟩, rfl⟩ := hD
  have hcorr := blockCorrespondence_atCut r w i
  have hsame (Z : Beacon (Fintype.card V)) (v : Time) (hZ : (Z, v) ∈ L.node.ac.blocks)
      (hZr : Z.root = a.target.root) : Z = eraseBlock B := by
    obtain ⟨T, hT, rfl⟩ := (blockCorrespondence_iff.mp hcorr).2.1 Z v hZ
    have hcoh := (heldBlocks_coherent hv hnc).1
    have hEq : T = B := hcoh (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, i, hT⟩)
      (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, i, hB⟩) (hZr.trans hDr.symm)
    rw [hEq]
  rw [hcorr.erase] at hE
  have hEq := hsame E u hE hEr
  refine ⟨B, hB, hDr, hDs, hDstatus, ⟨u, hu, hEq ▸ hE⟩, fun hf => ?_⟩
  obtain ⟨P, v, hP, hvEarly, Z, vz, hZ, hZr, hBind⟩ := hFull hf
  rw [hcorr.erase] at hZ
  exact ⟨P, v, hP, hvEarly, hsame Z vz hZ hZr ▸ hBind⟩

open Family in
/-- A unique successor-held supporter keeps its support whenever its reader target has
acceptance provenance and descends from both finalized roots. The capped relay case
would put two distinct ballots into the successor view and contradict uniqueness. -/
theorem regularSupport_in_successor {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    {w : V} {i j s : Nat} {R Q : Tally (Fintype.card V)}
    {a b : HeadVote (Fintype.card V)} {x : Node} {A : State (Fintype.card V)}
    (hR : RegularRead r w i R s x) (hg : g ≤ 4 * r.1.ΔAC * s)
    (hb : EmittedAt r b j) (hbs : b.slot = s + 1) (hjz : r.2.cutTime (j + 1) ≤ z)
    (hQ : Q ∈ Reads.talliesAt r (r.2.key b.signer) j) (hQb : Q.emittedHead = some b)
    (hHeads : (Reads.atCut r (r.2.key b.signer) j).node.ac.heads ⊆ A.heads)
    (hBlocks : ∀ e ∈ (Reads.atCut r (r.2.key b.signer) j).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks)
    (hEnv : (Reads.atCut r (r.2.key b.signer) j).node.ac.envelopes ⊆ A.envelopes)
    (hKeyed : ∀ B t, (B, t) ∈ A.blocks → ∀ D ∈ Q.frame.tree, D.root = B.root → D = B)
    (hSlot : b.slot = (params (Reads.atCut r (r.2.key b.signer) j)).slot Q.time)
    (haR : a ∈ R.heads.support)
    (haEarly : let L := Reads.atCut r w i
      a ∈ ((eraseState L.node.ac).headView (eraseFrame (Goldilocks.Node.frame L.node)) s
        (.of (4 * r.1.ΔAC * s + 2 * r.1.ΔAC))).support)
    (hUnique : let sp := params (Reads.atCut r (r.2.key b.signer) j)
      ∀ c ∈ (AC.views sp A Q.frame Q.time false).held, c.signer = a.signer → c = a)
    (hStamp : ∀ B ∈ (Reads.atCut r w i).node.fg.tree, B.root = a.target.root →
      ∀ u, (eraseBlock B, u) ∈ (Reads.atCut r w i).node.ac.blocks →
        ∃ e < i, AcceptAt r w e B ∧ evtTime r e = u)
    (hLine : ∀ B ∈ (Reads.atCut r w i).node.fg.tree, B.root = a.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key b.signer) j).node.fg.F B ∧
      ∀ F ∈ (Reads.atCut r (r.2.key b.signer) (j + 1)).node.fg.tree,
        F.root = Q.frame.F.root → (Reads.atCut r (r.2.key b.signer) (j + 1)).node.fg.Anc F B) :
    let sp := params (Reads.atCut r (r.2.key b.signer) j)
    a ∈ (AC.views sp A Q.frame Q.time false).support ∧
      ∃ B ∈ Q.frame.tree, B.root = a.target.root := by
  intro sp
  obtain ⟨has, hVote | ⟨c, d, hcd, hca, -, hck, -, hcs, -, hc, -⟩⟩ :=
    regularRead_pool_before_successor hv hnet hR hg hb hbs hjz haR
  · obtain ⟨B, hB, hBr, hBs, hStatus, ⟨u, hu, hEntry⟩, hFull⟩ :=
      regularSupport_early_receipts hv hnc haEarly
    obtain ⟨hPre, hCast⟩ := hLine B hB hBr
    obtain ⟨hFrame, -, hBlock⟩ := regularRead_relayed_block_in_cast hv hnet hR hg hb hbs hjz
      hQ hQb hEntry hu (hStamp B hB hBr u) hPre hCast
    refine ⟨?_, eraseBlock B, hFrame, hBr⟩
    apply regularRead_support_of_cast_receipts hHeads hBlocks hEnv hKeyed hSlot hbs has
      hVote hFrame hBr hBs hStatus hBlock
    intro hf
    obtain ⟨P, t, hP, ht, hBind⟩ := hFull hf
    obtain ⟨t', ht', hP'⟩ := regularRead_envelope_before_successor hv hnet hR hg hb hbs hjz hP ht
    exact ⟨P, t', hP', ht', hBind⟩
  · have hs : sp.slot Q.time = s + 1 := hSlot.symm.trans hbs
    have hF : Goldilocks.AC.freeze sp (sp.slot Q.time) = 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
      rw [hs]
      unfold Goldilocks.AC.freeze
      rw [show ((s + 1 : Nat) : Int) - 1 = s by omega]
      rfl
    obtain ⟨t, ht, hc⟩ := hc
    have hHeld : c ∈ (AC.views sp A Q.frame Q.time false).held :=
      AC.views_held_of_frozen (hs ▸ Nat.succ_ne_zero s) (by rwa [hs, Nat.add_sub_cancel])
        (hF.symm ▸ ht) (hHeads hc)
    exact (hca (hUnique c hHeld hck)).elim

open Classical in
/-- The supporters of a regular majority give a strict majority of unique supporters in
the successor view. The backward relay accounts for all held names, including merged ones.
`p` is evaluated in the reader's frame and `q` in the voter's. -/
theorem regularMajority_successor_cover {n : Nat} {α : Type} (R M : Declaration n α)
    (p q : α → Prop) (hRM : ∀ a ∈ R.support, HoldsOrEquivocates M a)
    (hMR : ∀ a ∈ M.held, HoldsOrEquivocates R a)
    (hSupport : ∀ a ∈ R.support, p a.target → (∀ b ∈ M.held, b.signer = a.signer → b = a) →
      a ∈ M.support ∧ q a.target)
    (hR : R.participants.card < 2 * R.score p) :
    ∃ S : Finset (Fin n), M.participants.card < 2 * S.card ∧
      ∀ k ∈ S, ∃ a ∈ M.held, a.signer = k ∧ a ∈ M.support ∧ q a.target ∧
        ∀ b ∈ M.held, b.signer = k → b = a := by
  classical
  have relay {D : Declaration n α} {a : Ballot n α} (ha : HoldsOrEquivocates D a) :
      a.signer ∈ D.participants ∧
      ((D.held.filter fun b => b.signer = a.signer).card ≤ 1 → a ∈ D.held) := by
    rcases holdsOrEquivocates_iff.mp ha with h | ⟨b, hb, c, hc, hbc, -, -, hba, hca, -⟩
    · exact ⟨Finset.mem_image.mpr ⟨a, h, rfl⟩, fun _ => h⟩
    · refine ⟨Finset.mem_image.mpr ⟨b, hb, hba⟩, fun h => ?_⟩
      exact (hbc (Finset.card_le_one.mp h b (Finset.mem_filter.mpr ⟨hb, hba⟩)
        c (Finset.mem_filter.mpr ⟨hc, hca⟩))).elim
  have hpart : M.participants ⊆ R.participants := by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    exact (relay (hMR a ha)).1
  let S := R.participants.filter fun k =>
    let own := R.held.filter fun a => a.signer = k
    if 1 < own.card then false = true else ∃ a ∈ own, a ∈ R.support ∧ p a.target
  refine ⟨S, (Finset.card_le_card hpart).trans_lt hR, fun k hk => ?_⟩
  have hs := (Finset.mem_filter.mp hk).2
  dsimp only at hs
  split at hs
  · cases hs
  rename_i hsize
  obtain ⟨a, haOwn, hSa, hpa⟩ := hs
  obtain ⟨ha, rfl⟩ := Finset.mem_filter.mp haOwn
  have huniq : ∀ b ∈ M.held, b.signer = a.signer → b = a := by
    intro b hb hba
    have hc : (R.held.filter fun c => c.signer = b.signer).card ≤ 1 := by
      rw [hba]; omega
    exact Finset.card_le_one.mp (Nat.le_of_not_gt hsize)
      b (Finset.mem_filter.mpr ⟨(relay (hMR b hb)).2 hc, hba⟩) a
      (Finset.mem_filter.mpr ⟨ha, rfl⟩)
  have haM : a ∈ M.held := by
    apply (relay (hRM a hSa)).2
    exact Finset.card_le_one.mpr fun b hb c hc =>
      (huniq b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2).trans
        (huniq c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2).symm
  obtain ⟨hMa, hqa⟩ := hSupport a hSa hpa huniq
  exact ⟨a, haM, rfl, hMa, hqa, huniq⟩

open Family in
/-- The first successor inherits a strict majority above the confirmation. The line
premise separates the geometry of the cast from the two pool relays. -/
theorem regularMajority_in_successor {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {w : V} {i j s : Nat} {R Q : Tally (Fintype.card V)}
    {b : HeadVote (Fintype.card V)} {x : Node} {A : State (Fintype.card V)}
    (hR : RegularRead r w i R s x) (hiz : r.2.cutTime (i + 1) ≤ z)
    (hg : g ≤ 4 * r.1.ΔAC * s) (hb : EmittedAt r b j) (hbs : b.slot = s + 1)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hQ : Q ∈ Reads.talliesAt r (r.2.key b.signer) j)
    (hQb : Q.emittedHead = some b)
    (hHeads : (Reads.atCut r (r.2.key b.signer) j).node.ac.heads ⊆ A.heads)
    (hHeads' : A.heads ⊆ (Reads.atCut r (r.2.key b.signer) (j + 1)).node.ac.heads)
    (hBlocks : ∀ e ∈ (Reads.atCut r (r.2.key b.signer) j).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks)
    (hEnv : (Reads.atCut r (r.2.key b.signer) j).node.ac.envelopes ⊆ A.envelopes)
    (hKeyed : ∀ B t, (B, t) ∈ A.blocks → ∀ D ∈ Q.frame.tree, D.root = B.root → D = B)
    (hSlot : b.slot = (params (Reads.atCut r (r.2.key b.signer) j)).slot Q.time)
    (hEarly : let L := Reads.atCut r w i
      let Φ := eraseFrame (Goldilocks.Node.frame L.node)
      R.heads.support ⊆ ((eraseState L.node.ac).headView Φ s
        (.of (4 * r.1.ΔAC * s + 2 * r.1.ΔAC))).support)
    (hStamp : ∀ a ∈ R.heads.support, Extends R.frame x a.target →
      ∀ B ∈ (Reads.atCut r w i).node.fg.tree, B.root = a.target.root →
      ∀ t, (eraseBlock B, t) ∈ (Reads.atCut r w i).node.ac.blocks →
        ∃ e < i, AcceptAt r w e B ∧ evtTime r e = t)
    (hLine : ∀ a ∈ R.heads.support, Extends R.frame x a.target →
      ∀ B ∈ (Reads.atCut r w i).node.fg.tree, B.root = a.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key b.signer) j).node.fg.F B ∧
      ∀ F ∈ (Reads.atCut r (r.2.key b.signer) (j + 1)).node.fg.tree,
        F.root = Q.frame.F.root → (Reads.atCut r (r.2.key b.signer) (j + 1)).node.fg.Anc F B)
    (hX : ∃ X ∈ Q.frame.tree, X.root = x.root) :
    let M := AC.views (params (Reads.atCut r (r.2.key b.signer) j)) A Q.frame Q.time false
    ∃ S : Finset (Fin (Fintype.card V)), M.participants.card < 2 * S.card ∧
      ∀ k ∈ S, ∃ a ∈ M.held, a.signer = k ∧ a ∈ M.support ∧
        Extends Q.frame ⟨x.root, .pending⟩ a.target ∧
        ∀ c ∈ M.held, c.signer = k → c = a := by
  intro M
  have hnet := hD.2.2.2.1.1
  obtain ⟨hi, hHon, hRead, -, -, hConfirm⟩ := regularRead_iff.mp hR
  have hHon' : r.2.point.HonestAt (r.2.key b.signer) (r.2.cutTime (j + 1)) := by
    obtain ⟨q, hq, hqb, hHon⟩ := emittedAt_iff.mp hb
    obtain ⟨e, he, ht⟩ := cast_event r hv hq hqb
    have hc : r.2.cutTime (j + 1) = q.time := by
      simp only [Model.Run.cutTime, he]
      exact ht
    exact hc ▸ hHon
  refine regularMajority_successor_cover R.heads M (Extends R.frame x)
    (Extends Q.frame ⟨x.root, .pending⟩)
    (regularRead_relayed_to_castView hv hnet hR hg hb hbs hjz hSlot hHeads)
    (regularRead_holds_castView hv hD hR hiz hg hb hbs hSlot hHeads')
    ?_ (Confirmation.deepest_spec hConfirm).1.2
  intro a ha hx hu
  obtain ⟨hSupport, hA⟩ := regularSupport_in_successor hv hnc hnet hR hg hb hbs hjz hQ hQb
    hHeads hBlocks hEnv hKeyed hSlot ha (hEarly ha) hu (hStamp a ha hx) (hLine a ha hx)
  have hPath := runExtends_in_cast hv hnc hQ hQb (emittedAt_lt_length hv hb) hHon'
    (runExtends_of_tally hv hi hHon hRead hx) hX hA
  obtain ⟨X, hX, hXr⟩ := hX
  cases x
  cases hXr
  exact ⟨hSupport, (split_extends hX .pending _ (fun h => (h rfl).elim)).trans hPath⟩

open Classical in
/-- The first-transfer walk needs a strict majority of its participants, not half of the
committee, once the saved-window argument supplies compatibility of all live stored locks. -/
theorem AC.tryHead_carry_of_live_comparable {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (hF : Φ.F ∈ Φ.tree)
    {b : Beacon sp.n} (hb : b ∈ Φ.tree) (hbs : b.slot < sp.slot t)
    (hFb : Extends Φ ⟨Φ.F.root, .pending⟩ ⟨b.root, .pending⟩)
    (S : Finset (Fin sp.n)) (hCount : (views sp A Φ t false).participants.card < 2 * S.card)
    (hS : ∀ k ∈ S, ∃ a ∈ (views sp A Φ t false).held, a.signer = k ∧
      a ∈ (views sp A Φ t false).support ∧ Extends Φ ⟨b.root, .pending⟩ a.target ∧
      ∀ c ∈ (views sp A Φ t false).held, c.signer = k → c = a)
    (hLocks : ∀ l ∈ live sp A Φ t,
      Extends Φ ⟨b.root, .pending⟩ l.target ∨ Extends Φ l.target ⟨b.root, .pending⟩)
    (hWalk : ∀ a d, (walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
      ∀ x, Extends Φ x ⟨b.root, .pending⟩ → d x)
    (hReady : ∀ C ∈ Φ.tree, Extends Φ ⟨C.root, .full⟩ ⟨b.root, .pending⟩ →
      ReadyPayload C A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
        (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id)
    (self : Fin sp.n) :
    ∀ e ∈ (tryHead sp A Φ t self).2, ∀ a, e.msg = .head a →
      Extends Φ ⟨b.root, .pending⟩ a.target := by
  let V := views sp A Φ t false
  let U := unlock sp A Φ t V (sp.slot t - 1)
  have hpart : S ⊆ V.participants := by
    intro k hk
    obtain ⟨a, ha, hak, -⟩ := hS k hk
    exact Finset.mem_image.mpr ⟨a, ha, hak⟩
  have hcount : (V.participants.filter fun k => k ∉ S ∨
      1 < (V.held.filter fun (v : HeadVote sp.n) => v.signer = k).card).card < S.card := by
    have hsub : (V.participants.filter fun k => k ∉ S ∨
        1 < (V.held.filter fun (v : HeadVote sp.n) => v.signer = k).card) ⊆
        V.participants \ S := by
      intro k hk
      obtain ⟨hp, h | h⟩ := Finset.mem_filter.mp hk
      · exact Finset.mem_sdiff.mpr ⟨hp, h⟩
      · refine Finset.mem_sdiff.mpr ⟨hp, fun hkS => ?_⟩
        obtain ⟨a, -, -, -, -, hu⟩ := hS k hkS
        exact (not_le_of_gt h) (Finset.card_le_one.mpr fun c hc d hd =>
          (hu c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2).trans
            (hu d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2).symm)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hpart] at hle
    change V.participants.card < 2 * S.card at hCount
    omega
  have hanchor : Extends Φ ⟨b.root, .pending⟩ (anchor sp U Φ t) ∨
      Extends Φ (anchor sp U Φ t) ⟨b.root, .pending⟩ := by
    apply anchor_comparable hFb
    intro l hl
    obtain ⟨l₁, hl₁, -, -, -, -, -, -, hx⟩ := mem_live hl
    obtain ⟨l₀, hl₀, -, -, -, hkeep, hmove⟩ := unlock_locks hl₁
    apply comparable_of_extends hRoot _ hx
    by_cases h : sp.slot t - 1 ≤ l₀.slot
    · rw [hkeep h]
      exact hLocks l₀ hl₀
    · rcases hmove (Nat.lt_of_not_ge h) with hF' | ⟨x, htarget, -, hxl, -⟩
      · exact Or.inr (hF'.symm ▸ hFb)
      · rw [htarget]
        exact comparable_of_extends hRoot (hLocks l₀ hl₀) hxl
  apply tryHead_target_of_walk hTree hRoot hF hb hFb _ hReady self
  unfold walk at hWalk ⊢
  dsimp only at hWalk ⊢
  have hDom := hWalk _ _ rfl
  simp only [Bool.false_eq_true, ↓reduceIte] at hDom ⊢
  have hroot := anchor_root (sp := sp) (A := U) (t := t) hF
  generalize anchor sp (unlock sp A Φ t (views sp A Φ t false) (sp.slot t - 1)) Φ t = a
    at hanchor hroot ⊢
  obtain ⟨hB, hBr⟩ := beacon_spec (sp := sp) hroot
  have ha : (⟨(beacon sp Φ a).root, a.status⟩ : Node) = a := by rw [hBr]
  rcases hanchor with h | h
  · refine h.trans ?_
    nth_rewrite 1 [← ha]
    exact headWalk_extends _ _ _ _ _ _ _ _ _ _ hB
  · rw [← ha] at h
    exact headWalk_cover hTree hRoot hb hbs S
      (fun k hk => ⟨hpart hk, Or.inr ((hS k hk).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)⟩)
      hcount hDom hB h

end Consensus.EpbsGoldilocks

end
