module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.FGLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Attest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Engine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.TreeFrom
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Lemmas.Model.DutyFold
import ConsensusLean.Lemmas.Model.Objects

public section

/-! # Held attestations were released before the event

An honest FG attestation in a block of a node's store at cut `j + 1` was released by its signer
at an event before `j` (`held_att_released_before`). The block's item was delivered (its parts
were released before the delivery), released before event `j`, or released by the node at its
tick `j`. A tick releases an item only at its `.propose` duty, which runs before `.attest`: up to
then the tick releases no FG attestation, so every FG attestation part the item carries was
already in the closure of what the node had seen before the tick. -/

namespace Consensus.EpbsGoldilocks

open Goldilocks Model Consensus.EpbsGoldilocks.Family FGProjection FGProjection.RunCuts
  FGProjection.Calls

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

section Engine

variable {E : Env V} (rho : Model.Run (epbsFamily ep) E)

/-- An object that is an FG attestation lies in the closure of `S`. -/
private def FGIn (S : List (Pr ep E).Object) (w : (Pr ep E).Object) : Prop :=
  ∀ a, w.msg = .data (.fg a) → w ∈ closure S

omit [DecidableEq V] in
/-- Releasing objects that are not FG attestations keeps FG attestation parts in the closure of
`S`. -/
private theorem releaseAll_fgIn (S : List (Pr ep E).Object) (k : Key (pubOf E))
    (cs : List (Pr ep E).Object) (nd : Model.Node (Pr ep E))
    (hs : ∀ y ∈ nd.seen, AllParts (FGIn S) y)
    (hc : ∀ c ∈ (releaseAll (Pr ep E) rho.hash k nd cs).2, ∀ a, c.msg ≠ .data (.fg a)) :
    (∀ y ∈ (releaseAll (Pr ep E) rho.hash k nd cs).1.seen, AllParts (FGIn S) y) ∧
      ∀ c ∈ (releaseAll (Pr ep E) rho.hash k nd cs).2, AllParts (FGIn S) c := by
  induction cs generalizing nd with
  | nil => exact ⟨hs, fun c hc => by cases hc⟩
  | cons c cs ih =>
    unfold releaseAll at hc ⊢
    by_cases hb : (releasable nd.seen c && (Pr ep E).dependencies.ready (closure nd.seen) c) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)] at hc ⊢
      have hcar := allParts_carried_of_releasable hs (Bool.and_eq_true_iff.mp hb).1
      have hcA : AllParts (FGIn S) c := by
        obtain ⟨au, m, zs⟩ := c
        exact AllParts.mk (fun a' ha' => absurd ha' (hc _ List.mem_cons_self a')) hcar
      obtain ⟨h2, h3⟩ := ih ⟨(Pr ep E).recordOwn nd.st c (digests rho.hash c), nd.seen ++ [c]⟩
        (fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · exact hs x hx
          · exact (List.mem_singleton.mp hx) ▸ hcA)
        (fun x hx => hc x (List.mem_cons_of_mem _ hx))
      exact ⟨h2, fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hcA) (h3 x)⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)] at hc ⊢
      exact ih nd hs hc

omit [DecidableEq V] in
private theorem runDuties_outAc (v : V) (ds : List (Pr ep E).Duty) (nd : Model.Node (Pr ep E))
    (hO : OutAc nd.st) : OutAc (rho.runDuties v nd ds).1.st := by
  induction ds generalizing nd with
  | nil => exact hO
  | cons d ds ih =>
    rw [Run.runDuties_cons]
    exact ih _ (dutyStep_queues rho v d nd hO).1

omit [DecidableEq V] in
/-- **Duties before `.attest`** keep FG attestation parts in the closure of `S`. -/
private theorem runDuties_fgIn (S : List (Pr ep E).Object) (v : V) (ds : List (Pr ep E).Duty)
    (hds : Duty.attest ∉ ds) (nd : Model.Node (Pr ep E)) (hO : OutAc nd.st)
    (hs : ∀ y ∈ nd.seen, AllParts (FGIn S) y) :
    (∀ y ∈ (rho.runDuties v nd ds).1.seen, AllParts (FGIn S) y) ∧
      ∀ c ∈ (rho.runDuties v nd ds).2, AllParts (FGIn S) c := by
  induction ds generalizing nd with
  | nil => exact ⟨hs, fun c hc => by cases hc⟩
  | cons d ds ih =>
    rw [Run.runDuties_cons]
    have hd : d ≠ .attest := fun h => hds (h ▸ List.mem_cons_self)
    have hnf : ∀ c ∈ (rho.dutyStep v nd d).2, ∀ a, c.msg ≠ .data (.fg a) :=
      fun c hc a hm => hd (dutyStep_fg rho v d nd hO hc hm).1
    have hstep : (∀ y ∈ (rho.dutyStep v nd d).1.seen, AllParts (FGIn S) y) ∧
        ∀ c ∈ (rho.dutyStep v nd d).2, AllParts (FGIn S) c := by
      rw [Run.dutyStep_eq] at hnf ⊢
      by_cases hsel : rho.ownKey v ∈ rho.sel ((Pr ep E).role d)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hsel)] at hnf ⊢
        exact releaseAll_fgIn rho S _ _ ⟨_, nd.seen⟩ hs hnf
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hsel)]
        exact ⟨hs, fun c hc => by cases hc⟩
    obtain ⟨h1, h2⟩ := hstep
    obtain ⟨h3, h4⟩ := ih (fun h => hds (List.mem_cons_of_mem _ h)) _
      (dutyStep_queues rho v d nd hO).1 h1
    exact ⟨h3, fun c hc => (List.mem_append.mp hc).elim (h2 c) (h4 c)⟩

/-- **An item released at a tick** carries FG attestation parts only from the closure of what
the node had seen before the tick. -/
private theorem tick_item_fgIn {j : Nat} {v : V} {t : Time} (he : rho.events[j]? = some (.tick v t))
    {o : (Pr ep E).Object} (ho : o ∈ rho.releasesAt j) {i : Wire.Item (pubOf E).n}
    (hi : o.msg = .item i) : AllParts (FGIn (rho.stateBefore j v).seen) o := by
  obtain ⟨hO, -⟩ := (queues_iff rho).mp (runQueues rho j v)
  simp only [Run.releasesAt, he] at ho
  cases hw : E.awake v t
  · rw [Run.tick_of_asleep rho _ v t hw] at ho; cases ho
  rw [Run.tick_of_awake rho _ v t hw] at ho
  set nd₀ : Model.Node (Pr ep E) := ⟨(Pr ep E).clock (rho.stateBefore j v).st t
    (mempool rho.inbox v t), (rho.stateBefore j v).seen⟩
  have hO₀ : OutAc nd₀.st := outAc_iff.mpr fun c hc => outAc_iff.mp hO c hc
  rcases List.mem_append.mp ho with ho | ho
  swap
  · exact absurd hi (gossip_items rho _ _ t o ho i)
  obtain ⟨pre, hpre, hna⟩ : ∃ pre : List (Pr ep E).Duty,
      (Pr ep E).duties t = pre ++ [.attest, .retry] ∧ Duty.attest ∉ pre := by
    refine ⟨[.tick t] ++
      (if t > 0 ∧ t % (4 * E.ΔAC) = 0 then [.propose (t / (4 * E.ΔAC)).toNat] else []) ++
      (if t % (4 * E.ΔAC) = 2 * E.ΔAC then [.offer ((t / (4 * E.ΔAC)).toNat + 1)] else []) ++
      [.receive t, .release], ?_, ?_⟩
    · change [Duty.tick t] ++
        (if t > 0 ∧ t % (4 * E.ΔAC) = 0 then [.propose (t / (4 * E.ΔAC)).toNat] else []) ++
        (if t % (4 * E.ΔAC) = 2 * E.ΔAC then [.offer ((t / (4 * E.ΔAC)).toNat + 1)] else []) ++
        [.receive t, .release, .attest, .retry] = _
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rfl
    · intro hm
      change Duty.attest ∈ [Duty.tick t] ++
        (if t > 0 ∧ t % (4 * E.ΔAC) = 0 then [.propose (t / (4 * E.ΔAC)).toNat] else []) ++
        (if t % (4 * E.ΔAC) = 2 * E.ΔAC then [.offer ((t / (4 * E.ΔAC)).toNat + 1)] else []) ++
        [.receive t, .release] at hm
      split_ifs at hm <;> simp at hm
  rw [hpre] at ho
  rw (config := {transparency := .default}) [rho.runDuties_append] at ho
  dsimp only at ho
  rcases List.mem_append.mp ho with ho | ho
  · exact (runDuties_fgIn rho _ v pre hna nd₀ hO₀
      (fun y hy => allParts_iff.mpr fun w hw _ _ => List.mem_flatMap.mpr ⟨y, hy, hw⟩)).2 o ho
  · exact absurd hi (runDuties_items rho v [.attest, .retry]
      (fun d hd s h => by
        subst h; cases hd with | tail _ hd => cases hd with | tail _ hd => cases hd) _
      (runDuties_outAc rho v pre nd₀ hO₀) o ho i)

/-- A delivery releases no item. -/
private theorem deliver_no_item {j : Nat} {v : V} {O : (Pr ep E).Object} {t : Time}
    (he : rho.events[j]? = some (.deliver v O t)) {o : (Pr ep E).Object}
    (ho : o ∈ rho.releasesAt j) (i : Wire.Item (pubOf E).n) : o.msg ≠ .item i := by
  obtain ⟨hO, -⟩ := (queues_iff rho).mp (runQueues rho j v)
  simp only [Run.releasesAt, he] at ho
  rw [Run.deliver_eq] at ho
  set nd₁ : Model.Node (Pr ep E) :=
    ⟨(Pr ep E).process (rho.stateBefore j v).st O (digests rho.hash O),
      (rho.stateBefore j v).seen ++ [O]⟩
  have hO₁ : OutAc nd₁.st := outAc_iff.mpr fun c hc => outAc_iff.mp hO c hc
  rcases List.mem_append.mp ho with ho | ho
  · exact runDuties_items rho v [.receive t, .release]
      (fun d hd s h => by
        subst h; cases hd with | tail _ hd => cases hd with | tail _ hd => cases hd)
      nd₁ hO₁ o ho i
  · exact gossip_items rho _ _ t o ho i

end Engine

variable {r : (epbsSystem ep V).Run}

/-- The core of `held_att_released_before`: honesty is needed only at the events before the
cut. -/
private theorem held_att_released_before_core (hv : (epbsSystem ep V).Valid r)
    (hn : 0 < (pubOf r.1).n)
    {v : V} {j : Nat} {Y : Beacon (Fintype.card V)}
    (hY : Y ∈ (Reads.atCut r v (j + 1)).node.fg.tree) {a : Goldilocks.FG.Att (Fintype.card V)}
    (ha : a ∈ Y.fgPayload)
    (hon : ∀ e, e < j + 1 → r.2.key a.val ∉ r.2.faultyAt (evTime r.2 e)) :
    ∃ j' < j, ∃ t x, r.2.SendsAt (r.2.key a.val) j' t ∧ x ∈ r.2.releasesAt j' ∧
      x.msg = .data (.fg a) := by
  have hv' : r.2.ExecutionValid := hv
  -- a part communicated at an event before `j`
  have fin : ∀ {j0 : Nat} {τ : Time} {O : Wire.Object (pubOf r.1).n}, j0 < j →
      ((r.2.SendsAt v j0 τ ∧ O ∈ r.2.releasesAt j0) ∨
        r.2.events[j0]? = some (.deliver v O τ)) →
      ∀ {x : Wire.Object (pubOf r.1).n}, x ∈ O.parts → x.auth = .signed a.val .fg →
        x.msg = .data (.fg a) →
        ∃ j' < j, ∃ t x, r.2.SendsAt (r.2.key a.val) j' t ∧ x ∈ r.2.releasesAt j' ∧
          x.msg = .data (.fg a) := by
    intro j0 τ O hj0 hc x hx hxa hxm
    have hτ : evTime r.2 j0 = τ := by
      rcases hc with ⟨hs, -⟩ | h
      · exact sendsAt_time r.2 hs
      · exact evTime_of h
    obtain ⟨j', hj', t', hs', hx'⟩ :=
      signed_part_released r.2 hv' hc hx hxa (hτ ▸ hon j0 (by omega))
    exact ⟨j', by omega, t', x, hs', hx', hxm⟩
  obtain rfl | ⟨o, ho, i, hm, -, -, hatt⟩ :=
    prov_iff.mp ((treeFrom_stateBefore r.2 (hn' := hn) (j + 1) v).prov hY)
  · cases ha
  obtain ⟨x, hx, hxa, hxm⟩ := hatt a ha
  have hsig : r.2.signerOf x = some (r.2.key a.val) := by
    obtain ⟨au, m, cs⟩ := x
    change au = _ at hxa
    subst hxa
    rfl
  have hsrc : Src r.2 v (j + 1) o :=
    ((held_iff.mp (held_stateBefore r.2 (j + 1) v)).1 o ho).self
  rcases (src_iff r.2).mp hsrc with ⟨j0, hj0, O, τ, he, hoO⟩ | ⟨j0, hj0, τ, hs, hor⟩
  · have hτ : evTime r.2 j0 = τ := evTime_of he
    obtain ⟨j', t', hj', hs', hx'⟩ := hv'.unforgeable j0 v O τ he x
      (Model.Obj.Contains.trans hoO hx) _ hsig (hτ ▸ hon j0 hj0)
    exact ⟨j', by omega, t', x, hs', hx', hxm⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj0 with hj0 | rfl
  · exact fin hj0 (Or.inl ⟨hs, hor⟩) hx hxa hxm
  rcases hs with he | ⟨O, he⟩
  · have hxc := allParts_iff.mp (tick_item_fgIn r.2 he hor hm) x hx a hxm
    obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.mp hxc
    rcases (src_iff r.2).mp (allParts_iff.mp ((held_seen_stateBefore r.2 j0 v).2 y hy) x hxy) with
      ⟨j1, hj1, O, τ, he, hxO⟩ | ⟨j1, hj1, τ, hs, hxr⟩
    · exact fin hj1 (Or.inr he) hxO hxa hxm
    · exact fin hj1 (Or.inl ⟨hs, hxr⟩) (Model.Obj.Contains.refl x) hxa hxm
  · exact absurd hm (deliver_no_item r.2 he hor i)

/-- **An honest attestation in a block of a node's store at cut `j + 1` was released by its
signer at an event before `j`.** -/
theorem held_att_released_before (hv : (epbsSystem ep V).Valid r) (hn : 0 < (pubOf r.1).n)
    {v : V} {j : Nat} {Y : Beacon (Fintype.card V)}
    (hY : Y ∈ (Reads.atCut r v (j + 1)).node.fg.tree) {a : Goldilocks.FG.Att (Fintype.card V)}
    (ha : a ∈ Y.fgPayload) (hk : r.2.point.HonestAt (r.2.key a.val) r.2.horizon) :
    ∃ j' < j, ∃ t x, r.2.SendsAt (r.2.key a.val) j' t ∧ x ∈ r.2.releasesAt j' ∧
      x.msg = .data (.fg a) :=
  held_att_released_before_core hv hn hY ha fun e _ hf =>
    hk (r.2.faultyAt_mono (evTime_le_horizon r.2 hv e) hf)

/-- **`held_att_released_before` with the signer honest only at the cut** `j + 1` (within the
execution): every event the proof reads is before the cut. -/
theorem held_att_released_before_of_cut (hv : (epbsSystem ep V).Valid r)
    (hn : 0 < (pubOf r.1).n) {v : V} {j : Nat} (hj : j + 1 ≤ r.2.events.length)
    {Y : Beacon (Fintype.card V)}
    (hY : Y ∈ (Reads.atCut r v (j + 1)).node.fg.tree) {a : Goldilocks.FG.Att (Fintype.card V)}
    (ha : a ∈ Y.fgPayload) (hk : r.2.point.HonestAt (r.2.key a.val) (r.2.cutTime (j + 1))) :
    ∃ j' < j, ∃ t x, r.2.SendsAt (r.2.key a.val) j' t ∧ x ∈ r.2.releasesAt j' ∧
      x.msg = .data (.fg a) := by
  have hv' : r.2.ExecutionValid := hv
  have hjl : j < r.2.events.length := by omega
  have hcut : evTime r.2 j = r.2.cutTime (j + 1) := by
    rw [evTime_of (List.getElem?_eq_getElem hjl)]
    simp [Model.Run.cutTime, List.getElem?_eq_getElem hjl]
  exact held_att_released_before_core hv hn hY ha fun e he hf =>
    hk (r.2.faultyAt_mono (hcut ▸ evTime_mono r.2 hv' (by omega)) hf)

end Consensus.EpbsGoldilocks

end
