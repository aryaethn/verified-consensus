module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

public section

/-! # Nonfinal progress and the drain budget -/

namespace Consensus.EpbsGoldilocks

open Blocks
open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

/-- Full participation rules out an honest wake event strictly after GST. -/
theorem restart_event_le_gst_of_healthy {g t : Time} {y : V}
    (hv : (epbsSystem ep V).Valid r)
    (hh : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (he : Event.restart y t ∈ r.2.events) : t ≤ max g 0 := by
  by_contra! hgt
  have ht : t ≤ r.2.horizon := (hv.in_horizon _ he).2
  have hy : r.2.point.HonestAt y t := hv.honest_only _ he
  have hprev : t - 1 ≤ t := Int.sub_le_self _ (by decide)
  have hy' : r.2.point.HonestAt y (t - 1) := fun hf =>
    hy (r.2.faultyAt_mono hprev hf)
  have hg : max g 0 ≤ t - 1 := Int.le_sub_one_of_lt hgt
  have ha := hh.2.1.2 y (t - 1) hg (hprev.trans ht) hy'
  have hw := (hv.restart_at_wake y t he).2
  exact Bool.noConfusion (ha.symm.trans hw.2)

private theorem restartTime_le_atCut {bound : Time} (v : V) (i : Nat)
    (hbound : ∀ j < i, ∀ t, r.2.events[j]? = some (.restart v t) → t ≤ bound) :
    (r.2.stateBefore i v).st.node.ac.restartTime ≤ (bound : WithBot Time) := by
  let Q := fun L : Family.Local ep (pubOf r.1) => L.node.ac.restartTime ≤ (bound : WithBot Time)
  have ha (L : Family.Local ep (pubOf r.1)) (d : Duty) (h : Q L) : Q (Family.act L d).1 := by
    unfold Q at h ⊢
    rwa [act_restartTime]
  have hr (L : Family.Local ep (pubOf r.1)) o ds (h : Q L) : Q (Family.recordOwn L o ds) := by
    unfold Q at h ⊢
    rwa [recordOwn_restartTime]
  induction i with
  | zero => exact bot_le
  | succ i ih =>
    have hprev := ih (fun j hj => hbound j (hj.trans (Nat.lt_succ_self i)))
    cases he : r.2.events[i]? with
    | none =>
      have hlen : r.2.events.length ≤ i := List.getElem?_eq_none_iff.mp he
      unfold Run.stateBefore at hprev ⊢
      rwa [List.take_of_length_le (hlen.trans (Nat.le_succ i)), ← List.take_of_length_le hlen]
    | some e =>
      rw [r.2.stateBefore_succ he]
      by_cases hw : e.node = v
      · cases e with
        | tick w t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          exact r.2.tick_invariant Q _ v t (fun L d _ => ha L d) (fun L o ds _ => hr L o ds) hprev
        | deliver w o t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          exact r.2.deliver_invariant Q _ v o t
            (fun L d _ => ha L d) (fun L x ds _ => hr L x ds) hprev
        | restart w t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          exact WithBot.coe_le_coe.mpr (hbound i (Nat.lt_succ_self i) t he)
      · cases e <;> simp only [Event.node] at hw <;>
        rw [Run.step, Function.update_of_ne (Ne.symm hw)] <;> exact hprev

/-- A selected honest proposer has a real tick at the opening. Its restart
time is already old enough to satisfy the preceding-slot join check. -/
theorem exists_opening_tick {g : Time} {s : Nat} {k : Fin (Fintype.card V)}
    (hv : (epbsSystem ep V).Valid r)
    (hh : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s) (hz : slotStart r s ≤ r.2.horizon)
    (hk : r.2.point.HonestAt (r.2.key k) (slotStart r s)) :
    ∃ i, r.2.events[i]? = some (.tick (r.2.key k) (slotStart r s)) ∧
      (r.2.stateBefore i (r.2.key k)).st.node.ac.restartTime ≤
        (slotStart r s - 4 * r.1.ΔAC : Time) := by
  have hΔ := r.1.ΔAC_pos
  have hg₀ := le_max_right g 0
  have hgt : max g 0 ≤ slotStart r s := by linarith only [hg, hΔ]
  have hz₀ : 0 ≤ slotStart r s := hg₀.trans hgt
  have hawake := hh.2.1.2 (r.2.key k) (slotStart r s) hgt hz hk
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (hv.tick_total _ _ hz₀ hz hk hawake)
  refine ⟨i, hi, restartTime_le_atCut _ i (fun j _ u hj => ?_)⟩
  have hu := restart_event_le_gst_of_healthy hv hh (List.mem_iff_getElem?.mpr ⟨j, hj⟩)
  linarith only [hg, hu]

omit [DecidableEq V] in
private theorem proposal_candidate {p : Model.Public} (L : Family.Local ep p) (s : Nat)
    (hj : AC.joined (Family.params L) (eraseState L.node.ac) L.time) :
    ∃ item : Wire.Item p.n, item.slot = s ∧
      (Family.act L (.propose s)).2 = [(.item item, L.seen.filter fun o => o.auth ≠ .none)] := by
  classical
  let a := AC.proposal (Family.params L) (eraseState L.node.ac)
    (eraseFrame (Goldilocks.Node.frame L.node)) L.time
  have hr : (Goldilocks.Node.acProposal L.node L.time).2.2 = a.2 := rfl
  simp only [Family.act, hr, a, AC.proposal, hj, not_true_eq_false, ↓reduceIte]
  exact ⟨_, rfl, rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem proposal_released (v : V) (nd : Model.Node (RunProto r)) (s : Nat)
    (hk : r.2.ownKey v ∈ r.2.sel (.proposer s))
    (hj : AC.joined (Family.params nd.st) (eraseState nd.st.node.ac) nd.st.time)
    (hseen : nd.st.seen ⊆ closure nd.seen) :
    ∃ item : Wire.Item (Fintype.card V), ∃ o ∈ (r.2.dutyStep v nd (.propose s)).2,
      item.slot = s ∧ o.msg = .item item ∧ o.auth = .signed (r.2.ownKey v) (.proposer s) := by
  classical
  obtain ⟨item, hs, hc⟩ := proposal_candidate nd.st s hj
  let o : (RunProto r).Object := .mk (.signed (r.2.ownKey v) (.proposer s))
    (.item item) (nd.st.seen.filter fun x => x.auth ≠ .none)
  have hcan : r.2.signedCandidate v (.propose s) (Family.act nd.st (.propose s)).2 = [o] := by
    rw [hc]
    simp only [Run.signedCandidate]
    change (if r.2.ownKey v ∈ r.2.sel (.proposer s) then
      [(.item item, nd.st.seen.filter fun x => x.auth ≠ .none)].filterMap (fun (m, cs) =>
        if r.2.ownKey v ∈ r.2.sel ((RunProto r).candidateRole (.propose s) m) then
          some (.mk (.signed (r.2.ownKey v) ((RunProto r).candidateRole (.propose s) m)) m cs)
        else none) else []) = [o]
    rw [ite_eq_left hk]
    simp only [List.filterMap_cons, List.filterMap_nil]
    have hrole : (RunProto r).candidateRole (.propose s) (.item item) = .proposer s :=
      congrArg Role.proposer hs
    rw [hrole, ite_eq_left hk]
    rfl
  have hReady : releasable nd.seen o = true :=
    List.all_eq_true.mpr (fun x hx => decide_eq_true (hseen (List.mem_filter.mp hx).1))
  have hDep : (RunProto r).dependencies.ready (closure nd.seen) o = true := rfl
  refine ⟨item, o, ?_, hs, rfl, rfl⟩
  have hsel : r.2.ownKey v ∈ r.2.sel ((RunProto r).role (.propose s)) := hk
  rw [r.2.dutyStep_eq, ite_eq_left hsel]
  change o ∈ (releaseAll (RunProto r) r.2.hash (r.2.ownKey v) _
    (r.2.signedCandidate v (.propose s) (Family.act nd.st (.propose s)).2)).2
  rw [hcan, releaseAll, hReady, hDep]
  exact List.mem_cons_self

private theorem opening_duties {s : Nat} (hs : 0 < s) :
    (RunProto r).duties (slotStart r s) =
      [.tick (slotStart r s), .propose s, .receive (slotStart r s), .release, .attest, .retry] := by
  let Δ := r.1.ΔAC
  have hL : 0 < 4 * Δ := Int.mul_pos (by decide) r.1.ΔAC_pos
  have ht := Int.mul_pos hL (show 0 < (s : Int) by exact_mod_cast hs)
  have h₂ : (0 : Int) ≠ 2 * Δ := ne_of_lt (Int.mul_pos (by decide) r.1.ΔAC_pos)
  change [.tick (4 * Δ * s)] ++
      (if 4 * Δ * s > 0 ∧ (4 * Δ * s) % (4 * Δ) = 0 then
        [Duty.propose ((4 * Δ * s) / (4 * Δ)).toNat] else []) ++
      (if (4 * Δ * s) % (4 * Δ) = 2 * Δ then
        [Duty.offer (((4 * Δ * s) / (4 * Δ)).toNat + 1)] else []) ++ _ = _
  simp [Int.mul_emod_right, Int.mul_ediv_cancel_left _ hL.ne', ht, h₂]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem joined_after_opening_tick {s i : Nat} {v : V}
    (hstart : (r.2.stateBefore i v).st.node.ac.restartTime ≤
      (slotStart r s - 4 * r.1.ΔAC : Time)) :
    let t := slotStart r s
    let start := r.2.stateBefore i v
    let pre : Model.Node (RunProto r) :=
      ⟨(RunProto r).clock start.st t (mempool r.2.inbox v t), start.seen⟩
    let mid := (r.2.dutyStep v pre (.tick t)).1
    AC.joined (Family.params mid.st) (eraseState mid.st.node.ac) mid.st.time := by
  let t := slotStart r s
  let start := r.2.stateBefore i v
  let pre : Model.Node (RunProto r) :=
    ⟨(RunProto r).clock start.st t (mempool r.2.inbox v t), start.seen⟩
  let Q := fun L : Family.Local ep (pubOf r.1) => L.time = t ∧
    L.node.ac.restartTime ≤ (t - 4 * r.1.ΔAC : Time)
  have hpre : Q pre.st := ⟨rfl, hstart⟩
  have hmid : Q (r.2.dutyStep v pre (.tick t)).1.st := by
    rw [r.2.dutyStep_eq]
    split
    · refine releaseAll_invariant (P := RunProto r) Q _ _ _ _ ?_ ?_
      · intro L o ds _ hL
        exact ⟨(congrArg Prod.snd (Family.recordOwn_key_time L o ds)).trans hL.1,
          recordOwn_restartTime L o ds ▸ hL.2⟩
      · change Q (Family.act pre.st (.tick t)).1
        exact ⟨rfl, act_restartTime pre.st (.tick t) ▸ hpre.2⟩
    · exact hpre
  let L := (r.2.dutyStep v pre (.tick t)).1.st
  change AC.joined (Family.params L) (eraseState L.node.ac) L.time
  have hL : 0 < 4 * r.1.ΔAC := Int.mul_pos (by decide) r.1.ΔAC_pos
  have ht : 0 ≤ t := Int.mul_nonneg hL.le (Int.natCast_nonneg s)
  have hz : L.time = t := hmid.1
  have hs := ProtocolBlocks.slot_eq (Family.params L) ht
  change _ = t / (4 * r.1.ΔAC) at hs
  rw [show t = 4 * r.1.ΔAC * s from rfl, Int.mul_ediv_cancel_left _ hL.ne'] at hs
  change ((Family.params L).slot t : Int) = s at hs
  unfold AC.joined
  rw [hz, hs]
  change L.node.ac.restartTime ≤ (↑(4 * r.1.ΔAC * ((s : Time) - 1)) : WithBot Time)
  rw [mul_sub, mul_one]
  exact hmid.2

set_option backward.isDefEq.respectTransparency false in
/-- The joined proposer duty produces an actual signed proposal, provided the pre-duty
engine holdings cover the protocol-local objects it carries. -/
private theorem proposed_of_joined_duty {s i : Nat} {k : Fin (Fintype.card V)}
    (hs : 0 < s) (hk : k ∈ r.2.sel (.proposer s))
    (he : r.2.events[i]? = some (.tick (r.2.key k) (slotStart r s)))
    (ha : r.1.awake (r.2.key k) (slotStart r s) = true)
    (hstart : (r.2.stateBefore i (r.2.key k)).st.node.ac.restartTime ≤
      (slotStart r s - 4 * r.1.ΔAC : Time))
    (hmid : let v := r.2.key k
      let t := slotStart r s
      let start := r.2.stateBefore i v
      let P := protoOf (epbsFamily ep) r.1
      let pre : Model.Node P := ⟨P.clock start.st t (mempool r.2.inbox v t), start.seen⟩
      let mid := (r.2.dutyStep v pre (.tick t)).1
      mid.st.seen ⊆ closure mid.seen) : ∃ B, Proposed ep r i B ∧ B.proposer = k ∧ B.slot = s := by
  let v := r.2.key k
  let t := slotStart r s
  let start := r.2.stateBefore i v
  let pre : Model.Node (RunProto r) :=
    ⟨(RunProto r).clock start.st t (mempool r.2.inbox v t), start.seen⟩
  let mid := (r.2.dutyStep v pre (.tick t)).1
  have hkey : r.2.ownKey v = k := r.2.key.symm_apply_apply _
  have hsel : r.2.ownKey v ∈ r.2.sel (.proposer s) := hkey.symm ▸ hk
  have hj := joined_after_opening_tick hstart
  obtain ⟨item, o, ho, his, hom, hoa⟩ := proposal_released v mid s hsel hj hmid
  let B := item.beacon ep.genesisRoot (r.2.hash item) k
  have hBs : B.slot = s := his
  have hm : o ∈ r.2.releasesAt i := by
    simp only [Run.releasesAt, he]
    rw [r.2.tick_of_awake start v t ha]
    apply List.mem_append_left
    rw [opening_duties hs, r.2.runDuties_cons]
    apply List.mem_append_right
    rw [r.2.runDuties_cons]
    exact List.mem_append_left _ ho
  refine ⟨B, ⟨?_, o, hm, item, hom, ?_, rfl⟩, rfl, hBs⟩
  · rw [hBs]
    exact he
  · rw [hoa, hkey, hBs]
    rfl

private theorem ready_opening_restart_bound {s i : Nat} {v : V}
    (hv : (epbsSystem ep V).Valid r) (hr : ReadyRead ep r v (slotStart r s))
    (he : r.2.events[i]? = some (.tick v (slotStart r s))) :
    (r.2.stateBefore i v).st.node.ac.restartTime ≤
      (slotStart r s - 4 * r.1.ΔAC : Time) := by
  apply restartTime_le_atCut v i
  intro j hj u hrestart
  obtain ⟨hl, hj'⟩ := List.getElem?_eq_some_iff.mp hrestart
  obtain ⟨hi, hi'⟩ := List.getElem?_eq_some_iff.mp he
  have order := List.pairwise_iff_getElem.mp hv.sorted j i hl hi hj
  rw [hj', hi'] at order
  have htime : u ≤ slotStart r s := order.elim LT.lt.le fun h => h.1.le
  have hΔ := r.1.ΔAC_pos
  by_contra! hlate
  obtain ⟨hu, _, hnot⟩ := hv.restart_at_wake v u (List.mem_iff_getElem?.mpr ⟨j, hrestart⟩)
  have lower : max 0 (slotStart r s - (epbsSystem ep V).cDur (epbsContract ep) r - 1) ≤
      u - 1 := by
    change max 0 (slotStart r s - 19 * r.1.ΔAC - 1) ≤ u - 1
    exact max_le (Int.le_sub_one_of_lt hu) (by linarith only [hlate, hΔ])
  have hup : u - 1 ≤ slotStart r s := (Int.sub_le_self _ (by decide)).trans htime
  have hread := hr.2.2.2 (u - 1) lower hup
  exact Bool.noConfusion (hread.symm.trans hnot)

private def HeldAt {p : Model.Public} (held : Set (Wire.Object p.n))
    (L : Family.Local ep p) : Prop :=
  (∀ o ∈ L.seen, o ∈ held) ∧ (∀ x ∈ L.pending ++ L.inbox, ∀ o ∈ x.1.parts, o ∈ held)

private theorem HeldAt.ingest {p : Model.Public} {held : Set (Wire.Object p.n)}
    {L : Family.Local ep p} (h : HeldAt held L) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) (ho : ∀ x ∈ o.parts, x ∈ held) :
    HeldAt held (Family.ingest L o ds) := by
  classical
  unfold Family.ingest
  split; · exact h
  split; · exact h
  split; · exact h
  split
  · refine ⟨h.1, ?_⟩
    intro x hx z hz
    split at hx
    · exact h.2 x hx z hz
    · rw [List.append_assoc] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h.2 x (List.mem_append_left _ hx) z hz
      · rcases List.mem_append.mp hx with hx | hx
        · obtain rfl := List.mem_singleton.mp hx
          exact ho z hz
        · exact h.2 x (List.mem_append_right _ hx) z hz
  · let U : Family.Local ep p := {L with
      seen := o :: L.seen
      relay := if o.auth = Auth.none then L.relay else o :: L.relay}
    have hU : HeldAt held U :=
      ⟨fun x hx => (List.mem_cons.mp hx).elim (fun e => e.symm ▸ ho o (Obj.Contains.refl _))
        (h.1 x), h.2⟩
    have hite (c : Prop) [Decidable c] (a b : Family.Local ep p)
        (ha : HeldAt held a) (hb : HeldAt held b) : HeldAt held (if c then a else b) := by
      split <;> assumption
    dsimp only
    repeat' split
    all_goals first | exact hU | exact hite _ _ _ hU hU

private theorem HeldAt.release {p : Model.Public} {held : Set (Wire.Object p.n)}
    {L : Family.Local ep p} (h : HeldAt held L) : HeldAt held (Family.release L) := by
  unfold Family.release
  dsimp only
  split <;> exact h

private theorem HeldAt.retry {p : Model.Public} {held : Set (Wire.Object p.n)}
    {L : Family.Local ep p} (h : HeldAt held L) (n : Nat) : HeldAt held (Family.retry n L) := by
  classical
  induction n generalizing L with
  | zero => exact h
  | succ n ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e he
      have h' : HeldAt held {L with pending := L.pending.erase e} :=
        ⟨h.1, fun f hf => h.2 f (by
          rcases List.mem_append.mp hf with hf | hf
          · exact List.mem_append_left _ (List.mem_of_mem_erase hf)
          · exact List.mem_append_right _ hf)⟩
      exact ih (h'.ingest e.1 e.2
        (h.2 e (List.mem_append_left _ (List.mem_of_find?_eq_some he)))).release

private theorem HeldAt.process {p : Model.Public} {held : Set (Wire.Object p.n)}
    {L : Family.Local ep p} (h : HeldAt held L) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) (ho : ∀ x ∈ o.parts, x ∈ held) :
    HeldAt held (Family.process L o ds) := by
  exact List.foldlRecOn (motive := HeldAt held) _ _
    (show HeldAt held (Family.noteProposals L o.parts ds) from h) fun _ hU x hx => by
    have hpart : ∀ y ∈ x.parts, y ∈ held :=
      fun y hy => ho y (Obj.Contains.trans (List.mem_reverse.mp hx) hy)
    exact (hU.ingest x ds hpart).release.retry _

private theorem HeldAt.recordOwn {p : Model.Public} {held : Set (Wire.Object p.n)}
    {L : Family.Local ep p} (h : HeldAt held L) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) (ho : ∀ x ∈ o.parts, x ∈ held) :
    HeldAt held (Family.recordOwn L o ds) := by
  classical
  let R := Family.noteProposals L [o] ds
  have hR : HeldAt held R := h
  let W := Family.release (Family.ingest R o ds)
  have hU (n : Nat) : HeldAt held (Family.retry n W) := (hR.ingest o ds ho).release.retry _
  unfold Family.recordOwn
  dsimp only
  generalize he : Family.retry (if L.atTick then 0 else W.pending.length) W = U
  repeat' split
  all_goals (subst he; first | exact hU _ |
    exact (show HeldAt held (Family.publish _ none _) from hU _).retry _)

private theorem HeldAt.act {p : Model.Public} {held : Set (Wire.Object p.n)}
    {L : Family.Local ep p} (h : HeldAt held L) (d : Duty) :
    HeldAt held (Family.act L d).1 := by
  classical
  cases d with
  | receive t =>
    let U : Family.Local ep p := {L with inbox := [], time := t}
    have hU : HeldAt held U :=
      ⟨h.1, fun x hx => h.2 x (List.mem_append_left _ (by simpa [U] using hx))⟩
    exact List.foldlRecOn (motive := HeldAt held) L.inbox (fun W (o, ds) => Family.process W o ds)
      hU (fun _ hw (o, ds) he => hw.process o ds (h.2 _ (List.mem_append_right _ he)))
  | release => exact h.release
  | retry => exact h.retry _
  | tick _ => exact h
  | propose _ | offer _ => simp only [Family.act]; split <;> exact h
  | attest =>
    simp only [Family.act]
    split; · exact h
    split; · exact h
    split <;> exact h

private theorem heldAt_closure_parts {seen : List (RunProto r).Object}
    {o x : (RunProto r).Object} (ho : o ∈ closure seen) (hx : x ∈ o.parts) : x ∈ closure seen := by
  obtain ⟨p, hp, hpo⟩ := (mem_closure_iff _ _).mp ho
  exact (mem_closure_iff _ _).mpr ⟨p, hp, hpo.trans hx⟩

set_option backward.isDefEq.respectTransparency false in
private theorem heldAt_releaseAll (v : V) (nd : Model.Node (RunProto r))
    (cs : List (RunProto r).Object) (h : HeldAt {o | o ∈ closure nd.seen} nd.st) :
    let mid := releaseAll (RunProto r) r.2.hash (r.2.ownKey v) nd cs
    HeldAt {o | o ∈ closure mid.1.seen} mid.1.st := by
  induction cs generalizing nd with
  | nil => exact h
  | cons c cs ih =>
    simp only [releaseAll]
    split
    · apply ih
      have incl {x : (RunProto r).Object} (hx : x ∈ closure nd.seen) :
          x ∈ closure (nd.seen ++ [c]) := closure_mono (fun _ hx => List.mem_append_left _ hx) hx
      have hc : c ∈ closure (nd.seen ++ [c]) := mem_closure_of_mem (by simp)
      exact HeldAt.recordOwn ⟨fun _ hx => incl (h.1 _ hx), fun _ hx _ hx' => incl (h.2 _ hx _ hx')⟩
        c _ (fun _ hx => heldAt_closure_parts hc hx)
    · exact ih nd h

set_option backward.isDefEq.respectTransparency false in
private theorem heldAt_dutyStep (v : V) (nd : Model.Node (RunProto r)) (d : Duty)
    (h : HeldAt {o | o ∈ closure nd.seen} nd.st) :
    let mid := r.2.dutyStep v nd d
    HeldAt {o | o ∈ closure mid.1.seen} mid.1.st := by
  dsimp only
  rw [r.2.dutyStep_eq]
  split
  · exact heldAt_releaseAll v _ _ (h.act d)
  · exact h

set_option backward.isDefEq.respectTransparency false in
private theorem heldAt_runDuties (v : V) (nd : Model.Node (RunProto r)) (ds : List Duty)
    (h : HeldAt {o | o ∈ closure nd.seen} nd.st) :
    let mid := r.2.runDuties v nd ds
    HeldAt {o | o ∈ closure mid.1.seen} mid.1.st := by
  induction ds generalizing nd with
  | nil => exact h
  | cons d ds ih =>
    dsimp only
    rw [r.2.runDuties_cons]
    exact ih _ (heldAt_dutyStep v nd d h)

set_option backward.isDefEq.respectTransparency false in
private theorem heldAt_stateBefore (v : V) (i : Nat) :
    let nd := r.2.stateBefore i v
    HeldAt {o | o ∈ closure nd.seen} nd.st := by
  induction i with
  | zero =>
    refine ⟨?_, ?_⟩ <;> intro _ h <;> cases h
  | succ i ih =>
    cases he : r.2.events[i]? with
    | none =>
      have hlen : r.2.events.length ≤ i := List.getElem?_eq_none_iff.mp he
      simp only [Run.stateBefore, List.take_of_length_le (hlen.trans (Nat.le_succ i))]
      simpa only [Run.stateBefore, List.take_of_length_le hlen] using ih
    | some e =>
      dsimp only
      rw [r.2.stateBefore_succ he]
      by_cases hw : e.node = v
      · cases e with
        | tick w t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          let nd := r.2.stateBefore i v
          let U : Model.Node (RunProto r) :=
            ⟨(RunProto r).clock nd.st t (mempool r.2.inbox v t), nd.seen⟩
          have hU : HeldAt {o | o ∈ closure U.seen} U.st := ih
          cases ha : r.1.awake v t
          · rw [r.2.tick_of_asleep nd v t ha]
            exact hU
          · rw [r.2.tick_of_awake nd v t ha]
            exact heldAt_releaseAll v _ _ (heldAt_runDuties v U _ hU)
        | deliver w o t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          let nd := r.2.stateBefore i v
          let U : Model.Node (RunProto r) :=
            ⟨(RunProto r).process nd.st o (digests r.2.hash o), nd.seen ++ [o]⟩
          have incl {x : (RunProto r).Object} (hx : x ∈ closure nd.seen) : x ∈ closure U.seen :=
            closure_mono (fun _ hx => List.mem_append_left _ hx) hx
          have ho : o ∈ closure U.seen := mem_closure_of_mem (by change o ∈ nd.seen ++ [o]; simp)
          have hU : HeldAt {x | x ∈ closure U.seen} U.st := by
            refine ⟨fun _ hx => incl (ih.1 _ hx), ?_⟩
            intro x hx z hz
            let entry : Wire.Object (Fintype.card V) × List (Wire.Item (Fintype.card V) × Nat) :=
              (o, digests r.2.hash o)
            change x ∈ nd.st.pending ++ (nd.st.inbox ++ [entry]) at hx
            rw [← List.append_assoc] at hx
            rcases List.mem_append.mp hx with hx | hx
            · exact incl (ih.2 _ hx _ hz)
            · obtain rfl := List.mem_singleton.mp hx
              exact heldAt_closure_parts ho hz
          rw [r.2.deliver_eq nd v o t]
          exact heldAt_releaseAll v _ _ (heldAt_runDuties v U _ hU)
        | restart w t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          exact ⟨ih.1, fun _ h => nomatch h⟩
      · cases e <;> simp only [Event.node] at hw <;>
        rw [Run.step, Function.update_of_ne (Ne.symm hw)] <;> exact ih

/-- A ready validator selected at a positive slot releases a proposal of that
slot. This uses the readiness window, not Healthy participation. -/
theorem exists_proposed_of_ready {s : Nat} {k : Fin (Fintype.card V)}
    (hs : 0 < s) (hk : k ∈ r.2.sel (.proposer s)) (hv : (epbsSystem ep V).Valid r)
    (hr : ReadyRead ep r (r.2.key k) (slotStart r s)) :
    ∃ i B, Proposed ep r i B ∧ B.proposer = k ∧ B.slot = s := by
  let t := slotStart r s
  let v := r.2.key k
  have ha := hr.2.2.2 t (max_le hr.1 (by
    have hΔ := r.1.ΔAC_pos
    change t - 19 * r.1.ΔAC - 1 ≤ t
    linarith only [hΔ])) le_rfl
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (hv.tick_total v t hr.1 hr.2.1 hr.2.2.1 ha)
  let start := r.2.stateBefore i v
  let pre : Model.Node (RunProto r) :=
    ⟨(RunProto r).clock start.st t (mempool r.2.inbox v t), start.seen⟩
  have hh : HeldAt {o | o ∈ closure pre.seen} pre.st := heldAt_stateBefore v i
  have hm := heldAt_dutyStep v pre (.tick t) hh
  exact ⟨i, proposed_of_joined_duty hs hk hi ha (ready_opening_restart_bound hv hr hi) hm.1⟩

/-- A reset signature strictly after the snapshot is itself the real post-snapshot event
required by the drain premise. -/
theorem post_snapshot_event_of_reset {g a : Time} (hr : IsReset r g a)
    (ha : resetCut r g < a) :
    ∃ i < r.2.events.length, resetCut r g < evtTime r i ∧ evtTime r i ≤ a := by
  obtain ⟨⟨_, i, _, _, ⟨_, hi, _⟩, _, hia⟩, _⟩ := hr
  exact ⟨i, hi, hia ▸ ha, hia.le⟩

private theorem gst_delay_le_resetCut (g : Time) : max g 0 + r.1.ΔAC ≤ resetCut r g := by
  let Δ := r.1.ΔAC
  let t := max g 0
  have hΔ : 0 < Δ := r.1.ΔAC_pos
  have hL : 0 < 4 * Δ := Int.mul_pos (by decide) hΔ
  have hq : 0 ≤ t / (4 * Δ) := Int.ediv_nonneg (le_max_right g 0) hL.le
  have hmod := Int.emod_lt_of_pos t hL
  have hdiv := Int.emod_add_mul_ediv t (4 * Δ)
  change t + Δ ≤ 4 * Δ * (((t / (4 * Δ)).toNat + 3 : Nat) : Time)
  push_cast
  rw [Int.toNat_of_nonneg hq]
  nlinarith only [hΔ, hmod, hdiv]

/-- Nonfinal progress supplies a positive opening slot in every complete progress
window. This selects the proposer; it does not yet assert an actual proposal. -/
theorem exists_ready_proposer_slot_of_nonfinal_prog {cap : Capability}
    (hc : cap = .available ∨ cap = .stable) {X : ℕ+} {ready stop t : Time}
    (hp : (epbsSystem ep V).prog (epbsProgress ep V) (epbsContract ep) cap X ready stop r)
    (ht : max ready 0 ≤ t) (hstop : t + (X : Time) * (4 * r.1.ΔAC) ≤ stop)
    (hhorizon : t + (X : Time) * (4 * r.1.ΔAC) ≤ r.2.horizon) :
    ∃ s, t < slotStart r s ∧ slotStart r s ≤ t + (X : Time) * (4 * r.1.ΔAC) ∧
      (r.2.sel (.proposer s)).Nonempty ∧ ∀ k ∈ r.2.sel (.proposer s),
        r.2.point.Ready ((epbsSystem ep V).cDur (epbsContract ep) r) (r.2.key k) (slotStart r s) ∧
        r.2.point.HonestAt (r.2.key k) (r.2.point.lookAhead r.1.ΔAC (slotStart r s)) := by
  have hr : PatternRecurrence r.2.point r.2.key (fun s => r.2.sel (.proposer s))
      ⟨4 * r.1.ΔAC, Int.mul_pos (by decide) r.1.ΔAC_pos⟩
      ⟨Pattern.single, X, 1⟩ ((epbsSystem ep V).cDur (epbsContract ep) r) ready stop := by
    rcases hc with rfl | rfl <;> exact hp
  have hlen : (⟨Pattern.single, X, 1⟩ : Recurrence).len = X := rfl
  rw [PatternRecurrence, hlen] at hr
  obtain ⟨s, hs, hu, hsel⟩ := hr t ht hstop hhorizon
  refine ⟨s, ?_, ?_, ?_⟩
  · simpa only [TimeGrid.slotTime, slotStart, mul_comm (s : Time)] using hs
  · simpa only [TimeGrid.slotTime, slotStart, mul_comm (s : Time)] using hu
  · have hΔ : r.2.point.env.ΔAC = r.1.ΔAC := rfl
    simpa only [Nat.add_zero, Nat.cast_one, one_mul, TimeGrid.slotTime, slotStart,
      mul_comm (s : Time), HonestReadyIn, hΔ] using hsel 0 (List.mem_singleton_self 0)

private theorem slotStart_drain_bounds {a : Time} (ha : 0 ≤ a) :
    a < slotStart r (drainTime ep r a) ∧
      slotStart r (drainTime ep r a) ≤ a + (8 * ep.k + 20 : Nat) * r.1.ΔAC := by
  let Δ := r.1.ΔAC
  have hΔ : 0 < Δ := r.1.ΔAC_pos
  have hL : 0 < 4 * Δ := Int.mul_pos (by decide) hΔ
  have hq : 0 ≤ a / (4 * Δ) := Int.ediv_nonneg ha hL.le
  have hmod := Int.emod_lt_of_pos a hL
  have hmod₀ := Int.emod_nonneg a hL.ne'
  have hdiv := Int.emod_add_mul_ediv a (4 * Δ)
  change a < 4 * Δ * (((a / (4 * Δ)).toNat + 2 * ep.k + 5 : Nat) : Time) ∧
    4 * Δ * (((a / (4 * Δ)).toNat + 2 * ep.k + 5 : Nat) : Time) ≤
      a + ((8 * ep.k + 20 : Nat) : Time) * Δ
  push_cast
  rw [Int.toNat_of_nonneg hq]
  have h := mul_nonneg (Int.natCast_nonneg ep.k) hΔ.le
  constructor <;> nlinarith only [h, hΔ, hmod, hmod₀, hdiv]

/-- The reset coefficient leaves a complete nonfinal proposer window after both readiness
and the drain, with enough time left over to read the opening. -/
theorem exists_ready_opening_slot {cap : Capability} (hc : cap = .available ∨ cap = .stable)
    {g a : Time} {X : ℕ+} (hparam : 3 * ep.fgSlots ≤ ep.timeout) (ha : 0 ≤ a)
    (hab : a ≤ (epbsSystem ep V).ready (epbsContract ep) g r + (resetCoeff ep X : Time) * r.1.ΔAC)
    (hp : (epbsSystem ep V).prog (epbsProgress ep V) (epbsContract ep) cap X
      ((epbsSystem ep V).ready (epbsContract ep) g r)
      ((epbsSystem ep V).heal (epbsContract ep) cap X g r) r)
    (hhorizon : (epbsSystem ep V).heal (epbsContract ep) cap X g r ≤ r.2.horizon) :
    ∃ s, drainTime ep r a ≤ s ∧ max g 0 + 4 * r.1.ΔAC ≤ slotStart r s ∧
      slotStart r s + 6 * r.1.ΔAC + 2 ≤ (epbsSystem ep V).heal (epbsContract ep) cap X g r ∧
      (r.2.sel (.proposer s)).Nonempty ∧ ∀ k ∈ r.2.sel (.proposer s),
        r.2.point.Ready ((epbsSystem ep V).cDur (epbsContract ep) r) (r.2.key k) (slotStart r s) ∧
        r.2.point.HonestAt (r.2.key k) (slotStart r s + r.1.ΔAC) := by
  let Δ := r.1.ΔAC
  have hΔ : 0 < Δ := r.1.ΔAC_pos
  let ready := (epbsSystem ep V).ready (epbsContract ep) g r
  let heal := (epbsSystem ep V).heal (epbsContract ep) cap X g r
  let t := max ready (slotStart r (drainTime ep r a))
  have hready : ready = max g 0 + 19 * Δ + 1 := rfl
  have hheal : heal = max g 0 + ((epbsContract ep).params.heal cap X : Time) * Δ := rfl
  have hr₀ : 0 ≤ ready := by
    rw [hready]
    linarith only [hΔ, le_max_right g 0]
  have hbudget := Int.mul_le_mul_of_nonneg_right
    (Int.ofNat_le.mpr (resetCoeff_fits ep X cap hparam)) hΔ.le
  push_cast at hbudget
  have hbound := (slotStart_drain_bounds (r := r) ha).2
  push_cast at hbound
  have htime : t + (X : Time) * (4 * Δ) + 6 * Δ + 2 ≤ heal := by
    have hR := mul_nonneg (Int.natCast_nonneg (resetCoeff ep X)) hΔ.le
    have hk := mul_nonneg (Int.natCast_nonneg ep.k) hΔ.le
    have hΔ₁ : 1 ≤ Δ := hΔ
    change a ≤ ready + (resetCoeff ep X : Time) * Δ at hab
    change slotStart r (drainTime ep r a) ≤ a + (8 * (ep.k : Time) + 20) * Δ at hbound
    dsimp only [t]
    rw [← max_add_add_right, ← max_add_add_right, ← max_add_add_right]
    refine max_le ?_ ?_ <;> nlinarith only [hready, hheal, hbudget, hab, hbound, hΔ₁, hR, hk]
  have ht : max ready 0 ≤ t := (max_eq_left hr₀).symm ▸ le_max_left _ _
  have hstop : t + (X : Time) * (4 * Δ) ≤ heal := by linarith only [htime, hΔ]
  obtain ⟨s, hs, hu, hne, hsel⟩ := exists_ready_proposer_slot_of_nonfinal_prog hc hp ht hstop
    (hstop.trans hhorizon)
  have hread : slotStart r s + 6 * Δ + 2 ≤ heal := by linarith only [hu, htime]
  have hslot : drainTime ep r a ≤ s := by
    have hlt := (le_max_right ready (slotStart r (drainTime ep r a))).trans_lt hs
    by_contra! h
    have hL : 0 ≤ 4 * Δ := by positivity
    have hmul := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h.le) hL
    exact hlt.not_ge hmul
  refine ⟨s, hslot, ?_, hread, hne, ?_⟩
  · linarith only [hready, le_max_left ready (slotStart r (drainTime ep r a)), hs, hΔ]
  · intro k hk
    obtain ⟨hr, hh⟩ := hsel k hk
    have hlook : slotStart r s + Δ ≤ r.2.horizon := by linarith only [hread, hhorizon, hΔ]
    exact ⟨hr, (min_eq_left hlook) ▸ hh⟩

/-- Assemble the drained premise from an observed reset, its bounded service, and the
existence of a post-snapshot event by the reset. -/
theorem drainedAt_of_reset_service {g a z : Time} {u : Nat}
    (hparam : ep.fgSlots ≤ ep.timeout)
    (hh : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (ha : max g 0 + r.1.ΔAC ≤ a) (hr : IsReset r g a)
    (hsnap : ∃ k < r.2.events.length, resetCut r g < evtTime r k ∧ evtTime r k ≤ a)
    (hs : NetService r g z) (hc : CatchRun r g (2 * r.1.ΔAC))
    (hn : ∀ y k, r.2.point.HonestAt y (evtTime r k) → RestartAt r y k → evtTime r k ≤ z →
      evtTime r k ≤ max g 0)
    (hu : drainTime ep r a ≤ u) (hz : slotStart r u ≤ z) (hzh : z ≤ r.2.horizon) :
    DrainedAt ep r g a u z := by
  have hΔ := r.1.ΔAC_pos
  have ha₀ : 0 ≤ a := by linarith only [ha, le_max_right g 0, hΔ]
  have hslot : slotStart r (drainTime ep r a) ≤ slotStart r u :=
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hu) (by linarith only [hΔ])
  have hau := (slotStart_drain_bounds (r := r) ha₀).1.le.trans hslot
  have haz := hau.trans hz
  obtain ⟨k, hk, hkt, hka⟩ := hsnap
  have hg : g ≤ slotStart r u - r.1.ΔAC := by linarith only [ha, le_max_left g 0, hau]
  exact ⟨hparam, hg, hh,
    ⟨hs, hr, haz, ⟨k, hk, hkt, hka.trans haz⟩, hc, hn⟩, hu, hzh⟩

/-- The drain budget once supplied with an observed bounded reset and network service.
The service input is through the run horizon, since callers may query any later cut. -/
theorem resetHealBudgetSupply_of_observed_reset
    (hreset : ∀ (r : (epbsSystem ep V).Run) g cap (X : ℕ+),
      (cap = .available ∨ cap = .stable) → 3 * ep.fgSlots ≤ ep.timeout → HealthyRun r g →
      let S := epbsSystem ep V
      let K := epbsContract ep
      let heal := S.heal K cap X g r
      S.prog (epbsProgress ep V) K cap X (S.ready K g r) heal r → heal ≤ r.2.horizon →
      ∃ a, IsReset r g a ∧ resetCut r g < a ∧
        a ≤ S.ready K g r + (resetCoeff ep X : Time) * r.1.ΔAC)
    (hservice : ∀ (r : (epbsSystem ep V).Run) g z, HealthyRun r g → z ≤ r.2.horizon →
      NetService r g z ∧ CatchRun r g (2 * r.1.ΔAC) ∧
        ∀ y i, r.2.point.HonestAt y (evtTime r i) → RestartAt r y i → evtTime r i ≤ z →
          evtTime r i ≤ max g 0) : ResetHealBudgetSupply ep V := by
  intro r g cap X hc hparam hh S K heal hp hzh
  obtain ⟨a, hr, hafter, hab⟩ := hreset r g cap X hc hparam hh hp hzh
  have ha := (gst_delay_le_resetCut (r := r) g).trans hafter.le
  have hsnap := post_snapshot_event_of_reset hr hafter
  have hΔ := r.1.ΔAC_pos
  have ha₀ : 0 ≤ a := by linarith only [ha, le_max_right g 0, hΔ]
  obtain ⟨s, hs, hg, hread, hn, hready⟩ :=
    exists_ready_opening_slot hc hparam ha₀ hab hp hzh
  have hslot : slotStart r (drainTime ep r a) ≤ slotStart r s :=
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hs) (by linarith only [hΔ])
  have hda := (slotStart_drain_bounds (r := r) ha₀).1
  have har : a ≤ heal := by linarith only [hread, hslot, hda, hΔ]
  obtain ⟨j, hj, hjc, hja⟩ := hsnap
  obtain ⟨k, hk⟩ := hn
  obtain ⟨hkready, hkhonest⟩ := hready k hk
  have hlo : 0 ≤ slotStart r s := by linarith only [hg, le_max_right g 0, hΔ]
  have hhi : slotStart r s ≤ r.2.horizon := by linarith only [hread, hzh, hΔ]
  have hspos : 0 < s := by
    by_contra h
    have hzero := Nat.eq_zero_of_not_pos h
    have hlt := hda.trans_le hslot
    rw [hzero, slotStart] at hlt
    exact ha₀.not_gt (by simpa using hlt)
  obtain ⟨i, B, hpB, hBk, hBs⟩ := exists_proposed_of_ready
    hspos hk hh.1.1 ⟨hlo, hhi, hkready⟩
  have hB : HonestProposal r i B := ⟨hpB, by rwa [hBk, hBs]⟩
  refine ⟨a, hr, hab, ⟨j, hj, hjc, hja.trans har⟩, ?_, ?_, i, B, hB, ?_⟩
  · intro u z hu hz hbound
    obtain ⟨hnet, hcatch, hrestart⟩ := hservice r g z hh hbound
    exact drainedAt_of_reset_service (by omega) hh.2.2 ha hr ⟨j, hj, hjc, hja⟩
      hnet hcatch hrestart hu hz hbound
  · linarith only [hread, hslot]
  · rw [hBs]
    refine ⟨hs, hg, ?_, hread⟩
    linarith only [hread, hzh]

end Consensus.EpbsGoldilocks

end
