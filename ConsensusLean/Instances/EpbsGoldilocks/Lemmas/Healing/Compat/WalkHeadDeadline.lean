module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WalkHeadCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OwnEmit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Deadline HEAD casts in a healthy run

A HEAD cast at its slot's deadline, in a run healthy from before the cast's previous slot, is
cast by the deadline tick's first entry from the cut's payload pools; so its walk head is ready
and it targets the presented walk head (`HonestHeadPresented`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The deadline tick's first entry emits the HEAD of a deadline cast.** In a run healthy from
`g` before the cast's previous slot, a HEAD cast at its slot's deadline is cast by the first
entry (the tick call) of a tick event, from a state recorded by the cast's `WalkInput` whose
payload pools are that entry's pre-state pools. -/
theorem deadline_head_tick_entry (hv : (epbsSystem ep V).Valid r) {g : Time}
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a)
    (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat)) (hs : 0 < a.slot)
    (ht : let sp := Family.params (Reads.atCut r y j)
      q.time = sp.ts (sp.slot q.time) + sp.Δ) :
    let sp := Family.params (Reads.atCut r y j)
    ∃ (use : LogEntry sp) (ℓ : Goldilocks.ACLabel (epbsAC sp)) (A : State sp.n) (self : Fin sp.n)
      (em : AC.Em sp),
      r.2.events[j]? = some (.tick y q.time) ∧ (eventLog r y j)[0]? = some use ∧
      use.cut = .ac ℓ ∧ q.frame = eraseFrame ℓ.frame ∧
      em ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ em.msg = .head a ∧
      WalkInput sp q false A ∧ A.envelopes = use.acPre.envelopes ∧
      A.observations = use.acPre.observations ∧ r.1.awake y q.time ∧
      q.time = 4 * r.1.ΔAC * a.slot + r.1.ΔAC := by
  intro sp
  have hΔ := r.1.ΔAC_pos
  obtain ⟨A₁, i, hi, -, -, -, huniq, -, hLo, hHi, -⟩ :=
    walkInput_of_head_cast_emit_order r hv hq hqa
  obtain ⟨A₂, -, -, hslot, -, -, -, -, -, -, -, -, ⟨self₂, em₂, hem₂, hm₂⟩, -, -, -, -, -, -,
    hmay₂⟩ := walkInput_of_head_cast_locks r hv hq hqa
  obtain ⟨a', hma', -, hmay'⟩ := Family.tryHead_emits' A₂ q.frame q.time self₂ em₂ hem₂
  have haa : a' = a := by rw [hm₂] at hma'; exact (Message.head.inj hma').symm
  rw [haa] at hmay'
  have hmayL : (Reads.atCut r y j).node.ac.mayHead (sp.slot q.time) = true := by
    rw [← hmay₂, ← hslot]; exact hmay'
  -- the cast is the deadline tick
  have hT : q.time = 4 * r.1.ΔAC * a.slot + r.1.ΔAC := by
    rw [hslot]; exact ht
  obtain ⟨ev, hev, het⟩ := cast_event r hv hq hqa
  have hj : evtTime r j = 4 * r.1.ΔAC * a.slot + r.1.ΔAC :=
    (Family.evtTime_of hev).trans (het.trans hT)
  have htick := deadline_cast_is_tick hv hH hq hqa hg hs hj
  rw [← hT] at htick
  have haw := hv.tick_awake y q.time (List.mem_of_getElem? htick)
  have hsel : r.2.ownKey y ∈ r.2.sel .localDuty := by
    rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
    exact Finset.mem_univ _
  have hlog := eventLog_tick_first r y j q.time htick haw hsel
  rw [List.head?_eq_getElem?] at hlog
  obtain ⟨use, huse⟩ : ∃ u, (eventLog r y j)[0]? = some u := ⟨_, hlog⟩
  let L := (Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore j y).st q.time
    (Model.mempool r.2.inbox y q.time)
  let f := Goldilocks.Node.frame L.node
  let z := (epbsAC (Family.params L)).onTick L.key L.node.ac f q.time
  have hu : use = ⟨.duty (.tick q.time), .ac ⟨.tick, f, z.2⟩, L.node.ac, z.1⟩ :=
    Option.some.inj (huse.symm.trans hlog)
  let A₀ := eraseState L.node.ac
  let Φ₀ := eraseFrame f
  -- the tick call is joined, has not voted and may cast
  have hR := (Compat.castReady_iff.mp (castReady_atCut hv y (max g 0 : Time)
    (fun _ _ h => WithBot.coe_le_coe.mpr (restart_event_le_gst_of_healthy hv hH
      (List.mem_of_getElem? h))) j)).2.2.2
  have hB : max g 0 ≤ 4 * r.1.ΔAC * ((a.slot : Int) - 1) := by
    rw [show (a.slot : Int) - 1 = ((a.slot - 1 : Nat) : Int) by omega]
    exact max_le hg (by positivity)
  have hjoin : AC.joined sp A₀ q.time := by
    change (Reads.atCut r y j).node.ac.restartTime ≤ _
    refine hR.trans (WithBot.coe_le_coe.mpr ?_)
    rw [← hslot]
    exact hB
  have hvoted : A₀.voted ≠ (sp.slot q.time : Int) := by
    change (Reads.atCut r y j).node.ac.voted ≠ _
    exact (lt_of_le_of_lt hLo hHi).ne
  have hmay0 : A₀.mayHead (sp.slot q.time) = true := hmayL
  obtain ⟨em, hem, v, hmv⟩ := AC.tryHead_emits_at_deadline (Φ := Φ₀) (self := L.key) hjoin hvoted
    ht hmay0
  have hz : z = AC.tryHead sp A₀ Φ₀ q.time L.key := by
    change AC.tick sp A₀ Φ₀ q.time L.key = _
    simp only [AC.tick, ite_not, hjoin, ↓reduceIte]
    split_ifs with h
    · rfl
    · exact absurd ht h
  have hcut : use.cut = .ac ⟨.tick, f, z.2⟩ := by rw [hu]
  have hemz : em ∈ (⟨.tick, f, z.2⟩ : Goldilocks.ACLabel (epbsAC sp)).emits := by
    change em ∈ z.2
    rw [hz]; exact hem
  obtain ⟨self', A', q', hem', hpost, hrp', hq'v, hq'Φ, hq't, hW', -⟩ :=
    eventLog_head_tally hv (List.mem_of_getElem? huse) hcut hemz hmv
  obtain ⟨⟨q0, hrp0⟩, hE0, hO0, -⟩ := AC.tryHead_readPoint hem
  obtain ⟨-, hE', hO', xs, hxs⟩ := AC.tryHead_readPoint hem'
  have hA' : A'.tallies = use.acPre.tallies := by
    have := hrp'.symm.trans hrp0
    rw [hu]
    exact (List.cons.inj this).2
  have hdelta : q' ∈ tallyDelta use := by
    rw [tallyDelta_eq, hpost, hxs, hrp', ← hA', List.length_append, List.length_cons,
      show xs.length + (A'.tallies.length + 1) - A'.tallies.length = (xs ++ [q']).length by
        simp; omega, show xs ++ q' :: A'.tallies = (xs ++ [q']) ++ A'.tallies by simp,
      List.take_left]
    simp
  obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.mp
    ((mem_talliesAt_iff hv).mpr ⟨0, use, huse, hdelta⟩)
  have hqq : q' = q := by
    have := huniq i' q' hi' (by rw [hq'v]; exact Option.some_ne_none _)
    subst this
    exact Option.some.inj (hi'.symm.trans hi)
  subst hqq
  have hva : v = a := Option.some.inj (hq'v.symm.trans hqa)
  subst hva
  refine ⟨use, ⟨.tick, f, z.2⟩, A', self', em, htick, huse, hcut, hq'Φ, ?_, hmv, hW',
    ?_, ?_, haw, hT⟩
  · rw [hq'Φ, hq't]; exact hem'
  · rw [← hE', hE0, hu]; rfl
  · rw [← hO', hO0, hu]; rfl

/-- **A deadline HEAD cast targets its presented walk head.** In a run healthy from `g` before
the cast's previous slot, the deadline tick's pre-state holds only samples taken strictly before
the tick (no restart at the tick time, so its state is that of a strictly earlier cut); each FULL
node below the walk head is ready, by a FULL edge of the store or, at the walk head itself, by
the walk's domain. -/
theorem honestHead_presented_deadline (hv : (epbsSystem ep V).Valid r) {g : Time}
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a)
    (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat)) (hs : 0 < a.slot)
    (ht : let sp := Family.params (Reads.atCut r y j)
      q.time = sp.ts (sp.slot q.time) + sp.Δ) :
    let sp := Family.params (Reads.atCut r y j)
    ∃ A, WalkInput sp q false A ∧
      (∃ self em, em ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ em.msg = .head a) ∧
      let H := (AC.walk sp A q.frame q.time false).2.1
      (∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ H →
        ReadyPayload C A.holds (fun E => ∃ u < sp.ts (sp.slot q.time) + sp.Δ,
          (⟨E.slot, E.root, E.payload⟩, u) ∈ A.observations) id) ∧
      ∃ k, a.target = AC.present H ((AC.beacon sp q.frame H).slot == sp.slot q.time || k) := by
  intro sp
  have hΔ := r.1.ΔAC_pos
  obtain ⟨use, ℓ, A, self, em, htick, huse, hcut, hΦ, hem, hm, hW, hE, hO, haw, hT⟩ :=
    deadline_head_tick_entry hv hH hq hqa hg hs ht
  obtain ⟨-, -, -, -, -, -, hRoot, -⟩ := walkInput_of_head_cast_lower r hv hq hqa
  -- the tick's pre-state samples are strictly older than the tick
  have hpos : max g 0 < q.time := by
    have h1 : ((a.slot - 1 : Nat) : Int) = a.slot - 1 := by omega
    rw [h1] at hg
    rw [hT]
    exact max_lt (by nlinarith) (by positivity)
  have hnr : ∀ k : Nat, r.2.events[k]? ≠ some (.restart y q.time) := fun k hk =>
    not_le_of_gt hpos (restart_event_le_gst_of_healthy hv hH (List.mem_of_getElem? hk))
  obtain ⟨k, hkj, hkt, hkeq⟩ :=
    tick_state_preCut hv htick hnr (lt_of_le_of_lt (le_max_right g 0) hpos)
  have hjl := (List.getElem?_eq_some_iff.mp htick).1
  have hS : ∀ b u, (b, u) ∈ A.observations → u < q.time := by
    intro b u hu
    rw [hO, (tick_first_payload_state hv htick haw huse).2.1, ← hkeq] at hu
    exact (sample_time_le_cut r.2 hv y (by omega) hu).trans_lt hkt
  have lift : ∀ C, ReadyPayload C A.holds A.sampled id →
      ReadyPayload C A.holds (fun E => ∃ u < sp.ts (sp.slot q.time) + sp.Δ,
        (⟨E.slot, E.root, E.payload⟩, u) ∈ A.observations) id := by
    rintro C ⟨P, hP, hb, u, hu⟩
    exact ⟨P, hP, hb, u, (hS _ u hu).trans_eq ht, hu⟩
  have erase : ∀ C, ReadyPayload C (eraseState use.acPre).holds (eraseState use.acPre).sampled id →
      ReadyPayload C A.holds A.sampled id := by
    rintro C ⟨P, ⟨e, he⟩, hb, u, hu⟩
    exact ⟨P, ⟨e, hE ▸ he⟩, hb, u, hO ▸ hu⟩
  have hready : ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩
      (AC.walk sp A q.frame q.time false).2.1 →
      ReadyPayload C A.holds (fun E => ∃ u < sp.ts (sp.slot q.time) + sp.Δ,
        (⟨E.slot, E.root, E.payload⟩, u) ∈ A.observations) id := by
    intro C hC hpath
    refine lift C ?_
    by_cases heq : (⟨C.root, .full⟩ : Node) =
        (AC.walk sp A q.frame q.time false).2.1
    · obtain ⟨B, hB, hBr, hBready⟩ :=
        AC.walk_full sp A q.frame q.time false false (by rw [← heq])
      obtain rfl : B = C := hRoot hB hC (hBr.trans (by rw [← heq]))
      exact hBready
    · rw [hΦ] at hC hpath heq
      exact erase C (armed_call_ready_below hv huse hcut hpath heq C hC .refl)
  exact ⟨A, hW, ⟨self, em, hem, hm⟩,
    AC.tryHead_target_walkHead (cast_frame_F_mem r hv hq hqa) hem hm (Or.inr hready)⟩

/-- **Honest HEAD targets are presented walk heads in a healthy run, on a state recorded by the
cast's `WalkInput`**: a cast before its slot's deadline by `tryHead`'s guard, a cast at the
deadline by `honestHead_presented_deadline`. -/
theorem honestHeadPresented_walkInput (hv : (epbsSystem ep V).Valid r) {g : Time}
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a)
    (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat)) (hs : 0 < a.slot) :
    let sp := Family.params (Reads.atCut r y j)
    ∃ A, WalkInput sp q false A ∧
      (∃ self em, em ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ em.msg = .head a) ∧
      let H := (AC.walk sp A q.frame q.time false).2.1
      (∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ H →
        ReadyPayload C A.holds (fun E => ∃ u < sp.ts (sp.slot q.time) + sp.Δ,
          (⟨E.slot, E.root, E.payload⟩, u) ∈ A.observations) id) ∧
      ∃ k, a.target = AC.present H ((AC.beacon sp q.frame H).slot == sp.slot q.time || k) := by
  obtain ⟨A, -, -, -, htimeout, -, -, hW, -, -, -, -, ⟨self, em, hem, hm⟩, -⟩ :=
    walkInput_of_head_cast_lower r hv hq hqa
  rcases lt_or_eq_of_le htimeout with hlt | heq
  · exact ⟨A, hW, ⟨self, em, hem, hm⟩,
      AC.tryHead_target_walkHead (cast_frame_F_mem r hv hq hqa) hem hm (Or.inl hlt)⟩
  · exact honestHead_presented_deadline hv hH hq hqa hg hs heq

theorem honestHeadPresented_of_healthy (hv : (epbsSystem ep V).Valid r) {g : Time} :
    HonestHeadPresented r g := by
  rw [honestHeadPresented_iff]
  intro hH y j q a hq hqa _ hg hs
  obtain ⟨A, -, hrest⟩ := honestHeadPresented_walkInput hv hH hq hqa hg hs
  exact ⟨A, hrest⟩

end Consensus.EpbsGoldilocks

end
