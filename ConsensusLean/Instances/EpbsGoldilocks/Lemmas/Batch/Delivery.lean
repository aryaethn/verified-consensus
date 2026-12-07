module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Carrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Delivery of a proposal's envelopes and samples

The reader side of delivery of the candidate `b` for G4(b): an envelope carried by an honest
proposal released at the slot start reaches every honest awake reader by one delay minus one,
which fixes the reader's first receipt; with availability at the slot start, `ServiceR`'s third
clause then gives the reader a sample strictly before the slot start plus one delay
(`sample_before_of_service`). Stock Goldilocks has no payload and no such step. -/

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- The first event at or after `T`, given one exists. Every earlier event is before `T`. -/
theorem first_event_at {r : (epbsSystem ep V).Run} {T : Time}
    (h : ∃ (k : Nat) (e : Event V (protoOf (epbsFamily ep) r.1).Object),
      r.2.events[k]? = some e ∧ T ≤ Event.time e) :
    ∃ (j : Nat) (e : Event V (protoOf (epbsFamily ep) r.1).Object),
      r.2.events[j]? = some e ∧ T ≤ Event.time e ∧
      ∀ k < j, ∀ e', r.2.events[k]? = some e' → Event.time e' < T := by
  classical
  let P := fun (k : Nat) => ∃ e : Event V (protoOf (epbsFamily ep) r.1).Object,
    r.2.events[k]? = some e ∧ T ≤ Event.time e
  have hP : ∃ k, P k := by obtain ⟨k, e, he, ht⟩ := h; exact ⟨k, e, he, ht⟩
  obtain ⟨e, he, ht⟩ := Nat.find_spec hP
  refine ⟨Nat.find hP, e, he, ht, fun k hk e' he' => ?_⟩
  by_contra hn
  exact Nat.find_min hP hk ⟨e', he', not_lt.mp hn⟩

/-- Every cut up to `j` has time below `T` when every event before `j` does and `0 < T`. -/
theorem cutTime_lt_of_before {r : (epbsSystem ep V).Run} {T : Time} (hT : 0 < T) {j : Nat}
    (hbefore : ∀ k < j, ∀ e' : Event V (protoOf (epbsFamily ep) r.1).Object,
      r.2.events[k]? = some e' → Event.time e' < T) :
    ∀ i ≤ j, r.2.cutTime i < T := by
  intro i hi
  cases i with
  | zero => exact hT
  | succ k =>
    simp only [Run.cutTime]
    cases he : r.2.events[k]? with
    | none => exact hT
    | some e => exact hbefore k (by omega) e he

/-- **The first receipt of a held envelope is before the times of the cuts up to it.** -/
theorem first_receipt_le {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {v : V}
    {j : Nat} (hj : j ≤ r.2.events.length) {P : Envelope (Fintype.card V)}
    (hP : (Reads.atCut r v j).node.ac.holds P) {c : Time} (hc : ∀ i ≤ j, r.2.cutTime i ≤ c) :
    ∃ e₀ ≤ c, (P, e₀) ∈ (Reads.atCut r v r.2.events.length).node.ac.envelopes ∧
      ∀ τ, (P, τ) ∈ (Reads.atCut r v r.2.events.length).node.ac.envelopes → e₀ ≤ τ := by
  classical
  obtain ⟨τ, hτ⟩ := hP
  obtain ⟨i, hi, hti, -⟩ := envelope_receipt_cut r.2 hv v hj hτ
  have hτc : τ ≤ c := by have := hc i hi; rw [hti] at this; exact this
  have hfin := envelope_mono r.2 hv v hj le_rfl hτ
  let L := (Reads.atCut r v r.2.events.length).node.ac.envelopes
  let S := (L.filter fun x => decide (x.1 = P)).map Prod.snd
  have mem {y : Time} : y ∈ S ↔ (P, y) ∈ L := by
    simp only [S, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨P', y'⟩, ⟨h, rfl⟩, rfl⟩; exact h
    · intro h; exact ⟨(P, y), ⟨h, rfl⟩, rfl⟩
  have hS : τ ∈ S := mem.mpr hfin
  have hpos : 0 < S.length := List.length_pos_of_mem hS
  let m := S.minimum_of_length_pos hpos
  have hmS : m ∈ S := List.minimum_of_length_pos_mem hpos
  exact ⟨m, (List.minimum_of_length_pos_le_of_mem hS hpos).trans hτc, mem.mp hmS,
    fun y hy => List.minimum_of_length_pos_le_of_mem (mem.mpr hy) hpos⟩

/-- The signer of a signed object. -/
theorem signerOf_of_auth {r : (epbsSystem ep V).Run} {o : Wire.Object (Fintype.card V)}
    {k : Fin (Fintype.card V)} {role : Role} (h : o.auth = .signed k role) :
    r.2.signerOf o = some (r.2.key k) := by
  cases o with
  | mk a m cs =>
    change a = _ at h
    subst h
    rfl

/-- A released object is unsigned or signed by its releaser. -/
theorem releases_signer {r : (epbsSystem ep V).Run} {w : V} {o : Wire.Object (Fintype.card V)}
    {u : Time} (h : r.2.releases w o u) : r.2.signerOf o = none ∨ r.2.signerOf o = some w := by
  obtain ⟨i, hs, ho⟩ := h
  rcases hs with he | ⟨x, he⟩
  · simp only [Run.releasesAt, he] at ho
    exact r.2.tick_signerOf _ w u ho
  · simp only [Run.releasesAt, he] at ho
    exact r.2.deliver_signerOf _ w x u ho

/-- **An honest release reaches every honest awake reader within one delay.** An object signed
by its honest releaser `v` at `t ≥ gst`, other than an FG attestation, backing an envelope `E`,
is first received as `E` by a different reader `w` by `t + Δ − 1`, when some event happens at
`t + Δ` or later. -/
theorem carried_envelope_first_receipt {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) {g : Time}
    (hHealthy : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {v w : V} {t : Time} {o : Wire.Object (Fintype.card V)} {k : Fin (Fintype.card V)}
    {role : Role} (hs : r.2.releases v o t) (hauth : o.auth = .signed k role) (hk : r.2.key k = v)
    (hn : ¬ (protoOf (epbsFamily ep) r.1).isFGAtt o) (hgt : g ≤ t) (ht0 : 0 ≤ t)
    {E : Envelope (Fintype.card V)} (hE : Wire.backed o.parts (.envelope E))
    (hg : E.root ≠ ep.genesisRoot) (hwv : w ≠ v)
    (hw : r.2.point.HonestAt w (t + r.1.ΔAC - 1)) (hH : t + r.1.ΔAC - 1 ≤ r.2.horizon)
    (hlater : ∃ (k' : Nat) (e : Event V (protoOf (epbsFamily ep) r.1).Object),
      r.2.events[k']? = some e ∧ t + r.1.ΔAC ≤ Event.time e) :
    ∃ e₀ ≤ t + r.1.ΔAC - 1,
      (E, e₀) ∈ (Reads.atCut r w r.2.events.length).node.ac.envelopes ∧
      ∀ τ, (E, τ) ∈ (Reads.atCut r w r.2.events.length).node.ac.envelopes → e₀ ≤ τ := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hnet : r.2.log.Delivers r.2.point (fun a => max a g + r.1.ΔAC - 1)
      (fun a => max a g + r.1.ΔFG - 1) r.2.horizon := (sysOf_delivers_iff r.2 _ _ _).mp hHealthy.1
  have hdl : max t g + r.1.ΔAC - 1 = t + r.1.ΔAC - 1 := by rw [max_eq_left hgt]
  obtain ⟨j, e, hj, hje, hbefore⟩ := first_event_at hlater
  have hjlen : j ≤ r.2.events.length := (List.getElem?_eq_some_iff.mp hj).1.le
  have hawake : r.2.point.AwakeOnClosed w t (max t g + r.1.ΔAC - 1) := by
    intro τ hτ hτd
    rw [hdl] at hτd
    exact hHealthy.2.1.2 w τ (max_le (hgt.trans hτ) (ht0.trans hτ)) (hτd.trans hH)
      (fun hf => hw (r.2.point.faultyAt_mono hτd hf))
  have hheld := transported_envelope_at_cut r hv hnet hs hn le_rfl (by rw [hdl]; exact hH)
    (by rw [hdl]; exact hH) (by rw [hdl]; exact hw) hawake hj
    (by change max t g + r.1.ΔAC - 1 < Event.time e; rw [hdl]; linarith) hE hg
    (fun u _ hu => by
      have hso := signerOf_of_auth (r := r) hauth
      rcases releases_signer hu with h | h
      · rw [hso] at h; cases h
      · rw [hso] at h
        exact (hwv ((Option.some.inj h).symm.trans hk)).elim)
  have hcut := cutTime_lt_of_before (by linarith : (0 : Time) < t + r.1.ΔAC) hbefore
  exact first_receipt_le hv hjlen hheld fun i hi => Int.le_sub_one_of_lt (hcut i hi)

/-- An envelope held at the proposal duty has a root other than the genesis root: the duty
starts from a cut, whose receipts have such roots, and adds only such receipts. -/
private theorem proposeLocal_envelope_root {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) {i : Nat} {v : V} {t : Time}
    (he : r.2.events[i]? = some (Event.tick v t)) {x : Envelope (Fintype.card V) × Time}
    (hx : x ∈ (proposeLocal r i v t).node.ac.envelopes) : x.1.root ≠ ep.genesisRoot := by
  let start : Model.Node (protoOf (epbsFamily ep) r.1) :=
    ⟨(protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore i v).st t
      (mempool r.2.inbox v t), (r.2.stateBefore i v).seen⟩
  have hL : Receipts start.st (r.2.runDuties v start [.tick t]).1.st :=
    r.2.runDuties_invariant (fun U => Receipts start.st U) v [.tick t] start
      (fun U d hd hu => by
        cases List.mem_singleton.mp hd
        exact hu.trans (receipts_act U (.tick t)))
      (fun U o ds _ hu => hu.trans (receipts_recordOwn U o ds)) (.of_eq rfl rfl)
  have heq : (r.2.runDuties v start [.tick t]).1 = (r.2.dutyStep v start (.tick t)).1 := by
    rw (config := {transparency := .default}) [r.2.runDuties_cons, r.2.runDuties_nil]
  rw [heq] at hL
  rcases hL.2.2 x hx with hx | hx
  · have hi : i ≤ r.2.events.length := (List.getElem?_eq_some_iff.mp he).1.le
    exact envelope_root_ne_genesis r.2 hv v hi hx
  · exact hx.2

/-- **An honest proposer binding its parent FULL holds the parent's envelope at the proposal
duty.** The parent is the beacon of the proposer's walk head, so the walk domain admitted it
FULL only with a held binding envelope and a local sample. -/
theorem proposer_holds_parent_envelope {r : (epbsSystem ep V).Run} {i : Nat}
    {B C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hpos : 0 < C.slot)
    (q : Tally (Fintype.card V)) (hq : q ∈ Reads.talliesAt r (r.2.key C.proposer) i)
    (hk : q.kind = .proposer)
    (hB : B = AC.beacon (Family.params (Reads.atCut r (r.2.key C.proposer) i)) q.frame
      ⟨B.root, .pending⟩)
    (hb : ChildBinds B C .full) :
    ∃ P : Envelope (Fintype.card V), P.Binds B id ∧
      (proposeLocal r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node.ac.holds P := by
  classical
  obtain ⟨-, q', hq', hw, hk', huniq, hparent, hheader, -, -⟩ := proposed_walk_read hC hpos
  obtain rfl := huniq q hq hk
  have hd := proposer_tally_domain _ _ _ _ hw
  rw [hd.1] at hB
  let L := proposeLocal r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)
  have hD := full_header_parent_domain (erased_frame_root_unique L) hparent hheader hb
  obtain ⟨X, hX, hr, hstatus | hReady⟩ := hD
  · cases hstatus
  have hXB : X = B := by
    obtain ⟨hbm, hbr⟩ := AC.beacon_spec (sp := Family.params (Reads.atCut r (r.2.key C.proposer) i))
      (x := ⟨B.root, .pending⟩) ⟨X, hX.1, hr⟩
    rw [← hB] at hbm hbr
    exact erased_frame_root_unique L X hX.1 B hbm (hr.trans hbr.symm)
  subst hXB
  obtain ⟨P, hP, hPB, -⟩ := hReady.1 rfl
  exact ⟨P, hPB, hP⟩

/-- **A reader samples a FULL-bound parent of an honest proposal before one delay.** The
proposal carries the parent's envelope, so a different honest reader first receives it by
`t + Δ − 1`; the proposer's own sample makes the parent available at the slot start `t`; then
`ServiceR`'s third clause at `t` gives the reader the envelope and a sample at a cut strictly
before `t + Δ`. -/
theorem reader_parent_sample_before {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) {avail : PayloadId → Time → Prop}
    (hAdm : Admissible ep r avail) {g : Time}
    (hHealthy : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {i : Nat} {B C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hpos : 0 < C.slot)
    (honest : r.2.point.HonestAt (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot))
    (q : Tally (Fintype.card V)) (hq : q ∈ Reads.talliesAt r (r.2.key C.proposer) i)
    (hk : q.kind = .proposer)
    (hB : B = AC.beacon (Family.params (Reads.atCut r (r.2.key C.proposer) i)) q.frame
      ⟨B.root, .pending⟩)
    (hb : ChildBinds B C .full) (hgt : g ≤ 4 * r.1.ΔAC * C.slot)
    {w : V} (hwv : w ≠ r.2.key C.proposer)
    (hw : r.2.point.HonestAt w (4 * r.1.ΔAC * C.slot + r.1.ΔAC))
    (hH : 4 * r.1.ΔAC * C.slot + r.1.ΔAC ≤ r.2.horizon)
    (hlater : ∃ (k' : Nat) (e : Event V (protoOf (epbsFamily ep) r.1).Object),
      r.2.events[k']? = some e ∧ 4 * r.1.ΔAC * C.slot + r.1.ΔAC ≤ Event.time e) :
    ∃ P : Envelope (Fintype.card V), P.Binds B id ∧ ∃ j ≤ r.2.events.length,
      r.2.cutTime j < 4 * r.1.ΔAC * C.slot + r.1.ΔAC ∧
      (∃ e₀, (P, e₀) ∈ (Reads.atCut r w j).node.ac.envelopes) ∧
      ∃ τ ≤ r.2.cutTime j, (payloadId B, τ) ∈ Reads.samples (Reads.atCut r w j).node.ac := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have ht0 : (0 : Time) ≤ 4 * r.1.ΔAC * C.slot :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) hΔ.le) (Int.natCast_nonneg _)
  obtain ⟨P, hPB, hheld⟩ := proposer_holds_parent_envelope hC hpos q hq hk hB hb
  obtain ⟨o, ho, hsp, hcarry⟩ := proposal_carries_held hv hC hpos
  obtain ⟨it, hm, hauth, -⟩ := hsp
  have hrel : r.2.releases (r.2.key C.proposer) o (4 * r.1.ΔAC * C.slot) :=
    ⟨i, Or.inl hC.1, ho⟩
  have hn : ¬ (protoOf (epbsFamily ep) r.1).isFGAtt o := by
    rintro ⟨a, ha, -⟩
    rw [hm] at ha
    cases ha
  have hg : P.root ≠ ep.genesisRoot := by
    obtain ⟨u, hu⟩ := hheld
    exact proposeLocal_envelope_root hv hC.1 hu
  obtain ⟨e₀, he₀, hfin, hfirst⟩ := carried_envelope_first_receipt hv hHealthy hrel hauth rfl hn
    hgt ht0 (hcarry P hheld) hg hwv (fun hf => hw (r.2.point.faultyAt_mono (by linarith) hf))
    (by linarith) hlater
  obtain ⟨τ, hτ⟩ := proposed_parent_sample hC hpos q hq hk hB hb
  have havail := proposal_sample_available hv hC hAdm honest hτ
  have hmax : max (4 * r.1.ΔAC * C.slot) (4 * r.1.ΔAC * C.slot) = 4 * r.1.ΔAC * C.slot :=
    max_self _
  obtain ⟨j, hj, -, hjt, hjP, hs⟩ := sample_before_of_service hAdm.2.2.1 hPB havail ht0 hfin
    hfirst (by rw [hmax]; exact he₀) (by rw [hmax]; exact hH) (by rw [hmax]; exact hw)
    (fun u hu hud => hHealthy.2.1.2 w u (max_le (hgt.trans hu) (ht0.trans hu))
      (by rw [hmax] at hud; exact hud.trans hH)
      (fun hf => hw (r.2.point.faultyAt_mono (by rw [hmax] at hud; exact hud) hf)))
  rw [hmax] at hjt
  exact ⟨P, hPB, j, hj, hjt, ⟨e₀, hjP⟩, hs⟩

end Consensus.EpbsGoldilocks

end
