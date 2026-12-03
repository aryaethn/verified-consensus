module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
public import ConsensusLean.Lemmas.Model.Truncate
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Lemmas.Model.Canonical.Events

public section

/-! # Availability on prefixes

The service deadline is strict. If it lies within a prefix, the full run's service
witness lies there too. A suffix cannot introduce an earlier envelope receipt.
-/

namespace Consensus.EpbsGoldilocks

open Model

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}

/-- Disclosure of a held envelope cannot require a later timestamp than its cut. -/
theorem held_envelope_disclosed_by (ρ : Run (epbsFamily ep) E) (hv : ρ.ExecutionValid)
    (v : V) {i : Nat} (hi : i ≤ ρ.events.length) {P : Envelope (Fintype.card V)}
    (hP : (Reads.atCut ⟨E, ρ⟩ v i).node.ac.holds P) :
    ∃ (w : V) (t : Time) (o d : Wire.Object (Fintype.card V)), t ≤ ρ.cutTime i ∧
      (ρ.releases w o t ∨ ρ.receives w o t) ∧ Obj.Contains o d ∧
      d.msg = .data (.ac (.envelope P)) := by
  have hback := Family.held_envelope_disclosed (ep := ep) (V := V)
  -- Use disclosure in a prefix, whose whole event list is bounded by the cut time.
  let b := ρ.cutTime i
  obtain ⟨ys, hs, hy⟩ := ρ.truncate_split hv.sorted b
  have hik : i ≤ (ρ.truncate b).events.length := by
    cases i with
    | zero => exact Nat.zero_le _
    | succ j =>
      have he := List.getElem?_eq_getElem (show j < ρ.events.length from hi)
      have ht : ρ.events[j].time ≤ b := by simp only [b, Run.cutTime, he, le_refl]
      exact Run.truncate_index_lt hs hy he ht
  have heq : Reads.atCut (ep := ep) ⟨E, ρ.truncate b⟩ v i = Reads.atCut ⟨E, ρ⟩ v i := by
    unfold Reads.atCut
    have h := ρ.stateBefore_append (ρ.truncate b).events ys hik
    rw [← hs, Run.withEvents_eq, Run.withEvents_eq, Run.truncate_eq] at h
    rw [Run.truncate_eq]
    exact congrArg (fun f => (f v).st) h.symm
  obtain ⟨w, t, o, h, d, hd, hm, _⟩ := hback ⟨E, ρ.truncate b⟩ v i (heq.symm ▸ hP)
  have hle (j : Nat) (e : Event V (protoOf (epbsFamily ep) E).Object)
      (he : (ρ.truncate b).events[j]? = some e) : e.time ≤ b := by
    have hx := List.mem_of_getElem? he
    rw [Run.truncate_eq] at hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  rcases h with ⟨j, hj, hr⟩ | ⟨j, hj⟩
  · obtain ⟨e, he, _, ht⟩ := hj.exists_event
    have htb := ht ▸ hle j e he
    exact ⟨w, t, o, d, htb, Or.inl ((Run.truncate_releases_iff hs hy htb).mp ⟨j, hj, hr⟩), hd, hm⟩
  · have htb : t ≤ b := hle j (.deliver w o t) hj
    exact ⟨w, t, o, d, htb, Or.inr ((Run.truncate_receives_iff hs hy htb).mp ⟨j, hj⟩), hd, hm⟩

omit [DecidableEq V] in
private theorem kept_cut {ρ : Run (epbsFamily ep) E} {b : Time}
    {ys : List (Event V (protoOf (epbsFamily ep) E).Object)}
    (hs : ρ.events = (ρ.truncate b).events ++ ys) (hy : ∀ e ∈ ys, b < e.time)
    {i : Nat} (hi : i ≤ ρ.events.length) (ht : ρ.cutTime i ≤ b) :
    i ≤ (ρ.truncate b).events.length := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ j =>
    have hj : j < ρ.events.length := hi
    have he := List.getElem?_eq_getElem hj
    simp only [Run.cutTime, he] at ht
    exact Run.truncate_index_lt hs hy he ht

/-- Restriction to a prefix preserves the same availability predicate. -/
theorem admissible_truncate (ρ : Run (epbsFamily ep) E) (hv : ρ.ExecutionValid)
    {avail : PayloadId → Time → Prop} (ha : Admissible ep ⟨E, ρ⟩ avail)
    {b : Time} (hb : b ≤ ρ.horizon) : Admissible ep ⟨E, ρ.truncate b⟩ avail := by
  obtain ⟨ys, hs, hy⟩ := ρ.truncate_split hv.sorted b
  let k := (ρ.truncate b).events.length
  have hl : ρ.events.length = k + ys.length := by rw [hs, List.length_append]
  have hlen : k ≤ ρ.events.length := by omega
  have hhorizon : (ρ.truncate b).horizon = b := by rw [Run.truncate_eq]
  have hhpoint (v : V) (t : Time) : (ρ.truncate b).point.HonestAt v t = ρ.point.HonestAt v t := by
    rw [Run.truncate_eq]; rfl
  have hawake (v : V) (t u : Time) :
      (ρ.truncate b).point.AwakeOnClosed v t u = ρ.point.AwakeOnClosed v t u := by
    rw [Run.truncate_eq]; rfl
  have hkey : (ρ.truncate b).key = ρ.key := by rw [Run.truncate_eq]
  have hst {i : Nat} (hi : i ≤ k) : (ρ.truncate b).stateBefore i = ρ.stateBefore i := by
    have h := ρ.stateBefore_append (ρ.truncate b).events ys hi
    rw [← hs] at h
    rw [Run.withEvents_eq, Run.withEvents_eq] at h
    rw [Run.truncate_eq]
    rw [Run.truncate_eq] at h
    exact h.symm
  have hstate (v : V) {i : Nat} (hi : i ≤ k) :
      Reads.atCut (ep := ep) ⟨E, ρ.truncate b⟩ v i = Reads.atCut ⟨E, ρ⟩ v i := by
    unfold Reads.atCut
    exact congrArg (fun f => (f v).st) (hst hi)
  have htallies (v : V) {i : Nat} (hi : i < k) :
      Reads.talliesAt (ep := ep) ⟨E, ρ.truncate b⟩ v i = Reads.talliesAt ⟨E, ρ⟩ v i := by
    unfold Reads.talliesAt
    dsimp only
    rw [hstate v hi.le, hstate v (show i + 1 ≤ k from hi)]
  have carry (v : V) (x : Envelope (Fintype.card V) × Time) (i : Nat)
      (hi : i ≤ ρ.events.length) (hki : k ≤ i) :
      let atCut := fun j => (Reads.atCut (ep := ep) ⟨E, ρ⟩ v j).node.ac.envelopes
      (x ∈ atCut k → x ∈ atCut i) ∧ (x ∈ atCut i → x ∈ atCut k ∨ b < x.2) := by
    induction i with
    | zero =>
      have hk : k = 0 := by omega
      rw [hk]
      exact ⟨id, Or.inl⟩
    | succ i ih =>
      by_cases h : k ≤ i
      · obtain ⟨hf, hr⟩ := ih (by omega) h
        obtain ⟨hm, hn⟩ := envelope_step ρ hv v i hi
        refine ⟨fun hx => hm (hf hx), fun hx => (hn x hx).elim hr (fun he => Or.inr ?_)⟩
        rw [he]
        exact lt_of_not_ge (fun ht => by have := kept_cut hs hy hi ht; omega)
      · have hk : i + 1 = k := by omega
        rw [hk]
        exact ⟨id, Or.inl⟩
  obtain ⟨hptc, hhead, ⟨hrel, hmon, hservice⟩, hsample⟩ := ha
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro v i hi q hq hh
    exact hptc v i (hi.trans_le hlen) q ((htallies v hi) ▸ hq) ((hhpoint ..) ▸ hh)
  · intro v i hi q hq hh
    exact hhead v i (hi.trans_le hlen) q ((htallies v hi) ▸ hq) ((hhpoint ..) ▸ hh)
  · intro v B P o t hh hk hB hR ho hA
    obtain ⟨i, hi, hm⟩ := hR
    obtain ⟨e, he, _, htime⟩ := Run.SendsAt.exists_event (ρ.truncate b) hi
    have ht : t ≤ b := htime ▸ (Run.mem_truncate_events.mp (List.mem_of_getElem? he)).2
    exact hrel v B P o t ((hhpoint ..) ▸ hh) (hkey ▸ hk) hB
      ((Run.truncate_releases_iff hs hy ht).mp ⟨i, hi, hm⟩) ho hA
  · intro p t u h htu hu
    change u ≤ (ρ.truncate b).horizon at hu
    rw [hhorizon] at hu
    exact hmon p t u h htu (hu.trans hb)
  · intro B P e₀ t v w hB ha hw
    dsimp only
    intro hP hfirst hd hh haw
    let a := max t w
    let d := if e₀ < a + E.ΔAC then a + E.ΔAC else e₀ + E.ΔAC
    have hd' : d ≤ (ρ.truncate b).horizon := hd
    rw [hhorizon] at hd'
    have he₀ : e₀ ≤ b := by
      have hΔ := E.ΔAC_pos
      dsimp only [d, a, Time] at hd' hΔ ⊢
      split at hd' <;> omega
    have hPk : (P, e₀) ∈ (Reads.atCut (ep := ep) ⟨E, ρ⟩ v k).node.ac.envelopes :=
      hstate v le_rfl ▸ hP
    have hfull := (carry v (P, e₀) ρ.events.length le_rfl (by omega)).1 hPk
    let full := (Reads.atCut (ep := ep) ⟨E, ρ⟩ v ρ.events.length).node.ac.envelopes
    have hleast τ (hτ : (P, τ) ∈ full) : e₀ ≤ τ := by
      rcases (carry v (P, τ) ρ.events.length le_rfl (by omega)).2 hτ with hp | hlt
      · exact hfirst τ ((hstate v le_rfl).symm ▸ hp)
      · exact he₀.trans hlt.le
    obtain ⟨i, hi, hz, hzd, hpi, hsample⟩ :=
      hservice B P e₀ t v w hB ha hw hfull hleast (hd'.trans hb)
        ((hhpoint ..) ▸ hh) ((hawake ..) ▸ haw)
    have hik := kept_cut hs hy hi (hzd.le.trans hd')
    refine ⟨i, hik, ?_⟩
    rw [Run.truncate_cutTime hs hik, hstate v hik]
    exact ⟨hz, hzd, hpi, hsample⟩
  · intro v i hi hh p τ hp
    rw [Run.truncate_cutTime hs hi] at hh
    rw [hstate v hi] at hp
    exact hsample v i (hi.trans hlen) ((hhpoint ..) ▸ hh) p τ hp

end Consensus.EpbsGoldilocks

end
