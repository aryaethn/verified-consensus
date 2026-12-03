module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
import ConsensusLean.Lemmas.Model.Credentials
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Core.BatchMajority

/-! # Signers in a healthy HEAD batch -/

public section

namespace Consensus.EpbsGoldilocks

open Model

private theorem signer_of_participants {n : Nat} {D : Declaration n Node} {k : Fin n}
    (hk : k ∈ D.participants) : ∃ a ∈ D.held, a.signer = k := by
  classical
  exact Finset.mem_image.mp hk

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- Authentic HEAD objects in the observed log have an assigned signer. This is the
wire-to-tally boundary: the adapter supplies a signed witness for each held ballot. -/
theorem participants_subset_seats {r : (epbsSystem ep V).Run} (hv : r.2.ExecutionValid)
    {s : Nat} {D : Declaration (Fintype.card V) Node}
    (backed : ∀ a ∈ D.held, a.slot = s ∧ ∃ o ∈ r.2.Observed,
      o.msg = .data (.ac (.head a)) ∧ Wire.authentic o (.head a)) :
    D.participants ⊆ r.2.sel (.c1 s) := by
  intro k hk
  obtain ⟨a, ha, rfl⟩ := signer_of_participants hk
  obtain ⟨hs, o, ho, hm, hab⟩ := backed a ha
  have hauth : o.auth = .signed a.signer (.c1 a.slot) := hab
  rw [← hs]
  apply r.2.selected_of_observed hv ho (Obj.Contains.refl _) hauth
  intro b hb
  rw [hm] at hb
  cases hb
  rfl

/-- A non-equivocating supported signer counts as a direct positive; the same signed
target contributes to actual support once its root is in the receiving frame. -/
theorem batch_majority {n : Nat} {Φ : Frame n} {D : Declaration n Node} {x : Node}
    {seats faults : Finset (Fin n)} (hParticipants : D.participants ⊆ seats)
    (hVotes : ∀ k ∈ seats \ faults, ∃ a ∈ D.held, a.signer = k ∧ a ∈ D.support ∧
      Extends Φ x a.target ∧ (∃ B ∈ Φ.tree, B.root = a.target.root) ∧
      ∀ b ∈ D.held, b.signer = k → b = a) :
    (3 * (seats ∩ faults).card < seats.card → D.participants.card < 2 * D.score (Extends Φ x)) ∧
    (4 * (seats ∩ faults).card < seats.card →
      3 * seats.card ≤ 4 * (Confirmation.actual Φ D x).card) := by
  classical
  let _ : DecidableEq Node := Classical.decEq _
  let own (k : Fin n) := D.held.filter fun b => b.signer = k
  let positive := D.participants.filter fun k =>
    if 1 < (own k).card then false = true else
      ∃ a ∈ own k, a ∈ D.support ∧ Extends Φ x a.target
  have hs : seats \ faults ⊆ positive := by
    intro k hk
    obtain ⟨a, ha, hkey, hsup, hext, _, hunique⟩ := hVotes k hk
    have hown : own k = {a} := by
      ext b
      simp only [own, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => hunique b h.1 h.2, fun h => h.symm ▸ ⟨ha, hkey⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, ha, hkey⟩, ?_⟩
    change (if 1 < (own k).card then false = true else
      ∃ b ∈ own k, b ∈ D.support ∧ Extends Φ x b.target)
    rw [hown]
    simp only [Finset.card_singleton, lt_irrefl, ite_false, Finset.mem_singleton, exists_eq_left]
    exact ⟨hsup, hext⟩
  have ha : seats \ faults ⊆ Confirmation.actual Φ D x := by
    intro k hk
    obtain ⟨a, ha, hkey, _, hext, hroot, _⟩ := hVotes k hk
    exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hext, hroot⟩, hkey⟩
  exact ProtocolBlocks.AC.batch_majority hParticipants hs ha

private theorem stamp_le_of_entry {α : Type} {entries : List (α × Time)} {ok : α → Prop}
    {a : α} {u : Time} (hm : (a, u) ∈ entries) (ha : ok a) :
    State.stamp entries ok ≤ Goldilocks.AC.ETime.of u := by
  classical
  unfold State.stamp
  suffices ∀ init : Goldilocks.AC.ETime,
      entries.foldl (fun v e => if ok e.1 then min v (Goldilocks.AC.ETime.of e.2) else v)
        init ≤ Goldilocks.AC.ETime.of u from this ⊤
  intro init
  induction entries generalizing init with
  | nil => simp at hm
  | cons e es ih =>
    simp only [List.mem_cons] at hm
    rw [List.foldl_cons]
    rcases hm with rfl | hm
    · rw [ite_eq_left ha]
      exact (List.foldlRecOn (motive := fun v => v ≤ Goldilocks.AC.ETime.of u) es
        _ (min_le_right _ _) fun v hv _ _ => by
          split
          · exact (min_le_left _ _).trans hv
          · exact hv)
    · exact ih hm _

/-- A retained ballot is in early support when its target also resolves
before the cut. For a FULL target the envelope needs its own strict stamp bound. -/
theorem honest_votes_in_early_view {n : Nat} {A : State n} {Φ : Frame n} {s : Nat}
    {a : HeadVote n} {c : Time} (hs : a.slot = s)
    (hVote : ∃ u < c, (a, u) ∈ A.heads)
    (hRoot : ∃ B ∈ Φ.tree, B.root = a.target.root ∧ B.slot ≤ a.slot ∧
      (B.slot = a.slot → a.target.status = .pending))
    (hBlock : ∃ B u, (B, u) ∈ A.blocks ∧ B.root = a.target.root ∧ u < c)
    (hFull : a.target.status = .full → ∃ P p B u, (P, p) ∈ A.envelopes ∧
      p < c ∧ (B, u) ∈ A.blocks ∧ B.root = a.target.root ∧ P.Binds B id) :
    a ∈ (A.headView Φ s (Goldilocks.AC.ETime.of c)).support := by
  classical
  obtain ⟨u, huc, hu⟩ := hVote
  obtain ⟨B, b, hb, hr, hbc⟩ := hBlock
  unfold State.headView Pool.read
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter]
  have hlt : ∀ {u : Time}, u < c → Goldilocks.AC.ETime.of u < Goldilocks.AC.ETime.of c :=
    fun h => WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr h)
  refine ⟨⟨(a, u), ⟨hu, decide_eq_true ⟨hs, ?_⟩⟩, rfl⟩, ?_⟩
  · exact hlt huc
  unfold State.headStamp State.targetStamp
  rw [ite_eq_left hRoot]
  have hB := (stamp_le_of_entry (ok := fun C => C.root = a.target.root) hb hr).trans_lt (hlt hbc)
  split
  · rename_i hf
    obtain ⟨P, p, C, v, hP, hpc, hC, hCr, hBind⟩ := hFull hf
    refine max_lt hB (lt_of_le_of_lt ?_ (hlt hpc))
    exact stamp_le_of_entry hP ⟨C, v, hC, hCr, hBind⟩
  · exact hB

/-- **Healthy delivery of an honest release.** An object released at `u ≥ gst` by a node honest
then, other than an FG attestation, is held by every node honest at `u + Δ - 1` by that time. -/
theorem held_of_release {r : (epbsSystem ep V).Run} {g : Time}
    (hHealthy : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {v w : V} {i : Nat} {u : Time} {o : Wire.Object (Fintype.card V)}
    (hsend : r.2.SendsAt v i u) (ho : o ∈ r.2.releasesAt i)
    (hNotFG : ¬ ∃ a, o.msg = .data (.fg a) ∧ o.auth = .signed a.val .fg)
    (hgu : g ≤ u) (hu0 : 0 ≤ u) (hv : r.2.point.HonestAt v u)
    (hw : r.2.point.HonestAt w (u + r.1.ΔAC - 1)) (hH : u + r.1.ΔAC - 1 ≤ r.2.horizon) :
    CommLog.Held r.2.point r.2.log w o (u + r.1.ΔAC - 1) := by
  obtain ⟨E, ρ⟩ := r
  obtain ⟨hSync, hHealthyOn, _⟩ := hHealthy
  have hΔ : 0 < E.ΔAC := E.ΔAC_pos
  let d := u + E.ΔAC - 1
  have hAwake : ρ.point.AwakeOnClosed w u d := by
    intro τ hτ hdτ
    exact hHealthyOn.2 w τ (max_le (hgu.trans hτ) (hu0.trans hτ)) (hdτ.trans hH)
      (fun hf => hw (ρ.point.faultyAt_mono hdτ hf))
  have hSource : ((epbsSystem ep V).log ⟨E, ρ⟩).sent v ⟨E, o⟩ u := ⟨o, rfl, i, hsend, ho⟩
  have hNot : ¬ ((epbsSystem ep V).log ⟨E, ρ⟩).fgAtt ⟨E, o⟩ := by
    rw [sysOf_log_fgAtt ρ o]
    exact hNotFG
  obtain hServed := hSync.msgs _ _ _ hSource hv hNot w u le_rfl
  rw [max_eq_left hgu] at hServed
  exact (sysOf_held_iff ρ w o d).mp (hServed hH hH hw hAwake)

/-- The network part of early-view ingress. The delivery bound is strict even for
the last legal cast, at start plus one delay. Healthy participation supplies the
receiver's awake interval, without a batch-start readiness premise. -/
theorem honest_vote_held_before_cutoff {r : (epbsSystem ep V).Run} {s : Nat} {w : V}
    {x : Node} {full : Option (Beacon (Fintype.card V))} {den : Nat}
    (h : HealthyBatch ep r s den x full) (k : Fin (Fintype.card V))
    (hk : k ∈ r.2.sel (.c1 s)) (hkHonest : r.2.point.HonestAt (r.2.key k) r.2.horizon)
    (hw : r.2.point.HonestAt w (4 * r.1.ΔAC * s + 2 * r.1.ΔAC))
    (hEnd : 4 * r.1.ΔAC * s + 2 * r.1.ΔAC ≤ r.2.horizon) :
    let t := 4 * r.1.ΔAC * (s : Time)
    ∃ a : HeadVote (Fintype.card V), a.signer = k ∧ a.slot = s ∧
      ∃ q : Tally (Fintype.card V), Extends q.frame x a.target ∧
        ∃ d, t ≤ d ∧ d < t + 2 * r.1.ΔAC ∧
          ∃ o, o.msg = .data (.ac (.head a)) ∧ Wire.authentic o (.head a) ∧
            CommLog.Held r.2.point r.2.log w o d := by
  obtain ⟨E, ρ⟩ := r
  intro t
  obtain ⟨⟨⟨g, hg, hSync, hHealthy, _⟩, _⟩, _, hPrompt⟩ := h
  obtain ⟨i, u, o, a, htu, hu, hsend, ho, hm, ha, hkey, hslot, q, _, _, _, _, hext, _⟩ :=
    hPrompt k hk (fun hf => hkHonest (ρ.point.faultyAt_mono hEnd hf))
  have hΔ : 0 < E.ΔAC := E.ΔAC_pos
  have ht : 0 ≤ t := Int.mul_nonneg (Int.mul_nonneg (by decide) hΔ.le) (Int.natCast_nonneg s)
  change t + 2 * E.ΔAC ≤ ρ.horizon at hEnd
  change t - E.ΔAC ≥ g at hg
  change t ≤ u at htu
  change u ≤ t + E.ΔAC at hu
  let d := u + E.ΔAC - 1
  have hd : d < t + 2 * E.ΔAC := by dsimp only [Time, d] at *; omega
  have hgu : g ≤ u := by dsimp only [Time] at *; omega
  have hH : d ≤ ρ.horizon := hd.le.trans hEnd
  have hHonest : ρ.point.HonestAt w d := fun hf => hw (ρ.point.faultyAt_mono hd.le hf)
  have hAwake : ρ.point.AwakeOnClosed w u d := by
    intro τ hτ hdτ
    exact hHealthy.2 w τ (max_le (hgu.trans hτ) (ht.trans (htu.trans hτ))) (hdτ.trans hH)
      (fun hf => hHonest (ρ.point.faultyAt_mono hdτ hf))
  have hSource : ((epbsSystem ep V).log ⟨E, ρ⟩).sent (ρ.key k) ⟨E, o⟩ u :=
    ⟨o, rfl, i, hsend, ho⟩
  have hNotFG : ¬ ((epbsSystem ep V).log ⟨E, ρ⟩).fgAtt ⟨E, o⟩ := by
    rw [sysOf_log_fgAtt ρ o]
    change ¬ ∃ a, o.msg = .data (.fg a) ∧ o.auth = .signed a.val .fg
    rw [hm]
    rintro ⟨_, hImpossible, _⟩
    cases hImpossible
  have hud : u ≤ d := by dsimp only [Time, d] at *; omega
  have huH : u ≤ ρ.horizon := hud.trans hH
  obtain hServed := hSync.msgs _ _ _ hSource
    (fun hf => hkHonest (ρ.point.faultyAt_mono huH hf)) hNotFG w u le_rfl
  rw [max_eq_left hgu] at hServed
  exact ⟨a, hkey, hslot, q, hext, d, htu.trans hud, hd, o, hm, ha,
    (sysOf_held_iff ρ w o d).mp (hServed hH hH hHonest hAwake)⟩

/-- **A healthy batch has an honest HEAD vote on its candidate.** -/
theorem healthyBatch_honest_vote (r : (epbsSystem ep V).Run) (s den : Nat) (x : Node)
    (full : Option (Beacon (Fintype.card V))) (hden : 1 ≤ den)
    (hH : 4 * r.1.ΔAC * s + 2 * r.1.ΔAC ≤ r.2.horizon)
    (h : HealthyBatch ep r s den x full) :
    ∃ k ∈ r.2.sel (.c1 s),
      r.2.point.HonestAt (r.2.key k) (4 * r.1.ΔAC * s + 2 * r.1.ΔAC) ∧
      ∃ i u o, ∃ a : HeadVote (Fintype.card V), 4 * r.1.ΔAC * s ≤ u ∧
        u ≤ 4 * r.1.ΔAC * s + r.1.ΔAC ∧
        r.2.SendsAt (r.2.key k) i u ∧ o ∈ r.2.releasesAt i ∧ o.msg = .data (.ac (.head a)) ∧
        Wire.authentic o (.head a) ∧ a.signer = k ∧ a.slot = s ∧
        ∃ q ∈ Reads.talliesAt r (r.2.key k) i, q.kind = .voter ∧ q.emittedHead = some a ∧
          q.time = u ∧ Extends q.frame x a.target := by
  obtain ⟨-, hf, hp⟩ := h
  have hex : ∃ k ∈ r.2.sel (.c1 s), r.2.key k ∉ r.2.point.faultyAt r.2.horizon := by
    by_contra hno
    push Not at hno
    have hsub : (r.2.sel (.c1 s)).map r.2.key.toEmbedding ⊆ r.2.point.faultyAt r.2.horizon := by
      intro v hv
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hv
      exact hno k hk
    unfold HeadFaultBound at hf
    dsimp only at hf
    rw [Finset.inter_eq_left.2 hsub] at hf
    have := Nat.le_mul_of_pos_left ((r.2.sel (.c1 s)).map r.2.key.toEmbedding).card hden
    omega
  obtain ⟨k, hk, hhon⟩ := hex
  have hon : r.2.point.HonestAt (r.2.key k) (4 * r.1.ΔAC * s + 2 * r.1.ΔAC) :=
    fun hm => hhon (r.2.point.faultyAt_mono hH hm)
  obtain ⟨i, u, o, a, h1, h2, h3, h4, h5, h6, h7, h8, q, hq, hq1, hq2, hq3, hq4, -⟩ := hp k hk hon
  exact ⟨k, hk, hon, i, u, o, a, h1, h2, h3, h4, h5, h6, h7, h8, q, hq, hq1, hq2, hq3, hq4⟩

end Consensus.EpbsGoldilocks

end
