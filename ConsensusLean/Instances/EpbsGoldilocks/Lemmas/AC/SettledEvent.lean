module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledSuffix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Lemmas.Model.Objects

/-! # Draining duties leave a final node

Retries and releases end quiet; a processed delivery ends quiet with every queued item blocked;
queued items stay of a slot at most the clock's. -/

public section

namespace Consensus.EpbsGoldilocks.Family

open Wire Model

variable {ep : EpbsParams} {p : Model.Public}

/-- **A retry from a quiet node ends quiet.** -/
theorem retry_quiet (k : Nat) {L : Local ep p} (hh : Headers L) (hq : QuietRelease L) :
    QuietRelease (retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact hq
  | succ k ih =>
    simp only [retry]
    split
    · exact hq
    · rename_i e _
      have hh₀ : Headers {L with pending := L.pending.erase e} := hh.of_eq rfl rfl
      exact ih (hh₀.ingest e.1 e.2).release (release_step (hh₀.ingest e.1 e.2)).2.1

/-- **A processed object ends quiet with every queued item blocked.** -/
theorem process_final {L : Local ep p} (hh : Headers L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) :
    QuietRelease (process L o ds) ∧
      ∀ e ∈ (process L o ds).pending, missingDependency (process L o ds) e.1 := by
  unfold process
  obtain ⟨l, x, hl⟩ : ∃ l x, o.parts.reverse = l ++ [x] := by
    rcases List.eq_nil_or_concat o.parts.reverse with h | ⟨l, x, h⟩
    · rw [Obj.parts_eq] at h; simp at h
    · exact ⟨l, x, by rw [h, List.concat_eq_append]⟩
  rw [hl, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hu : Headers (l.foldl (fun u x =>
      let v := release (ingest u x ds)
      retry v.pending.length v) (noteProposals L o.parts ds)) :=
    List.foldlRecOn (motive := Headers) _ _ (hh.of_eq rfl rfl)
      fun U hU x _ => ((hU.ingest x ds).release).retry _
  generalize l.foldl _ (noteProposals L o.parts ds) = u at hu ⊢
  have h1 := hu.ingest x ds
  exact ⟨retry_quiet _ h1.release (release_step h1).2.1, retry_all_missing _ le_rfl⟩

/-- Queued items of a slot at most the clock's stay so when the queue shrinks. -/
theorem PendSlot.of_sub {L U : Local ep p} (h : PendSlot L) (hs : U.pending ⊆ L.pending)
    (ht : U.time = L.time) : PendSlot U := by
  rw [pendSlot_iff] at h ⊢
  intro e he i hi
  rw [ht]
  exact h e (hs he) i hi

theorem ingest_pendSlot {L : Local ep p} (h : PendSlot L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : PendSlot (ingest L o ds) := by
  classical
  have ht : (ingest L o ds).time = L.time := (Prod.mk.inj (ingest_key_time L o ds)).2
  by_cases hm : missingDependency L o
  · rw [pendSlot_iff] at h ⊢
    rw [ht]
    unfold ingest
    by_cases hF : Forwarding o
    · simp only [hF, ↓reduceIte]; exact h
    by_cases hS : o ∈ L.seen
    · simp only [hF, hS, ↓reduceIte]; exact h
    by_cases hU : futureSlot L o
    · simp only [hF, hS, hU, ↓reduceIte]; exact h
    simp only [hF, hS, hU, hm, ↓reduceIte]
    intro e he i hi
    split at he
    · exact h e he i hi
    · rcases List.mem_append.mp he with he | he
      · exact h e he i hi
      · obtain rfl := List.mem_singleton.mp he
        by_contra hc
        exact hU (Or.inr (Or.inr ⟨i, hi, Nat.lt_of_not_le hc⟩))
  · exact h.of_sub (by rw [ingest_pending _ hm]) ht

theorem release_pendSlot {L : Local ep p} (h : PendSlot L) : PendSlot (release L) :=
  h.of_sub (by rw [release_pending]) (by
    rcases release_cases L with ⟨cs, h⟩ | ⟨B, u, cs, c, -, -, -, h⟩ <;> rw [h])

theorem retry_pendSlot (k : Nat) {L : Local ep p} (h : PendSlot L) : PendSlot (retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [retry]
    split
    · exact h
    · rename_i e _
      exact ih (release_pendSlot (ingest_pendSlot
        (h.of_sub (U := {L with pending := L.pending.erase e}) List.erase_subset rfl) e.1 e.2))

theorem process_pendSlot {L : Local ep p} (h : PendSlot L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : PendSlot (process L o ds) := by
  unfold process
  exact List.foldlRecOn (motive := PendSlot) _ _ (h.of_sub (fun _ h => h) rfl)
    fun U hU x _ => retry_pendSlot _ (release_pendSlot (ingest_pendSlot hU x ds))

theorem recordOwn_pendSlot {L : Local ep p} (h : PendSlot L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : PendSlot (recordOwn L o ds) := by
  have hU := retry_pendSlot (if L.atTick then 0 else
    (release (ingest (noteProposals L [o] ds) o ds)).pending.length)
    (release_pendSlot (ingest_pendSlot (h.of_sub (fun _ h => h) rfl : PendSlot
      (noteProposals L [o] ds)) o ds))
  unfold recordOwn
  dsimp only
  generalize retry _ _ = U at hU ⊢
  split
  · split
    · exact retry_pendSlot _ (hU.of_sub (fun _ h => h) rfl)
    · exact hU
  · exact hU

end Consensus.EpbsGoldilocks.Family

end
