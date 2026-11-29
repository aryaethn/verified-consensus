module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transport
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Defs
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks Healing, HR.4: relay after the GST and the writers of fast locks

The relay of a counted vote and its head to a next voter under `Sync` on a window `[a₀, b]` instead
of `Sync[0, b]` (`carryAt_of_writer_window`, with the extra premise that the head was accepted at or
after `a₀`), and what a writer of a fast lock did with its counted votes before `t_s + 2Δ`
(`fastLock_writer`, main's Sleepy `result_writer` / `optimistic_writer` for both origins of a fast
lock, the fast test's selected block instead of the result), with the counted votes nonempty
(`fastLock_counted_nonempty`). The timing and writer-carry steps are the shared ones of
`Compose/Sleepy/Timing` and `Compose.carryAt_of_writer_heads`. -/

namespace Consensus.Goldilocks.Healing

open AC (ACParams Vote Payload)
open Compose

/-- The AC service projects to AC synchrony on any source window after GST. Only message and
relay service are used. -/
theorem ACService.syncAC {sp : ACParams}
    {tr : GoldilocksTrace sp} {H : Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {g lo hi : Time}
    (hs : ACService tr H g) {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hg : g ≤ lo) : SyncAC (goldilocksNode sp) H (tr.HonestBlocks H) lo hi tr.projAC := by
  have h := hrun.toLocalRun
  constructor
  · intro x hx i m hsa hai _ y hy j ℓ hc hdl
    obtain ⟨ℓ₀, hc₀, hm⟩ := hsa
    have hsa' : tr.SendOrAdmitAt x i m := ⟨ℓ₀, projAC_callAt.1 hc₀, by
      rw [projAC_state h hx] at hm
      exact hm⟩
    have he : max (tr.time i) g = tr.time i := max_eq_left (hg.trans hai)
    obtain ⟨k, hkj, htk, hp, hlt⟩ := hs.message x hx i m hsa' y hy j
      ⟨_, projAC_callAt.1 hc⟩ (by rw [he, ← projAC_deadline]; exact hdl)
    refine ⟨k, hkj, htk, ?_, ?_⟩
    · rcases hp with ⟨ℓ', hc', hm'⟩ | ⟨ℓ', hc', hm'⟩
      exacts [⟨ℓ', projAC_callAt.2 hc', Or.inl hm'⟩, ⟨ℓ', projAC_callAt.2 hc', Or.inr hm'⟩]
    · rw [projAC_deadline]
      change tr.time k < tr.deadline y k (tr.time i) sp.Δ
      simpa only [he] using hlt
  · intro x hx i B hacc hai _ y hy j ℓ hc hdl hanc
    obtain ⟨ℓ₀, hc₀, hb⟩ := hacc
    obtain ⟨i', rfl, hi', hti⟩ := acBlock_prev h hx (projAC_callAt.1 hc₀) hb
    have hfr : ℓ.frame.F = (tr.state y j).fg.F := by
      rw [(h.cutLaw y hy j _ (projAC_callAt.1 hc)).1]
      rfl
    have hgi : g ≤ tr.time i' := hti ▸ hg.trans hai
    have he : max (tr.time i') g = tr.time (i' + 1) := (max_eq_left hgi).trans hti
    apply acRelay_of_acceptNext (σ := tr.time (i' + 1)) hc ?_ (fun _ _ => accept_next h hy)
    simpa only [he] using hs.relay x hx i' B hi' hgi y hy j ⟨_, projAC_callAt.1 hc⟩
      (by rw [he, ← projAC_deadline]; exact hdl) (hfr ▸ hanc)

/-- Reset service projects to AC synchrony on any source window after GST (`ACService.syncAC`);
signed-attestation processing times play no role. -/
theorem ResetService.syncAC {sp : ACParams}
    {tr : GoldilocksTrace sp} {H : Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {g ΔF b lo hi : Time}
    (hs : ResetService tr H g ΔF b) {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hg : g ≤ lo) : SyncAC (goldilocksNode sp) H (tr.HonestBlocks H) lo hi tr.projAC :=
  hs.toACService.syncAC hrun hg

/-! ### One honest node over an AC trace -/

section Node

variable {FGP : Type} {sp : ACParams} {H : Set (Fin sp.n)}
  {U : Set (AC.Blk sp.n FGP)} {T : AC.GTrace sp FGP}

/-- At an honest vote, the pool of a slot other than the vote's, and the stamps of its votes,
are those of the state after the vote's call (main's Sleepy `readPoint_slot`). -/
theorem readPoint_pool_of_ne {ini} (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U T ini)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (AC.goldilocksAC sp FGP)}
    {e : AC.Em sp FGP} (hc : AC.CastAt T y i ℓ e) {σ : Nat} (hσ : e.msg.slot ≠ σ) :
    (T.state y (i + 1)).pool σ = e.readPoint.pool σ ∧
      ∀ u : Vote sp.n, u.slot = σ → (T.state y (i + 1)).voteStamp u = e.readPoint.voteStamp u := by
  rw [Trace.state_succ_of_call T hc.1, AC.post_of_castAtU hr.toU hy hc]
  have hopt : ∀ A : AC.ACState sp.n,
      (AC.optimisticConfirmation sp A ℓ.frame (T.time i)).pool = A.pool ∧
        (AC.optimisticConfirmation sp A ℓ.frame (T.time i)).voteStamp = A.voteStamp := by
    intro A
    unfold AC.optimisticConfirmation AC.updateLatestConfirmed
    split
    · exact ⟨rfl, rfl⟩
    · split_ifs <;> exact ⟨rfl, rfl⟩
  rw [(hopt _).1, (hopt _).2]
  unfold AC.admitVote
  split_ifs with hh
  · exact ⟨rfl, fun _ _ => rfl⟩
  · exact ⟨rfl, fun _ _ => rfl⟩
  · rw [AC.pool_append, AC.stamp_append _ _ _ (fun hv => hh (Or.inr (Or.inr hv)))]
    exact ⟨Function.update_of_ne (Ne.symm hσ) _ _,
      fun u hu => Function.update_of_ne (by rintro rfl; exact hσ hu) _ _⟩

/-- **`Carry_y` from a writer, after the GST** (under `Sync[a₀, b]` instead of `Sync[0, b]`). For an
honest `y` casting its slot-`(s+1)` vote, with `a₀ ≤ t_s` and `t_s + 2Δ ≤ b`: if each counted vote
is of slot `s`, was sent or admitted by an honest writer `w` at a time in `[t_s, t_s + 2Δ)`, and has
a head above `y`'s `Σ.F` that is genesis or that `w` accepted in `[a₀, t_s + 2Δ)`, then
`Carry_y(s, ·, ·)` holds for the counted votes. -/
theorem carryAt_of_writer_window {ini} (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U T ini)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (ini y))
    {a₀ b : Time} (hsync : SyncAC (AC.goldilocksAC sp FGP) H U a₀ b T) {s : Nat}
    (ha₀ : a₀ ≤ sp.ts s) (hb : sp.ts s + 2 * sp.Δ ≤ b) {w : Fin sp.n} (hw : w ∈ H) {y : Fin sp.n}
    (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (AC.goldilocksAC sp FGP)} {e : AC.Em sp FGP}
    (hc : AC.CastAt T y i ℓ e) (hs : e.msg.slot = s + 1) {CV : Set (Vote sp.n)}
    (hW : ∀ v ∈ CV, v.slot = s ∧
      (∃ k, T.SendOrAdmit w k v ∧ sp.ts s ≤ T.time k ∧ T.time k < sp.ts s + 2 * sp.Δ) ∧
      ∃ Hv ∈ U, Hv.root = v.head ∧ Anc U ℓ.frame.F Hv ∧
        (Hv.root = sp.genesisRoot ∨
          ∃ k, T.AcceptAt w k Hv ∧ a₀ ≤ T.time k ∧ T.time k < sp.ts s + 2 * sp.Δ)) :
    AC.CarryAt T U y i e s CV := by
  refine carryAt_of_writer_heads hr hini ha₀ hb hw hy hc hs (Or.inl hsync) fun v hv => ?_
  obtain ⟨h₁, h₂, Hv, hHv, hHvr, hFHv, hacc⟩ := hW v hv
  refine ⟨h₁, h₂, Hv, hHv, hHvr, hFHv, ?_⟩
  rcases hacc with hg | hw'
  · exact Or.inr (Or.inl hg)
  · exact Or.inl hw'

/-- **What the writer of a fast lock did with its counted votes** (main's Sleepy
`result_writer` and `optimistic_writer`, for the selected block): each was admitted (or sent) by
the writer at a time in `[t_s, t_s + 2Δ)`, and its head extends the selected block and is genesis
or was accepted by the writer before `t_s + 2Δ`. -/
theorem fastLock_writer {ini} (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U T ini)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (ini y))
    {x : Fin sp.n} (hx : x ∈ H) {i₀ s : Nat} {D : AC.Blk sp.n FGP} {CV : Set (Vote sp.n)}
    (hfl : AC.FastLockAt T x i₀ s D CV) :
    ∀ v ∈ CV, v.slot = s ∧
      (∃ k, T.SendOrAdmit x k v ∧ sp.ts s ≤ T.time k ∧ T.time k < sp.ts s + 2 * sp.Δ) ∧
      ∃ Hv ∈ U, Hv.root = v.head ∧ Anc U D Hv ∧
        (Hv.root = sp.genesisRoot ∨ ∃ k, T.AcceptAt x k Hv ∧ T.time k < sp.ts s + 2 * sp.Δ) := by
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hts : sp.ts (s + 1 : Nat) = sp.ts s + 4 * sp.Δ := by
    simp only [ACParams.ts]; push_cast; ring
  rcases hfl with ⟨ℓX, C, ⟨hcX, htick, -, -⟩, -, -, -, rfl⟩ | ⟨ℓx, A, hp, hsl, hsel, rfl⟩
  · have hΦXU : ℓX.frame.tree ⊆ U := (AC.frameIn_of_callAt hr hx hcX).2
    rintro v ⟨hvp, -, hvres, R, hR, hRr, hCR⟩
    have hvs : v.slot = s := AC.state_pool_slotU sp hr.toU hini hx i₀ s v hvp
    obtain ⟨hvst, hbst⟩ : (T.state x i₀).voteStamp v < AC.ETime.of (sp.ts s + 2 * sp.Δ) ∧
        (T.state x i₀).blockStamp v.head < AC.ETime.of (sp.ts s + 2 * sp.Δ) := by
      unfold AC.resolutionTime at hvres
      split at hvres
      · exact absurd hvres (by simp [AC.ETime.of])
      · split_ifs at hvres
        · exact absurd hvres (by simp [AC.ETime.of])
        · exact max_lt_iff.1 hvres
    refine ⟨hvs, ?_, R, hΦXU hR, hRr, Anc.mono hΦXU hCR, ?_⟩
    · rcases AC.pool_origin hr hini hx i₀ v (by rw [hvs]; exact hvp) with
        ⟨k, -, hsend, hst, hsl⟩ | ⟨k, -, ℓk, hck, -, hst, B, hB, hvB⟩
      · rw [hst, AC.etime_of_lt_of] at hvst
        exact ⟨k, hsend, (AC.ts_le_iff_le_slot sp (hr.time_nonneg k) s).2
          (by rw [← hvs]; exact_mod_cast hsl), hvst⟩
      · exfalso
        rw [hst, AC.etime_of_lt_of] at hvst
        have hBv := (AC.frame_validPayloadU sp hr.toU hx hck B hB).1 v hvB
        have hBs := AC.frame_slot_leU sp hr.toU hx hck B hB
        have : ¬ ((s + 1 : Nat) : Int) ≤ sp.slot (T.time k) := fun h => by
          have := (AC.ts_le_iff_le_slot sp (hr.time_nonneg k) _).2 h
          rw [hts] at this; linarith only [hΔ, hvst, this]
        omega
    · rcases frame_anc_acceptedU hr.toU hx i₀ ℓX hcX R hR R Relation.ReflTransGen.refl with
        hg | ⟨k, hk, hacc⟩
      · exact Or.inl hg
      · refine Or.inr ⟨k, hacc, not_le.1 fun hge => ?_⟩
        have hki : k < i₀ := by
          refine lt_of_le_of_ne hk ?_
          rintro rfl
          obtain ⟨ℓ', hc', hcall⟩ := hacc
          rw [Option.some.inj (hc'.2.symm.trans hcX.2), htick] at hcall
          cases hcall
        rw [← hRr] at hbst
        have h := (blockStamp_ge_of_accept hr hx hacc (AC.accept_ne_genesisU sp hr.toU hx hacc) i₀
          hki).trans_lt hbst
        rw [AC.etime_of_lt_of] at h
        linarith only [hge, h]
  · have hc := hp.1
    have hti : T.time i₀ < sp.ts (sp.slot (T.time i₀)) + 2 * sp.Δ := by
      unfold AC.optimisticSelect at hsel
      dsimp only at hsel
      split_ifs at hsel with h
      all_goals first
        | cases hsel
        | exact not_le.1 fun h' => h (Or.inr (Or.inr (Or.inl h')))
    rw [hsl] at hti
    have hΦU : ℓx.frame.tree ⊆ U := (AC.frameIn_of_callAt hr hx hc).2
    rintro v ⟨hvA, R, hR, hRr, hCR⟩
    have hv1 := AC.optimisticPoint_pool_postU hr.toU hx hp s hvA
    have hvs : v.slot = s := AC.state_pool_slotU sp hr.toU hini hx (i₀ + 1) s v hv1
    refine ⟨hvs, ?_, R, hΦU hR, hRr, Anc.mono hΦU hCR, ?_⟩
    · rcases AC.pool_origin hr hini hx (i₀ + 1) v (by rw [hvs]; exact hv1) with
        ⟨k, hk, hsend, -, hsl'⟩ | ⟨k, hk, ℓk, hck, -, -, B, hB, hvB⟩
      · exact ⟨k, hsend, (AC.ts_le_iff_le_slot sp (hr.time_nonneg k) s).2
          (by rw [← hvs]; exact_mod_cast hsl'), lt_of_le_of_lt (hr.time_mono (by omega)) hti⟩
      · exfalso
        have hBv := (AC.frame_validPayloadU sp hr.toU hx hck B hB).1 v hvB
        have hBs := AC.frame_slot_leU sp hr.toU hx hck B hB
        have := AC.slot_mono sp (hr.time_nonneg k) (hr.time_mono (show k ≤ i₀ by omega))
        omega
    · rcases frame_anc_acceptedU hr.toU hx i₀ ℓx hc R hR R Relation.ReflTransGen.refl with
        hg | ⟨k, hk, hacc⟩
      · exact Or.inl hg
      · exact Or.inr ⟨k, hacc, lt_of_le_of_lt (hr.time_mono hk) hti⟩

/-- **A fast lock counts a vote**: the fast test passes with half of the committee (`n ≥ 1`), the
optimistic test with three quarters, and each counted validator has a counted vote. -/
theorem fastLock_counted_nonempty (hcommittee : 0 < sp.committeeSize)
    {x : Fin sp.n} {i₀ s : Nat} {D : AC.Blk sp.n FGP}
    {CV : Set (Vote sp.n)} (hfl : AC.FastLockAt T x i₀ s D CV) : CV.Nonempty := by
  rcases hfl with ⟨ℓX, C, -, -, hsel, rfl⟩ | ⟨ℓx, A, -, hsl, hsel, rfl⟩
  · obtain ⟨⟨-, -, hfast⟩, -⟩ := AC.deepest_mem hsel
    unfold AC.FastTest AC.confirmationScore at hfast
    dsimp only at hfast
    generalize hS : AC.supporters _ _ _ _ = S at hfast
    obtain ⟨i, hi⟩ := Set.nonempty_of_ncard_ne_zero (s := S) (by omega)
    rw [← hS] at hi
    obtain ⟨hi, v, ⟨hvp, hvres⟩, rfl, -, hv⟩ := hi
    exact ⟨v, hvp, hi, hvres, hv⟩
  · unfold AC.optimisticSelect at hsel
    dsimp only at hsel
    split_ifs at hsel
    obtain ⟨⟨-, hq, -⟩, -⟩ := AC.deepest_mem hsel
    generalize hS : AC.optimisticVoters _ _ _ _ _ = S at hq
    obtain ⟨i, hi⟩ := Set.nonempty_of_ncard_ne_zero (s := S) (by omega)
    rw [← hS] at hi
    obtain ⟨v, hv, -, hvD⟩ := hi
    exact ⟨v, hsl ▸ hv, hvD⟩

/-- A raw writer supplies a counted head above the target, accepted before the slot freeze. -/
theorem raw_writer_relay_source
    (hcommittee : 0 < sp.committeeSize) {ini}
    (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U T ini)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (ini y))
    {x : Fin sp.n} (hx : x ∈ H) {i s : Nat}
    {B C : AC.Blk sp.n FGP} {CV : Set (Vote sp.n)}
    (hwriter : AC.ResultAt T x i s C CV ∨ AC.FastLockAt T x i s C CV)
    (hBC : Anc U B C) :
    ∃ v ∈ CV, ∃ D ∈ U, D.root = v.head ∧ Anc U B D ∧
      (D.root = sp.genesisRoot ∨
        ∃ q, T.AcceptAt x q D ∧ T.time q < sp.ts s + 2 * sp.Δ) := by
  have hne : CV.Nonempty := by
    rcases hwriter with hR | hF
    · have hm := AC.result_majority hR
      obtain ⟨w, v, hv, _⟩ := Set.nonempty_of_ncard_ne_zero
        (s := {w | ∃ v ∈ CV, v.val = w}) (by omega)
      exact ⟨v, hv⟩
    · exact fastLock_counted_nonempty hcommittee hF
  obtain ⟨v, hv⟩ := hne
  have hw := hwriter.elim (fun hR => result_writer hr hini hx hR v hv)
    (fun hF => fastLock_writer hr hini hx hF v hv)
  obtain ⟨D, hD, hDr, hCD, hacc⟩ := hw.2.2
  exact ⟨v, hv, D, hD, hDr, hBC.trans hCD, hacc⟩

end Node

end Consensus.Goldilocks.Healing

end
