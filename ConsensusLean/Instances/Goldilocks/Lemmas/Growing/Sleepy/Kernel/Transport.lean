module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.CarryServed
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Timing
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVoteTransfer
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ETimeOrder
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Batch
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Carry
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Writer
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Relay
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks under `Sleepy` with growing faults: what an origin carries to the next voters

The growing-fault forms of `Compose/Sleepy/Transport`. Each event is read with its node honest at
its own cut: the writer of an origin at its event cut `i₀`, the next voter at its vote cut `i`;
a vote or a head travels from the writer to the voter (`SleepyServiceFrom`, the service from a
start `a` with `a + κ ≤ t_s`) with the writer honest at its send or acceptance, which may be long
before a compromise that comes before the vote; a head the writer accepted before `a` reaches the
voter by the catch-up, before `a + κ`.

* `carryAt_of_writer_at`: `Carry_y` for votes released by a writer while honest in
  `[t_s, t_s + 2Δ)` whose heads, above the voter's `Σ.F`, are genesis or accepted by the writer
  while honest before `t_s + 2Δ`;
* `writer_votes_at`: what either kind of writer did with its counted votes;
* `writer_carry_at`: `Carry_y` for the counted votes of an origin of label
  `s` at a slot-`(s+1)` vote whose `Σ.F` is at or below it;
* `result_writer_pool_at` (A1.8 (d)): every slot-`s` vote of the voter's merged view reaches the
  pool of the result's writer, honest at its update (`t_s + 6Δ`); the voter relays each vote it
  admitted while honest.

The voter's side is the static argument on the prefix through its vote, with the deliveries as
premises (`carryAt_of_delivered`); the deliveries come from the service. -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Vote Payload)

/-! ### One honest voter over an AC trace, with the deliveries given -/

section Node

variable {FGP : Type} {sp : ACParams} {H : Set (Fin sp.n)}
  {U : Set (AC.Blk sp.n FGP)} {T : AC.GTrace sp FGP}

/-- **`Carry_y` from deliveries.** For an honest `y` casting its slot-`(s+1)` vote: if each
counted vote is of slot `s`, has a release time `τ ∈ [t_s, t_s + 2Δ)` at which it is served to
`y` (once `y`'s deadline for `τ` is at or before the vote), and has a head that is genesis or is
relayed to `y` from a time before `t_s + 2Δ` (likewise) or that `y` accepted before the freeze
`t_s + 3Δ`, then `Carry_y(s, ·, ·)` holds for the counted votes: `carryAt_of_served`, with the
frames closed under acceptance by `frame_anc_acceptedU`. This is the voter's side of
`carryAt_of_writer_heads`, without the sender. -/
theorem carryAt_of_delivered {ini} (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U T ini)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (ini y)) {s : Nat}
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (AC.goldilocksAC sp FGP)}
    {e : AC.Em sp FGP} (hc : AC.CastAt T y i ℓ e) (hs : e.msg.slot = s + 1)
    {CV : Set (Vote sp.n)}
    (hW : ∀ v ∈ CV, v.slot = s ∧
      (∃ τ, sp.ts s ≤ τ ∧ τ < sp.ts s + 2 * sp.Δ ∧
        (T.deadline y i τ ≤ T.time i → AC.MessageServedBefore T y i τ v)) ∧
      ∃ Hv : AC.Blk sp.n FGP, Hv.root = v.head ∧
        ((∃ τ, τ < sp.ts s + 2 * sp.Δ ∧ (T.deadline y i τ ≤ T.time i →
            ∃ k ≤ i, T.AcceptAt y k Hv ∧ T.time k < T.deadline y k τ)) ∨
          AC.AcceptedBefore T y Hv (sp.ts s + 3 * sp.Δ))) :
    AC.CarryAt T U y i e s CV :=
  carryAt_of_served hr hini (frame_anc_acceptedU hr.toU hy) hy hc hs hW

end Node

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)}

/-! ### From the writer to the voter -/

/-- **`Carry_y` from a writer, under growing faults**: for a node honest at its slot-`(s+1)` vote
at a time `≤ b`, with the service from `a` (`a + κ ≤ t_s`), `Carry_y(s, ·, ·)` holds for votes of
slot `s` that a writer `w` sent or admitted while honest at a time in `[t_s, t_s + 2Δ)`, whose
heads are above the voter's `Σ.F` and are genesis or accepted by `w` while honest before
`t_s + 2Δ`. A head accepted before `a` is caught up by the voter before `a + κ ≤ t_s`. -/
theorem carryAt_of_writer_at {ini}
    (hrun : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b) {s : Nat}
    (hsa : a + κ ≤ sp.ts s) {w y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1) (hi : tr.time i ≤ b)
    {CV : Set (Vote sp.n)}
    (hW : ∀ v ∈ CV, v.slot = s ∧
      (∃ k, w ∈ H (tr.time k) ∧ tr.projAC.SendOrAdmit w k v ∧ sp.ts s ≤ tr.time k ∧
        tr.time k < sp.ts s + 2 * sp.Δ) ∧
      ∃ Hv, Hv.root = v.head ∧ Anc (tr.HonestBlocksAt H) ℓ.frame.F Hv ∧
        (Hv.root = sp.genesisRoot ∨ ∃ k, w ∈ H (tr.time k) ∧ tr.projAC.AcceptAt w k Hv ∧
          tr.time k < sp.ts s + 2 * sp.Δ)) :
    AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y i e s CV := by
  have hm := hrun.time_mono
  have hd := hrun.time_nonneg i
  have hra := hac.upTo hd
  have hr := hra.localRun
  have hΔ := sp.toParams.hΔ
  have ha : a ≤ sp.ts s := (le_add_of_nonneg_right hsync.kappa).trans hsa
  have hti : sp.ts s ≤ tr.time i := by
    have h := (castAt_spec_at hrun hac hy hc).2.1
    rw [hs] at h
    exact (AC.ts_le_iff_le_slot sp hd (s : Int)).2 (by omega)
  have hc' : AC.CastAt (tr.projAC.upTo (tr.time i)) y i ℓ e := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hcarry := carryAt_of_delivered hr hra.vstart hy hc' hs (CV := CV) fun v hv => by
    obtain ⟨hvs, ⟨k, hwk, hsend, hk1, hk2⟩, Hv, hHvr, hFHv, hacc⟩ := hW v hv
    refine ⟨hvs, ⟨tr.time k, hk1, hk2, fun hdl => ?_⟩, Hv, hHvr, ?_⟩
    · rw [ACTrace.upTo_deadline (tr := tr.projAC) (d := tr.time i) hm (le_refl _)] at hdl
      exact (AC.upTo_messageServedBefore hm le_rfl).2 (hsync.message w k v hwk hsend
        (ha.trans hk1) y i ℓ hy hc.1 (hdl.trans hi) hdl)
    rcases hacc with hg | ⟨kw, hwkw, hkw, hkwt⟩
    · exact Or.inr (Or.inl hg)
    by_cases hakw : a ≤ tr.time kw
    · refine Or.inl ⟨tr.time kw, hkwt, fun hdl => ?_⟩
      rw [ACTrace.upTo_deadline (tr := tr.projAC) (d := tr.time i) hm (le_refl _)] at hdl
      obtain ⟨ky, hky, hacc', hkyt⟩ := hsync.acRelay w kw Hv hwkw hkw hakw y i ℓ
        hy hc.1 (hdl.trans hi) hdl hFHv
      have hkyd : tr.time ky ≤ tr.time i := hm hky
      exact ⟨ky, hky, (ACTrace.upTo_acceptAt (tr := _)).mpr ⟨hkyd, hacc'⟩,
        by rw [ACTrace.upTo_deadline (tr := tr.projAC) (d := tr.time i) hm hkyd]; exact hkyt⟩
    · -- a head accepted before `a`: caught up by the voter before `a + κ ≤ t_s`
      obtain ⟨ky, -, hacc', hkyt⟩ := hsync.acOld w kw Hv hwkw hkw (lt_of_not_ge hakw) y i ℓ
        hy hc.1 (hsa.trans hti) hFHv
      have hkyd : tr.time ky ≤ tr.time i := (hkyt.trans_le (hsa.trans hti)).le
      refine Or.inr (Or.inr ⟨ky, (ACTrace.upTo_acceptAt (tr := _)).mpr ⟨hkyd, hacc'⟩, ?_⟩)
      change tr.time ky < sp.ts s + 3 * sp.Δ
      linarith
  refine ⟨hcarry.awake.1, hcarry.joined, fun v hv => ?_, hcarry.holds⟩
  obtain ⟨Hv, hHv, hHvr, hacc⟩ := hcarry.heads v hv
  exact ⟨Hv, hHv, hHvr, fun X hX => (hacc X hX).imp_right
    fun ⟨k, hk, hkt⟩ => ⟨k, (ACTrace.upTo_acceptAt.mp hk).2, hkt⟩⟩

/-- An origin's counted votes reach the next voter, with the writer honest at its update or
check, and the voter honest at its slot-`(s+1)` vote within `b`. The voter's `Σ.F` is at or below
the origin and the service is from `a` (`a + κ ≤ t_s`). -/
theorem writer_carry_at {ini}
    (hrun : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b)
    {X : Fin sp.n} {i₀ s : Nat} (hsa : a + κ ≤ sp.ts s)
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hX : X ∈ H (tr.time i₀))
    (hw : AC.ResultAt tr.projAC X i₀ s C CV ∨ AC.OptimisticLockAt tr.projAC X i₀ s C CV)
    {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time i)) (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1)
    (hib : tr.time i ≤ b) (hF : Anc (tr.HonestBlocksAt H) ℓ.frame.F C) :
    AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y i e s CV :=
  carryAt_of_writer_at hrun hac hsync hsa hy hc hs hib fun v hv => by
    obtain ⟨h₁, h₂, Hv, -, hHvr, hCHv, h₃⟩ := writer_votes_at hrun hac hX hw v hv
    exact ⟨h₁, h₂, Hv, hHvr, hF.trans hCHv, h₃⟩

/-! ### The voter's slot-`s` votes reach the result's writer (A1.8 (d)) -/

/-- **A vote released while honest reaches an update**: a slot-`s` vote that a node honest then
sent or admitted at a time in `[t_s, t_s + 5Δ]` is held at an update of slot `s` (at
`t_s + 6Δ ≤ b`) of a writer honest then whose restarts are at or before `t_s`, or two other votes
of its validator are. -/
theorem served_held_at {ini}
    (hrun : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b)
    {X x : Fin sp.n} {c s : Nat} (ha : a ≤ sp.ts s) {ℓ : ACLabel (goldilocksNode sp)}
    (hX : X ∈ H (tr.time c))
    (hc : tr.projAC.CallAt X c ℓ) (ht : tr.time c = sp.ts s + 6 * sp.Δ) (hcb : tr.time c ≤ b)
    (hrs : ∀ k ≤ c, tr.projAC.RestartAt X k → tr.time k ≤ sp.ts s) {v : Vote sp.n}
    (hvs : v.slot = s) {k : Nat} (hx : x ∈ H (tr.time k)) (hsend : tr.projAC.SendOrAdmit x k v)
    (h1 : sp.ts s ≤ tr.time k) (h2 : tr.time k ≤ sp.ts s + 5 * sp.Δ) :
    v ∈ (tr.projAC.state X c).pool s ∨
      v.val ∈ AC.equivocators {w | w ∈ (tr.projAC.state X c).pool s} := by
  have hΔ := sp.toParams.hΔ
  have hr := hac.localRun
  have hsvc : AC.Growing.ServiceWindowBefore H (tr.HonestBlocksAt H) a b tr.projAC :=
    ⟨hsync.message, hsync.acRelay⟩
  have hts₂ : sp.ts (s + 2 : Nat) = sp.ts s + 8 * sp.Δ := by
    simp only [ACParams.ts]; push_cast; ring
  have hdl : tr.time k + sp.Δ ≤ tr.time c := by linarith
  have h := AC.Growing.sync_window_before_forward hr hsvc hx hsend (ha.trans h1) (hdl.trans hcb)
    hX hc (fun j hj hjr => (hrs j hj hjr).trans h1) hdl fun t ht₁ ht₂ => by
      change tr.time k ≤ t at ht₁
      change t < tr.time k + sp.Δ at ht₂
      have ht0 : 0 ≤ t := (hrun.time_nonneg k).trans ht₁
      have hsl := (AC.ts_le_iff_le_slot sp ht0 s).1 (h1.trans ht₁)
      have hb : ¬ ((s + 2 : Nat) : Int) ≤ sp.slot t := fun h => by
        have := (AC.ts_le_iff_le_slot sp ht0 _).2 h
        rw [hts₂] at this; linarith only [this, ht₂, h2, hΔ]
      rw [hvs]
      clear * - hsl hb
      omega
  rwa [hvs] at h

/-- **A1.8 (d) under growing faults**: for a result whose writer is honest at its update within
`b`, every slot-`s` vote of the merged view of a node honest at its slot-`(s+1)` vote is in the
writer's pool, or its validator equivocates there. The voter relays each vote it admitted while
honest; the writer receives it before its update (`t_s + 6Δ`). -/
theorem result_writer_pool_at {ini}
    (hrun : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b)
    {X : Fin sp.n} {i₀ s : Nat} (ha : a ≤ sp.ts s)
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hX : X ∈ H (tr.time i₀)) (hR : AC.ResultAt tr.projAC X i₀ s C CV) (hi₀ : tr.time i₀ ≤ b)
    {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1) :
    ∀ v ∈ (AC.mergedVoteView sp e.readPoint ℓ.frame (s + 1)).votes, v.slot = s →
      v ∈ (tr.projAC.state X i₀).pool s ∨
        v.val ∈ AC.equivocators {w | w ∈ (tr.projAC.state X i₀).pool s} := by
  have hm := hrun.time_mono
  obtain ⟨ℓX, hupd, -, -⟩ := hR
  have hd₀ := hrun.time_nonneg i₀
  have hrX := (hac.upTo hd₀).localRun
  have hrsX : ∀ k ≤ i₀, tr.projAC.RestartAt X k → tr.time k ≤ sp.ts s := fun k hk hrk =>
    Compose.update_restarts hrX hX ((AC.upTo_updateAt hm).2 ⟨le_rfl, hupd⟩) k hk
      ((ACTrace.upTo_restartAt (tr := tr.projAC)).2 ⟨hm hk, hrk⟩)
  have ht₀ : tr.time i₀ = sp.ts s + 6 * sp.Δ := hupd.2.2.1
  -- the voter's side, on the prefix through its vote
  have hd := hrun.time_nonneg i
  have hr := (hac.upTo hd).localRun
  have hc' : AC.CastAt (tr.projAC.upTo (tr.time i)) y i ℓ e := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hti : tr.time i ≤ sp.ts s + 5 * sp.Δ := by
    have h := (cast_head_fcRoot_at hrun hac hy hc).2
    rw [hs] at h
    simp only [ACParams.ts] at h ⊢
    push_cast at h
    linarith only [h]
  intro v hv hvs
  refine AC.merged_declared_at_writer (P := {w | w ∈ (tr.projAC.state X i₀).pool s})
    (fun w hw => ?_) hvs hv
  have hp := (AC.readPoint_poolU hr.toU hy hc' hw).1
  have hws := AC.state_pool_slotU sp hr.toU hrun.vstart hy (i + 1) s w hp
  obtain ⟨k, hk, hsend, -, hsl⟩ := AC.pool_origin_sentU hr.toU hrun.vstart hy (i + 1) w (hws ▸ hp)
  have hsk : sp.ts s ≤ tr.time k :=
    (AC.ts_le_iff_le_slot sp (hrun.time_nonneg k) s).2 (by rw [← hws]; exact_mod_cast hsl)
  have hki : tr.time k ≤ tr.time i := hm (Nat.le_of_lt_succ hk)
  exact served_held_at hrun hac hsync ha hX hupd.1 ht₀ hi₀ hrsX hws (hrun.antitone hki hy)
    ((ACTrace.upTo_sendOrAdmit hm).mp hsend).2 hsk (hki.trans hti)

end Consensus.Goldilocks.Compose.Growing.SleepyKernel

end
