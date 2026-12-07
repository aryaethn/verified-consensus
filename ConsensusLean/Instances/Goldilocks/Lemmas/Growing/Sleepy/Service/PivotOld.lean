module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Chain
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Provenance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transfer
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.PivotBase
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameLabels
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ReadPoint
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Origin
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Walk
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Pool
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Chain
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.ProposalCall
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Committee

public section

/-! # Goldilocks under `Sleepy` with growing faults: the proposal walk passes the old origins

The σ-copies of the first half of `Compose/Service/Pivot`: the old origins of slot `s`
(`OldOrigin`, by nodes honest at their event), the relay of honest heads to the slot's proposer,
and the walk's children towards an old origin. The proposer is honest at its proposal cut
(`t_s`); the voters, writers and relaying nodes are honest at their own cuts.

The counts in `proposal_best_toward_from` are at the proposer's cut, `d = t_s`, inside the
slot-`(s−1)` committee `K (s − 1)`: the pool's validators honest at `d` cast their votes (Lemma G,
`pool_vote_at`) and have one vote in it, the others are members of `K (s − 1)` in `(H d)ᶜ` (P);
the honest slot-`(s−1)` batch is `VotersAt (s − 1) d`, which outnumbers `K (s − 1) ∩ (H d)ᶜ`
(`faults_lt_voters`, `d = t_{s−1} + 4Δ`); an optimistic origin of label `s − 1` has
`3/4 · committeeSize` counted seats of `K (s − 1)` against
`2 |K (s − 1) ∩ (H d)ᶜ| < committeeSize`. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}

/-- **The old origins of slot `s`**: the regular origins of labels at most `s − 2` and the
optimistic origins of labels at most `s − 1`, each by a node honest at its event. -/
def OldOrigin (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n)) (s : Nat)
    (O : AC.Blk sp.n (List (FG.Att sp.n))) : Prop :=
  ∃ x k m CV, x ∈ H (tr.time k) ∧ ((AC.ResultAt tr.projAC x k m O CV ∧ m + 2 ≤ s) ∨
    (AC.OptimisticLockAt tr.projAC x k m O CV ∧ m + 1 ≤ s))

theorem oldOrigin_iff {s : Nat} {O : AC.Blk sp.n (List (FG.Att sp.n))} : OldOrigin tr H s O ↔
    ∃ x k m CV, x ∈ H (tr.time k) ∧ ((AC.ResultAt tr.projAC x k m O CV ∧ m + 2 ≤ s) ∨
      (AC.OptimisticLockAt tr.projAC x k m O CV ∧ m + 1 ≤ s)) := Iff.rfl

/-- **The old origins of slot `s` of label at least `ρ`**: those of `OldOrigin` whose label is
`≥ ρ` (all of them at `ρ = 0`). -/
def OldOriginAbove (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n)) (ρ s : Nat)
    (O : AC.Blk sp.n (List (FG.Att sp.n))) : Prop :=
  ∃ x k m CV, x ∈ H (tr.time k) ∧ ρ ≤ m ∧ ((AC.ResultAt tr.projAC x k m O CV ∧ m + 2 ≤ s) ∨
    (AC.OptimisticLockAt tr.projAC x k m O CV ∧ m + 1 ≤ s))

theorem oldOriginAbove_iff {ρ s : Nat} {O : AC.Blk sp.n (List (FG.Att sp.n))} :
    OldOriginAbove tr H ρ s O ↔ ∃ x k m CV, x ∈ H (tr.time k) ∧ ρ ≤ m ∧
      ((AC.ResultAt tr.projAC x k m O CV ∧ m + 2 ≤ s) ∨
        (AC.OptimisticLockAt tr.projAC x k m O CV ∧ m + 1 ≤ s)) := Iff.rfl

/-- The old origins are those above `0`. -/
theorem oldOrigin_iff_above {s : Nat} {O : AC.Blk sp.n (List (FG.Att sp.n))} :
    OldOrigin tr H s O ↔ OldOriginAbove tr H 0 s O := by
  rw [oldOrigin_iff, oldOriginAbove_iff]
  exact ⟨fun ⟨x, k, m, CV, hx, h⟩ => ⟨x, k, m, CV, hx, Nat.zero_le _, h⟩,
    fun ⟨x, k, m, CV, hx, _, h⟩ => ⟨x, k, m, CV, hx, h⟩⟩

/-- Old origins of label at least `ρ` are within every horizon containing the slot's proposal
time, over selected execution. -/
theorem OldOriginAbove.within_with {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {ini}
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {ρ s : Nat} {O : AC.Blk sp.n (List (FG.Att sp.n))} {b : Time}
    (h : OldOriginAbove tr H ρ s O) (hb : sp.ts s ≤ b) :
    ∃ m < s, ρ ≤ m ∧ OriginWithin tr H O m b := by
  obtain ⟨x, k, m, CV, hx, hρ, ⟨hR, hm⟩ | ⟨hO, hm⟩⟩ := oldOriginAbove_iff.1 h
  · refine ⟨m, by omega, hρ, originWithin_iff.2 ⟨x, k, CV, hx, ?_, Or.inl hR⟩⟩
    obtain ⟨ℓ, hu, _⟩ := hR
    have ht : tr.time k = sp.ts m + 6 * sp.Δ := hu.2.2.1
    have hs : (m : Int) + 2 ≤ s := by exact_mod_cast hm
    have hΔ := sp.toParams.hΔ
    simp only [ACParams.ts] at hb ht
    linarith only [hb, ht, sp.toParams.hΔ, mul_le_mul_of_nonneg_left hs sp.toParams.hΔ.le]
  · refine ⟨m, by omega, hρ, originWithin_iff.2 ⟨x, k, CV, hx, ?_, Or.inr hO⟩⟩
    obtain ⟨ℓ, A, _, hs, _⟩ := hO
    change sp.slot (tr.time k) = m at hs
    have ht : tr.time k < sp.ts s := by
      by_contra ht
      have hle := (AC.ts_le_iff_le_slot sp (run.time_nonneg k) (s : Int)).1 (le_of_not_gt ht)
      rw [hs] at hle
      omega
    exact ht.le.trans hb

/-- Old origins of label at least `ρ` are within every horizon containing the slot's proposal
time. -/
theorem OldOriginAbove.within {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    {ρ s : Nat} {O : AC.Blk sp.n (List (FG.Att sp.n))} {b : Time}
    (h : OldOriginAbove tr H ρ s O) (hb : sp.ts s ≤ b) :
    ∃ m < s, ρ ≤ m ∧ OriginWithin tr H O m b :=
  h.within_with hrun hb

/-- Old origins are within every horizon containing the slot's proposal time, over selected
execution. -/
theorem OldOrigin.within_with {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {ini}
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {s : Nat} {O : AC.Blk sp.n (List (FG.Att sp.n))} {b : Time}
    (h : OldOrigin tr H s O) (hb : sp.ts s ≤ b) :
    ∃ m < s, OriginWithin tr H O m b :=
  let ⟨m, hm, _, hO⟩ := (oldOrigin_iff_above.1 h).within_with run hb
  ⟨m, hm, hO⟩

/-- Old origins are within every horizon containing the slot's proposal time. -/
theorem OldOrigin.within {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    {s : Nat} {O : AC.Blk sp.n (List (FG.Att sp.n))} {b : Time}
    (h : OldOrigin tr H s O) (hb : sp.ts s ≤ b) :
    ∃ m < s, OriginWithin tr H O m b :=
  h.within_with hrun hb

/-- A block held while honest with the genesis root is below every block held while honest. -/
theorem honestAt_genesis_root_anc {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hU : Coherent (tr.HonestBlocksAt H)) {B C : AC.Blk sp.n (List (FG.Att sp.n))}
    (hB : B ∈ tr.HonestBlocksAt H) (hr : B.root = sp.genesisRoot) (hC : C ∈ tr.HonestBlocksAt H) :
    Anc (tr.HonestBlocksAt H) B C := by
  rw [honestAt_eq_genesis hrun hU hB hr]
  exact (honestAt_genesis_anc hrun hC).2

/-- The proposer's restarts up to its proposal are at or before `t_{s−1}` (lifted at the
proposal's time). -/
theorem proposal_call_restarts_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {p : Fin sp.n} {i : Nat} (hp : p ∈ H (tr.time i))
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay)) :
    ∀ c ≤ i, tr.projAC.RestartAt p c →
      tr.projAC.time c ≤ sp.ts ((sp.slot (tr.time i) : Int) - 1) := by
  have hm := hrun.time_mono
  have h := proposal_call_restarts (hrun.upTo (hrun.time_nonneg i)) (hnc.upTo _) hp
    (by rw [RunTrace.upTo_projAC]; exact (Trace.upTo_callAt_of_le _ le_rfl).mpr hc) hcall
    (by rw [RunTrace.upTo_projAC, projAC_upTo_state hrun le_rfl]; exact hd)
  intro c hci hrc
  exact h c hci (by
    rw [RunTrace.upTo_projAC]
    exact (ACTrace.upTo_restartAt (tr := _)).mpr ⟨hm hci, hrc⟩)

/-- **A message sent or admitted from `a` by a node honest then is held by a later caller**
(forwarding, windowed): under the service from `a`, a slot-window message
sent at `τ ≥ a` by a node honest then is in the pool of a caller honest at a cut at or after
`τ + Δ`, whose restarts up to it are at or before `τ`, or its sender equivocates there. -/
theorem sync_from_forward_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b)
    {y X : Fin sp.n} {k : Nat} {v : Vote sp.n} (ha : a ≤ tr.time k) (hy : y ∈ H (tr.time k))
    (hsend : tr.projAC.SendOrAdmit y k v) (hb : tr.time k + sp.Δ ≤ b) {i : Nat}
    (hX : X ∈ H (tr.time i)) {ℓ : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt X i ℓ)
    (hrs : ∀ k' ≤ i, tr.projAC.RestartAt X k' → tr.time k' ≤ tr.time k)
    (hdl : tr.time k + sp.Δ ≤ tr.time i)
    (hslot : ∀ t, tr.time k ≤ t → t < tr.time k + sp.Δ →
      (sp.slot t : Int) - 1 ≤ v.slot ∧ v.slot ≤ sp.slot t) :
    v ∈ (tr.projAC.state X i).pool v.slot ∨
      v.val ∈ AC.equivocators {w | w ∈ (tr.projAC.state X i).pool v.slot} := by
  have hm := hrun.time_mono
  have hd := hrun.time_nonneg i
  have hdl' : tr.projAC.deadline X i (tr.time k) ≤ tr.time k + sp.Δ :=
    (ac_deadline_le_of_restarts hrs _).trans (by rw [max_self])
  have hserv := hsync.message y k v hy hsend ha X i ℓ hX hc (hdl'.trans hb) (hdl'.trans hdl)
  have h := AC.held_of_deadline_serviceU (acRun_upTo hrun hnc hd).localRun.toU (k := k) hX
    (fun k' hk' hrk => hrs k' hk' ((ACTrace.upTo_restartAt (tr := _)).mp hrk).2) hdl hslot
    ((AC.upTo_messageServedBefore hm le_rfl).2 hserv)
  rwa [projAC_upTo_state hrun le_rfl] at h

/-- **A block accepted by `t_{s−1} + 2Δ` by a node honest then reaches the proposer** of slot
`s`, under the service from `a` with its catch-up before `a + κ ≤ max (t_{s−1} + 3Δ) 0`
(`SleepyServiceFrom`; at `a + κ ≤ 0` no acceptance is before `a`; the proposer awake since its
last restart at or before `t_{s−1}`): when the proposer's `Σ.F` is below it, it is in the
proposal's frame, accepted before `t_{s−1} + 3Δ`. An
acceptance from `a` on is relayed; an older one is caught up before `a + κ`. -/
theorem proposer_relay_from {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b)
    {p : Fin sp.n} {s i : Nat} (hp : p ∈ H (tr.time i))
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (hb : tr.time i ≤ b)
    (hκ : a + κ ≤ max (sp.ts ((s : Int) - 1) + 3 * sp.Δ) 0)
    {x : Fin sp.n} {B : AC.Blk sp.n (List (FG.Att sp.n))} (hB : B ∈ tr.HonestBlocksAt H)
    (hacc : B.root = sp.genesisRoot ∨ ∃ kx, x ∈ H (tr.time kx) ∧ tr.projAC.AcceptAt x kx B ∧
      tr.projAC.time kx ≤ sp.ts ((s : Int) - 1) + 2 * sp.Δ)
    (hFB : Anc (tr.HonestBlocksAt H) ℓp.frame.F B) :
    B ∈ ℓp.frame.tree ∧ AC.AcceptedBefore tr.projAC p B (sp.ts ((s : Int) - 1) + 3 * sp.Δ) := by
  have hU := honestBlocksAt_coherent hrun hnc
  have hΔ := sp.toParams.hΔ
  obtain ⟨hΦ, hΦU⟩ := frameIn_at hrun hnc hp hc
  rcases hacc with hg | ⟨kx, hx, hacc, hkxt⟩
  · refine ⟨?_, Or.inl hg⟩
    have h2 := (honestAt_genesis_anc hrun (hΦU hΦ.rooted.1)).2
    rw [← honestAt_eq_genesis hrun hU hB hg] at h2
    rw [← Anc.antisymm hU hFB h2]
    exact hΦ.rooted.1
  have hts : sp.ts (s : Int) = sp.ts ((s : Int) - 1) + 4 * sp.Δ := by
    simp only [ACParams.ts]; ring
  obtain ⟨hdl, hdi⟩ := proposal_relay_deadline (T := tr.projAC) hti
    (proposal_call_restarts_at hrun hnc hp hc hcall hd) hkxt
  by_cases hka : a ≤ tr.time kx
  · obtain ⟨k', hk'i, hAp, hk't⟩ := hsync.acRelay x kx B hx hacc hka
      p i ℓp hp hc (hdi.trans hb) hdi hFB
    exact ⟨mem_tree_of_acceptAt_at hrun hnc hp hAp hk'i hc hFB,
      Or.inr ⟨k', hAp, lt_of_lt_of_le hk't (hdl k' hk'i)⟩⟩
  · have hκ' : a + κ ≤ sp.ts ((s : Int) - 1) + 3 * sp.Δ := by
      rcases le_total 0 (sp.ts ((s : Int) - 1) + 3 * sp.Δ) with h | h
      · rwa [max_eq_left h] at hκ
      · rw [max_eq_right h] at hκ
        have := hrun.time_nonneg kx
        linarith only [hκ, hsync.kappa, this, lt_of_not_ge hka]
    obtain ⟨k', hk'i, hAp, hk't⟩ := hsync.acOld x kx B hx hacc (lt_of_not_ge hka)
      p i ℓp hp hc (by linarith only [hκ', hti, hts, hΔ]) hFB
    exact ⟨mem_tree_of_acceptAt_at hrun hnc hp hAp hk'i.le hc hFB,
      Or.inr ⟨k', hAp, lt_of_lt_of_le hk't hκ'⟩⟩

/-- **The head of a vote of a slot before `s`, cast by a node honest then, reaches the proposer**
of slot `s`: its voter accepted it (or it is genesis) by `t_{s−1} + Δ`, and
`proposer_relay_from`, under the service from `a` with its catch-up before
`a + κ ≤ max (t_{s−1} + 3Δ) 0`. -/
theorem proposer_accepts_head_from {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b)
    {p : Fin sp.n} {s i : Nat} (hp : p ∈ H (tr.time i))
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (hb : tr.time i ≤ b)
    (hκ : a + κ ≤ max (sp.ts ((s : Int) - 1) + 3 * sp.Δ) 0)
    {x : Fin sp.n} {j : Nat} {e : AC.Em sp (List (FG.Att sp.n))}
    (hv : HVoteAt tr H x j e) (hes : e.msg.slot + 1 ≤ s)
    {Hd : AC.Blk sp.n (List (FG.Att sp.n))} (hHd : Hd ∈ tr.HonestBlocksAt H)
    (hHdr : Hd.root = e.msg.head) (hFHd : Anc (tr.HonestBlocksAt H) ℓp.frame.F Hd) :
    Hd ∈ ℓp.frame.tree ∧ AC.AcceptedBefore tr.projAC p Hd (sp.ts ((s : Int) - 1) + 3 * sp.Δ) ∧
      Hd.slot ≤ e.msg.slot := by
  have hU := honestBlocksAt_coherent hrun hnc
  have hΔ := sp.toParams.hΔ
  obtain ⟨hx, ℓx, hcx, hex⟩ := hVoteAt_iff.1 hv
  obtain ⟨⟨Hd', hHd't, hHd'r, -⟩, hjt⟩ := cast_head_fcRoot_at hrun hnc hx ⟨hcx, hex⟩
  have hHdeq : Hd' = Hd :=
    hU.1 ((frameIn_at hrun hnc hx hcx).2 hHd't) hHd (hHd'r.trans hHdr.symm)
  rw [hHdeq] at hHd't
  have hj0 : tr.projAC.time j = tr.time j := rfl
  have hjt' : tr.projAC.time j ≤ sp.ts ((s : Int) - 1) + sp.Δ := by
    have : sp.ts (e.msg.slot : Int) ≤ sp.ts ((s : Int) - 1) := by
      simp only [ACParams.ts]
      exact mul_le_mul_of_nonneg_left (show (e.msg.slot : Int) ≤ (s : Int) - 1 by omega)
        (mul_nonneg zero_le_four hΔ.le)
    linarith only [hjt, this, hj0]
  have hslot : Hd.slot ≤ e.msg.slot := by
    rw [(castAt_spec_at hrun hnc hx ⟨hcx, hex⟩).2.1]
    exact frame_slot_le_at hrun hnc hx hcx Hd hHd't
  have hacc : Hd.root = sp.genesisRoot ∨ ∃ kx, x ∈ H (tr.time kx) ∧ tr.projAC.AcceptAt x kx Hd ∧
      tr.projAC.time kx ≤ sp.ts ((s : Int) - 1) + 2 * sp.Δ := by
    rcases frame_anc_accepted_at hrun hnc hx hcx hHd't .refl with hg | ⟨kx, hkx, hacc⟩
    · exact Or.inl hg
    · exact Or.inr ⟨kx, hrun.antitone (hrun.time_mono hkx) hx, hacc,
        (hrun.time_mono hkx).trans (by linarith only [hjt', hΔ, hj0])⟩
  obtain ⟨h1, h2⟩ := proposer_relay_from hrun hnc hsync hp hc hcall hd hti hb hκ hHd hacc hFHd
  exact ⟨h1, h2, hslot⟩

/-- **The proposer holds every old origin of label `≥ ρ`, or it is below its `Σ.F`**, under the
service from `a ≤ t_ρ` with its catch-up before `a + κ ≤ max (t_{s−1} + 3Δ) 0` and the counts
from `σ₀ ≤ ρ`, given that the proposal's `Σ.F` is compatible with every origin of a label in
`[ρ, s)` (`hFc`): an old origin has a supporting vote of a slot before `s` by a node honest at it
(`honest_supporter_at`), whose head reaches the proposer when `Σ.F` is below the origin
(`proposer_accepts_head_from`); otherwise it is below `Σ.F`. -/
theorem proposal_holds_old_from {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b) {σ₀ : Nat}
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K σ₀ b) {ρ : Nat} (hσρ : σ₀ ≤ ρ) (haρ : a ≤ sp.ts ρ)
    {p : Fin sp.n} {s i : Nat} (hp : p ∈ H (tr.time i))
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (hb : tr.time i ≤ b)
    (hκ : a + κ ≤ max (sp.ts ((s : Int) - 1) + 3 * sp.Δ) 0)
    (hFc : ∀ O m, OriginWithin tr H O m b → ρ ≤ m → m < s →
      Compatible (tr.HonestBlocksAt H) ℓp.frame.F O) :
    ∀ O, OldOriginAbove tr H ρ s O →
      O ∈ ℓp.frame.tree ∨ Anc (tr.HonestBlocksAt H) O ℓp.frame.F := by
  intro O hO
  have hU := honestBlocksAt_coherent hrun hnc
  obtain ⟨hΦ, hΦU⟩ := frameIn_at hrun hnc hp hc
  obtain ⟨m, hm, hρm, hOm⟩ := hO.within hrun (hti ▸ hb)
  obtain ⟨x, j, e, hv, _, hes, Hd, hHd, hHdr, hOHd⟩ := honest_supporter_at hrun hnc
      hKB hsync hBK
    (hσρ.trans hρm) (haρ.trans ((AC.ts_le_iff sp).2 (by exact_mod_cast hρm))) hOm
  rcases hFc O m hOm hρm hm with hFO | hOF
  · left
    have hHdt := (proposer_accepts_head_from hrun hnc hsync hp hc hcall hd hti hb hκ hv
      (by omega) hHd hHdr (hFO.trans hOHd)).1
    exact mem_between hU hΦ hΦU hΦ.rooted.1 hHdt hFO hOHd
  · exact Or.inr hOF

/-- **The proposer holds every old origin, or it is below its `Σ.F`** (the form from `ρ = 0` and
`a = κ = 0`): `Σ.F`, on the origin chain, is compatible with every origin (S1). -/
theorem proposal_holds_old_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {b : Time} (hsync : SleepyServiceBefore tr H ΔF b)
    (hinv : SleepyInvariantUpTo tr H b) {p : Fin sp.n} {s i : Nat}
    (hp : p ∈ H (tr.time i))
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (hb : tr.time i ≤ b)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K 0 b) :
    ∀ O, OldOrigin tr H s O → O ∈ ℓp.frame.tree ∨ Anc (tr.HonestBlocksAt H) O ℓp.frame.F := by
  intro O hO
  obtain ⟨hΦ, hΦU⟩ := frameIn_at hrun hnc hp hc
  have hFc : OnOriginChainWithin tr H ℓp.frame.F b := by
    rw [frame_of_projAC_at hrun hp hc]
    exact (hinv.caches_at_cut hrun ((hrun.time_nonneg i).trans hb) hp
      (fun k hk => (hrun.time_mono hk.le).trans hb)).1
  exact proposal_holds_old_from hrun hnc (hsync.toFrom hrun)
    hKB hBK
    le_rfl (ts_natCast_nonneg 0) hp
    hc hcall hd hti hb (by rw [zero_add]; exact le_max_right _ _)
    (fun O m hOm _ _ => OnOriginChainWithin.compatible hrun hnc hinv.origins_compatible
      (hΦU hΦ.rooted.1) (hOm.mem hrun) hFc
      (onOriginChainWithin_iff.2 (Or.inr ⟨O, m, hOm, .refl⟩)))
    O (oldOrigin_iff_above.1 hO)

/-- **The support of an old origin at the votes of slot `s − 1`**: an old origin of slot `s`
within `b ≥ t_s` of a label below `s − 1` is extended by every slot-`(s−1)` vote by a node honest
at it, at a time `≤ b` (S2); otherwise it is an optimistic origin of label `s − 1`. -/
theorem OldOrigin.support_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini) {b : Time}
    (hinv : SleepyInvariantUpTo tr H b) {s : Nat} {O : AC.Blk sp.n (List (FG.Att sp.n))}
    (hO : OldOrigin tr H s O) (hb : sp.ts s ≤ b) :
    (∀ x j e, HVoteAt tr H x j e → e.msg.slot + 1 = s → tr.time j ≤ b →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg O) ∨
      ∃ x k CV, x ∈ H (tr.time k) ∧ AC.OptimisticLockAt tr.projAC x k (s - 1) O CV := by
  have hΔ := sp.toParams.hΔ
  obtain ⟨x, k, m, CV, hx, ⟨hR, hm⟩ | ⟨hOp, hm⟩⟩ := hO
  · have hOm : OriginWithin tr H O m b := by
      refine originWithin_iff.2 ⟨x, k, CV, hx, ?_, Or.inl hR⟩
      obtain ⟨ℓ, hu, _⟩ := hR
      have ht : tr.time k = sp.ts m + 6 * sp.Δ := hu.2.2.1
      have hs : (m : Int) + 2 ≤ s := by exact_mod_cast hm
      simp only [ACParams.ts] at hb ht
      linarith only [hb, ht, hΔ, mul_le_mul_of_nonneg_left hs hΔ.le]
    exact Or.inl fun y j e hv hes hjb => hinv.vote_extends O m hOm y j e hv hjb (by omega)
  rcases Nat.lt_or_ge (m + 1) s with hlt | hge
  · have hOm : OriginWithin tr H O m b := by
      refine originWithin_iff.2 ⟨x, k, CV, hx, ?_, Or.inr hOp⟩
      obtain ⟨ℓ, A, _, hs, _⟩ := hOp
      change sp.slot (tr.time k) = m at hs
      have ht : tr.time k < sp.ts s := by
        by_contra ht
        have hle := (AC.ts_le_iff_le_slot sp (hrun.time_nonneg k) (s : Int)).1 (le_of_not_gt ht)
        rw [hs] at hle
        omega
      exact ht.le.trans hb
    exact Or.inl fun y j e hv hes hjb => hinv.vote_extends O m hOm y j e hv hjb (by omega)
  · exact Or.inr ⟨x, k, CV, hx, by rwa [show s - 1 = m by omega]⟩

/-- **The children towards a supported held block win the proposal walk**, under the service
from `a ≤ t_{s−1}` with its catch-up before `a + κ ≤ max (t_{s−1} + 3Δ) 0` and the counts from
`σ₀ ≤ s − 1`: at every block `X` (of the full viable tree, with the proposal's slot-`(s−1)` pool
view `pay`), a viable child `Cx` of `X` below a block `O` held by the proposer is the best eligible
child, when every slot-`(s−1)` vote by a node honest at it extends `O`, or `O` is an optimistic
origin of label `s − 1`. Counted at the proposer's cut, `d = t_s`, inside the slot-`(s−1)`
committee `K (s − 1)`: a validator honest at `d` has one vote in the pool (`pool_vote_at`,
`one_vote_per_slot_at`), the others are members of `K (s − 1)` in `(H d)ᶜ` (P). In the first
case every such vote is relayed to the proposer (`sync_from_forward_at`) and resolved there
(`proposer_accepts_head_from`), so the slot-`(s−1)` voters still honest at `d` support `O` and
outnumber `K (s − 1) ∩ (H d)ᶜ` (`faults_lt_voters`). For an optimistic origin of label `s − 1`,
its at least `3/4 · committeeSize` counted votes, all by members of `K (s − 1)`, are relayed
likewise, so each of its seats supports it or equivocates, against
`2 |K (s − 1) ∩ (H d)ᶜ| < committeeSize` (the slot count of `hBK`, `AC.isBest_of_cover`). -/
theorem proposal_best_toward_from {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b) {σ₀ : Nat}
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K σ₀ b) {p : Fin sp.n} {s i : Nat} (hp : p ∈ H (tr.time i))
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (hb : tr.time i ≤ b) (hs0 : 0 < s) (hσ₀ : σ₀ + 1 ≤ s)
    (ha : a ≤ sp.ts ((s : Int) - 1)) (hκ : a + κ ≤ max (sp.ts ((s : Int) - 1) + 3 * sp.Δ) 0)
    {O : AC.Blk sp.n (List (FG.Att sp.n))} (hOt : O ∈ ℓp.frame.tree)
    (hO : (∀ x j e, HVoteAt tr H x j e → e.msg.slot + 1 = s → tr.time j ≤ b →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg O) ∨
      ∃ x k CV, x ∈ H (tr.time k) ∧ AC.OptimisticLockAt tr.projAC x k (s - 1) O CV) :
    ∀ X Cx : AC.Blk sp.n (List (FG.Att sp.n)),
      Cx ∈ ℓp.frame.viableTree ℓp.frame.tree → Cx.parent = some X.root → ℓp.frame.Anc Cx O →
      AC.IsBest sp (AC.headScore sp ℓp.frame (AC.View.ofLists pay) ((s : Int) - 1))
        {B | B ∈ ℓp.frame.viableTree ℓp.frame.tree ∧ B.parent = some X.root ∧
          AC.headEligible sp ℓp.frame (tr.time i) (AC.View.ofLists pay) ((s : Int) - 1) B}
        Cx := by
  intro X Cx hCx hpar hCxO
  have hU := honestBlocksAt_coherent hrun hnc
  have hΔ := sp.toParams.hΔ
  obtain ⟨hΦ, hΦU⟩ := frameIn_at hrun hnc hp hc
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have hσ : (((s' + 1 : Nat) : Int) - 1) = (s' : Int) := by push_cast; ring
  rw [hσ] at ha hκ
  have hsi : sp.slot (tr.time i) = s' + 1 := by
    rw [hti]; simpa using (AC.slot_arithmetic sp (s' + 1)).1 0 (by omega)
  have hts : sp.ts ((s' + 1 : Nat) : Int) = sp.ts (s' : Int) + 4 * sp.Δ := by
    simp only [ACParams.ts]; push_cast; ring
  have hii : tr.projAC.time i = tr.time i := rfl
  rw [hσ]
  set A := tr.projAC.state p i with hA
  -- the payload is the proposer's slot-`(s−1)` pool
  obtain ⟨hvotes, hsupv⟩ := acProposal_pay_view hd hsi
  have hsub : (AC.View.ofLists pay).support ⊆ (AC.View.ofLists pay).votes := fun v hv =>
    (hvotes v).2 ((hsupv v).1 hv).1
  have hvotes' : ∀ v, v ∈ (AC.View.ofLists pay).votes ↔ v ∈ A.pool s' := fun v =>
    ⟨fun h => ((hvotes v).1 h).1, fun h => (hvotes v).2 ⟨h, pool_stamp_lt_top_at hrun hnc hp h⟩⟩
  -- a validator honest at the proposal has at most one vote in the pool
  have hnoeq : ∀ w ∈ H (tr.time i), w ∉ AC.equivocators {v | v ∈ A.pool s'} := by
    rintro w hw ⟨v₁, hv₁, v₂, hv₂, hne, rfl, h2⟩
    obtain ⟨j₁, -, e₁, hve₁, rfl⟩ := pool_vote_at hrun hnc hp hv₁ hw
    obtain ⟨j₂, -, e₂, hve₂, rfl⟩ := pool_vote_at hrun hnc hp hv₂ (h2 ▸ hw)
    have hs₁ := state_pool_slot_at hrun hnc hp s' _ hv₁
    have hs₂ := state_pool_slot_at hrun hnc hp s' _ hv₂
    rw [h2] at hve₂
    obtain ⟨-, rfl⟩ := one_vote_per_slot_at hrun hnc hve₁ hve₂ (hs₁.trans hs₂.symm)
    exact hne rfl
  have hequiv : AC.equivocators (AC.View.ofLists pay).votes ⊆ (H (tr.time i))ᶜ := by
    rintro w ⟨v₁, hv₁, v₂, hv₂, hne, h1, h2⟩ hw
    exact hnoeq w hw ⟨v₁, (hvotes' v₁).1 hv₁, v₂, (hvotes' v₂).1 hv₂, hne, h1, h2⟩
  have hequivK : AC.equivocators (AC.View.ofLists pay).votes ⊆
      K.committee s' ∩ (H (tr.time i))ᶜ := by
    intro w hw
    have hwF := hequiv hw
    obtain ⟨v, hv, _, _, _, hvw, _⟩ := hw
    exact ⟨hvw ▸ hKB.hP.1 (tr.time i) p hp i (fun k hk => hrun.time_mono hk.le)
      s' v ((hvotes' v).1 hv), hwF⟩
  -- the proposer's restarts, and the relay window
  have hrs := proposal_call_restarts_at hrun hnc hp hc hcall hd
  rw [hsi, hσ] at hrs
  -- a vote sent or admitted in `[t_{s−1}, t_{s−1} + 2Δ)` by a node honest then is in the pool
  have hfwd : ∀ x kx v, x ∈ H (tr.time kx) → tr.projAC.SendOrAdmit x kx v → v.slot = s' →
      sp.ts (s' : Int) ≤ tr.projAC.time kx → tr.projAC.time kx < sp.ts (s' : Int) + 2 * sp.Δ →
      v ∈ A.pool s' ∨ v.val ∈ AC.equivocators {w | w ∈ A.pool s'} := by
    intro x kx v hx hsend hvs hk1 hk2
    have hk0 : tr.projAC.time kx = tr.time kx := rfl
    have h := sync_from_forward_at hrun hnc hsync (ha.trans (hk0 ▸ hk1)) hx hsend
      (by rw [hti, hts] at hb; linarith only [hk2, hb, hΔ, hk0]) hp hc
      (fun k' hk' hrk' => (hrs k' hk' hrk').trans (hk0 ▸ hk1))
      (by rw [hti, hts]; linarith only [hk2, hΔ, hk0])
      (fun t ht1 ht2 => by
        have := AC.slot_of_mem sp s' ((hk0 ▸ hk1).trans ht1)
          (by rw [hts]; linarith only [ht2, hk2, hΔ, hk0])
        omega)
    rwa [hvs] at h
  -- a vote of the pool whose head, of a slot at most its own, the proposer accepted is resolved
  have hres : ∀ v ∈ A.pool s', ∀ Hv ∈ ℓp.frame.tree, Hv.root = v.head → Hv.slot ≤ v.slot →
      AC.AcceptedBefore tr.projAC p Hv (sp.ts (s' : Int) + 3 * sp.Δ) →
      v ∈ (AC.View.ofLists pay).support := by
    intro v hv Hv hHv hHvr hHvs hacc
    refine (hsupv v).2 ⟨⟨hv, pool_stamp_lt_top_at hrun hnc hp hv⟩, ?_⟩
    have hbs := blockStamp_lt_of_acceptedBefore_at hrun hnc hp hc hHv hacc
      (fun k hk hrk => lt_of_le_of_lt (hrs k hk hrk) (lt_add_of_pos_right _ (mul_pos three_pos hΔ)))
      (by
        rw [hti, hts]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num : (3 : Time) ≤ 4) hΔ.le))
    apply (AC.resolutionTime_lt_iff hΦ).2
    exact ⟨⟨Hv, hHv, hHvr, hHvs⟩, pool_stamp_lt_top_at hrun hnc hp hv,
      hHvr ▸ (lt_trans hbs (WithBot.coe_lt_coe.2 (WithTop.coe_lt_top _)))⟩
  have hFO : Anc (tr.HonestBlocksAt H) ℓp.frame.F O := Anc.mono hΦU (hΦ.rooted.2 O hOt)
  rcases hO with hO | ⟨x, k, CV, hx, hOp⟩
  · -- an origin of label below `s − 1`: every honest slot-`(s−1)` vote extends it
    refine AC.isBest_of_majority hΦ hsub (fun B hB => hB.1)
      (SX := VotersAt tr H s' (tr.time i))
      (VX := VotersAt tr H s' (tr.time i) ∪ (K.committee s' ∩ (H (tr.time i))ᶜ))
      ?_ ?_ ?_ hCx hpar hCxO
    · rintro w hwS
      obtain ⟨hw, j, e, hv, hes⟩ := votersAt_iff.1 hwS
      obtain ⟨hwj, ℓw, hcw, hew⟩ := hVoteAt_iff.1 hv
      have hj0 : tr.projAC.time j = tr.time j := rfl
      have hjt := (cast_head_fcRoot_at hrun hnc hwj ⟨hcw, hew⟩).2
      have hjb : tr.time j ≤ b := by
        rw [hes] at hjt
        rw [hti, hts] at hb
        linarith only [hjt, hb, hΔ]
      obtain ⟨Hd, hHd, hHdr, hOHd⟩ := hO w j e hv (by omega) hjb
      obtain ⟨hHdt, hacc, hHds⟩ := proposer_accepts_head_from hrun hnc hsync hp hc hcall hd hti hb
        (by rw [hσ]; exact hκ) hv (by omega) hHd hHdr (hFO.trans hOHd)
      have hvw : e.msg.val = w := (castAt_spec_at hrun hnc hwj ⟨hcw, hew⟩).1
      have hj1 : sp.ts (s' : Int) ≤ tr.projAC.time j := by
        rw [← hes, (castAt_spec_at hrun hnc hwj ⟨hcw, hew⟩).2.1]
        exact (AC.ts_le_iff_le_slot sp (hrun.time_nonneg j) _).2 le_rfl
      have hvp : e.msg ∈ A.pool s' := by
        rcases hfwd w j e.msg hwj ⟨ℓw, hcw, Or.inl ⟨e, hew, rfl⟩⟩ hes hj1
          (by rw [hes] at hjt; linarith only [hjt, hΔ, hj0]) with h | h
        · exact h
        · exact absurd (hvw ▸ h) (hnoeq w hw)
      refine ⟨fun h => hnoeq w hw (by
          obtain ⟨v₁, hv₁, v₂, hv₂, hne, h1, h2⟩ := h
          exact ⟨v₁, (hvotes' v₁).1 hv₁, v₂, (hvotes' v₂).1 hv₂, hne, h1, h2⟩),
        e.msg, hres e.msg hvp Hd hHdt hHdr hHds (by rw [← hσ]; exact hacc), hvw, by rw [hes],
        Hd, hHdt, hHdr, ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hOt hOHd hHdt⟩
    · rintro w ⟨v, hv, rfl⟩
      by_cases hw : v.val ∈ H (tr.time i)
      · obtain ⟨j, -, e, hve, rfl⟩ := pool_vote_at hrun hnc hp ((hvotes' v).1 hv) hw
        exact Or.inl (votersAt_iff.2
          ⟨hw, j, e, hve, state_pool_slot_at hrun hnc hp s' _ ((hvotes' _).1 hv)⟩)
      · exact Or.inr ⟨hKB.hP.1 (tr.time i) p hp i
          (fun k hk => hrun.time_mono hk.le) s' v ((hvotes' v).1 hv), hw⟩
    · have hcount := faults_lt_voters hrun hnc hKB hBK (s := s') (d := tr.time i) (by omega)
        (by rw [hti, hts]; linarith only [hΔ]) hb (by rw [hti, hts]; linarith only [hΔ])
      have := Set.ncard_union_le (VotersAt tr H s' (tr.time i))
        (K.committee s' ∩ (H (tr.time i))ᶜ)
      omega
  · -- an optimistic origin of label `s − 1`: its counted votes
    rw [Nat.add_sub_cancel] at hOp
    have hW := writer_votes_at hrun hnc hx (Or.inr hOp)
    obtain ⟨ℓx, Ax, hpt, hslx, hsel, rfl⟩ := hOp
    have h34 := AC.optimisticSelect_pass hsel
    rw [hslx] at h34
    have hΦxU := (frameIn_at hrun hnc hx hpt.1).2
    refine AC.isBest_of_cover hΦ hsub (fun B hB => hB.1) (SX := AC.optimisticVoters sp Ax ℓx.frame
      s' O) ?_ (AC.cover_sdiff_lt ?_) hCx hpar hCxO
    · rintro u ⟨v, hvA, rfl, R, hR, hRr, hOR⟩
      obtain ⟨hvs, ⟨kx, hxkx, hsend, hk1, hk2⟩, Hv, hHv, hHvr, hOHv, hacc⟩ :=
        hW v ⟨hvA, R, hR, hRr, hOR⟩
      have hRHv : R = Hv := hU.1 (hΦxU hR) hHv (hRr.trans hHvr.symm)
      rw [← hRHv] at hHv hOHv hacc
      by_cases heq : v.val ∈ AC.equivocators (AC.View.ofLists pay).votes
      · exact Or.inr heq
      left
      rcases hfwd x kx v hxkx hsend hvs hk1 hk2 with hvp | ⟨a₁, ha₁, a₂, ha₂, hne, h1, h2⟩
      swap
      · exact absurd ⟨a₁, (hvotes' a₁).2 ha₁, a₂, (hvotes' a₂).2 ha₂, hne, h1, h2⟩ heq
      obtain ⟨hRt, hacc'⟩ := proposer_relay_from hrun hnc hsync hp hc hcall hd hti hb
        (by rw [hσ]; exact hκ) hHv (by rw [hσ]; exact hacc.imp_right fun ⟨kx, hx, h, hk⟩ =>
          ⟨kx, hx, h, hk.le⟩) (hFO.trans hOHv)
      have hRs : R.slot ≤ v.slot := by
        rw [hvs, ← hslx]
        exact frame_slot_le_at hrun hnc hx hpt.1 R hR
      exact ⟨heq, v, hres v hvp R hRt hRr hRs (by rw [← hσ]; exact hacc'), rfl,
        by rw [hvs], R, hRt, hRr, ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hOt hOHv hRt⟩
    · have hle : (AC.voters (AC.View.ofLists pay).votes \ AC.optimisticVoters sp Ax ℓx.frame s'
          O).ncard + (AC.optimisticVoters sp Ax ℓx.frame s' O).ncard ≤ sp.committeeSize := by
        rw [← Set.ncard_union_eq Set.disjoint_sdiff_left]
        have hpK : AC.voters (AC.View.ofLists pay).votes ⊆ K.committee s' := by
          rintro w ⟨v, hv, rfl⟩
          exact hKB.hP.1 (tr.time i) p hp i (fun k hk => hrun.time_mono hk.le)
            s' v ((hvotes' v).1 hv)
        have hoK : AC.optimisticVoters sp Ax ℓx.frame s' O ⊆ K.committee s' := by
          rintro w ⟨v, hv, rfl, _⟩
          exact hKB.hP.2 x k ℓx Ax hx hpt s' v hv
        exact (Set.ncard_le_ncard (Set.union_subset (Set.Subset.trans Set.sdiff_subset hpK)
          hoK)).trans (hKB.hsize s').le
      have hEf := Set.ncard_le_ncard hequivK (Set.toFinite _)
      have hf := AC.cs2_of_cs (K.committee s') (fun _ h => h.1)
        (hBK.slotK s' (tr.time i) (by omega) (by rw [hti, hts]; linarith) hb
          (by rw [hti, hts]; linarith))
      rw [hKB.hsize s'] at hf
      omega

end Consensus.Goldilocks.Compose.Growing

end
