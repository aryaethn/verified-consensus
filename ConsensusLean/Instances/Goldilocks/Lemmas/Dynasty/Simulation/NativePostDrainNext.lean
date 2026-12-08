module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalProgress
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.AC
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalRegime
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalUnanimousFloor
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ACSync
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeProposalService
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeHealthyPrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeVoteLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDriven
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.UnanimousNextCore
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The slot after a post-drain unanimous slot, natively

Every honest slot-`(u + 1)` vote up to a cutoff extends the unanimous slot-`u`
proposal, with no frame window. The native run supplies the AC run, synchrony,
catch-up, the frame law, committee facts, the vote batch and the fault bounds;
the reset voter floor supplies the finalized tip and the viability of each
slot-`(u + 1)` cast. -/

public section
namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

set_option backward.isDefEq.respectTransparency false in
/-- After a unanimous slot `u` after GST, every honest slot-`(u + 1)` vote up to
`b ≤ Q.deadline` extends the unanimous proposal, for a reset `a` before slot `u + 1`
under the quarantine or the high-source cover. The reset voter floor puts the
finalized tip of each slot-`(u + 1)` cast below `P` and keeps `P` viable there. -/
theorem final_post_drain_next_votes_extend (Q : HealthyQueryAt S A V cfg M cap)
    {b : Time} (hb : b ≤ Q.deadline) {u : Nat} {P : Blk Q.params}
    (hP : P ∈ Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}))
    (hslot : P.slot = u)
    (hg : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    (hub : Q.params.ts (u + 1 : Nat) ≤ b)
    (hun : ∀ y j e, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.VoteAt Q.trace.projAC y j e → Q.trace.time j ≤ b →
      e.msg.slot = u → e.msg.head = P.root)
    {a : Time} (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    (has : Q.params.slot a < u + 1) :
    ∀ y j e, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.VoteAt Q.trace.projAC y j e → Q.trace.time j ≤ b → e.msg.slot = u + 1 →
      AC.VoteExtends (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) e.msg P := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hΔ := Q.params.toParams.hΔ
  have hnext : Q.params.ts (u + 1 : Nat) = Q.params.ts u + 4 * Q.params.Δ := by
    simp only [AC.ACParams.ts]
    push_cast
    ring
  have hu : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · subst h
      have h0 : Q.params.ts ((0 : Nat) : Int) = 0 := by simp [AC.ACParams.ts]
      have := AC.gbar_nonneg Q.gst
      linarith
    · exact h
  obtain ⟨hbh, hnet, hboot, hawake, hf, hcs, hnr, -⟩ := final_native_regime Q hb
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  -- one honest slot-`u` vote by `ts u + Δ`, from a committee member honest then
  have hcount : ∀ c, Q.params.ts u + Q.params.Δ ≤ Q.trace.time c → Q.trace.time c ≤ b →
      ∀ x ∈ (voteK S policy Q.run.2).committee u ∩
        {x | Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time c)},
      ∃ j e, AC.VoteAt Q.trace.projAC x j e ∧ e.msg.slot = u ∧
        Q.trace.time j ≤ Q.params.ts u + Q.params.Δ :=
    fun c h1 h2 => Simulation.projectedTrace_warm_vote_batch S policy Q.run.2 Q.hn Q.valid
      Q.noCollision hnet hbh hboot hawake hf hcs hnr hg h1 h2
  let t := Q.params.ts u + Q.params.Δ
  have htb : t ≤ b := by linarith
  -- every node honest one delay into slot `u` has a cut at that time
  have htick : ∀ x, Q.run.2.key x ∉ Q.run.2.faultyAt t → ∃ c, Q.trace.time c = t := by
    intro x hx
    have hpub : Q.params.toParams.IsPublic t := by
      refine ⟨4 * (u : Int) + 1, ?_⟩
      simp only [t, AC.ACParams.ts]
      ring
    have haw := hawake x t hx (by linarith) htb
    have hwn : (Simulation.nativeACTrace S policy Q.run.2 Q.hn).awake x t := by
      rw [Simulation.nativeACTrace_awake_iff]
      exact (projectedTrace_awake S policy Q.run.2 Q.hn x t).mp haw
    obtain ⟨c, _, _, _, hct⟩ := Simulation.nativeACTrace_tick_of_awake S policy Q.run.2 Q.hn
      Q.valid hx hpub hwn
    exact ⟨c, by simpa only [Simulation.nativeACTrace_time_eq, projectedTrace_time] using hct⟩
  have hvotes : ∀ x, Q.run.2.key x ∉ Q.run.2.faultyAt (Q.params.ts (u + 1 : Nat)) →
      x ∈ (voteK S policy Q.run.2).committee u → ∃ q e,
      AC.VoteAt Q.trace.projAC x q e ∧ e.msg.slot = u ∧
        Q.trace.time q ≤ Q.params.ts u + Q.params.Δ := by
    intro x hx hxK
    have hxt : Q.run.2.key x ∉ Q.run.2.faultyAt t :=
      fun hfa => hx (Q.run.2.faultyAt_mono (by simp only [t]; linarith) hfa)
    obtain ⟨c, hct⟩ := htick x hxt
    exact hcount c hct.ge (hct ▸ htb) x ⟨hxK, hct ▸ hxt⟩
  have hwit : ∃ w q e', Q.run.2.key w ∉ Q.run.2.faultyAt (Q.trace.time q) ∧
      AC.VoteAt Q.trace.projAC w q e' ∧ e'.msg.slot = u ∧
      Q.trace.time q ≤ Q.params.ts u + Q.params.Δ := by
    have hhalf : 2 * ((voteK S policy Q.run.2).committee u ∩
        {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}ᶜ).ncard < Q.params.committeeSize :=
      hcs t (by linarith [AC.gbar_nonneg Q.gst]) htb u (by linarith) (by linarith)
    have hsize : ((voteK S policy Q.run.2).committee u).ncard = Q.params.committeeSize :=
      voteK_ncard S policy Q.run.2 Q.hn Q.valid u
    obtain ⟨z, hzK, hz⟩ : ∃ z ∈ (voteK S policy Q.run.2).committee u,
        Q.run.2.key z ∉ Q.run.2.faultyAt t := by
      by_contra hno
      push Not at hno
      have hsub : (voteK S policy Q.run.2).committee u ⊆
          (voteK S policy Q.run.2).committee u ∩
            {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}ᶜ :=
        fun y hy => ⟨hy, by simpa using hno y hy⟩
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      have hpos : 0 < Q.params.committeeSize := S.committeeSize_pos (Model.pubOf Q.run.1) Q.hn
      omega
    obtain ⟨c, hct⟩ := htick z hz
    obtain ⟨q, e', hv, hvs, hq⟩ := hcount c hct.ge (hct ▸ htb) z ⟨hzK, hct ▸ hz⟩
    exact ⟨z, q, e', fun hfa => hz (Q.run.2.faultyAt_mono hq hfa), hv, hvs, hq⟩
  have hslotge : ∀ i, Q.params.ts (u + 1 : Nat) ≤ Q.trace.time i →
      (u : Int) ≤ (Q.params.slot (Q.trace.time i) : Int) - 1 := by
    intro i hi
    have h0 : 0 ≤ Q.trace.time i := by linarith [AC.gbar_nonneg Q.gst]
    have := (AC.ts_le_iff_le_slot Q.params h0 ((u + 1 : Nat) : Int)).mp hi
    push_cast at this
    omega
  -- the reset voter floor at each bounded slot-`(u + 1)` cast
  have hrun := (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hcastSlot : ∀ {y j ell e}, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.CastAt Q.trace.projAC y j ell e → e.msg.slot = Q.params.slot (Q.trace.time j) :=
    fun hy hc => (AC.castAt_specU (hac.upTo (hrun.time_nonneg _)).localRun.toU hy
      (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)).2.1
  have hunD : ∀ y j e, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.VoteAt Q.trace.projAC y j e → Q.trace.time j ≤ Q.deadline →
      e.msg.slot = u → e.msg.head = P.root := by
    intro y j e hy hv _ hes
    obtain ⟨ell, hc⟩ := hv
    have hsj := hcastSlot hy hc
    refine hun y j e hy ⟨ell, hc⟩ (le_trans (le_of_lt (lt_of_not_ge fun hge => ?_)) hub) hes
    have := (AC.ts_le_iff_le_slot Q.params (hrun.time_nonneg j) ((u + 1 : Nat) : Int)).mp hge
    change ((u + 1 : Nat) : Int) ≤ (Q.params.slot (Q.trace.time j) : Int) at this
    push_cast at this
    omega
  have ha0 : 0 ≤ a := by
    obtain ⟨⟨_, k, _, _, _, _, hk⟩, _⟩ := ha
    exact hk ▸ hrun.time_nonneg k
  have hau : a < Q.params.ts (u + 1 : Nat) := lt_of_not_ge fun hge => by
    have := (AC.ts_le_iff_le_slot Q.params ha0 ((u + 1 : Nat) : Int)).mp hge
    push_cast at this
    omega
  have floor : ∀ y j ell e, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.CastAt Q.trace.projAC y j ell e → e.msg.slot = u + 1 → Q.trace.time j ≤ b →
      Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}))
          (Q.trace.state y j).fg.F P ∧
        (P ∈ (Q.trace.state y j).fg.tree → (Q.trace.state y j).fg.IsViable P) := by
    intro y j ell e hy hc hes hjb
    have hsj := hcastSlot hy hc
    have hjs : Q.params.ts (u + 1 : Nat) ≤ Q.trace.time j :=
      (AC.ts_le_iff_le_slot Q.params (hrun.time_nonneg j) _).mpr (by rw [← hes, hsj])
    exact final_unanimous_voter_floor Q ha hcover hP hunD hg hy (hjb.trans hb) hc hes
      (hau.trans_le hjs) has
  have hs := Simulation.nativeACTrace_syncACAt S policy Q.run.2 Q.hn Q.valid Q.noCollision hnet
  rw [← projectedTrace_projAC] at hs
  have hsync : SyncACAt (goldilocksNode Q.params)
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})
      (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}))
      Q.gst (Q.params.ts u + 2 * Q.params.Δ) Q.trace.projAC := by
    have hlim : Q.params.ts u + 2 * Q.params.Δ ≤ Q.run.2.horizon := by linarith
    constructor
    · intro x i v hx hi hgi hit y j ell hy hj hdl
      exact hs.1 x i v hx hi hgi (hit.trans hlim) y j ell hy hj hdl
    · intro x i B hx hi hgi hit y j ell hy hj hdl hF
      exact hs.2 x i B hx hi hgi (hit.trans hlim) y j ell hy hj hdl hF
  refine Healing.Growing.unanimous_next_votes_extend_core_atWith hac hsync
    (fun _ _ _ hw ha ht _ _ _ hy hc hi hanc =>
      Simulation.projectedTrace_historical_ac_catch S policy Q.run.2 Q.hn Q.valid
        Q.noCollision hnet hboot hw ha ht hy hc hi hanc)
    (fun _ _ _ _ hc => Simulation.projectedTrace_call_frame S policy Q.run.2 Q.hn
      (Compose.projAC_callAt.mp hc))
    hP hslot hu hun (by linarith)
    (Simulation.projectedTrace_committeePAt S policy Q.run.2 Q.hn Q.valid Q.noCollision)
    (Simulation.projectedTrace_committeeT S policy Q.run.2 Q.hn Q.valid Q.noCollision)
    (voteK_ncard S policy Q.run.2 Q.hn Q.valid)
    (fun y k hy hr hk => hnr y k hy (Compose.projAC_restartAt.mpr hr) hk) hwit
    hvotes
    (fun i hi hib => Simulation.projectedTrace_warm_faultBoundK S policy Q.run.2 Q.hn Q.valid
      Q.noCollision hawake hnr hib
      (hg.trans' (by linarith) |>.trans ((AC.ts_le_iff Q.params).mpr (hslotge i hi)))
      (by linarith)
      (hcs _ (by linarith [AC.gbar_nonneg Q.gst]) hib u (by linarith) (by linarith)))
    (fun i hi hib => hcs _ (by linarith [AC.gbar_nonneg Q.gst]) hib (u + 1) (by linarith)
      hi)
    (fun y j ell e hy hc hes hjb => (floor y j ell e hy hc hes hjb).1)
    (fun y j ell e hy hc hes hjb => (floor y j ell e hy hc hes hjb).2)

end Consensus.Goldilocks.Dynasty.FinalProgress
end
