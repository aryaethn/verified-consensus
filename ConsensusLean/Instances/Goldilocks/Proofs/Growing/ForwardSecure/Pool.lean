module
public import ConsensusLean.Instances.Goldilocks.Proofs.Growing.ForwardSecure.VoteDeadline
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Restart
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo

public section

/-! # Forward-secure vote keys: the provenance of a pool vote

`pool_vote_cast_by_deadline`: on a growing-fault Goldilocks run with forward-secure vote keys, a
vote in the slot-`σ` pool of a node honest at `T`, before a cut whose earlier cuts are at times
`≤ T`, whose validator is honest at the slot's deadline `t_σ + Δ`, is of slot `σ` and was cast by
that validator at an earlier cut by the deadline. `upTo_pool_vote_cast_by_deadline` is the same for
the states of the prefix through `T` (`Trace.upTo_state_exists`). Under ordinary keys the same
holds for a validator honest at `T` (`Compose.pool_vote_emitted`, through the prefix run); here the
validator need only be honest at the deadline, which may be long before `T`.

The proof follows `pool_vote_emitted`: by induction over the node's calls, a vote enters the pool
only fresh, as the call's message or the node's own emission (`step_pool_insertion_source`; a
restart empties the pools, a block admits none of its declared votes). A message is the law's
case (`Growing.ForwardSecureVotes`); an own emission meets its deadline
(`Regimes.Growing.step_emits_by_deadline`). The pool holds only votes of its slot
(`AC.state_pool_slotU` on the prefix run through `T`). -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}

/-- **A forward-secure pool vote was cast by its validator by the deadline.** -/
theorem pool_vote_cast_by_deadline {ini}
    (hrun : Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) (hfs : Goldilocks.Growing.ForwardSecureVotes tr H)
    {T : Time} (hT : 0 ≤ T) {y : Fin sp.n} (hy : y ∈ H T) {c : Nat}
    (hcT : ∀ k < c, tr.time k ≤ T) {σ : Nat} {v : Vote sp.n}
    (hv : v ∈ (tr.projAC.state y c).pool σ)
    (hval : v.val ∈ H (Goldilocks.Growing.voteDeadline sp σ)) :
    v.slot = σ ∧ ∃ j < c, tr.time j ≤ Goldilocks.Growing.voteDeadline sp σ ∧
      ∃ e, AC.VoteAt tr.projAC v.val j e ∧ e.msg = v := by
  -- the pool holds only votes of its slot (the prefix run through `T`)
  have hslot : v.slot = σ := by
    have hac := acRun_upTo hrun hnc hT
    have hv' : v ∈ ((tr.projAC.upTo T).state y c).pool σ := by
      rwa [Trace.upTo_state tr.projAC y hcT]
    exact AC.state_pool_slotU sp hac.localRun.toU hrun.vstart hy c σ v hv'
  refine ⟨hslot, ?_⟩
  subst hslot
  induction c using Nat.strong_induction_on with
  | h c ih =>
    rcases tr.projAC.noCall_or_lastCall y c with hn | ⟨k, hk, ℓ, hc, hn⟩
    · rw [tr.projAC.state_of_noCall hn] at hv
      have hy0 : y ∈ H 0 := hrun.antitone hT hy
      simp [RunTrace.projAC, hrun.init y hy0, Node.initWith, (hrun.vstart y).pool] at hv
    · rw [tr.projAC.state_of_lastCall hc hk hn] at hv
      have hyk : y ∈ H (tr.time k) := hrun.antitone (hcT k hk) hy
      have hcN := projAC_callAt.mp hc
      obtain ⟨-, hex, -, -⟩ := hrun.cutLaw y k _ hcN hyk
      rw [← projAC_state_at hrun hyk] at hex
      have hΦ : FrameOK ℓ.frame := (frameIn_at hrun hnc hyk hc).1
      by_cases hr : ℓ.call = .restart
      · have hs := AC.restart_state sp _ y (tr.projAC.state y k) ℓ.frame
          (tr.time k) hΦ (hrun.time_nonneg k)
        have hp : (AC.acRestart sp y (tr.projAC.state y k) ℓ.frame (tr.time k)).1 =
            tr.projAC.post k := by
          simpa [hr, ACInterface.step, RunTrace.projAC] using congrArg Prod.fst hex
        rw [← hp, hs.2.2.2.2.2.2.2.1 v.slot] at hv
        exact absurd hv List.not_mem_nil
      · by_cases hold : v ∈ (tr.projAC.state y k).pool v.slot
        · obtain ⟨j, hj, hjt, e, he, hev⟩ :=
            ih k hk (fun k' hk' => hcT k' (hk'.trans hk)) hold
          exact ⟨j, hj.trans hk, hjt, e, he, hev⟩
        · have hnew : v ∈ ((goldilocksNode sp).step y (tr.projAC.state y k) ℓ.frame (tr.time k)
              ℓ.call).1.pool v.slot := by
            rw [hex]
            exact hv
          rcases step_pool_insertion_source y _ _ _ _ hr v hold hnew with hm | ⟨e, he, hev⟩
          · -- a received vote: the forward-secure law
            have hmc : tr.MsgCallAt y k v := ⟨ℓ, hcN, hm⟩
            obtain ⟨j, hj, hjt, ℓ', hc', e, he, rfl⟩ :=
              hfs y k v hyk hmc (hrun.antitone (min_le_right _ _) hval)
            exact ⟨j, hj.trans hk, hjt, e, ⟨ℓ', projAC_callAt.2 hc', he⟩, rfl⟩
          · -- the node's own emission: its own vote, by its deadline
            have hes : ((goldilocksNode sp).step y (tr.projAC.state y k) ℓ.frame (tr.time k)
                ℓ.call).2 = ℓ.emits := congrArg Prod.snd hex
            have hvy : v.val = y :=
              hev ▸ AC.step_emission_signer y _ _ _ _ hΦ (hrun.time_nonneg k) he
            have hdl := Regimes.Growing.step_emits_by_deadline y _ _ _ _ e he
            rw [hev] at hdl
            exact ⟨k, hk, hdl, e, hvy.symm ▸ ⟨ℓ, hc, hes ▸ he⟩, hev⟩

/-- **A forward-secure pool vote was cast by its validator by the deadline**, for the states of
the prefix through `d ≥ 0` of a node honest at `d`. -/
theorem upTo_pool_vote_cast_by_deadline {ini}
    (hrun : Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) (hfs : Goldilocks.Growing.ForwardSecureVotes tr H)
    {d : Time} (hd : 0 ≤ d) {y : Fin sp.n} (hy : y ∈ H d) (c : Nat) {σ : Nat} {v : Vote sp.n}
    (hv : v ∈ ((tr.projAC.upTo d).state y c).pool σ)
    (hval : v.val ∈ H (Goldilocks.Growing.voteDeadline sp σ)) :
    v.slot = σ ∧ ∃ j < c, tr.time j ≤ Goldilocks.Growing.voteDeadline sp σ ∧
      ∃ e, AC.VoteAt tr.projAC v.val j e ∧ e.msg = v := by
  obtain ⟨c₀, hc₀, hb, hs⟩ := Trace.upTo_state_exists tr.projAC hrun.time_mono y c
  rw [hs] at hv
  obtain ⟨hsl, j, hj, hjt, e, he, hev⟩ := pool_vote_cast_by_deadline hrun hnc hfs hd hy hb hv hval
  exact ⟨hsl, j, lt_of_lt_of_le hj hc₀, hjt, e, he, hev⟩

end Consensus.Goldilocks.Compose.Growing

end
