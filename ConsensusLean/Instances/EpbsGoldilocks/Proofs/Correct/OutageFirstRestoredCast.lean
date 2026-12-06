module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderObligations
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Safe
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderTiming
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The first restored cast

A HEAD of the first restored slot `j₁` extends the source read. The caster is ready at some
`d` whose look-back reaches the start of the arming window, so it is honest and awake from
the window start through its cast. A cast by the stop is on the pre-stop vote line of the
source's origin; a later cast is carried by its own armed predecessor or cover writer
(`outage_holder_cast_of_writer`), since `j₁ ≤ j₀ + k` keeps that writer's lock live. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks Goldilocks.AC ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

open Classical in
/-- The writer premise of
`outage_holder_cast_of_writer` for a caster honest and awake from
the arming window start through its cast. -/
private theorem first_restored_writer {r : (epbsSystem ep V).Run}
    {avail : PayloadId → Time → Prop} {T b₀ b₁ : Time}
    (clean : CleanRun r) (adm : Admissible ep r avail) (hout : OutagePolicy r T b₀ b₁)
    (hn : 0 < (Model.pubOf r.1).n) (pre : ACServiceBefore r b₀)
    {a P : Node} {σ j : Nat} (kernel : PrefixKernel r b₀) (source : OriginBy r b₀ σ P)
    (below : RunExtends r a P) (sourceStart : 4 * r.1.ΔAC * σ ≤ T)
    (genesis : RunExtends r ⟨ep.genesisRoot, .pending⟩ a)
    (previous : OutageHolderLine (r := r) hn T b₀ b₁ a j)
    (locks : ∀ k ≤ j, OutageLiveFastCompatible r a k)
    {v : HeadVote (Fintype.card V)} (hem : EmittedAt r v j) (stop : b₀ < evtTime r j)
    (exp : v.slot ≤ coverLabel (clock ep (Model.pubOf r.1) hn) b₀ + ep.k)
    (hz : evtTime r j ≤
      ProtocolBlocks.outageWinEnd (clock ep (Model.pubOf r.1) hn) b₁ r.2.horizon)
    (awake : r.2.point.AwakeOnClosed (r.2.key v.signer)
      (ProtocolBlocks.outageWinStart (clock ep (Model.pubOf r.1) hn) b₀ r.2.horizon)
      (evtTime r j))
    (honest : ∀ u ≤ evtTime r j, r.2.point.HonestAt (r.2.key v.signer) u) :
    let y := r.2.key v.signer
    let sp := clock ep (Model.pubOf r.1) hn
    ∀ p, HonestHeadAt r y j p v →
      RunExtends r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ ∨
      ∃ (s i : Nat) (f : LogEntry (Family.params (Reads.atCut r y i)))
        (κ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))),
        Earlier i 0 j p ∧
        r.2.events[i]? = some (.tick y (4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC)) ∧
        (eventLog r y i)[0]? = some f ∧ f.cut = .ac κ ∧
        T < sp.ts s ∧ ProtocolBlocks.outageWinStart sp b₀ r.2.horizon ≤ sp.ts s ∧
        sp.slot (evtTime r j) ≤ s + ep.k ∧
        (∃ x, RunExtends r a x ∧ (⟨x, s, false, s + ep.k⟩ : Lock) ∈ f.acPost.locks) ∧
        (∀ l ∈ f.acPost.locks, l.slot = s →
          FullReadyIn (eraseFrame (fgBeforeCall r y i 0).toFrame) f.acPost l.target) ∧
        (∃ B ∈ (eraseFrame κ.frame).tree, B.root = a.root) ∧
        ∀ B ∈ (eraseFrame κ.frame).tree, Extends (eraseFrame κ.frame) ⟨B.root, .full⟩ a →
          ReadyPayload B f.acPre.holds (fun b => ∃ τ < evtTime r i,
            (⟨b.slot, b.root, b.payload⟩, τ) ∈ f.acPre.observations) id := by
  sorry

/-- Pending a characterising lemma next to `OutageLiveFastCompatible`, whose body is not
exposed: the property quantifies over the events below the cut, so it holds at smaller cuts. -/
private theorem fast_mono {r : (epbsSystem ep V).Run} {a : Node} {m n : Nat}
    (h : OutageLiveFastCompatible r a n) (hmn : m ≤ n) : OutageLiveFastCompatible r a m := by
  sorry

open Classical in
/-- **The first restored cast extends the source read** (`OutageFirstRestoredCast`). -/
theorem outage_first_restored_cast (r : (epbsSystem ep V).Run) {avail : PayloadId → Time → Prop}
    {T b₀ b₁ : Time} {x : V} (hn : 0 < (Model.pubOf r.1).n)
    (clean : CleanRun r) (adm : Admissible ep r avail) (hout : OutagePolicy r T b₀ b₁)
    (pre : ACServiceBefore r b₀) (_post : PostStopService r b₁) (kernel : PrefixKernel r b₀)
    (hx : ReadyRead ep r x T) :
    let sp := clock ep (Model.pubOf r.1) hn
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let a := confirmedRead r x T
    ∀ (v : HeadVote (Fintype.card V)) (i : Nat) (d : Time), EmittedAt r v i →
      v.slot = outageRestoredLabel sp b₁ → evtTime r i ≤ d → d ≤ r.2.horizon →
      max 0 (d - η) ≤ outageWinStart sp b₀ r.2.horizon →
      max 0 (d - η) ≤ sp.ts v.slot → r.2.key v.signer ∈ (r.2.point.retain d).readyAt c d →
      OutageHolderLine (r := r) hn T b₀ b₁ a i → OutageLiveFastCompatible r a i →
      RunExtends r a v.target := by
  intro sp η c a v i d hem hslot hid hdh hlookW _hlookS hready line fast
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  obtain ⟨hT, hlag, -, -⟩ := hout.1
  change T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ at hlag
  have hTb : T ≤ b₀ := (le_add_of_nonneg_right (by positivity)).trans hlag
  obtain ⟨hσk, hj₀, hj₁k, -⟩ := outage_restored_window hout hn
  obtain ⟨q, hq, hvq, hqh⟩ := emittedAt_iff.mp hem
  obtain ⟨p, hp⟩ := honestHeadAt_of_recorded hv hq hvq hqh
  obtain ⟨-, hqt, hstart, hend⟩ := head_cast_sends hv hq hvq
  -- The source read is genesis, below genesis, or below a pre-stop origin.
  have hxcut : HonestCut r x (((epbsSystem ep V).trace r).endCut T) := by
    change Nat.findGreatest (fun i => r.2.cutTime i ≤ T) r.2.events.length ≤
      r.2.events.length ∧ _
    refine ⟨Nat.findGreatest_le _, fun hf => hx.2.2.1 (r.2.faultyAt_mono ?_ hf)⟩
    exact Nat.findGreatest_spec (P := fun i => r.2.cutTime i ≤ T) (Nat.zero_le _)
      (by simpa only [Model.Run.cutTime] using hx.1)
  have hga : RunExtends r ⟨ep.genesisRoot, .pending⟩ a := genesis_le_confirmed hv hxcut
  have hgv : RunExtends r ⟨ep.genesisRoot, .pending⟩ v.target :=
    genesis_le_of_emitted_target hv hem (by
      obtain ⟨B, hB, -⟩ := hga
      exact ⟨B, hB, Relation.ReflTransGen.refl⟩)
  have origin : a = ⟨ep.genesisRoot, .pending⟩ ∨
      RunExtends r a ⟨ep.genesisRoot, .pending⟩ ∨
      ∃ σ P, OriginBy r b₀ σ P ∧ 4 * r.1.ΔAC * σ ≤ T ∧ RunExtends r a P := by
    rcases kernel.readOrigin x T hTb hx with he | ⟨σ, P, ho, hs, ha⟩ |
        ⟨hf, he | ⟨σ, P, ho, hs, ha⟩⟩
    · exact Or.inl he
    · exact Or.inr (Or.inr ⟨σ, P, ho.mono hTb, hs, ha⟩)
    · exact Or.inr (Or.inl (he ▸ hf))
    · exact Or.inr (Or.inr ⟨σ, P, ho.mono hTb, hs, hf.trans ha⟩)
  rcases origin with he | hle | ⟨σ, P, source, sourceStart, below⟩
  · exact he ▸ hgv
  · exact hle.trans hgv
  have hσ : sp.ts σ ≤ T := sourceStart
  have hσv : σ < v.slot := by
    have h₁ := hσk σ hσ
    have h₂ : v.slot = outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ := hslot
    omega
  by_cases stop : evtTime r i ≤ b₀
  · exact below.trans (kernel.voteLine σ P source _ i p v hp stop hσv)
  -- The caster is honest and awake from the window start through its cast.
  have hc : η - 1 ≤ c := le_max_right _ _
  obtain ⟨hhon, hawake⟩ := (Finset.mem_filter.mp hready).2
  have hleft : max 0 (d - c - 1) ≤ outageWinStart sp b₀ r.2.horizon :=
    (max_le_max_left 0 (by linarith)).trans hlookW
  have hz : evtTime r i ≤ outageWinEnd sp b₁ r.2.horizon := by
    rw [outageWinEnd_eq]
    refine le_min ?_ (hid.trans hdh)
    have hg := outage_restored_gate_le_winEnd hout hn
    rw [← hslot] at hg
    change evtTime r i ≤ b₁ + (4 * (ep.k : Time) + 6) * r.1.ΔAC
    linarith
  exact outage_holder_cast_of_writer clean hout hn kernel source below sourceStart hga line
    (fun k hk => fast_mono fast hk) hem hz
    (first_restored_writer clean adm hout hn pre kernel source below sourceStart hga
      line (fun k hk => fast_mono fast hk) hem (lt_of_not_ge stop)
      (hslot ▸ hj₁k) hz
      (fun u hu hui => hawake u (hleft.trans hu) (hui.trans hid))
      (fun u hu hf => hhon (r.2.point.faultyAt_mono (hu.trans hid) hf)))

theorem outageFirstRestoredCast : OutageFirstRestoredCast ep V :=
  outageFirstRestoredCast_iff.mpr fun r _ _ _ _ _ hn clean adm hout pre post kernel hx =>
    outage_first_restored_cast r hn clean adm hout pre post kernel hx

end Consensus.EpbsGoldilocks.Correct

end
