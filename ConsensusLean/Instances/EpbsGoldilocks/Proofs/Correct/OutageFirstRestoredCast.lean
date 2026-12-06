module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderObligations
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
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
(`outage_holder_cast_of_writer`), since `j₁ ≤ j₀ + k` keeps that writer's lock live.
The slow writer never protects a genesis-rooted node, so a genesis-rooted source read
with a FULL or EMPTY status is the separate open lemma
`first_restored_cast_genesis_rooted`. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks Goldilocks.AC ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

open Classical in
/-- **The first restored cast extends a non-genesis origin.** The holder and fast lines are
rebuilt for the origin itself through the cast's cut (`outage_holder_and_fast_lines`): every
earlier holder cast is in a slot up to `j₁ ≤ j₀ + k`, so its own armed writer carries it
(`outage_holder_writer_of_window`). The origin, unlike a genesis-rooted read, is protected
by the slow writer. Needs the first restored vote time within the horizon. -/
theorem first_restored_cast_extends_origin {r : (epbsSystem ep V).Run}
    {avail : PayloadId → Time → Prop} {T b₀ b₁ : Time}
    (clean : CleanRun r) (adm : Admissible ep r avail) (hout : OutagePolicy r T b₀ b₁)
    (hn : 0 < (Model.pubOf r.1).n) (pre : ACServiceBefore r b₀) (kernel : PrefixKernel r b₀)
    {σ : Nat} {P : Node} (source : OriginBy r b₀ σ P) (sourceStart : 4 * r.1.ΔAC * σ ≤ T)
    (genesis : RunExtends r ⟨ep.genesisRoot, .pending⟩ P) (nonGenesis : P.root ≠ ep.genesisRoot)
    {v : HeadVote (Fintype.card V)} {i : Nat} (hem : EmittedAt r v i)
    (hslot : v.slot = outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁)
    (stop : b₀ < evtTime r i)
    (hgate : 4 * r.1.ΔAC * v.slot + r.1.ΔAC ≤ r.2.horizon)
    (awake : r.2.point.AwakeOnClosed (r.2.key v.signer)
      (outageWinStart (clock ep (Model.pubOf r.1) hn) b₀ r.2.horizon) (evtTime r i))
    (honest : ∀ u ≤ evtTime r i, r.2.point.HonestAt (r.2.key v.signer) u) :
    RunExtends r P v.target := by
  let sp := clock ep (Model.pubOf r.1) hn
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  obtain ⟨hT, hlag, -, -⟩ := hout.1
  change T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ at hlag
  have hb₀ : 0 ≤ b₀ := hT.trans ((le_add_of_nonneg_right (by positivity)).trans hlag)
  obtain ⟨-, -, hj₁k, -⟩ := outage_restored_window hout hn
  have hwin := outage_restored_gate_le_winEnd hout hn
  rw [← hslot] at hwin hj₁k
  have hPP : RunExtends r P P := by
    obtain ⟨B, hB, -⟩ := genesis
    exact ⟨B, hB, Relation.ReflTransGen.refl⟩
  obtain ⟨q, hq, hvq, -⟩ := emittedAt_iff.mp hem
  obtain ⟨-, -, hstart, hend⟩ := head_cast_sends hv hq hvq
  have hil : i < r.2.events.length := emittedAt_lt_length hv hem
  -- every event below the cast is within the window end, and so is its slot's vote time
  have hzi : evtTime r i ≤ outageWinEnd sp b₁ r.2.horizon := by
    rw [outageWinEnd_eq]
    exact le_min (by change _ ≤ b₁ + (4 * (ep.k : Time) + 6) * r.1.ΔAC; linarith)
      (hend.trans hgate)
  have window : ∀ y n, n < i → b₀ < evtTime r n →
      let sp' := Family.params (Reads.atCut r y n)
      let z := ProtocolBlocks.outageWinEnd sp' b₁ r.2.horizon
      evtTime r n ≤ z ∧ sp'.ts (sp'.slot (evtTime r n)) + sp'.Δ ≤ z := by
    intro y n hn' hbn sp' z
    have hni := evtTime_mono hv hn'.le hil
    have hz : z = min (b₁ + (4 * (ep.k : Time) + 6) * r.1.ΔAC) r.2.horizon := by
      change ProtocolBlocks.outageWinEnd sp' b₁ r.2.horizon = _
      rw [ProtocolBlocks.outageWinEnd_eq]; rfl
    have hn0 : 0 ≤ evtTime r n := hb₀.trans hbn.le
    have hsi : sp'.slot (evtTime r i) = v.slot := by
      apply ProtocolBlocks.slot_of_mem sp' v.slot hstart
      change evtTime r i < 4 * r.1.ΔAC * ((v.slot + 1 : Nat) : Int)
      push_cast; linarith
    have hsl : sp'.slot (evtTime r n) ≤ v.slot :=
      hsi ▸ ProtocolBlocks.slot_mono sp' hn0 hni
    have hts : sp'.ts (sp'.slot (evtTime r n)) ≤ sp'.ts v.slot :=
      (ProtocolBlocks.ts_le_iff sp').2 (by exact_mod_cast hsl)
    have hvt : sp'.ts v.slot + sp'.Δ ≤ z := by
      rw [hz]
      change 4 * r.1.ΔAC * (v.slot : Int) + r.1.ΔAC ≤ _
      exact le_min (by linarith) hgate
    have hzi' : evtTime r i ≤ b₁ + (4 * (ep.k : Time) + 6) * r.1.ΔAC := by
      rw [outageWinEnd_eq] at hzi
      exact hzi.trans (min_le_left _ _)
    exact ⟨hz ▸ le_min (hni.trans hzi') ((hni.trans hend).trans hgate),
      by linarith⟩
  have step : ∀ n < i, b₀ < evtTime r n → OutageHolderLine (r := r) hn T b₀ b₁ P n →
      (∀ k ≤ n, OutageLiveFastCompatible r P k) →
      let w := ProtocolBlocks.outageWinStart sp b₀ r.2.horizon
      let z := ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon
      let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
      let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
      let R := (r.2.point.retain z).readyAt c z
      ∀ b : HeadVote (Fintype.card V), EmittedAt r b n → r.2.key b.signer ∈ R →
        T < sp.ts b.slot → w ≤ sp.ts b.slot → evtTime r n ≤ z → RunExtends r P b.target := by
    intro n hn' hbn prev locks w z η c R b hb hR _ _ hz
    obtain ⟨awakeR, honestR⟩ := outage_holder_window hout hn hv.horizon_nonneg hR
    obtain ⟨qb, hqb, hbq, -⟩ := emittedAt_iff.mp hb
    obtain ⟨-, -, hbstart, -⟩ := head_cast_sends hv hqb hbq
    have hbv : b.slot ≤ v.slot := by
      have hni := evtTime_mono hv hn'.le hil
      by_contra! h
      have h' : ((v.slot + 1 : Nat) : Time) ≤ b.slot := by exact_mod_cast h
      push_cast at h'
      nlinarith
    exact outage_holder_cast_of_writer clean hout hn kernel source hPP sourceStart genesis prev
      locks hb hz (outage_holder_writer_of_window clean adm hout hn pre kernel source hPP
        sourceStart genesis nonGenesis prev locks hb hbn (hbv.trans hj₁k) hz
        (fun u hu hun => awakeR u hu (hun.trans hz)) (fun u hu => honestR u (hu.trans hz)))
  obtain ⟨lineP, fastP⟩ := outage_holder_and_fast_lines clean hout hn (a := P) (cut := i)
    kernel source sourceStart hPP genesis hb₀ window step
  exact outage_holder_cast_of_writer clean hout hn kernel source hPP sourceStart genesis lineP
    (fun k hk => fastP.mono hk) hem hzi (outage_holder_writer_of_window clean adm hout hn pre
      kernel source hPP sourceStart genesis nonGenesis lineP (fun k hk => fastP.mono hk) hem
      stop hj₁k hzi awake honest)

open Classical in
/-- **Open: a genesis-rooted FULL or EMPTY source read.** The remaining case of
`outage_first_restored_cast`: the source read is genesis-rooted with a non-PENDING status,
below a genesis-rooted pre-stop origin (a non-genesis origin is protected:
`first_restored_cast_extends_origin`), or the first restored vote time is beyond the horizon,
and the cast comes after the stop. -/
theorem first_restored_cast_genesis_rooted {r : (epbsSystem ep V).Run}
    {avail : PayloadId → Time → Prop} {T b₀ b₁ : Time} {x : V}
    (clean : CleanRun r) (adm : Admissible ep r avail) (hout : OutagePolicy r T b₀ b₁)
    (hn : 0 < (Model.pubOf r.1).n) (pre : ACServiceBefore r b₀) (kernel : PrefixKernel r b₀)
    (hx : ReadyRead ep r x T) {σ : Nat} {P : Node} (source : OriginBy r b₀ σ P)
    (sourceStart : 4 * r.1.ΔAC * σ ≤ T) (below : RunExtends r (confirmedRead r x T) P)
    (genesisRoot : (confirmedRead r x T).root = ep.genesisRoot)
    (notPending : (confirmedRead r x T).status ≠ .pending)
    (residual : P.root = ep.genesisRoot ∨
      r.2.horizon < 4 * r.1.ΔAC * outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ +
        r.1.ΔAC)
    {v : HeadVote (Fintype.card V)} {i : Nat} (hem : EmittedAt r v i)
    (hslot : v.slot = outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁)
    (stop : b₀ < evtTime r i)
    (hz : evtTime r i ≤ outageWinEnd (clock ep (Model.pubOf r.1) hn) b₁ r.2.horizon)
    (awake : r.2.point.AwakeOnClosed (r.2.key v.signer)
      (outageWinStart (clock ep (Model.pubOf r.1) hn) b₀ r.2.horizon) (evtTime r i))
    (honest : ∀ u ≤ evtTime r i, r.2.point.HonestAt (r.2.key v.signer) u)
    (line : OutageHolderLine (r := r) hn T b₀ b₁ (confirmedRead r x T) i)
    (fast : OutageLiveFastCompatible r (confirmedRead r x T) i) :
    RunExtends r (confirmedRead r x T) v.target := by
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
  have hawW : r.2.point.AwakeOnClosed (r.2.key v.signer) (outageWinStart sp b₀ r.2.horizon)
      (evtTime r i) := fun u hu hui => hawake u (hleft.trans hu) (hui.trans hid)
  have honW : ∀ u ≤ evtTime r i, r.2.point.HonestAt (r.2.key v.signer) u :=
    fun u hu hf => hhon (r.2.point.faultyAt_mono (hu.trans hid) hf)
  by_cases nonGenesis : a.root = ep.genesisRoot
  · by_cases hpend : a.status = .pending
    · have he : a = ⟨ep.genesisRoot, .pending⟩ := by rw [← nonGenesis, ← hpend]
      exact he ▸ hgv
    by_cases hP : P.root ≠ ep.genesisRoot ∧
        4 * r.1.ΔAC * v.slot + r.1.ΔAC ≤ r.2.horizon
    · exact below.trans (first_restored_cast_extends_origin clean adm hout hn pre kernel source
        sourceStart (hga.trans below) hP.1 hem hslot (lt_of_not_ge stop) hP.2 hawW honW)
    refine first_restored_cast_genesis_rooted clean adm hout hn pre kernel hx source sourceStart
      below nonGenesis hpend ?_ hem hslot (lt_of_not_ge stop) hz hawW honW line fast
    rw [← hslot]
    by_contra! h
    exact hP ⟨h.1, h.2⟩
  exact outage_holder_cast_of_writer clean hout hn kernel source below sourceStart hga line
    (fun k hk => fast.mono hk) hem hz
    (outage_holder_writer_of_window clean adm hout hn pre kernel source below sourceStart hga
      nonGenesis line (fun k hk => fast.mono hk) hem (lt_of_not_ge stop)
      (hslot ▸ hj₁k) hz
      hawW honW)

theorem outageFirstRestoredCast : OutageFirstRestoredCast ep V :=
  outageFirstRestoredCast_iff.mpr fun r _ _ _ _ _ hn clean adm hout pre post kernel hx =>
    outage_first_restored_cast r hn clean adm hout pre post kernel hx

end Consensus.EpbsGoldilocks.Correct

end
