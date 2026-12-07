module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.SelectedReadCommittee
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.HandlerFields
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Restart
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Carry
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.SideCount
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Agree
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Restarts
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Components
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Selected outage result counts

Actual AC ticks are located by the supplied calendar, without a fixed offset.
Joining is transported only in the direction needed to produce a vote.
-/

namespace Consensus.Goldilocks.Compose.Growing
open AC (ACParams Payload Vote)

variable {sp : ACParams} {ι : Type} {Kfg : QuorumFamily ι sp.n}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {horizon : Time}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  (D : OutageLockPremisesWith Kfg law labels horizon tr H proposer dg ini)

include D

/-- A selected tick produces the honest committee member's vote, even when
admission cuts precede the AC tick in its engine-event group. -/
theorem vote_of_awake_joined_at_with {y : Fin sp.n} {s : Nat}
    (hy : y ∈ H (sp.ts s + sp.Δ)) (hyK : y ∈ D.K.committee s)
    (hw : tr.awake y (sp.ts s + sp.Δ))
    (hj : AC.JoinedAt tr.projAC y (sp.ts s + sp.Δ)) :
    ∃ k e, HVoteAt tr H y k e ∧ e.msg.slot = s ∧ tr.time k ≤ sp.ts s + sp.Δ := by
  have hd : (0 : Time) ≤ sp.ts s + sp.Δ := by
    have := sp.toParams.hΔ
    simp only [ACParams.ts]
    positivity
  simpa only [hVoteAt_iff, and_assoc] using
    Generic.selected_vote_of_awake_joined D.hrun.toLocalRun D.calendar D.acRun hy
      (fun i hi => (D.facts.hGate _ hd y hy i hi s).mpr hyK) hw hj

omit D in
private theorem selected_exists_counted {X : Fin sp.n} {i₀ s : Nat}
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hR : AC.ResultAt tr.projAC X i₀ s C CV) {T Q : Set (Fin sp.n)}
    (hT : T ⊆ AC.voters {v | v ∈ (tr.projAC.state X i₀).pool s})
    (hQT : Q.ncard < T.ncard) : ∃ v ∈ CV, v.val ∈ T ∨ v.val ∉ Q := by
  by_contra hno
  push Not at hno
  have hmaj := AC.result_majority hR
  obtain ⟨ℓ, -, -, hCV⟩ := hR
  have hSV : {w | ∃ v ∈ CV, v.val = w} ⊆ AC.voters {v | v ∈ (tr.projAC.state X i₀).pool s} := by
    rintro w ⟨v, hv, rfl⟩
    rw [hCV] at hv
    exact ⟨v, hv.1, rfl⟩
  have hdisj : Disjoint T {w | ∃ v ∈ CV, v.val = w} :=
    Set.disjoint_left.2 fun w hwT ⟨v, hv, hvw⟩ => (hno v hv).1 (hvw ▸ hwT)
  have h1 := Set.ncard_union_eq hdisj
  have h2 := Set.ncard_le_ncard (Set.union_subset hT hSV)
  have h3 : {w | ∃ v ∈ CV, v.val = w}.ncard ≤ Q.ncard :=
    Set.ncard_le_ncard fun w ⟨v, hv, hvw⟩ => hvw ▸ (hno v hv).2
  omega

private theorem selected_counted_honest {y : Fin sp.n} {k m : Nat}
    (hy : y ∈ H (tr.time k)) {C : AC.Blk sp.n (List (FG.Att sp.n))}
    {CV : Set (Vote sp.n)} (hR : AC.ResultAt tr.projAC y k m C CV)
    {v : Vote sp.n} (hv : v ∈ CV) (hvH : v.val ∈ H (tr.time k)) :
    ∃ j < k, ∃ e, HVoteAt tr H v.val j e ∧ e.msg = v ∧ v.slot = m ∧
      ∃ R ∈ tr.HonestBlocksAt H, R.root = v.head ∧ Anc (tr.HonestBlocksAt H) C R := by
  have hr := D.acRun.upTo (D.hrun.time_nonneg k)
  have hst := Trace.upTo_state tr.projAC y
    (show ∀ j < k, tr.projAC.time j ≤ tr.time k from fun _ hj => D.hrun.time_mono hj.le)
  obtain ⟨ℓ, hu, -, hCV⟩ := hR
  rw [hCV] at hv
  obtain ⟨hvp, -, -, R, hR, hRr, hCR⟩ := hv
  obtain ⟨j, hj, e, he, hev⟩ := D.acRun.honest.pool_vote y k m hy v hvp hvH
  have hvs := AC.state_pool_slotU sp hr.localRun.toU hr.vstart hy k m v (hst.symm ▸ hvp)
  have hΦU := (AC.frameIn_of_callAt hr.localRun hy
    ((AC.upTo_updateAt D.hrun.time_mono).mpr ⟨le_rfl, hu⟩).1).2
  exact ⟨j, hj, e, hVoteAt_iff.mpr ⟨D.hrun.antitone (D.hrun.time_mono hj.le) hvH, he⟩,
    hev, hvs, R, hΦU hR, hRr, hCR.mono hΦU⟩

private theorem selected_voter_of_ready {y : Fin sp.n} {k m : Nat}
    {ℓ : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))}
    (hy : y ∈ H (tr.time k)) (hu : AC.UpdateAt tr.projAC y k m ℓ) (hm : D.r ≤ m)
    {x : Fin sp.n} (hx : x ∈ H (sp.ts m + sp.Δ)) (hxK : x ∈ D.K.committee m)
    (haw : tr.awake x (sp.ts m + sp.Δ))
    (hjn : AC.JoinedAt tr.projAC x (sp.ts m + sp.Δ)) :
    x ∈ AC.voters {v | v ∈ (tr.projAC.state y k).pool m} := by
  obtain ⟨k', e, hve, hes, hkt⟩ := vote_of_awake_joined_at_with D hx hxK haw hjn
  obtain ⟨hx', ℓ', hc', he'⟩ := hVoteAt_iff.mp hve
  have hr := D.acRun.upTo (D.hrun.time_nonneg k')
  have hval := (AC.castAt_specU hr.localRun.toU hx'
    ⟨(Trace.upTo_callAt_of_le tr.projAC le_rfl).mpr hc', he'⟩).1
  have hproj := projAC_stateWith (D.hrun.upTo (D.hrun.time_nonneg k)).toLocalRun hy k
  have hb : ∀ j < k, tr.time j ≤ tr.time k := fun _ hj => D.hrun.time_mono hj.le
  rw [RunTrace.upTo_projAC, Trace.upTo_state tr.projAC y hb,
    Trace.upTo_state tr y hb] at hproj
  rcases D.PG y k m ℓ hy hu hm x k' e hve hes with hp | ⟨v, hv, -, -, -, hvx, -⟩
  · rw [← hproj] at hp
    exact ⟨e.msg, hp, hval⟩
  · rw [← hproj] at hv
    exact ⟨v, hv, hvx.trans hval⟩

private theorem selected_voter_early {y x : Fin sp.n} {k m : Nat}
    {ℓ : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))}
    (hy : y ∈ H (tr.time k)) (hu : AC.UpdateAt tr.projAC y k m ℓ)
    (hb : sp.ts m + 2 * sp.Δ ≤ D.b₀) (hx : x ∈ H (tr.time k))
    (hxK : x ∈ D.K.committee m) (haw : tr.awake x (sp.ts m + sp.Δ))
    (hjn : AC.JoinedAt tr.projAC x (sp.ts m + sp.Δ)) :
    x ∈ AC.voters {v | v ∈ (tr.projAC.state y k).pool m} := by
  have hd := D.hrun.time_nonneg k
  have hr := D.acRun.upTo hd
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have ht : tr.time k = sp.ts m + 6 * sp.Δ := hu.2.2.1
  have hmkt : sp.ts m + sp.Δ ≤ tr.time k := by rw [ht]; linarith
  obtain ⟨j, e, hv, hes, hj⟩ := vote_of_awake_joined_at_with D
    (D.hrun.antitone hmkt hx) hxK haw hjn
  obtain ⟨hxj, ℓj, hcj, hem⟩ := hVoteAt_iff.mp hv
  have hcj' := (Trace.upTo_callAt_of_le tr.projAC (hj.trans hmkt)).mpr hcj
  have hval := (AC.castAt_specU hr.localRun.toU hx ⟨hcj', hem⟩).1
  have hslot := (AC.castAt_specU hr.localRun.toU hx ⟨hcj', hem⟩).2.1
  have hsk : sp.ts m ≤ tr.time j := by
    apply (AC.ts_le_iff_le_slot sp (D.hrun.time_nonneg j) m).mpr
    change e.msg.slot = sp.slot (tr.time j) at hslot
    rw [← hslot, hes]
  have hu' := (AC.upTo_updateAt D.hrun.time_mono).mpr ⟨le_rfl, hu⟩
  have hsvc : AC.Growing.ServiceWindowBefore H (tr.HonestBlocksAt H) 0 D.b₀ tr.projAC :=
    ⟨D.hpreSvc.message, D.hpreSvc.acRelay⟩
  have hsvc' : AC.ServiceWindowBefore (H (tr.time k)) (tr.HonestBlocksAt H)
      0 D.b₀ (tr.projAC.upTo (tr.time k)) := by
    refine ⟨?_, ?_⟩
    · intro a ha i v hv h0 b hb j ℓ hc hdb hdj
      obtain ⟨hit, hv⟩ := (ACTrace.upTo_sendOrAdmit D.hrun.time_mono).mp hv
      obtain ⟨hjt, hc⟩ := (Trace.upTo_callAt tr.projAC).mp hc
      rw [ACTrace.upTo_deadline D.hrun.time_mono hjt] at hdb hdj
      exact (AC.upTo_messageServedBefore D.hrun.time_mono hjt).mpr
        (hsvc.message a i v (D.hrun.antitone hit ha) hv h0 b j ℓ
          (D.hrun.antitone hjt hb) hc hdb hdj)
    · intro a ha i B hi h0 b hb j ℓ hc hdb hdj hanc
      obtain ⟨hit, hi⟩ := (ACTrace.upTo_acceptAt (A := AC.goldilocksAC sp _)).mp hi
      obtain ⟨hjt, hc⟩ := (Trace.upTo_callAt tr.projAC).mp hc
      rw [ACTrace.upTo_deadline D.hrun.time_mono hjt] at hdb hdj
      obtain ⟨i', hij, hi', ht'⟩ := hsvc.relay a i B (D.hrun.antitone hit ha) hi h0 b j ℓ
        (D.hrun.antitone hjt hb) hc hdb hdj hanc
      have hi't := (D.hrun.time_mono hij).trans hjt
      exact ⟨i', hij, (ACTrace.upTo_acceptAt (A := AC.goldilocksAC sp _)).mpr ⟨hi't, hi'⟩,
        by rwa [ACTrace.upTo_deadline D.hrun.time_mono hi't]⟩
  have hts : sp.ts (m + 1 : Nat) = sp.ts m + 4 * sp.Δ := by
    simp only [ACParams.ts]; push_cast; ring
  have hkb : (tr.projAC.upTo (tr.time k)).time j + sp.Δ ≤ D.b₀ := by
    change tr.time j + sp.Δ ≤ D.b₀
    linarith
  have hki : (tr.projAC.upTo (tr.time k)).time j + sp.Δ ≤
      (tr.projAC.upTo (tr.time k)).time k := by
    change tr.time j + sp.Δ ≤ tr.time k
    rw [ht]; linarith
  have hb0 : (0 : Time) ≤ sp.ts m := by simp only [ACParams.ts]; positivity
  have h := AC.sync_window_before_forward hr.localRun hsvc' hx
    ⟨ℓj, hcj', Or.inl ⟨e, hem, rfl⟩⟩ (hb0.trans hsk) hkb hy hu'.1
    (fun j' hj' hrs => (Compose.update_restarts hr.localRun hy hu' j' hj' hrs).trans hsk) hki
    (fun t h₁ h₂ => by
      change tr.time j ≤ t at h₁
      change t < tr.time j + sp.Δ at h₂
      have : sp.slot t = m := AC.slot_of_mem sp m (hsk.trans h₁) (by rw [hts]; linarith)
      omega)
  rw [hes] at h
  have hst := Trace.upTo_state tr.projAC y
    (show ∀ j < k, tr.projAC.time j ≤ tr.time k from fun _ hj => D.hrun.time_mono hj.le)
  rw [hst] at h
  rw [← hval]
  exact AC.voter_of_backed h

private theorem selected_holder_ready {x : Fin sp.n} (hx : x ∈ D.A₀) {m : Nat}
    (hm : D.j₀ + 1 ≤ m) (hmK : m ≤ D.j₀ + sp.k)
    (hcall : ∃ y i, y ∈ H (tr.time i) ∧ tr.IsCall y i ∧ sp.ts m + sp.Δ ≤ tr.time i) :
    tr.awake x (sp.ts m + sp.Δ) ∧ AC.JoinedAt tr.projAC x (sp.ts m + sp.Δ) := by
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hj := ts_le_ts (sp := sp) (show D.j₀ ≤ m - 1 by omega)
  have hmK' := ts_le_ts (sp := sp) hmK
  have hm1 : sp.ts (m - 1 : Nat) + 4 * sp.Δ = sp.ts m := by
    simp only [ACParams.ts]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hz := D.hzc (sp.ts m + sp.Δ) (by linarith) hcall
  refine ⟨D.hA₀awake x hx _ (by linarith [D.ha]) hz, ?_⟩
  apply (Compose.projAC_joinedAt_iff D.hrun.time_nonneg x _).mp
  intro k hk hkt
  have hslot : sp.slot (sp.ts m + sp.Δ) = m :=
    AC.slot_of_mem sp m (by linarith) (by simp only [ACParams.ts]; push_cast; linarith)
  change 0 < sp.slot (sp.ts m + sp.Δ) ∧
    tr.time k ≤ sp.toParams.slotTime (sp.slot (sp.ts m + sp.Δ) - 1)
  rw [hslot, sp.slotTime_eq]
  refine ⟨by omega, ?_⟩
  have := (D.hA₀join x hx k hk (hkt.trans hz)).trans D.ha
  have h' : sp.ts (m - 1 : Nat) = 4 * sp.Δ * ((m - 1 : Nat) : Int) := rfl
  rw [← h']
  linarith

/-- An unpolluted selected result is compatible with the protected block.
Every count is taken at the actual writer's update cut. -/
theorem OutageVoteInvWith.result_compatible_at_with {i : Nat} (hinv : OutageVoteInvWith D i)
    {y : Fin sp.n} {k : Nat} (hk : k ≤ i) (hy : y ∈ H (tr.time k))
    {m : Nat} {C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hR : AC.ResultAt tr.projAC y k m C CV) (hm : m ≤ D.j₀ ∨ D.r ≤ m) :
    Compatible (tr.HonestBlocksAt H) C D.P := by
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  obtain ⟨ℓ, hu, hC, _⟩ := id hR
  have ht : tr.time k = sp.ts m + 6 * sp.Δ := hu.2.2.1
  have hcallk : tr.IsCall y k := ⟨_, projAC_callAt.mp hu.1⟩
  have hcall : ∃ x i, x ∈ H (tr.time i) ∧ tr.IsCall x i ∧ tr.time k ≤ tr.time i :=
    ⟨y, k, hy, hcallk, le_rfl⟩
  have hj₀ := D.hj₀
  have hrk := D.hrk
  have hσ := D.hσ
  have finish : ∀ v ∈ CV, v.val ∈ H (tr.time k) →
      (∀ j < k, ∀ e, HVoteAt tr H v.val j e → e.msg = v → e.msg.slot = m →
        VoteCompat (tr.HonestBlocksAt H) e.msg D.P) →
      Compatible (tr.HonestBlocksAt H) C D.P := by
    intro v hv hvH hcompat
    obtain ⟨j, hj, e, hve, rfl, hvs, R, hRU, hRr, hCR⟩ :=
      selected_counted_honest D hy hR hv hvH
    obtain ⟨Hd, hHd, hHdr, hHdP⟩ := voteCompat_iff.mp (hcompat j hj e hve rfl hvs)
    obtain rfl : Hd = R := D.coherent.1 hHd hRU (hHdr.trans hRr.symm)
    rcases hHdP with h | h
    · exact Or.inl (hCR.trans h)
    · exact Anc.total D.coherent hCR h
  have hmemCV : ∀ v ∈ CV, v.val ∈ D.K.committee m := by
    obtain ⟨ℓ', -, -, hCV⟩ := id hR
    intro v hv
    rw [hCV] at hv
    exact D.facts.hP.1 (tr.time k) y hy k (fun _ hk' => D.hrun.time_mono hk'.le) m v hv.1
  have hslot : (D.K.committee m ∩ (H (tr.time k))ᶜ).ncard <
      (D.K.committee m ∩ {x | x ∈ H (tr.time k) ∧ tr.projAC.awake x (sp.ts m + sp.Δ) ∧
        AC.JoinedAt tr.projAC x (sp.ts m + sp.Δ)}).ncard :=
    (D.hBK _ hcall).slotK m (tr.time k) (Nat.zero_le _) (by rw [ht]; linarith) le_rfl ht.le
  have originCompat : OriginWithin tr H C m D.b₀ → Compatible (tr.HonestBlocksAt H) C D.P := by
    intro ho
    rcases D.hP.2 with hg | hP
    · have hc := projAC_callAt.mp hu.1
      have hd := D.hrun.time_nonneg k
      have hh := D.call_le_horizon y k hcallk
      have hb : ∀ j < k, tr.time j ≤ tr.time k := fun _ hj => D.hrun.time_mono hj.le
      have hf := (D.hrun.cutLaw y k (.ac ℓ) hc hy).1
      have hCt := (AC.deepest_mem hC).1.1
      rw [hf] at hCt
      obtain ⟨hG, _, _, _, hGC⟩ := D.geometry.genesis y k (tr.time k) hd hh hb hy
      have hGU : sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload ∈
          tr.HonestBlocksAt H := ⟨y, k, tr.time k, hd, hb, hy, hG⟩
      have heq : D.P = sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload :=
        D.coherent.1 D.hP.1 hGU hg
      rw [heq]
      exact Or.inr ((hGC C hCt.1).mono fun X hX => ⟨y, k, tr.time k, hd, hb, hy, hX⟩)
    · exact D.hpre.origins_compatible C m D.P D.σ ho hP
  rcases lt_or_ge m D.j₀ with hlt | hge
  · have hmj : sp.ts m + 6 * sp.Δ ≤ D.b₀ := by
      have := ts_le_ts (sp := sp) (show m + 1 ≤ D.j₀ by omega)
      have hts : sp.ts (m + 1 : Nat) = sp.ts m + 4 * sp.Δ := by
        simp only [ACParams.ts]; push_cast; ring
      linarith
    exact originCompat (OriginWithin.of_result hy (ht ▸ hmj) hR)
  rcases hm with hm | hm
  · have hmeq : m = D.j₀ := le_antisymm hm hge
    have hT : D.K.committee m ∩ {x | x ∈ H (tr.time k) ∧ tr.projAC.awake x (sp.ts m + sp.Δ) ∧
        AC.JoinedAt tr.projAC x (sp.ts m + sp.Δ)} ⊆
        AC.voters {v | v ∈ (tr.projAC.state y k).pool m} := by
      rintro x ⟨hxK, hx, hw, hj⟩
      exact selected_voter_early D hy hu (hmeq ▸ hj₀.1) hx hxK hw hj
    obtain ⟨v, hv, hvT⟩ := selected_exists_counted hR hT hslot
    have hvH : v.val ∈ H (tr.time k) :=
      hvT.elim (fun h => h.2.1) fun h => not_not.mp fun hn => h ⟨hmemCV v hv, hn⟩
    refine finish v hv hvH fun j hj e hve he hs => ?_
    obtain ⟨hx, ℓj, hcj, hem⟩ := hVoteAt_iff.mp hve
    have hr := D.acRun.upTo (D.hrun.time_nonneg j)
    have hc' : AC.CastAt (tr.projAC.upTo (tr.time j)) v.val j ℓj e :=
      AC.upTo_castAt.mpr ⟨le_rfl, hcj, hem⟩
    have hte := AC.vote_time_leU hr.localRun.toU hx ⟨ℓj, hc'⟩
    have hsl := (AC.castAt_specU hr.localRun.toU hx hc').2.1
    change e.msg.slot = sp.slot (tr.time j) at hsl
    change tr.time j ≤ sp.ts (sp.slot (tr.time j)) + sp.Δ at hte
    rw [← hsl, hs, hmeq] at hte
    exact (hinv.votes v.val j (by omega) e hve (by omega) (by omega)
      (Or.inl (by linarith))).voteCompat
  rcases le_or_gt m (D.j₀ + sp.k) with hmK | hmK
  · have hkz : tr.time k ≤ D.z :=
      D.hzc _ (by rw [ht]; linarith [ts_le_ts (sp := sp) hmK]) hcall
    have hT : D.K.committee m ∩ D.A₀ ⊆ AC.voters {v | v ∈ (tr.projAC.state y k).pool m} := by
      rintro x ⟨hxK, hx⟩
      have hcm : ∃ y i, y ∈ H (tr.time i) ∧ tr.IsCall y i ∧ sp.ts m + sp.Δ ≤ tr.time i :=
        ⟨y, k, hy, hcallk, by rw [ht]; linarith⟩
      obtain ⟨haw, hjn⟩ := selected_holder_ready D hx (by omega) hmK hcm
      exact selected_voter_of_ready D hy hu hm
        (D.hrun.antitone (D.hzc _ (by linarith [ts_le_ts (sp := sp) hmK]) hcm) (D.hA₀ hx))
        hxK haw hjn
    obtain ⟨v, hv, hvT⟩ := selected_exists_counted hR hT
      (D.hopponentsK m (by omega) hmK
        ⟨y, k, hy, hcallk, by rw [ht]; linarith⟩)
    have hvz : v.val ∈ H D.z := by
      rcases hvT with h | h
      · exact D.hA₀ h.2
      · by_contra hn; exact h ⟨hmemCV v hv, Or.inl hn⟩
    refine finish v hv (D.hrun.antitone hkz hvz) fun j hj e hve he hs => ?_
    rcases hvT with hA | hQ
    · exact (hinv.votes v.val j (by omega) e hve (by omega) (by omega) (Or.inr hA.2)).voteCompat
    · exact voteCompat_of_not_opponent_with D hinv (by omega) hve (by omega)
        fun _ => ⟨hvz, fun h => hQ ⟨hmemCV v hv, Or.inr h⟩⟩
  · have hT : D.K.committee m ∩ {x | x ∈ H (tr.time k) ∧ tr.projAC.awake x (sp.ts m + sp.Δ) ∧
        AC.JoinedAt tr.projAC x (sp.ts m + sp.Δ)} ⊆
        AC.voters {v | v ∈ (tr.projAC.state y k).pool m} := by
      rintro x ⟨hxK, hx, hw, hj⟩
      exact selected_voter_of_ready D hy hu hm (D.hrun.antitone (by rw [ht]; linarith) hx) hxK hw hj
    obtain ⟨v, hv, hvT⟩ := selected_exists_counted hR hT hslot
    have hvH : v.val ∈ H (tr.time k) :=
      hvT.elim (fun h => h.2.1) fun h => not_not.mp fun hn => h ⟨hmemCV v hv, hn⟩
    exact finish v hv hvH fun j hj e hve he hs => hinv.late v.val j (by omega) e hve (by omega)

/-- Every unpolluted selected result has an earlier honest vote extending it. -/
theorem result_extending_vote_at_with {y : Fin sp.n} {k m : Nat}
    (hy : y ∈ H (tr.time k)) {C : AC.Blk sp.n (List (FG.Att sp.n))}
    {CV : Set (Vote sp.n)} (hR : AC.ResultAt tr.projAC y k m C CV)
    (hm : m ≤ D.j₀ ∨ D.r ≤ m) :
    ∃ x j e, j < k ∧ HVoteAt tr H x j e ∧ e.msg.slot = m ∧
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg C := by
  obtain ⟨ℓ, hu, -, -⟩ := id hR
  have ht : tr.time k = sp.ts m + 6 * sp.Δ := hu.2.2.1
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hcall : ∃ x i, x ∈ H (tr.time i) ∧ tr.IsCall x i ∧ tr.time k ≤ tr.time i :=
    ⟨y, k, hy, ⟨_, projAC_callAt.mp hu.1⟩, le_rfl⟩
  have hmemCV : ∀ v ∈ CV, v.val ∈ D.K.committee m := by
    obtain ⟨ℓ', -, -, hCV⟩ := id hR
    intro v hv
    rw [hCV] at hv
    exact D.facts.hP.1 (tr.time k) y hy k (fun _ hk' => D.hrun.time_mono hk'.le) m v hv.1
  have hslot : (D.K.committee m ∩ (H (tr.time k))ᶜ).ncard <
      (D.K.committee m ∩ {x | x ∈ H (tr.time k) ∧ tr.projAC.awake x (sp.ts m + sp.Δ) ∧
        AC.JoinedAt tr.projAC x (sp.ts m + sp.Δ)}).ncard :=
    (D.hBK _ hcall).slotK m (tr.time k) (Nat.zero_le _) (by rw [ht]; linarith) le_rfl ht.le
  have hT : D.K.committee m ∩ {x | x ∈ H (tr.time k) ∧ tr.projAC.awake x (sp.ts m + sp.Δ) ∧
      AC.JoinedAt tr.projAC x (sp.ts m + sp.Δ)} ⊆
      AC.voters {v | v ∈ (tr.projAC.state y k).pool m} := by
    rintro x ⟨hxK, hx, hw, hj⟩
    rcases hm with hm | hm
    · have hmb : sp.ts m + 2 * sp.Δ ≤ D.b₀ :=
        le_trans (by linarith [ts_le_ts (sp := sp) hm]) D.hj₀.1
      exact selected_voter_early D hy hu hmb hx hxK hw hj
    · exact selected_voter_of_ready D hy hu hm (D.hrun.antitone (by rw [ht]; linarith) hx)
        hxK hw hj
  obtain ⟨v, hv, hvT⟩ := selected_exists_counted hR hT hslot
  have hvH : v.val ∈ H (tr.time k) :=
    hvT.elim (fun h => h.2.1) fun h => not_not.mp fun hn => h ⟨hmemCV v hv, hn⟩
  obtain ⟨j, hj, e, hve, rfl, hvs, R, hRU, hRr, hCR⟩ :=
    selected_counted_honest D hy hR hv hvH
  exact ⟨e.msg.val, j, e, hj, hve, hvs, R, hRU, hRr, hCR⟩

end Consensus.Goldilocks.Compose.Growing
end
