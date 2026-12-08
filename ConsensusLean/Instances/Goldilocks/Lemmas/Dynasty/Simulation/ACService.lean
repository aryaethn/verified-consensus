module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ACServiceSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeAcceptanceCarrier
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.PostCarrierDeadline
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierStamp
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Deadline
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.DeadlineWake
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.ProcessingCut

public section

/-! # Native available-chain message service

Source processing and recursive receipt timing use the actual registry-indexed
execution, without replaying the stock finality gadget.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Move native service back to its processing cut when a later restart has
enlarged the reader's deadline. This uses only native cut-time monotonicity
and growing honesty, not a stock local-run replay. -/
private theorem native_service_at_processing_cut (hv : rho.ExecutionValid)
    {H : Time → Set (Fin (Fintype.card V))} (hH : Antitone H)
    {y : Fin (Fintype.card V)} {τ : Time} {inScope processed : Nat → Prop}
    (earlier : ∀ {k j}, k ≤ j → y ∈ H ((nativeACTrace S epochOf rho hn).time j) →
      inScope j → inScope k)
    (step : ∀ j, y ∈ H ((nativeACTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).IsCall y j → inScope j →
      (nativeACTrace S epochOf rho hn).deadline y j τ ≤ (nativeACTrace S epochOf rho hn).time j →
      ∃ k ≤ j, (∃ l, (nativeACTrace S epochOf rho hn).CallAt y k l) ∧ processed k ∧
        (nativeACTrace S epochOf rho hn).time k < (nativeACTrace S epochOf rho hn).deadline y j τ)
    {j : Nat} (hy : y ∈ H ((nativeACTrace S epochOf rho hn).time j))
    (hj : (projectedTrace S epochOf rho hn).IsCall y j) (hs : inScope j)
    (hd : (nativeACTrace S epochOf rho hn).deadline y j τ ≤ (nativeACTrace S epochOf rho hn).time
        j) :
    ∃ k ≤ j, processed k ∧
      (nativeACTrace S epochOf rho hn).time k < (nativeACTrace S epochOf rho hn).deadline y k
          τ := by
  have hmono : Monotone (nativeACTrace S epochOf rho hn).time :=
    fun _ _ h => by
      simp only [nativeACTrace_time_eq]
      exact nativeTrace_time_mono S epochOf rho hn hv h
  exact RunTrace.service_at_processing_cut_of_antitone
    (fun _ _ h hh => hH (hmono h) hh) earlier
    (fun j hy hj hs hd => by
      obtain ⟨k, hkj, ⟨l, hc⟩, hp, ht⟩ := step j hy hj hs hd
      exact ⟨k, hkj, ⟨.ac l, Compose.projAC_callAt.mp
        ((projectedTrace_projAC_callAt S epochOf rho hn y k l).mpr hc)⟩, hp, ht⟩)
    hy hj hs hd

/-- A native reader is continuously awake from its effective source/restart
start. The interval follows from actual restart cuts, not an outage field. -/
private theorem projected_deadline_awake_interval (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {j : Nat} {τ Δ : Time}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j))
    (hj : (projectedTrace S epochOf rho hn).IsCall y j) (hτ : 0 ≤ τ) :
    ∃ a, τ ≤ a ∧ (projectedTrace S epochOf rho hn).deadline y j τ Δ = a + Δ ∧
      rho.point.AwakeOnClosed (rho.key y) a ((projectedTrace S epochOf rho hn).time j) := by
  obtain ⟨a, ha, hd, hw⟩ := (projectedTrace S epochOf rho hn).deadline_awake_of_call
    (projectedTrace_time_mono S epochOf rho hn hv) hj
    (projectedTrace_awake_of_call S epochOf rho hn hv hj)
    (fun u hu huj hs hw => projectedTrace_restart_at_wake S epochOf rho hn hv hy hu huj hs hw)
    (fun k hk _ => projectedTrace_sleep_of_restart S epochOf rho hn hv hk) hτ Δ
  refine ⟨a, ha, hd, fun u hau huj => ?_⟩
  exact ((nativeTrace_awake_iff S epochOf rho hn y u).mp
    ((projectedTrace_awake S epochOf rho hn y u).mp (hw u hau huj))).1

/-- An actual projected call is at or before the horizon. -/
theorem projectedTrace_call_le_horizon (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {j : Nat} (hc : (projectedTrace S epochOf rho hn).IsCall y j) :
    (projectedTrace S epochOf rho hn).time j ≤ rho.horizon :=
  ((nativeTrace_awake_iff S epochOf rho hn y _).mp
    ((projectedTrace_awake S epochOf rho hn y _).mp
      (projectedTrace_awake_of_call S epochOf rho hn hv hc))).2.2

/-- Native reader deadlines can only grow at later cuts. -/
private theorem native_deadline_mono (hv : rho.ExecutionValid) (y : Fin (Fintype.card V))
    (σ : Time) : Monotone fun k => (nativeACTrace S epochOf rho hn).deadline y k σ := by
  intro a b hab
  have h := RunTrace.deadline_mono_cut_of_time_mono (projectedTrace S epochOf rho hn)
    (projectedTrace_time_mono S epochOf rho hn hv) y σ (S.params (pubOf E) hn).Δ hab
  dsimp only at h ⊢
  rw [← Dynasty.projectedTrace_projAC S epochOf rho hn, Compose.projAC_deadline,
    Compose.projAC_deadline]
  exact h

/-- Raw network re-service uses the reader's actual wake start. The sender
need only have been honest at publication, not at the later deadline. Delivery
is needed only for deadlines up to `cut`. -/
private theorem publication_held_before_reader (hv : rho.ExecutionValid)
    {g τ σ cut : Time} (hnet : rho.log.Delivers rho.point
      (fun a => max a g + E.ΔAC - 1) (fun a => max a g + E.ΔFG - 1) cut)
    {v : V} {y : Fin (Fintype.card V)} {j : Nat}
    {o : Wire (Fintype.card V) S.vote}
    (hrel : rho.releases v o τ) (hs : rho.point.HonestAt v τ)
    (hrow : ¬ rho.log.fgAtt o) (hg : g ≤ σ) (hτ : 0 ≤ σ) (hτσ : τ ≤ σ)
    (hy : rho.key y ∉ rho.faultyAt ((nativeACTrace S epochOf rho hn).time j))
    (hc : (projectedTrace S epochOf rho hn).IsCall y j)
    (hd : (nativeACTrace S epochOf rho hn).deadline y j σ ≤
      (nativeACTrace S epochOf rho hn).time j)
    (hb : (nativeACTrace S epochOf rho hn).deadline y j σ ≤ cut) :
    rho.log.Held rho.point (rho.key y) o
      ((nativeACTrace S epochOf rho hn).deadline y j σ - 1) := by
  have htime : (projectedTrace S epochOf rho hn).time j =
      (nativeACTrace S epochOf rho hn).time j := by
    rw [projectedTrace_time, nativeACTrace_time_eq]
  have hdeadline : (projectedTrace S epochOf rho hn).deadline y j σ E.ΔAC =
      (nativeACTrace S epochOf rho hn).deadline y j σ := by
    rw [← Dynasty.projectedTrace_projAC S epochOf rho hn, Compose.projAC_deadline]
  obtain ⟨a, hτa, ha, haw⟩ := projected_deadline_awake_interval S epochOf rho hn hv
    (htime ▸ hy) hc hτ (Δ := E.ΔAC)
  rw [hdeadline] at ha
  have hga : max a g = a := max_eq_left (hg.trans hτa)
  have he : max a g + E.ΔAC - 1 =
      (nativeACTrace S epochOf rho hn).deadline y j σ - 1 := by rw [hga, ha]
  have hbound : (nativeACTrace S epochOf rho hn).deadline y j σ - 1 ≤
      (nativeACTrace S epochOf rho hn).time j := (sub_le_self _ zero_le_one).trans hd
  have hhw : rho.point.HonestAt (rho.key y)
      ((nativeACTrace S epochOf rho hn).deadline y j σ - 1) :=
    fun hf => hy (rho.faultyAt_mono hbound hf)
  have hhor : (nativeACTrace S epochOf rho hn).time j ≤ rho.horizon := by
    rw [← htime]
    exact ((nativeTrace_awake_iff S epochOf rho hn y _).mp
      ((projectedTrace_awake S epochOf rho hn y _).mp
        (projectedTrace_awake_of_call S epochOf rho hn hv hc))).2.2
  have h := hnet.msgs v o τ hrel hs hrow (rho.key y) a (hτσ.trans hτa)
    (he.symm ▸ (sub_le_self _ zero_le_one).trans hb) (he.symm ▸ hbound.trans hhor)
    (he.symm ▸ hhw) (he.symm ▸ fun u hau hub => haw u hau (htime ▸ hub.trans hbound))
  change rho.log.Held rho.point (rho.key y) o (max a g + E.ΔAC - 1) at h
  rwa [he] at h

/-- A first-release vote carrier reaches the native reader before its
restart-aware deadline. Self-publication uses the source processing call;
network receipt uses the actual recursive message call. -/
private theorem voteForward_service_before_reader (hv : rho.ExecutionValid)
    {g τ σ cut : Time} (hnet : rho.log.Delivers rho.point
      (fun a => max a g + E.ΔAC - 1) (fun a => max a g + E.ΔFG - 1) cut)
    {source i : Nat} {x y : Fin (Fintype.card V)} {j : Nat}
    {m : AC.Vote (Fintype.card V)} {z : Nat}
    (hx : rho.key x ∉ rho.faultyAt τ) (hs : rho.SendsAt (rho.key x) source τ)
    (hrel : Model.Obj.mk (.signed x .poll) (.data (.voteForward τ (encodeVote m)))
      [voteObj m z] ∈ rho.releasesAt source)
    (hfirst : ∀ q < source,
      Model.Obj.mk (.signed x .poll) (.data (.voteForward τ (encodeVote m)))
        [voteObj m z] ∉ rho.releasesAt q)
    (hcheck : rho.verify (m.val, S.vote.voteRole m.slot, encodeVote m) z = true)
    (hsource : (nativeACTrace S epochOf rho hn).ProcessAt x i m)
    (ht : (nativeACTrace S epochOf rho hn).time i = τ)
    (hg : g ≤ σ) (hσ : 0 ≤ σ) (hτσ : τ ≤ σ)
    (hy : rho.key y ∉ rho.faultyAt ((nativeACTrace S epochOf rho hn).time j))
    (hc : (projectedTrace S epochOf rho hn).IsCall y j)
    (hd : (nativeACTrace S epochOf rho hn).deadline y j σ ≤
      (nativeACTrace S epochOf rho hn).time j)
    (hb : (nativeACTrace S epochOf rho hn).deadline y j σ ≤ cut) :
    ∃ k ≤ j, (∃ l', (nativeACTrace S epochOf rho hn).CallAt y k l') ∧
      (nativeACTrace S epochOf rho hn).ProcessAt y k m ∧
      τ ≤ (nativeACTrace S epochOf rho hn).time k ∧
      (nativeACTrace S epochOf rho hn).time k < (nativeACTrace S epochOf rho hn).deadline y j
          σ := by
  have hrow : ¬ rho.log.fgAtt
      (Model.Obj.mk (.signed x .poll) (.data (.voteForward τ (encodeVote m)))
        [voteObj m z]) := by
    change ¬ isFGAtt (binding := S.vote) (Model.Obj.mk (.signed x .poll)
      (.data (.voteForward τ (encodeVote m))) [voteObj m z])
    simp only [isFGAtt, IsAttObj, not_false_eq_true]
  have hh := publication_held_before_reader S epochOf rho hn hv hnet
    (show rho.releases (rho.key x) _ τ from ⟨source, hs, hrel⟩)
    hx hrow hg hσ hτσ hy hc hd hb
  have hmono : Monotone (nativeACTrace S epochOf rho hn).time := by
    intro a b hab
    simp only [nativeACTrace_time_eq]
    exact nativeTrace_time_mono S epochOf rho hn hv hab
  have finish : ∀ k, (nativeACTrace S epochOf rho hn).ProcessAt y k m →
      τ ≤ (nativeACTrace S epochOf rho hn).time k →
      (nativeACTrace S epochOf rho hn).time k < (nativeACTrace S epochOf rho hn).deadline y j σ →
      ∃ k ≤ j, (∃ l', (nativeACTrace S epochOf rho hn).CallAt y k l') ∧
        (nativeACTrace S epochOf rho hn).ProcessAt y k m ∧
        τ ≤ (nativeACTrace S epochOf rho hn).time k ∧
        (nativeACTrace S epochOf rho hn).time k < (nativeACTrace S epochOf rho hn).deadline y j
            σ := by
    intro k hp hlo hhi
    have hkj : k ≤ j := by
      by_contra h
      exact (not_lt_of_ge ((hd.trans (hmono (Nat.le_of_lt (Nat.lt_of_not_ge h)))))) hhi
    exact ⟨k, hkj, ⟨hp.choose, hp.choose_spec.1⟩, hp, hlo, hhi⟩
  rcases held_voteForward_source_or_process S epochOf rho hn hv hcheck hx hs hfirst hh with
      hself | ⟨k, hp, hlo, hhi⟩
  · subst y
    apply finish i hsource ht.symm.le
    have hpos : τ < σ + (S.params (pubOf E) hn).Δ :=
      hτσ.trans_lt (lt_add_of_pos_right _ (S.params (pubOf E) hn).toParams.hΔ)
    rw [ht]
    apply hpos.trans_le
    unfold ACTrace.deadline
    cases (nativeACTrace S epochOf rho hn).lastWake x j with
    | bot => exact le_rfl
    | coe w => exact add_le_add (le_max_left _ _) le_rfl
  · exact finish k hp hlo (hhi.trans_lt (sub_one_lt _))

/-- Re-service of a first-release carrier meets the processing cut's own
deadline, even if a later reader restart enlarges its deadline. -/
private theorem voteForward_service_at_processing_cut (hv : rho.ExecutionValid)
    {g τ σ cut : Time} (hnet : rho.log.Delivers rho.point
      (fun a => max a g + E.ΔAC - 1) (fun a => max a g + E.ΔFG - 1) cut)
    {source i : Nat} {x y : Fin (Fintype.card V)} {j : Nat}
    {m : AC.Vote (Fintype.card V)} {z : Nat}
    (hx : rho.key x ∉ rho.faultyAt τ) (hs : rho.SendsAt (rho.key x) source τ)
    (hrel : Model.Obj.mk (.signed x .poll) (.data (.voteForward τ (encodeVote m)))
      [voteObj m z] ∈ rho.releasesAt source)
    (hfirst : ∀ q < source,
      Model.Obj.mk (.signed x .poll) (.data (.voteForward τ (encodeVote m)))
        [voteObj m z] ∉ rho.releasesAt q)
    (hcheck : rho.verify (m.val, S.vote.voteRole m.slot, encodeVote m) z = true)
    (hsource : (nativeACTrace S epochOf rho hn).ProcessAt x i m)
    (ht : (nativeACTrace S epochOf rho hn).time i = τ)
    (hg : g ≤ σ) (hσ : 0 ≤ σ) (hτσ : τ ≤ σ)
    (hy : rho.key y ∉ rho.faultyAt ((nativeACTrace S epochOf rho hn).time j))
    (hc : (projectedTrace S epochOf rho hn).IsCall y j)
    (hd : (nativeACTrace S epochOf rho hn).deadline y j σ ≤
      (nativeACTrace S epochOf rho hn).time j)
    (hb : (nativeACTrace S epochOf rho hn).deadline y j σ ≤ cut) :
    ∃ k ≤ j, τ ≤ (nativeACTrace S epochOf rho hn).time k ∧
      (nativeACTrace S epochOf rho hn).ProcessAt y k m ∧
      (nativeACTrace S epochOf rho hn).time k < (nativeACTrace S epochOf rho hn).deadline y k
          σ := by
  have hH : Antitone (fun t => {v : Fin (Fintype.card V) | rho.key v ∉ rho.faultyAt t}) :=
    fun _ _ hab _ hh hf => hh (rho.faultyAt_mono hab hf)
  obtain ⟨k, hkj, ⟨hlo, hp⟩, hhi⟩ := native_service_at_processing_cut S epochOf rho hn hv hH
    (inScope := fun k => (nativeACTrace S epochOf rho hn).deadline y k σ ≤ cut)
    (processed := fun k => τ ≤ (nativeACTrace S epochOf rho hn).time k ∧
      (nativeACTrace S epochOf rho hn).ProcessAt y k m)
    (fun hkj _ h => (native_deadline_mono S epochOf rho hn hv y σ hkj).trans h)
    (fun r hr hcall hrb hdeadline => by
      obtain ⟨k, hkr, hkc, hp, hlo, hhi⟩ :=
        voteForward_service_before_reader S epochOf rho hn hv hnet hx hs hrel hfirst
          hcheck hsource ht hg hσ hτσ hr hcall hdeadline hrb
      exact ⟨k, hkr, hkc, ⟨hlo, hp⟩, hhi⟩)
    hy hc hb hd
  exact ⟨k, hkj, hlo, hp, hhi⟩

/-- Fresh native admissions are processed by an honest reader within the
effective post-GST budget, with the original admission as the lower bound. -/
private theorem native_admission_service (hv : rho.ExecutionValid)
    {g cut : Time} (hnet : rho.log.Delivers rho.point
      (fun a => max a g + E.ΔAC - 1) (fun a => max a g + E.ΔFG - 1) cut)
    {x y : Fin (Fintype.card V)} {i j : Nat} {m : AC.Vote (Fintype.card V)}
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (nativeACTrace S epochOf rho hn).CallAt x i l) (hm : l.call = .message m)
    (hold : m ∉ ((nativeACTrace S epochOf rho hn).state x i).pool m.slot)
    (hnew : m ∈ ((nativeACTrace S epochOf rho hn).post i).pool m.slot)
    (hx : rho.key x ∉ rho.faultyAt ((nativeACTrace S epochOf rho hn).time i))
    (hy : rho.key y ∉ rho.faultyAt ((nativeACTrace S epochOf rho hn).time j))
    (hr : (projectedTrace S epochOf rho hn).IsCall y j)
    (hd : (nativeACTrace S epochOf rho hn).deadline y j
      (max ((nativeACTrace S epochOf rho hn).time i) g) ≤ (nativeACTrace S epochOf rho hn).time j)
    (hb : (nativeACTrace S epochOf rho hn).deadline y j
      (max ((nativeACTrace S epochOf rho hn).time i) g) ≤ cut) :
    ∃ k ≤ j, (nativeACTrace S epochOf rho hn).time i ≤ (nativeACTrace S epochOf rho hn).time k ∧
      (nativeACTrace S epochOf rho hn).ProcessAt y k m ∧
      (nativeACTrace S epochOf rho hn).time k < (nativeACTrace S epochOf rho hn).deadline y k
        (max ((nativeACTrace S epochOf rho hn).time i) g) := by
  obtain ⟨source, t, z, hs, ht, hrel, hcheck, hfirst⟩ :=
    nativeACTrace_message_insertion_released S epochOf rho hn hv hc hm hold hnew
  have hnonneg : 0 ≤ (nativeACTrace S epochOf rho hn).time i := by
    rw [nativeACTrace_time_eq]
    exact nativeTrace_time_nonneg S epochOf rho hn hv i
  rw [← ht] at hs hrel hfirst
  exact voteForward_service_at_processing_cut S epochOf rho hn hv hnet hx hs hrel hfirst
    hcheck ⟨l, hc, Or.inl hm⟩ rfl (le_max_right _ _)
    (hnonneg.trans (le_max_left _ _)) (le_max_left _ _) hy hr hd hb

/-- An actual native acceptance publishes its own carrier and PSync services
that carrier at the reader's restart-aware deadline. The source universe is
post-event, so same-event block recording is included. -/
theorem acceptance_service_before_reader (hv : rho.ExecutionValid)
    {g : Time} (hnet : rho.log.PSync rho.point g)
    {x y : Fin (Fintype.card V)} {i j : Nat}
    {B : Blk (S.params (pubOf E) hn)}
    (hx : rho.key x ∉ rho.faultyAt ((nativeACTrace S epochOf rho hn).time i))
    (hi : (nativeACTrace S epochOf rho hn).AcceptAt x i B)
    (hg : g ≤ (nativeACTrace S epochOf rho hn).time i)
    (hτ : 0 ≤ (nativeACTrace S epochOf rho hn).time i)
    (hs : 0 < B.slot)
    (hy : rho.key y ∉ rho.faultyAt ((nativeACTrace S epochOf rho hn).time j))
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (nativeACTrace S epochOf rho hn).CallAt y j l)
    (hd : (nativeACTrace S epochOf rho hn).deadline y j
      ((nativeACTrace S epochOf rho hn).time i) ≤ (nativeACTrace S epochOf rho hn).time j)
    {U : Set (Blk (S.params (pubOf E) hn))} (hU : Goldilocks.Coherent U)
    (hsrc : ∀ a e, rho.events[a]? = some e → e.node = rho.key x →
      e.time = (nativeACTrace S epochOf rho hn).time i →
      (stateAt S epochOf rho hn (rho.key x) (a + 1)).fg.tree ⊆ U)
    (hreader : ((nativeTrace S epochOf rho hn).state y j).fg.tree ⊆ U)
    (hFB : Goldilocks.Anc U ((nativeTrace S epochOf rho hn).state y j).fg.F B) :
    ∃ k < j, (nativeACTrace S epochOf rho hn).AcceptAt y k B ∧
      (nativeACTrace S epochOf rho hn).time k < (nativeACTrace S epochOf rho hn).deadline y j
        ((nativeACTrace S epochOf rho hn).time i) := by
  obtain ⟨a, e, he, hnode, ht, p, hrel, hcarrier, hdecode⟩ :=
    nativeACTrace_acceptance_carrier S epochOf rho hn hv hi
  have hrow : ¬ rho.log.fgAtt
      (forwardObj (S.params (pubOf E) hn) x e.time p B) := by
    change ¬ isFGAtt (forwardObj (S.params (pubOf E) hn) x e.time p B)
    simp only [forwardObj, isFGAtt, IsAttObj, not_false_eq_true]
  have hj : (projectedTrace S epochOf rho hn).IsCall y j := ⟨.ac l, Compose.projAC_callAt.mp
    ((projectedTrace_projAC_callAt S epochOf rho hn y j l).mpr hc)⟩
  have hjh : (nativeACTrace S epochOf rho hn).time j ≤ rho.horizon := by
    rw [nativeACTrace_time_eq, ← projectedTrace_time]
    exact projectedTrace_call_le_horizon S epochOf rho hn hv hj
  have hh := publication_held_before_reader S epochOf rho hn hv hnet hrel (ht.symm ▸ hx)
    hrow (ht.symm ▸ hg) (ht.symm ▸ hτ) le_rfl hy hj (ht.symm ▸ hd)
    (ht.symm ▸ hd.trans hjh)
  have hsourceTime : e.time < (nativeACTrace S epochOf rho hn).deadline y j e.time := by
    apply (lt_add_of_pos_right e.time (S.params (pubOf E) hn).toParams.hΔ).trans_le
    unfold ACTrace.deadline
    cases (nativeACTrace S epochOf rho hn).lastWake y j with
    | bot => exact le_rfl
    | coe w => exact add_le_add (le_max_left _ _) le_rfl
  have hown : rho.ownKey (rho.key x) = x := rho.key.symm_apply_apply x
  conv_rhs at hdecode => rw [← hown]
  have hresult := post_carrier_service_before_call S epochOf rho hn hv (rho.key x) a
    he hsourceTime hcarrier hdecode hs hh (sub_lt_self _ zero_lt_one) hc
    (ht.symm ▸ hd) (fun r u hr => received_forward_stamp_le_of_stamp_at S epochOf rho hn hv
      hr (.refl _) (by simpa only [Model.Run.ownKey, rho.key.apply_symm_apply] using
        (ht.symm ▸ hx)) hdecode) hU (hsrc a e he hnode ht) hreader hFB
  simpa only [ht] using hresult

/-- Honesty at the carrier's claimed stamp discharges receipt-clock validation.
No per-receipt clock assumption is added to the service interface. -/
theorem honest_carrier_service_reader_accepts_before (hv : rho.ExecutionValid)
    (v : V) (a : Nat) {y : Fin (Fintype.card V)} {r j : Nat} {d t D : Time}
    {e ea : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[r]? = some e) (hea : rho.events[a]? = some ea)
    (hsourceTime : ea.time < D)
    {o : Wire (Fintype.card V) S.vote}
    (ho : CarrierBlocks (stateAt S epochOf rho hn v a).fg.tree o)
    {B : Blk (S.params (pubOf E) hn)} {p : Option (Wire (Fintype.card V) S.vote)}
    (hd : Goldilocks.Simulation.decodeForward (S.params (pubOf E) hn)
      (Model.digests rho.hash o) o = some (rho.ownKey v, t, p, B))
    (hs : 0 < B.slot) (hhonest : v ∉ rho.faultyAt t)
    (hh : rho.log.Held rho.point (rho.key y) o d)
    (hdD : d < D) (hDe : D ≤ e.time)
    (har : a ≤ r) (hrj : nativeCutMap S epochOf rho hn r ≤ j)
    {U : Set (Blk (S.params (pubOf E) hn))} (hU : Goldilocks.Coherent U)
    (hsrc : (stateAt S epochOf rho hn v a).fg.tree ⊆ U)
    (hreader : ((nativeTrace S epochOf rho hn).state y j).fg.tree ⊆ U)
    (hFB : Goldilocks.Anc U ((nativeTrace S epochOf rho hn).state y j).fg.F B) :
    ∃ k < j, (nativeACTrace S epochOf rho hn).AcceptAt y k B ∧
      (nativeACTrace S epochOf rho hn).time k < D := by
  refine carrier_service_reader_accepts_before S epochOf rho hn hv v a he hea hsourceTime
    ho hd hs hh hdD hDe ?_ har hrj hU hsrc hreader hFB
  intro i u hi
  exact received_forward_stamp_le_of_stamp_at S epochOf rho hn hv hi (.refl _)
    (by simpa only [Model.Run.ownKey, rho.key.apply_symm_apply] using hhonest) hd

private theorem native_emission_slots_ne (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {i j : Nat} (hij : i < j)
    {e e' : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (he : AC.VoteAt (nativeACTrace S epochOf rho hn) y i e)
    (he' : AC.VoteAt (nativeACTrace S epochOf rho hn) y j e') :
    e.msg.slot ≠ e'.msg.slot := by
  apply AC.vote_slot_ne_of_exec (H := Set.univ)
    (fun k => by rw [nativeACTrace_time_eq]; exact nativeTrace_time_nonneg S epochOf rho hn hv k)
    (fun a b hab => by
      simp only [nativeACTrace_time_eq]
      exact nativeTrace_time_mono S epochOf rho hn hv hab) ?_ ?_ (Set.mem_univ y) hij he he'
  · intro x _ k l hc
    have h := nativeACTrace_exec S epochOf rho hn hc.2
    rw [hc.1] at h
    exact h
  · intro x _ k l hc
    exact nativeACTrace_frame_ok S epochOf rho hn hc

private theorem native_source_event_interval
    {y : Fin (Fintype.card V)} {k : Nat}
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (nativeACTrace S epochOf rho hn).CallAt y k l) :
    ∃ i, nativeCutMap S epochOf rho hn i ≤ k ∧
      k < nativeCutMap S epochOf rho hn (i + 1) ∧
      (Nat.unpair ((nativeTrace S epochOf rho hn).event k)).1 = i := by
  have hcn := (nativeACTrace_callAt S epochOf rho hn y k l).mp hc
  obtain ⟨i, j, e, he, hg, hk, _⟩ := nativeTrace_origin S epochOf rho hn hcn.2
  refine ⟨i, by omega, ?_, ?_⟩
  · rw [nativeCutMap_succ, nativeEventAddresses_length S epochOf rho hn he]
    have hlen := (List.getElem?_eq_some_iff.mp hg).1
    omega
  · simp only [hk, (nativeTrace_at S epochOf rho hn he hg).2.2.1, Nat.unpair_pair]

/-- Earlier canonical releases would require an earlier native emission of
the same slot, contradicting the shared AC one-vote-per-slot law. -/
private theorem native_emission_first (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {i k : Nat}
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (he : AC.VoteAt (nativeACTrace S epochOf rho hn) y k e)
    (hlo : nativeCutMap S epochOf rho hn i ≤ k) (z : Nat) :
    ∀ j < i, voteObj e.msg z ∉ rho.releasesAt j := by
  intro j hji hj
  obtain ⟨l, hc, hem⟩ := he
  have hval := (nativeACTrace_emission_token S epochOf rho hn hv hc hem).1
  obtain ⟨u, hs⟩ := rho.signed_release_sender hj rfl
  obtain ⟨a, ha, em, he', hm⟩ := Dynasty.released_vote_before S epochOf rho hn hs e.msg z hj
  have hkey : rho.ownKey (rho.key e.msg.val) = e.msg.val := rho.key.symm_apply_apply _
  rw [hkey, hval] at he'
  have hcut := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt hji)
  exact native_emission_slots_ne S epochOf rho hn hv (ha.trans_le (hcut.trans hlo))
    he' ⟨l, hc, hem⟩ (congrArg AC.Vote.slot hm)

/-- Source honesty excludes prior received copies as well as prior own
emissions, so an emitted vote is absent from the source's pre-pool. -/
private theorem native_emission_fresh (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {i : Nat}
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (he : AC.VoteAt (nativeACTrace S epochOf rho hn) y i e)
    (hy : rho.key y ∉ rho.faultyAt ((nativeACTrace S epochOf rho hn).time i)) :
    e.msg ∉ ((nativeACTrace S epochOf rho hn).state y i).pool e.msg.slot := by
  intro hp
  obtain ⟨l, hc, hem⟩ := he
  have hval := (nativeACTrace_emission_token S epochOf rho hn hv hc hem).1
  obtain ⟨k, hk, l', hc', hmessage | ⟨em, hem, hm⟩⟩ :=
    Dynasty.nativeACTrace_pool_source S epochOf rho hn y i e.msg.slot e.msg hp
  · have hh : rho.key e.msg.val ∉ rho.faultyAt ((nativeACTrace S epochOf rho hn).time k) := by
      rw [hval]
      exact fun hf => hy (rho.faultyAt_mono (by
        simp only [nativeACTrace_time_eq]
        exact nativeTrace_time_mono S epochOf rho hn hv hk.le) hf)
    obtain ⟨j, hj, em, he', hm⟩ :=
      Dynasty.nativeACTrace_message_vote S epochOf rho hn hv y k l' e.msg hc' hmessage hh
    rw [hval] at he'
    exact native_emission_slots_ne S epochOf rho hn hv (hj.trans hk) he' ⟨l, hc, hem⟩
      (congrArg AC.Vote.slot hm)
  · exact native_emission_slots_ne S epochOf rho hn hv hk ⟨l', hc', hem⟩ ⟨l, hc, ‹e ∈ l.emits›⟩
      (congrArg AC.Vote.slot hm)

/-- A first canonical own publication cannot have been received before its
source event while its vote signer was honest at publication. -/
private theorem received_own_vote_time_le (hv : rho.ExecutionValid)
    {source i : Nat} {x : Fin (Fintype.card V)} {v : V} {τ u : Time}
    {m : AC.Vote (Fintype.card V)} {z : Nat}
    (hval : m.val = x) (hx : rho.key x ∉ rho.faultyAt τ)
    (hs : rho.SendsAt (rho.key x) source τ)
    (hfirst : ∀ j < source, voteObj m z ∉ rho.releasesAt j)
    (he : rho.events[i]? = some (.deliver v (voteObj m z) u)) : τ ≤ u := by
  by_contra hlt
  have hxu : rho.key x ∉ rho.faultyAt u :=
    fun h => hx (rho.faultyAt_mono (le_of_lt (lt_of_not_ge hlt)) h)
  obtain ⟨j, s, hji, _, hrel⟩ := hv.unforgeable i v _ u he _ (.refl _)
    (rho.key x) (by change some (rho.key m.val) = some (rho.key x); rw [hval]) hxu
  have hsj : source ≤ j := by
    by_contra h
    exact hfirst j (Nat.lt_of_not_ge h) hrel
  have hbefore : i < source := by
    rcases hs with hs | ⟨o, hs⟩ <;>
      exact event_before_of_time_lt S epochOf rho hv he hs (lt_of_not_ge hlt)
  omega

/-- Holding the first canonical own publication supplies either the source
itself or an actual native receipt processing call at its receipt clock. -/
private theorem held_own_vote_source_or_process (hv : rho.ExecutionValid)
    {source : Nat} {x y : Fin (Fintype.card V)} {τ d : Time}
    {m : AC.Vote (Fintype.card V)} {z : Nat}
    (hval : m.val = x) (hx : rho.key x ∉ rho.faultyAt τ)
    (hs : rho.SendsAt (rho.key x) source τ)
    (hfirst : ∀ j < source, voteObj m z ∉ rho.releasesAt j)
    (hcheck : rho.verify (m.val, S.vote.voteRole m.slot, encodeVote m) z = true)
    (hh : rho.log.Held rho.point (rho.key y) (voteObj m z) d) :
    y = x ∨ ∃ k, (nativeACTrace S epochOf rho hn).ProcessAt y k m ∧
      τ ≤ (nativeACTrace S epochOf rho hn).time k ∧ (nativeACTrace S epochOf rho hn).time k ≤
          d := by
  obtain ⟨u, hud, hsend | hrecv, _⟩ := hh
  · obtain ⟨i, hi, hrel⟩ := hsend
    have hxy : x = rho.ownKey (rho.key y) := by
      rcases hi with he | ⟨o, he⟩
      · simp only [Model.Run.releasesAt, he] at hrel
        rcases rho.tick_auth _ _ _ hrel with h | ⟨r, h, _⟩
        · cases h
        · exact hval.symm.trans (Model.Auth.signed.inj h).1
      · simp only [Model.Run.releasesAt, he] at hrel
        rcases rho.deliver_auth _ _ _ _ hrel with h | ⟨r, h, _⟩
        · cases h
        · exact hval.symm.trans (Model.Auth.signed.inj h).1
    exact Or.inl (hxy.trans (rho.key.symm_apply_apply y)).symm
  · obtain ⟨i, hi⟩ := hrecv
    have hlo := received_own_vote_time_le S epochOf rho hv hval hx hs hfirst hi
    have hc : Goldilocks.NodeAsChainShape.canonEvent
        (wireCodec (S.params (pubOf E) hn) S.vote
          (stateAt S epochOf rho hn (rho.key y) i).envelope.voteIO)
        (Model.digests rho.hash (voteObj m z)) (voteObj m z) = some (.message m) := by
      change canonEvent _ _ _ _ = _
      rw (config := { transparency := .default })
        [Goldilocks.Simulation.canonEvent_voteObj, stateAt_voteIO]
      exact ite_eq_left hcheck
    obtain ⟨k, _, _, hp, ht⟩ := received_message_processAt S epochOf rho hn hi hc
    rw [receipt_clock_eq S epochOf rho hn hv hi] at ht
    refine Or.inr ⟨k, ?_, ht.symm ▸ hlo, ht.symm ▸ hud⟩
    simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using hp

/-- Own emissions reach actual native message processing, using their first
canonical release and the effective post-GST reader deadline. -/
private theorem native_emission_service (hv : rho.ExecutionValid)
    {g cut : Time} (hnet : rho.log.Delivers rho.point
      (fun a => max a g + E.ΔAC - 1) (fun a => max a g + E.ΔFG - 1) cut)
    {x y : Fin (Fintype.card V)} {i j : Nat}
    {em : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (he : AC.VoteAt (nativeACTrace S epochOf rho hn) x i em)
    (hx : rho.key x ∉ rho.faultyAt ((nativeACTrace S epochOf rho hn).time i))
    (hy : rho.key y ∉ rho.faultyAt ((nativeACTrace S epochOf rho hn).time j))
    (hr : (projectedTrace S epochOf rho hn).IsCall y j)
    (hd : (nativeACTrace S epochOf rho hn).deadline y j
      (max ((nativeACTrace S epochOf rho hn).time i) g) ≤ (nativeACTrace S epochOf rho hn).time j)
    (hb : (nativeACTrace S epochOf rho hn).deadline y j
      (max ((nativeACTrace S epochOf rho hn).time i) g) ≤ cut) :
    ∃ k ≤ j, (nativeACTrace S epochOf rho hn).time i ≤ (nativeACTrace S epochOf rho hn).time k ∧
      (nativeACTrace S epochOf rho hn).ProcessAt y k em.msg ∧
      (nativeACTrace S epochOf rho hn).time k < (nativeACTrace S epochOf rho hn).deadline y k
        (max ((nativeACTrace S epochOf rho hn).time i) g) := by
  obtain ⟨l, hc, hem⟩ := he
  obtain ⟨source, t, z, hs, ht, hz, hrel, hsource⟩ :=
    nativeACTrace_emission_released S epochOf rho hn hv hc hem
  obtain ⟨z', hz', hchecks⟩ := nativeACTrace_emission_verifies S epochOf rho hn hv hc hem
  have hzz : z' = z := Option.some.inj (hz'.symm.trans hz)
  subst z'
  have hcheck := hchecks (rho.key y) 0
  rw [stateAt_voteIO] at hcheck
  have hval := (nativeACTrace_emission_token S epochOf rho hn hv hc hem).1
  obtain ⟨a, hlo, _, ha⟩ := native_source_event_interval S epochOf rho hn hc
  rw [← ha, hsource] at hlo
  have hfirst := native_emission_first S epochOf rho hn hv ⟨l, hc, hem⟩ hlo z
  rw [← ht] at hs
  have hmono : Monotone (nativeACTrace S epochOf rho hn).time := by
    intro a b hab
    simp only [nativeACTrace_time_eq]
    exact nativeTrace_time_mono S epochOf rho hn hv hab
  have hnonneg : 0 ≤ (nativeACTrace S epochOf rho hn).time i := by
    rw [nativeACTrace_time_eq]
    exact nativeTrace_time_nonneg S epochOf rho hn hv i
  have hH : Antitone (fun t => {v : Fin (Fintype.card V) | rho.key v ∉ rho.faultyAt t}) :=
    fun _ _ hab _ hh hf => hh (rho.faultyAt_mono hab hf)
  obtain ⟨k, hkj, ⟨hlo, hp⟩, hhi⟩ := native_service_at_processing_cut S epochOf rho hn hv hH
    (inScope := fun k => (nativeACTrace S epochOf rho hn).deadline y k
      (max ((nativeACTrace S epochOf rho hn).time i) g) ≤ cut)
    (processed := fun k => (nativeACTrace S epochOf rho hn).time i ≤
      (nativeACTrace S epochOf rho hn).time k ∧ (nativeACTrace S epochOf rho hn).ProcessAt y k
          em.msg)
    (fun hkj _ h => (native_deadline_mono S epochOf rho hn hv y _ hkj).trans h)
    (fun r hyr hcall hrb hdr => by
      have hrow : ¬ rho.log.fgAtt (voteObj em.msg z) := by
        change ¬ isFGAtt (voteObj em.msg z)
        cases S.vote.participationKind <;> simp [voteObj, isFGAtt, IsAttObj]
      have hh := publication_held_before_reader S epochOf rho hn hv hnet
        ⟨source, hs, hrel⟩ hx hrow (le_max_right _ _)
        (hnonneg.trans (le_max_left _ _)) (le_max_left _ _) hyr hcall hdr hrb
      rcases held_own_vote_source_or_process S epochOf rho hn hv hval hx hs hfirst hcheck hh with
        hself | ⟨k, hp, hklo, hkhi⟩
      · subst y
        have hlt : (nativeACTrace S epochOf rho hn).time i <
            (nativeACTrace S epochOf rho hn).deadline x r
              (max ((nativeACTrace S epochOf rho hn).time i) g) := by
          apply (lt_of_le_of_lt (le_max_left _ _)
            (lt_add_of_pos_right _ (S.params (pubOf E) hn).toParams.hΔ)).trans_le
          · unfold ACTrace.deadline
            cases (nativeACTrace S epochOf rho hn).lastWake x r with
            | bot => exact le_rfl
            | coe w => exact add_le_add (le_max_left _ _) le_rfl
        have hir : i ≤ r := le_of_not_gt fun h =>
          (not_lt_of_ge (hmono h.le)) (hlt.trans_le hdr)
        exact ⟨i, hir, ⟨l, hc⟩, ⟨le_rfl, l, hc, Or.inr ⟨em, hem, rfl⟩⟩, hlt⟩
      · have hlt := hkhi.trans_lt (sub_one_lt _)
        have hkr : k ≤ r := le_of_not_gt fun h =>
          (not_lt_of_ge (hmono h.le)) (hlt.trans_le hdr)
        exact ⟨k, hkr, ⟨hp.choose, hp.choose_spec.1⟩, ⟨hklo, hp⟩, hlt⟩)
    hy hr hb hd
  exact ⟨k, hkj, hlo, hp, hhi⟩

/-- Native message service covers both emission and fresh admission at their
actual source cut, including publications before GST. -/
private theorem native_sendOrAdmit_service (hv : rho.ExecutionValid)
    {g cut : Time} (hnet : rho.log.Delivers rho.point
      (fun a => max a g + E.ΔAC - 1) (fun a => max a g + E.ΔFG - 1) cut)
    {x y : Fin (Fintype.card V)} {i j : Nat} {m : AC.Vote (Fintype.card V)}
    (hs : (nativeACTrace S epochOf rho hn).SendOrAdmit x i m)
    (hx : rho.key x ∉ rho.faultyAt ((nativeACTrace S epochOf rho hn).time i))
    (hy : rho.key y ∉ rho.faultyAt ((nativeACTrace S epochOf rho hn).time j))
    (hr : (projectedTrace S epochOf rho hn).IsCall y j)
    (hd : (nativeACTrace S epochOf rho hn).deadline y j
      (max ((nativeACTrace S epochOf rho hn).time i) g) ≤ (nativeACTrace S epochOf rho hn).time j)
    (hb : (nativeACTrace S epochOf rho hn).deadline y j
      (max ((nativeACTrace S epochOf rho hn).time i) g) ≤ cut) :
    ∃ k ≤ j, (nativeACTrace S epochOf rho hn).time i ≤ (nativeACTrace S epochOf rho hn).time k ∧
      (nativeACTrace S epochOf rho hn).ProcessAt y k m ∧
      (nativeACTrace S epochOf rho hn).time k < (nativeACTrace S epochOf rho hn).deadline y k
        (max ((nativeACTrace S epochOf rho hn).time i) g) := by
  rcases nativeACTrace_sendOrAdmit_cases S epochOf rho hn hs with
      ⟨l, hc, em, hem, rfl⟩ | ⟨l, hc, hm, hold, hnew⟩
  · exact native_emission_service S epochOf rho hn hv hnet ⟨l, hc, hem⟩ hx hy hr hd hb
  · exact native_admission_service S epochOf rho hn hv hnet hc hm hold hnew hx hy hr hd hb

/-- The native projected run supplies the message field of generic service:
all source cuts and all honest reader calls, at the effective GST deadline, for
reader deadlines up to the delivery cut. -/
theorem projectedTrace_message_service_upTo (hv : rho.ExecutionValid)
    {g cut : Time} (hnet : rho.log.Delivers rho.point
      (fun a => max a g + E.ΔAC - 1) (fun a => max a g + E.ΔFG - 1) cut) :
    ∀ x i m,
      x ∈ NodeAsChainShape.CanonicalTrace.honestKeysAt rho
        ((projectedTrace S epochOf rho hn).time i) →
      (projectedTrace S epochOf rho hn).SendOrAdmitAt x i m →
      ∀ y j, y ∈ NodeAsChainShape.CanonicalTrace.honestKeysAt rho
        ((projectedTrace S epochOf rho hn).time j) →
        (projectedTrace S epochOf rho hn).IsCall y j →
        (projectedTrace S epochOf rho hn).deadline y j
          (max ((projectedTrace S epochOf rho hn).time i) g) (S.params (pubOf E) hn).Δ ≤
          (projectedTrace S epochOf rho hn).time j →
        (projectedTrace S epochOf rho hn).deadline y j
          (max ((projectedTrace S epochOf rho hn).time i) g) (S.params (pubOf E) hn).Δ ≤ cut →
        (projectedTrace S epochOf rho hn).MsgDeliveredBy y j
            ((projectedTrace S epochOf rho hn).time i)
          (max ((projectedTrace S epochOf rho hn).time i) g) m := by
  intro x i m hx hs y j hy hr hd hb
  rw [NodeAsChainShape.CanonicalTrace.mem_honestKeysAt_iff] at hx hy
  rw [min_eq_left (projectedTrace_call_le_horizon S epochOf rho hn hv ⟨_, hs.choose_spec.1⟩)] at hx
  rw [min_eq_left (projectedTrace_call_le_horizon S epochOf rho hn hv hr)] at hy
  have htime (k : Nat) : (projectedTrace S epochOf rho hn).time k =
      (nativeACTrace S epochOf rho hn).time k := by
    rw [projectedTrace_time, nativeACTrace_time_eq]
  have hdeadline (k : Nat) (t : Time) :
      (projectedTrace S epochOf rho hn).deadline y k t (S.params (pubOf E) hn).Δ =
        (nativeACTrace S epochOf rho hn).deadline y k t := by
    rw [← projectedTrace_projAC S epochOf rho hn, Compose.projAC_deadline]
  have hsource : (nativeACTrace S epochOf rho hn).SendOrAdmit x i m := by
    obtain ⟨l, hc, hm⟩ := hs
    refine ⟨l, (projectedTrace_projAC_callAt S epochOf rho hn x i l).mp
      (Compose.projAC_callAt.mpr hc), ?_⟩
    rcases hm with he | ⟨hnr, hold, hnew⟩
    · exact Or.inl he
    · refine Or.inr ⟨hnr, ?_, ?_⟩
      · rw [projectedTrace_state, project_eq] at hold
        rwa [nativeACTrace_state]
      · rw [projectedTrace_post, project_eq] at hnew
        rwa [nativeACTrace_post_eq]
  rw [htime] at hx hy hd hb ⊢
  rw [hdeadline, htime] at hd
  rw [hdeadline] at hb
  obtain ⟨k, hkj, hlo, hp, hhi⟩ :=
    native_sendOrAdmit_service S epochOf rho hn hv hnet hsource hx hy hr hd hb
  refine ⟨k, hkj, ?_, ?_, ?_⟩
  · rwa [htime]
  · obtain ⟨l, hc, hm | he⟩ := hp
    · exact Or.inl ⟨l, Compose.projAC_callAt.mp
        ((projectedTrace_projAC_callAt S epochOf rho hn y k l).mpr hc), hm⟩
    · exact Or.inr ⟨l, Compose.projAC_callAt.mp
        ((projectedTrace_projAC_callAt S epochOf rho hn y k l).mpr hc), he⟩
  · rwa [htime, hdeadline]

/-- `projectedTrace_message_service_upTo` at the horizon cut. -/
theorem projectedTrace_message_service (hv : rho.ExecutionValid)
    {g : Time} (hnet : rho.log.PSync rho.point g) :
    ∀ x i m,
      x ∈ NodeAsChainShape.CanonicalTrace.honestKeysAt rho
        ((projectedTrace S epochOf rho hn).time i) →
      (projectedTrace S epochOf rho hn).SendOrAdmitAt x i m →
      ∀ y j, y ∈ NodeAsChainShape.CanonicalTrace.honestKeysAt rho
        ((projectedTrace S epochOf rho hn).time j) →
        (projectedTrace S epochOf rho hn).IsCall y j →
        (projectedTrace S epochOf rho hn).deadline y j
          (max ((projectedTrace S epochOf rho hn).time i) g) (S.params (pubOf E) hn).Δ ≤
          (projectedTrace S epochOf rho hn).time j →
        (projectedTrace S epochOf rho hn).MsgDeliveredBy y j
            ((projectedTrace S epochOf rho hn).time i)
          (max ((projectedTrace S epochOf rho hn).time i) g) m :=
  fun x i m hx hs y j hy hr hd => projectedTrace_message_service_upTo S epochOf rho hn hv hnet
    x i m hx hs y j hy hr hd (hd.trans (projectedTrace_call_le_horizon S epochOf rho hn hv hr))

end Consensus.Goldilocks.Dynasty.Simulation
end
