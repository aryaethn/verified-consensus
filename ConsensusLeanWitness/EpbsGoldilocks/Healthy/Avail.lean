module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Ticks

@[expose] public section

/-! # Healthy kit: HK is admissible for its released envelopes

The availability `availH b τ`: some envelope of payload `b` was released in HK by `τ`. Its clauses:

* service: an honest release makes the payload available (`availH_of_release`), availability
  persists, and held envelopes are sampled in time (`ServOk`, `serviceR_of`);
* sample soundness: every sample a node holds after any event is of a payload released by the
  sample's time (`SampW`, one fold over the run);
* both oracles: every tally an event adds, for every block of the node's held chain, a HEAD or PTC
  majority for its FULL status means the payload was released by the tally's time (`OrW`). A tally
  frame is the chain frame of an infix of that chain (`FrS`), and extension only grows with the
  tree, so the chain's counts bound the frame's. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

/-- The envelopes HK releases: payload key and release time. -/
noncomputable def envRel : List (PayloadId × Time) := (relOf w0 esH).filterMap fun x =>
  match x.2.2.msg with
  | .data (.ac (.envelope P)) => some (envKey P, x.2.1)
  | _ => none

/-- The kit's availability: an envelope of the payload was released by the time. -/
def availH (b : PayloadId) (τ : Time) : Prop := ∃ x ∈ envRel, x.1 = b ∧ x.2 ≤ τ

noncomputable instance (b : PayloadId) (τ : Time) : Decidable (availH b τ) := by
  unfold availH; infer_instance

theorem availH_mono {b : PayloadId} {t u : Time} (h : availH b t) (htu : t ≤ u) : availH b u := by
  obtain ⟨x, hx, hb, ht⟩ := h
  exact ⟨x, hx, hb, ht.trans htu⟩

theorem availH_of_release (h : HKOk) {v : VH} {o : PH.Object} {t : Time} {P : Envelope N}
    (hr : RH.2.releases v o t) (hm : o.msg = .data (.ac (.envelope P))) :
    availH (envKey P) t := by
  obtain ⟨i, hs, ho⟩ := hr
  have hmem : (v, t, o) ∈ relOf w0 esH := by
    rcases hs with he | ⟨p, he⟩
    · exact mem_relOf_of h.1 he ho
    · exact mem_relOf_of h.1 he ho
  refine ⟨(envKey P, t), List.mem_filterMap.2 ⟨_, hmem, ?_⟩, rfl, le_rfl⟩
  simp only [hm]

theorem hk_serviceR (h : HKOk) (hs : ServOk) (hc : CutTimeOk) : ServiceR RH availH := by
  apply serviceR_of RH availH
    (fun v B P o t _ _ hb hr hm _ => (payloadId_of_binds hb) ▸ availH_of_release h hr hm)
    (fun _ _ _ hb htu _ => availH_mono hb htu) rfl rfl
  intro z hz v x hx hxz
  rw [atCut_final h v, loc_ac] at hx
  obtain ⟨hx', y, hy, hyk, hyt⟩ := hs z (List.mem_range.2 hz) v x hx hxz
  refine ⟨cutH z, ?_, hc z (List.mem_range.2 hz), ?_, y, ?_, hyk, hyt⟩
  · rw [events_RH]; exact cutH_le hz
  · rw [atCut_cutH h hz, loc_ac]; exact hx'
  · rw [atCut_cutH h hz, loc_ac]; exact hy

/-! ## Sample soundness -/

/-- Every sample of every node of `w` is of an available payload. -/
def SampAt (w : Wd) : Prop := ∀ v : VH, ∀ y ∈ (w v).S.ac.observations, availH y.1 y.2

noncomputable instance (w : Wd) : Decidable (SampAt w) := by unfold SampAt; infer_instance

/-- `SampAt` before every event of the list and after the last. -/
def SampW : Wd → List Ev → Prop
  | w, [] => SampAt w
  | w, e :: es => SampAt w ∧ SampW (stepE w e).1 es

noncomputable instance decSampW : ∀ (w : Wd) (es : List Ev), Decidable (SampW w es)
  | w, [] => by unfold SampW; infer_instance
  | w, e :: es => by
    unfold SampW
    haveI := decSampW (stepE w e).1 es
    infer_instance

theorem sampW_take : ∀ (es : List Ev) (w : Wd) (i : Nat), SampW w es → SampAt (simW w (es.take i))
  | [], w, _, h => by rw [List.take_nil]; exact h
  | e :: es, w, 0, h => h.1
  | e :: es, w, i + 1, h => sampW_take es (stepE w e).1 i h.2

theorem hk_sampleSound (h : HKOk) (hs : SampW w0 esH) : SampleSound RH availH := by
  intro v i _ _ b τ hb
  rw [atCut_eq h] at hb
  exact sampW_take esH w0 i hs v (b, τ) hb

/-! ## The oracles -/

/-- The oracle conditions for the tallies event `e` adds, over each node's held chain. -/
def OrAt (w : Wd) (e : Ev) : Prop := ∀ v : VH, ∀ q ∈ talW w e v, ∀ B ∈ ((stepE w e).1 v).S.E,
  ((participantsC q.heads).card < 2 * (actualC ((stepE w e).1 v).S.E q.heads ⟨B.root, .full⟩).card →
    availH (payloadId B) q.time) ∧
  ∀ p ∈ q.ptc, B.slot = q.slot →
    (participantsC p).card < 2 * scoreC p (· = ⟨B.root, B.acPayload.bid.digest, true⟩) →
    availH (payloadId B) q.time

noncomputable instance (w : Wd) (e : Ev) : Decidable (OrAt w e) := by
  unfold OrAt; infer_instance

/-- `OrAt` at every event of the list. -/
def OrW : Wd → List Ev → Prop
  | _, [] => True
  | w, e :: es => OrAt w e ∧ OrW (stepE w e).1 es

noncomputable instance decOrW : ∀ (w : Wd) (es : List Ev), Decidable (OrW w es)
  | _, [] => isTrue trivial
  | w, e :: es => by
    unfold OrW
    haveI := decOrW (stepE w e).1 es
    infer_instance

theorem orW_at : ∀ (es : List Ev) (w : Wd) {i : Nat} {e : Ev}, OrW w es → es[i]? = some e →
    OrAt (simW w (es.take i)) e
  | [], _, _, _, _, he => by cases he
  | e' :: es, w, 0, e, h, he => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at he
    subst he; exact h.1
  | e' :: es, w, i + 1, e, h, he => orW_at es (stepE w e').1 h.2 he

variable {n : Nat}

theorem extends_mono {Φ Ψ : Frame n} (h : ∀ B ∈ Φ.tree, B ∈ Ψ.tree) {x y : Node}
    (hx : Extends Φ x y) : Extends Ψ x y := by
  induction hx with
  | refl => exact .refl
  | tail _ hab ih =>
    obtain ⟨B, hB, hr, hc⟩ := hab
    exact ih.tail ⟨B, h B hB, hr, hc.imp id fun ⟨h1, C, hC, h2⟩ => ⟨h1, C, h C hC, h2⟩⟩

theorem actual_mono {Φ Ψ : Frame n} (h : ∀ B ∈ Φ.tree, B ∈ Ψ.tree) (V : Declaration n Node)
    (x : Node) : Confirmation.actual Φ V x ⊆ Confirmation.actual Ψ V x := by
  classical
  unfold Confirmation.actual
  refine Finset.image_subset_image (Finset.monotone_filter_right _ fun v _ hv => ?_)
  obtain ⟨he, B, hB, hr⟩ := hv
  exact ⟨extends_mono h he, B, h B hB, hr⟩

theorem Sym.Ok.chainE {S : Sym} (h : S.Ok) : Chain S.E := chain_map (FrameOk.chain h)

/-- A tally of the event at `i` has a chain frame of an infix of the node's chain after it. -/
theorem tally_frame (h : HKOk) {i : Nat} {e : Ev} (he : esH[i]? = some e) {v : VH} {q : Tally N}
    (hq : q ∈ talW (simW w0 (esH.take i)) e v) :
    ∃ c F hr, q.frame = chainFrame c F hr ∧ c <:+: ((stepE (simW w0 (esH.take i)) e).1 v).S.E ∧
      ((stepE (simW w0 (esH.take i)) e).1 v).S.Ok := by
  have hg := good_sim h.1 (i + 1) v
  rw [simW_take_succ he] at hg
  have hq' : q ∈ ((stepE (simW w0 (esH.take i)) e).1 v).S.ac.tallies :=
    List.mem_of_mem_take (List.mem_reverse.1 hq)
  obtain ⟨c, F, hr, hf, hc⟩ := hg.fr q hq'
  exact ⟨c, F, hr, hf, hc, hg.ok⟩

theorem hk_headOracle (h : HKOk) (ho : OrW w0 esH) : HeadOracle RH availH := by
  intro v i hi q hq _ B hB
  dsimp only
  intro hmaj
  rw [events_RH] at hi
  have he : esH[i]? = some esH[i] := List.getElem?_eq_getElem hi
  rw [talliesAt_eq h he] at hq
  obtain ⟨c, F, hr, hf, hc, hok⟩ := tally_frame h he hq
  rw [hf] at hB hmaj
  have hBE := hc.subset hB
  have hsub := actual_mono (Φ := chainFrame c F hr)
    (Ψ := chainFrame ((stepE (simW w0 (esH.take i)) esH[i]).1 v).S.E F hr)
    (fun B hB => hc.subset (mem_tree.1 hB)) q.heads ⟨B.root, .full⟩
  erw [hok.chainE.actual_eq] at hsub
  refine (orW_at esH w0 ho he v q hq B hBE).1 ?_
  rw [← participants_eq]
  exact lt_of_lt_of_le hmaj (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))

theorem hk_ptcOracle (h : HKOk) (ho : OrW w0 esH) : PtcOracle RH availH := by
  intro v i hi q hq _ p hp B hB hs hmaj
  rw [events_RH] at hi
  have he : esH[i]? = some esH[i] := List.getElem?_eq_getElem hi
  rw [talliesAt_eq h he] at hq
  obtain ⟨c, F, hr, hf, hc, -⟩ := tally_frame h he hq
  rw [hf] at hB
  refine (orW_at esH w0 ho he v q hq B (hc.subset hB)).2 p hp hs ?_
  rw [← participants_eq, ← score_eq]
  exact hmaj

theorem hk_admissible (h : HKOk) (hs : ServOk) (hc : CutTimeOk) (hsm : SampW w0 esH)
    (ho : OrW w0 esH) : Admissible epH RH availH :=
  ⟨hk_ptcOracle h ho, hk_headOracle h ho, hk_serviceR h hs hc, hk_sampleSound h hsm⟩

end Consensus.EpbsGoldilocks.Healthy

end
