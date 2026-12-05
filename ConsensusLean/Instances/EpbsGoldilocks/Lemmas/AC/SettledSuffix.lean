module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledRecord
import ConsensusLean.Lemmas.Model.Candidates

/-! # The final suffix of an event

The records after an event's last outbox-draining duty, of its drained candidates and then of its
gossip, keep a final node final; in particular they queue nothing (`final_releaseAll`). A retry
over the whole queue leaves every queued item blocked (`retry_all_missing`). -/

public section

namespace Consensus.EpbsGoldilocks.Family

open Wire Model

variable {ep : EpbsParams} {p : Model.Public}

/-- A candidate safe to record on a final node. -/
def FinalCand (L : Local ep p) (o : Object p.n) : Prop :=
  CandOK L o.msg ∨ Forwarding o ∨ o.msg = .data .forwarded ∨
    (L.atTick = true ∧ ∃ a, o.msg = .data (.fg a))

theorem finalCand_iff {L : Local ep p} {o : Object p.n} :
    FinalCand L o ↔ CandOK L o.msg ∨ Forwarding o ∨ o.msg = .data .forwarded ∨
      (L.atTick = true ∧ ∃ a, o.msg = .data (.fg a)) := Iff.rfl

/-- The store's blocks after an attestation. -/
theorem onAttestation_blocks {sp : Goldilocks.AC.ACParams}
    (st : Goldilocks.Store sp.toParams (epbsAC sp).Payload) (a : Goldilocks.FG.Att sp.n) :
    (st.onAttestation a).blocks = st.blocks := by
  unfold Goldilocks.Store.onAttestation
  split <;> rfl

/-- **An own attestation recorded at a tick on a final node** queues nothing and keeps it final. -/
theorem final_record_att {s : Nat} {L : Local ep p} (hF : FinalOK s L) (ht : L.atTick = true)
    (o : Object p.n) (ds : List (Item p.n × Nat)) {a : Goldilocks.FG.Att p.n}
    (hm : o.msg = .data (.fg a)) :
    (recordOwn L o ds).outbox = L.outbox ∧ FinalOK s (recordOwn L o ds) ∧
      Mono L (recordOwn L o ds) ∧ (Sett L → Sett (recordOwn L o ds)) ∧
      (recordOwn L o ds).atTick = L.atTick := by
  classical
  obtain ⟨ho, hq, -, hh, hs, hn, hls⟩ := finalOK_iff.mp hF
  have hnote : noteProposals L [o] ds = L :=
    noteProposals_of_not_item L o ds (fun _ _ i _ h => by rw [hm] at h; cases h)
  -- the ingested node: unchanged, or the attestation added to the store
  have hI : ∃ U : Local ep p, ingest L o ds = U ∧ U.outbox = L.outbox ∧ U.key = L.key ∧
      U.time = L.time ∧ U.released = L.released ∧ U.offered = L.offered ∧
      U.reservations = L.reservations ∧ U.atTick = L.atTick ∧ U.node.ac = L.node.ac ∧
      (U.node = L.node ∨ U.node = {L.node with fg := L.node.fg.onAttestation a}) := by
    have hF' : ¬ Forwarding o := by
      rintro ⟨t, h | ⟨m', h⟩⟩ <;> rw [hm] at h <;> cases h
    have hM : ¬ missingDependency L o := by
      rintro ⟨i, hi, -⟩; rw [hm] at hi; cases hi
    unfold ingest
    by_cases hS : o ∈ L.seen
    · simp only [hF', hS, ↓reduceIte]
      exact ⟨L, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩
    by_cases hU : futureSlot L o
    · simp only [hF', hS, hU, ↓reduceIte]
      exact ⟨L, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩
    simp only [hF', hS, hU, hM, ↓reduceIte, hm]
    split
    · refine ⟨_, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr rfl⟩
      change L.outbox ++ [] = L.outbox
      rw [List.append_nil]
    · exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩
  obtain ⟨U, hU, uo, uk, ut, ur, uf, ures, ua, uac, un⟩ := hI
  have hr := (AC.nodeChain_iff.mp hn).1
  have hfr : Goldilocks.Node.frame U.node = Goldilocks.Node.frame L.node := by
    rcases un with h | h
    · rw [h]
    · rw [h]; exact frame_onAttestation hn a
  have hqU : QuietRelease U := QuietRelease.of_inputs hq uk ut ur uf ures (by rw [uac])
    (by rw [uac, hfr, ut])
  obtain ⟨cs, hcs⟩ := release_of_quiet hqU
  have hrec : recordOwn L o ds = {U with releaseChecks := cs} := by
    unfold recordOwn
    rw [hnote, hU, hcs]
    simp only [ht, ↓reduceIte, hm]
    rfl
  rw [hrec]
  have hnU : AC.NodeChain (sp := params L) U.node := by
    rcases un with h | h
    · rw [h]; exact hn
    · rw [h]; exact AC.nodeChain_fgAttestation hn a
  have hlU : AC.LockSlot (sp := params L) s U.node := by
    rcases un with h | h
    · rw [h]; exact hls
    · rw [h]; exact AC.lockSlot_keep hls ((Goldilocks.Store.tree_grows _ _ _ L.node.fg hr).2 a) rfl
  have hhU : Headers U := by
    have hf : U.node.fg.blocks = L.node.fg.blocks := by
      rcases un with h | h
      · rw [h]
      · rw [h]; exact onAttestation_blocks L.node.fg a
    rw [headers_iff] at hh ⊢
    intro e he
    rw [uac] at he
    obtain ⟨h1, h2, B, hB, hBe⟩ := hh e he
    exact ⟨h1, h2, B, by rw [hf]; exact hB, hBe⟩
  refine ⟨uo, finalOK_iff.mpr ⟨by rw [← ho]; exact uo,
    QuietRelease.of_inputs hqU rfl rfl rfl rfl rfl rfl rfl,
    fun h => absurd (ua.symm.trans h) (by rw [ht]; exact Bool.noConfusion), hhU.of_eq rfl rfl,
    by rw [← hs]; change (params L).slot U.time = _; rw [ut], hnU, hlU⟩,
    mono_iff.mpr ⟨uk, ut, by rw [ur], by rw [uac],
      ⟨[], by change U.node.ac.heads = _; rw [uac]; rfl⟩,
      fun h => by change U.node.ac.voted = _; rw [uac]; exact h⟩,
    fun h => (h.of_same uk ut uac hfr).of_same rfl rfl rfl rfl, ua⟩

/-- **`final_recordOwn_outbox_stable`.** The records of a list of candidates, each safe on a
final node in slot `s`, keep the node final in slot `s`; so its outbox stays empty. -/
theorem final_releaseAll {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)
    (v : V) (s : Nat) (nd : Model.Node (protoOf (epbsFamily ep) r.1))
    (cs : List (Object (Fintype.card V))) (hF : FinalOK s nd.st)
    (hc : ∀ c ∈ cs, FinalCand nd.st c) :
    FinalOK s (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd cs).1.st := by
  refine (releaseAll_invariant_digests r v (fun L => FinalOK s L ∧ ∀ c ∈ cs, FinalCand L c) nd cs
    (fun L o ho hL => ?_) ⟨hF, hc⟩).1
  obtain ⟨hF', hc'⟩ := hL
  have step : ∀ U, FinalOK s U → Mono L U → (Sett L → Sett U) → U.atTick = L.atTick →
      FinalOK s U ∧ ∀ c ∈ cs, FinalCand U c := by
    intro U hF'' hm hs ha
    refine ⟨hF'', fun c hcc => ?_⟩
    rcases hc' c hcc with h | h | h | ⟨h1, h2⟩
    · exact Or.inl (h.mono hm hs)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨ha.trans h1, h2⟩))
  rcases hc' o (releaseAll_subset _ _ _ _ o ho) with h | h | h | ⟨h1, a, h2⟩
  · obtain ⟨-, h3, h4, h5, h6⟩ := final_record hF' o _ (Or.inl h); exact step _ h3 h4 h5 h6
  · obtain ⟨-, h3, h4, h5, h6⟩ := final_record hF' o _ (Or.inr (Or.inl h))
    exact step _ h3 h4 h5 h6
  · obtain ⟨-, h3, h4, h5, h6⟩ := final_record hF' o _ (Or.inr (Or.inr h))
    exact step _ h3 h4 h5 h6
  · obtain ⟨-, h3, h4, h5, h6⟩ := final_record_att hF' h1 o _ h2; exact step _ h3 h4 h5 h6

end Consensus.EpbsGoldilocks.Family

end
