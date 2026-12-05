module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.OlderHeadRun

/-! # A strict FULL majority at an honest cast makes the next proposer ready

At an honest HEAD cast of slot `k + 1`, if FULL at a beacon `B` of the cast frame has a strict
majority of the cast's slot-`k` participants (`participants < 2f`), then `B`'s payload is ready at
the slot-`k + 1` proposal's read. Counting gives an honest held ballot extending `⟨B, FULL⟩` (an
honest majority of participants, each honest one holding one ballot: `castHonestMajority`); its
voter sampled `B`'s payload before `ts k + Δ`, and the sample reaches the proposer through
`SampleSound`, the relayed envelope and `ServiceR` (`honestFull_proposalReady`).

This is the readiness half of the older FULL condition shared by the strict-majority arm of every
FULL eligibility rule; it reads neither `parentViable` nor head viability. -/

public section

namespace Consensus.EpbsGoldilocks

/-- `Finset.mem_filter` with the decidability instance found by unification. -/
private theorem mem_filter'' {α : Type} {s : Finset α} {p : α → Prop} {inst : DecidablePred p}
    {a : α} : a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter α p inst s a

open Classical in
/-- **A strict FULL majority carries an honest FULL ballot.** With an honest majority of `J`'s
participants and honest participants holding at most one ballot, `participants < 2f` for
`⟨B, FULL⟩` gives an honest supported ballot of `J` extending `⟨B, FULL⟩`: otherwise the FULL count
is at most the dishonest participants (wildcard credit goes only to equivocators). -/
theorem honestFull_of_strictMajority {n : Nat} {Φ : Frame n} {J : Declaration n Node}
    {B : Beacon n} (Honest : Fin n → Prop)
    (hMaj : (J.participants.filter fun i => ¬ Honest i).card <
      (J.participants.filter Honest).card)
    (hSingle : ∀ i ∈ J.participants, Honest i → (J.held.filter fun v => v.signer = i).card ≤ 1)
    (hlt : J.participants.card < 2 * J.score (Extends Φ ⟨B.root, .full⟩) true) :
    ∃ v ∈ J.held, v ∈ J.support ∧ Honest v.signer ∧ Extends Φ ⟨B.root, .full⟩ v.target := by
  by_contra hno
  push Not at hno
  have hcard := Finset.card_filter_add_card_filter_not (s := J.participants) Honest
  have hF : J.score (Extends Φ ⟨B.root, .full⟩) true ≤
      (J.participants.filter fun i => ¬ Honest i).card := by
    unfold Declaration.score
    refine Finset.card_le_card fun i hi => ?_
    rw [mem_filter''] at hi ⊢
    refine ⟨hi.1, fun hH => ?_⟩
    have h2 := hi.2
    simp only at h2
    split at h2
    · exact absurd (hSingle i hi.1 hH) (by omega)
    · obtain ⟨v, hv, hs, hFv⟩ := h2
      rw [mem_filter''] at hv
      exact hno v hv.1 hs (hv.2 ▸ hH) hFv
  omega

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

open Classical in
/-- **A strict FULL majority at an honest cast makes the next proposer ready.** In a healthy run
(service horizon `z`, committee bound from `σ`), at an honest HEAD `a` of slot `k + 1` cast by `z`
at its cast state `A`, with the previous slot's honest ballots relayed: if `⟨B, FULL⟩` (`B` in the
cast frame) has a strict majority of the cast's participants, then `B`'s payload is ready at the
read of the honest slot-`k + 1` proposal `C`. -/
theorem strictFull_proposalReady {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time}
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hzH : z ≤ r.2.horizon) {avail : PayloadId → Time → Prop}
    (hS : ServiceR r avail) (hSS : SampleSound r avail) (hnet : NetService r g z) {σ : Nat}
    (hCH : CommitteeHonestHalf r σ) (hgσ : g ≤ 4 * r.1.ΔAC * σ)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hσa : σ + 2 ≤ a.slot)
    (hRH : RelayedHeads r (a.slot - 1) (r.2.key a.signer) j)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    {i k : Nat} {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hCs : C.slot = k + 1)
    (hak : a.slot = k + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i)) (hz : evtTime r i ≤ z)
    (hg : g ≤ 4 * r.1.ΔAC * k + r.1.ΔAC)
    (hrs : ∀ k' ≤ i, RestartAt r (r.2.key C.proposer) k' →
      evtTime r k' ≤ 4 * r.1.ΔAC * k + r.1.ΔAC)
    (hAwake : r.2.point.AwakeOnClosed (r.2.key C.proposer) (4 * r.1.ΔAC * k)
      (4 * r.1.ΔAC * k + r.1.ΔAC + r.1.ΔAC))
    {B : Beacon (Fintype.card V)} (hB : B ∈ q.frame.tree)
    (hlt : let D :=
        AC.views (Family.params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time false
      D.participants.card < 2 * D.score (Extends q.frame ⟨B.root, .full⟩) true) :
    let L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * (k + 1 : Nat))
    ReadyPayload B L.node.ac.holds L.node.ac.sampled id := by
  obtain ⟨hMaj, hSingle⟩ := castHonestMajority hv hH hzH hCH hgσ ha hjz hσa hRH hA
  obtain ⟨c, hc, -, hck, hext⟩ := honestFull_of_strictMajority _ hMaj hSingle hlt
  exact honestFull_proposalReady hv hnc hS hSS hnet ha hq hA hC hCs hak hy hz hg hrs hAwake hB hc
    hck hext

end Consensus.EpbsGoldilocks

end
