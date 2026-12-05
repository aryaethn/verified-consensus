module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.EpbsGoldilocks

open Consensus.ProtocolBlocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}

open Classical in
/-- A retained HEAD from a non-equivocating seat is the exact stamped ballot,
not an equivocation pair. Target resolution is separate. -/
theorem AC.stamped_head_of_retained {n : Nat} {A : State n} {v : HeadVote n} {d : Time}
    (hret : RetainedBefore A (.head v) d)
    (huniq : ∀ a u b w, (a, u) ∈ A.heads → (b, w) ∈ A.heads →
      a.slot = v.slot → b.slot = v.slot → a.signer = v.signer → b.signer = v.signer → a = b) :
    ∃ u < d, (v, u) ∈ A.heads := by
  have pair {a : HeadVote n}
      (ha : a ∈ (A.heads.filter fun e => e.2 < d).map Prod.fst) :
      ∃ u < d, (a, u) ∈ A.heads := by
    obtain ⟨⟨b, u⟩, hb, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hbu, hu⟩ := List.mem_filter.mp hb
    exact ⟨u, of_decide_eq_true hu, hbu⟩
  change Pool.counts (A.heads.filter fun e => e.2 < d) v at hret
  unfold Pool.counts at hret
  rcases hret with h | ⟨a, ha, b, hb, hne, has, hbs, hak, hbk⟩
  · exact pair h
  · obtain ⟨u, _, hau⟩ := pair ha
    obtain ⟨w, _, hbw⟩ := pair hb
    exact (hne (huniq a u b w hau hbw has hbs hak hbk)).elim

/-- Pool provenance rules out two ballots of an honest signer in one slot,
so equivocation cannot stand in for the retained ballot at this cut. -/
theorem stamped_head_atCut_of_honest (hv : (epbsSystem ep V).Valid r)
    {y : V} {j : Nat} {v : HeadVote (Fintype.card V)} {d : Time}
    (hj : j ≤ r.2.events.length) (honest : r.2.point.HonestAt (r.2.key v.signer) (r.2.cutTime j))
    (hret : RetainedBefore (Reads.atCut r y j).node.ac (.head v) d) :
    ∃ u < d, (v, u) ∈ (Reads.atCut r y j).node.ac.heads := by
  apply AC.stamped_head_of_retained hret
  intro a u b w ha hb has hbs hak hbk
  obtain ⟨i, _, hi⟩ := pool_ballot_emitted hv hj ha (hak.symm ▸ honest)
  obtain ⟨k, _, hk⟩ := pool_ballot_emitted hv hj hb (hbk.symm ▸ honest)
  exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) a b i k hi hk
    (hak.trans hbk.symm) (has.trans hbs.symm)

/-- Supply the restricted kernel on the original run; no all-run Sleepy premise. -/
def OutagePrefixSupply (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (r : (epbsSystem ep V).Run) avail T b₀ b₁, CleanRun r → Admissible ep r avail →
    OutagePolicy r T b₀ b₁ → b₀ ≤ r.2.horizon → ACServiceBefore r b₀ → PrefixKernel r b₀

/-- Preserve the exact source read, including when its provenance runs through
the finalized cache. Later prefix votes extend the same refined source. -/
theorem outage_prefix_vote_line (supply : OutagePrefixSupply ep V) (clean : CleanRun r)
    {avail : PayloadId → Time → Prop} (adm : Admissible ep r avail)
    (h : OutagePolicy r T b₀ b₁) (pre : ACServiceBefore r b₀)
    (hn : 0 < (Model.pubOf r.1).n) {t : Time} (ht : b₁ + 9 * r.1.ΔAC ≤ t)
    (horizon : t ≤ r.2.horizon) {x : V} (hx : ReadyRead ep r x T) :
    let a := confirmedRead r x T
    let sp := clock ep (Model.pubOf r.1) hn
    a = ⟨ep.genesisRoot, .pending⟩ ∨ RunExtends r a ⟨ep.genesisRoot, .pending⟩ ∨
      ∃ s P, OriginBy r T s P ∧ s + ep.k < coverLabel sp b₀ ∧ RunExtends r a P ∧
        ∀ y i p v, HonestHeadAt r y i p v → evtTime r i ≤ b₀ → s < v.slot →
          RunExtends r a v.target := by
  obtain ⟨_, hlag, hstop, _⟩ := h.1
  have hΔ := r.1.ΔAC_pos
  change T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ at hlag
  have hTb : T ≤ b₀ := (le_add_of_nonneg_right (by positivity)).trans hlag
  have hb : b₀ ≤ r.2.horizon := hstop.trans (by linarith)
  have kernel := supply r avail T b₀ b₁ clean adm h hb pre
  let a := confirmedRead r x T
  let sp := clock ep (Model.pubOf r.1) hn
  have pack {s P} (origin : OriginBy r T s P) (hs : 4 * r.1.ΔAC * s ≤ T)
      (ha : RunExtends r a P) :
      ∃ s P, OriginBy r T s P ∧ s + ep.k < coverLabel sp b₀ ∧ RunExtends r a P ∧
        ∀ y i p v, HonestHeadAt r y i p v → evtTime r i ≤ b₀ → s < v.slot →
          RunExtends r a v.target := by
    exact ⟨s, P, origin, (outage_restored_window h hn).1 s hs, ha,
      fun y i p v hv htime hslot =>
        ha.trans (kernel.voteLine s P (origin.mono hTb) y i p v hv htime hslot)⟩
  rcases kernel.readOrigin x T hTb hx with he | ⟨s, P, ho, hs, ha⟩ | ⟨hf, he | ⟨s, P, ho, hs, ha⟩⟩
  · exact Or.inl he
  · exact Or.inr (Or.inr (pack ho hs ha))
  · exact Or.inr (Or.inl (he ▸ hf))
  · exact Or.inr (Or.inr (pack ho hs (hf.trans ha)))

/-- A pre-stop fast-lock origin and the source of the read are comparable.
Taking ancestors of either, as `live` and `toFG` do, cannot create a conflict. -/
theorem PrefixKernel.compatible_below_origins {b : Time} (kernel : PrefixKernel r b)
    (clean : CleanRun r) {s l : Nat} {P Q a u : Node} (hP : OriginBy r b s P)
    (hQ : OriginBy r b l Q) (ha : RunExtends r a P) (hu : RunExtends r u Q) :
    CompatibleNodes r a u := by
  rcases kernel.origins s l P Q hP hQ with hPQ | hQP
  · exact run_extends_total clean (ha.trans hPQ) hu
  · exact run_extends_total clean ha (hu.trans hQP)

end Consensus.EpbsGoldilocks

end
