module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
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

/-- OB-L at the actual FG-source call: a recent live fast target is comparable
with the protected refined node. This is about the domain projection of a lock,
not just its stored beacon or its stored target. -/
def OutageLiveFastCompatible (r : (epbsSystem ep V).Run) (a : Node) (cut : Nat) : Prop :=
  ∀ y i, i < cut → r.2.point.HonestAt y (evtTime r i) → ∀ e ∈ eventLog r y i,
    ∀ ℓ, e.cut = .ac ℓ → ℓ.call = .toFG →
    let sp := Family.params (Reads.atCut r y i)
    let t := evtTime r i
    ∀ l ∈ AC.live sp (eraseState e.acPre) (eraseFrame ℓ.frame) t,
      l.fast → sp.slot t ≤ l.slot + 2 → CompatibleNodes r a l.target

private theorem run_extends_of_frame_subset {Φ : Frame (Fintype.card V)}
    (htree : Φ.tree ⊆ HonestBlocks r) {D : Beacon (Fintype.card V)} (hD : D ∈ Φ.tree)
    {x z : Node} (hxz : Extends Φ x z) : RunExtends r x z := by
  refine ⟨D, htree hD, Relation.ReflTransGen.mono ?_ _ _ hxz⟩
  rintro u v ⟨C, hC, hr, hedge | ⟨hp, E, hE, hEr, hbind⟩⟩
  · exact ⟨C, htree hC, hr, Or.inl hedge⟩
  · exact ⟨C, htree hC, hr, Or.inr ⟨hp, E, htree hE, hEr, hbind⟩⟩

/-- A domain projection is an ancestor of its stored fast target. For compatibility
alone, no envelope or sample durability is needed in this step. Those inputs and
FULL-line viability are needed to keep the projection *above* the protected node. -/
theorem outageLiveFastCompatible_of_stored (clean : CleanRun r) {a : Node} {cut : Nat}
    (stored : ∀ y i, i < cut → r.2.point.HonestAt y (evtTime r i) → ∀ e ∈ eventLog r y i,
      ∀ ℓ, e.cut = .ac ℓ → ℓ.call = .toFG →
      (eraseFrame ℓ.frame).tree ⊆ HonestBlocks r ∧
      ∀ l ∈ (eraseState e.acPre).locks, l.fast →
        (Family.params (Reads.atCut r y i)).slot (evtTime r i) ≤ l.slot + 2 →
        CompatibleNodes r a l.target) :
    OutageLiveFastCompatible r a cut := by
  intro y i hi hy e he ℓ hℓ hc sp t l hl hf hs
  obtain ⟨htree, hstored⟩ := stored y i hi hy e he ℓ hℓ hc
  obtain ⟨m, hm, _, ⟨D, hD, _⟩, hslot, hfast, _, _, hbelow⟩ := AC.mem_live hl
  have hlm := run_extends_of_frame_subset htree hD hbelow
  rcases hstored m hm (hfast ▸ hf) (hslot ▸ hs) with ham | hma
  · exact run_extends_total clean ham hlm
  · exact Or.inr (hlm.trans hma)

open Classical in
/-- The source selected by `toFG` is below a recent live fast target. Its own
refined status is retained here; mapping the source to a beacon in the FG call
does not identify the two statuses at that root. -/
theorem outage_toFG_source_compatible (clean : CleanRun r) {a : Node} {cut : Nat}
    (locks : OutageLiveFastCompatible r a cut) {y : V} {i : Nat} (hi : i < cut)
    (hy : r.2.point.HonestAt y (evtTime r i)) {e : LogEntry (Family.params (Reads.atCut r y i))}
    (he : e ∈ eventLog r y i) {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (hℓ : e.cut = .ac ℓ) (hc : ℓ.call = .toFG) (htree : (eraseFrame ℓ.frame).tree ⊆ HonestBlocks r)
    {B : Beacon (Fintype.card V)}
    (hB : ((epbsAC (Family.params (Reads.atCut r y i))).toFG e.acPre ℓ.frame (evtTime r i)).2 =
      some B) :
    ∃ x : Node, B.root = x.root ∧ CompatibleNodes r a x := by
  let sp := Family.params (Reads.atCut r y i)
  let Φ := eraseFrame ℓ.frame
  let A := eraseState e.acPre
  let t := evtTime r i
  change (if AC.joined sp A t then _ else none) = some B at hB
  by_cases hj : AC.joined sp A t
  · rw (config := {transparency := .default}) [ite_eq_left hj] at hB
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hB
    obtain ⟨⟨D, hD, hDr, _⟩, l, hl, hf, hs, hxl⟩ := (Confirmation.deepest_spec hx).1
    have hrun := run_extends_of_frame_subset htree hD.1 hxl
    refine ⟨x, (AC.beacon_spec (sp := sp) (Φ := Φ) ⟨D, hD.1, hDr⟩).2, ?_⟩
    rcases locks y i hi hy e he ℓ hℓ hc l hl hf hs with hal | hla
    · exact run_extends_total clean hal hrun
    · exact Or.inr (hrun.trans hla)
  · rw (config := {transparency := .default}) [ite_eq_right hj] at hB
    cases hB

/-- A row sourced by this actual call is comparable at PENDING once its refined
entry ancestry is supplied. Lifting a beacon path to that ancestry requires
the committed child bindings, not an identification of FULL and EMPTY. -/
theorem outage_pending_compatible_of_source (clean : CleanRun r) {a : Node} {cut : Nat}
    (locks : OutageLiveFastCompatible r a cut) {y : V} {i : Nat} (hi : i < cut)
    (hy : r.2.point.HonestAt y (evtTime r i)) {e : LogEntry (Family.params (Reads.atCut r y i))}
    (he : e ∈ eventLog r y i) {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (hℓ : e.cut = .ac ℓ) (hc : ℓ.call = .toFG) (htree : (eraseFrame ℓ.frame).tree ⊆ HonestBlocks r)
    {E B : Beacon (Fintype.card V)}
    (hB : ((epbsAC (Family.params (Reads.atCut r y i))).toFG e.acPre ℓ.frame (evtTime r i)).2 =
      some B)
    (entry : ∀ st, RunExtends r ⟨E.root, .pending⟩ ⟨B.root, st⟩)
    : CompatibleNodes r a ⟨E.root, .pending⟩ := by
  obtain ⟨x, hBr, source⟩ := outage_toFG_source_compatible clean locks hi hy he hℓ hc htree hB
  have hEx : RunExtends r ⟨E.root, .pending⟩ x := by
    rw [show x = ⟨B.root, x.status⟩ by rw [hBr]]
    exact entry x.status
  rcases source with hax | hxa
  · exact run_extends_total clean hax hEx
  · exact Or.inr (hEx.trans hxa)

/-- Restart clears the short-lived vote pools, not the matching envelope and
positive observation used by FULL domain membership. -/
theorem outage_readyPayload_after_restart {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {k : Fin sp.n} {B : Beacon sp.n}
    (ready : ReadyPayload B A.holds A.sampled id) :
    let U := ((epbsAC sp).step k A Φ t .restart).1
    ReadyPayload B U.holds U.sampled id := ready

open Classical in
/-- Directional lock protection is stronger than OB-L. If the protected node
is still in the domain below the stored target, the live projection cannot
regress beneath it. For FULL, the domain premise needs both viable FG ancestry
and a retained matching envelope and observation. -/
theorem outage_live_fast_covers {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {a : Node} {m : Lock}
    (finite : Φ.tree.Finite) (roots : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (stored : m ∈ A.locks) (expiry : sp.slot t ≤ m.expiry) (fast : m.fast)
    (recent : sp.slot t ≤ m.slot + 2) (rooted : ∃ B ∈ Φ.tree, B.root = m.target.root)
    (domain : AC.domain sp A Φ Φ.tree a) (covers : Extends Φ a m.target) :
    ∃ l ∈ AC.live sp A Φ t, l.fast ∧ sp.slot t ≤ l.slot + 2 ∧ Extends Φ a l.target := by
  obtain ⟨l, hl, hslot, hfast, _, hcover⟩ :=
    AC.exists_live finite roots stored expiry rooted domain covers
  exact ⟨l, hl, hfast.symm ▸ fast, hslot.symm ▸ recent, hcover⟩

end Consensus.EpbsGoldilocks

end
