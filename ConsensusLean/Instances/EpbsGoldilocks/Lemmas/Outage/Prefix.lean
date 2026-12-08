module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.TreeFrom
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Attest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CacheQuorum
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore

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
  ∀ (r : (epbsSystem ep V).Run) avail T b₀ b₁, CleanRun r → Relayed r avail →
    OutagePolicy r T b₀ b₁ → b₀ ≤ r.2.horizon → ACServiceBefore r b₀ → PrefixKernel r b₀

theorem outagePrefixSupply_iff : OutagePrefixSupply ep V ↔
    ∀ (r : (epbsSystem ep V).Run) avail T b₀ b₁, CleanRun r → Relayed r avail →
      OutagePolicy r T b₀ b₁ → b₀ ≤ r.2.horizon → ACServiceBefore r b₀ → PrefixKernel r b₀ := by
  rfl

/-- Preserve the exact source read, including when its provenance runs through
the finalized cache. Later prefix votes extend the same refined source. -/
theorem outage_prefix_vote_line (supply : OutagePrefixSupply ep V) (clean : CleanRun r)
    {avail : PayloadId → Time → Prop} (adm : Relayed r avail)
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

/-- A holder already covered by finality at event start needs no lock to cast
above the protected node. Replay may advance the cast's finalized root further. -/
theorem outage_cast_of_finalized_at_cut (clean : CleanRun r) {i : Nat}
    {v : HeadVote (Fintype.card V)} (hem : EmittedAt r v i) {a : Node}
    (cover : RunExtends r a ⟨(Reads.atCut r (r.2.key v.signer) i).node.fg.F.root, .pending⟩) :
    RunExtends r a v.target := by
  obtain ⟨q, hq, hv, hh⟩ := emittedAt_iff.mp hem
  have hi := emittedAt_lt_length clean.1 hem
  have hy : r.2.point.HonestAt (r.2.key v.signer) (evtTime r i) :=
    (head_cast_sends clean.1 hq hv).2.1.symm ▸ hh
  obtain ⟨e, he, ℓ, hc, _, hf⟩ := Family.mem_talliesAt_frame clean.1 hq hv
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp he
  have hanc := finalized_anc_fgBeforeCall (List.getElem?_eq_some_iff.mp hp).1.le
    (fun k _ => fgBeforeCall_honestBlocks clean.1 hi hy (p := k))
  have hr := reachable_fgBeforeCall (r := r) (r.2.key v.signer) i 0
  have hF := fgBeforeCall_honestBlocks clean.1 hi hy (p := 0)
    (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  have hpath := runExtends_pending_of_anc (honestChildBinds clean.1 clean.2) hF hanc .pending
  apply cast_extends_below_root clean.1 hi hy hq hv
  rw [hf, acCall_frame_eq_replay hp hc]
  exact cover.trans hpath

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

theorem OutageLiveFastCompatible.mono {a : Node} {cut cut' : Nat}
    (h : OutageLiveFastCompatible r a cut) (hle : cut' ≤ cut) : OutageLiveFastCompatible r a cut' :=
  fun y i hi => h y i (hi.trans_le hle)

private theorem run_extends_of_frame_subset {Φ : Frame (Fintype.card V)}
    (htree : ∀ B ∈ Φ.tree, ∃ C ∈ HonestBlocks r, eraseBlock C = eraseBlock B)
    {D : Beacon (Fintype.card V)} (hD : D ∈ Φ.tree)
    {x z : Node} (hxz : Extends Φ x z) : RunExtends r x z := by
  obtain ⟨G, hG, _⟩ := htree D hD
  refine ⟨G, hG, Relation.ReflTransGen.mono ?_ _ _ hxz⟩
  rintro u v ⟨C, hC, hr, hedge⟩
  obtain ⟨C', hC', heC⟩ := htree C hC
  have hrC : C'.root = C.root := congrArg (·.root) heC
  refine ⟨C', hC', hrC.trans hr, ?_⟩
  rcases hedge with ⟨hu, hv, hn⟩ | ⟨hp, E, hE, hEr, hbind⟩
  · exact Or.inl ⟨hu, hv.trans hrC.symm, hn⟩
  · obtain ⟨E', hE', heE⟩ := htree E hE
    have hrE : E'.root = E.root := congrArg (·.root) heE
    have hb : ChildBinds (eraseBlock C) (eraseBlock E) u.status := hbind
    rw [← heC, ← heE] at hb
    exact Or.inr ⟨hp, E', hE', hrE.trans hEr, hb⟩

/-- A domain projection is an ancestor of its stored fast target. For compatibility
alone, no envelope or sample durability is needed in this step. Those inputs and
FULL-line viability are needed to keep the projection *above* the protected node. -/
theorem outageLiveFastCompatible_of_stored (clean : CleanRun r) {a : Node} {cut : Nat}
    (stored : ∀ y i, i < cut → r.2.point.HonestAt y (evtTime r i) → ∀ e ∈ eventLog r y i,
      ∀ ℓ, e.cut = .ac ℓ → ℓ.call = .toFG →
      (∀ B ∈ (eraseFrame ℓ.frame).tree, ∃ C ∈ HonestBlocks r, eraseBlock C = eraseBlock B) ∧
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

/-- Source-lock compatibility only needs the writing confirmation. A fast lock
may be written earlier in the very event whose `toFG` call uses it. -/
theorem outageLiveFastCompatible_of_writers (clean : CleanRun r) {a : Node} {cut : Nat}
    (writers : ∀ y i, i < cut → r.2.point.HonestAt y (evtTime r i) →
      ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y i))),
        (eventLog r y i)[p]? = some e → ∀ ℓ, e.cut = .ac ℓ → ℓ.call = .toFG →
        ∀ m ∈ e.acPre.locks, m.fast →
          (Family.params (Reads.atCut r y i)).slot (evtTime r i) ≤ m.slot + 2 →
          ∀ v j q x, WrittenBy r m (i + 1) v j q x → CompatibleNodes r a x) :
    OutageLiveFastCompatible r a cut := by
  apply outageLiveFastCompatible_of_stored clean
  intro y i hi hy e he ℓ hℓ hc
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp he
  have hil := (isCall_of_log_index (List.getElem?_eq_some_iff.mp hp).1).1
  have hsub := fgBeforeCall_honestBlocks clean.1 hil hy (p := p)
  constructor
  · rw [acCall_frame_eq_replay hp hℓ]
    rintro _ ⟨C, hC, rfl⟩
    exact ⟨C, hsub hC.1, rfl⟩
  · intro l hl hf hs
    obtain ⟨v, j, q, x, hw, _⟩ := entry_fastLock_writer clean.1 hy hp hl hf
    obtain ⟨_, _, _, _, _, _, _, below⟩ := writtenBy_iff.mp hw
    rcases writers y i hi hy p e hp ℓ hℓ hc l hl hf hs v j q x hw with h | h
    · exact run_extends_total clean h below
    · exact Or.inr (below.trans h)

open Classical in
/-- The source selected by `toFG` is below a recent live fast target. Its own
refined status is retained here; mapping the source to a beacon in the FG call
does not identify the two statuses at that root. -/
theorem outage_toFG_source_compatible (clean : CleanRun r) {a : Node} {cut : Nat}
    (locks : OutageLiveFastCompatible r a cut) {y : V} {i : Nat} (hi : i < cut)
    (hy : r.2.point.HonestAt y (evtTime r i)) {e : LogEntry (Family.params (Reads.atCut r y i))}
    (he : e ∈ eventLog r y i) {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (hℓ : e.cut = .ac ℓ) (hc : ℓ.call = .toFG)
    (htree : ∀ B ∈ (eraseFrame ℓ.frame).tree, ∃ C ∈ HonestBlocks r, eraseBlock C = eraseBlock B)
    {B : Beacon (Fintype.card V)}
    (hB : ((epbsAC (Family.params (Reads.atCut r y i))).toFG e.acPre ℓ.frame (evtTime r i)).2 =
      some B) :
    B ∈ (eraseFrame ℓ.frame).tree ∧ ∃ x : Node, B.root = x.root ∧ CompatibleNodes r a x := by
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
    obtain ⟨hmem, hroot⟩ := AC.beacon_spec (sp := sp) (Φ := Φ) ⟨D, hD.1, hDr⟩
    refine ⟨hmem, x, hroot, ?_⟩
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
    (hℓ : e.cut = .ac ℓ) (hc : ℓ.call = .toFG)
    (htree : ∀ B ∈ (eraseFrame ℓ.frame).tree, ∃ C ∈ HonestBlocks r, eraseBlock C = eraseBlock B)
    {E B : Beacon (Fintype.card V)}
    (hB : ((epbsAC (Family.params (Reads.atCut r y i))).toFG e.acPre ℓ.frame (evtTime r i)).2 =
      some B)
    (entry : ∀ st, RunExtends r ⟨E.root, .pending⟩ ⟨B.root, st⟩)
    : CompatibleNodes r a ⟨E.root, .pending⟩ := by
  obtain ⟨_, x, hBr, source⟩ :=
    outage_toFG_source_compatible clean locks hi hy he hℓ hc htree hB
  have hEx : RunExtends r ⟨E.root, .pending⟩ x := by
    rw [show x = ⟨B.root, x.status⟩ by rw [hBr]]
    exact entry x.status
  rcases source with hax | hxa
  · exact run_extends_total clean hax hEx
  · exact Or.inr (hEx.trans hxa)

private theorem mem_middle_duty {α β γ : Type} (f : β → α → β × List γ)
    (start : β) (pre post : List α) (d : α) {e : γ}
    (he : e ∈ (f (CallLog.foldLog f start pre).1 d).2) :
    e ∈ (CallLog.foldLog f start (pre ++ d :: post)).2 := by
  let step := fun (r : β × List γ) a => let u := f r.1 a; (u.1, r.2 ++ u.2)
  change e ∈ ((pre ++ d :: post).foldl step (start, [])).2
  rw [List.foldl_append, List.foldl_cons]
  have keep (xs : List α) (w : β × List γ) (h : e ∈ w.2) : e ∈ (xs.foldl step w).2 := by
    induction xs generalizing w with
    | nil => exact h
    | cons a xs ih => exact ih (step w a) (List.mem_append_left _ h)
  exact keep post _ (List.mem_append_right _ he)

open Goldilocks Model Family FGProjection in
/-- A released row and its AC source come from the same `.attest` duty and use
its actual mid-tick store, not the pre-tick store or a reconstructed head. -/
theorem outage_attest_logged_entry {v : V} {j : Nat} {t : Time}
    (hs : r.2.SendsAt v j t) {o : Wire.Object (Fintype.card V)} (ho : o ∈ r.2.releasesAt j)
    {a : FG.Att (Fintype.card V)} (hm : o.msg = .data (.fg a)) :
    ∃ pre post, (protoOf (epbsFamily ep) r.1).duties t = pre ++ .attest :: post ∧
      r.2.events[j]? = some (.tick v t) ∧ r.1.awake v t = true ∧
      let L := (Family.tickPre r v j t pre).1.st
      ∃ (B : Beacon (Fintype.card V)) (Λ : FG.Record),
        (L.node.record.createAtt L.key (L.node.fg.σ (L.node.fg.σ B.root).Th)) = some (a, Λ) ∧
        ∃ e ∈ eventLog r v j, ∃ ℓ, e.cut = .ac ℓ ∧ ℓ.call = .toFG ∧
          ℓ.frame = Node.frame L.node ∧ e.acPre = L.node.ac ∧
          ((epbsAC (params (Reads.atCut r v j))).toFG e.acPre ℓ.frame (evtTime r j)).2 =
            some B := by
  obtain ⟨he, _, haw, hsel, pre, post, hsplit, hatt⟩ := RunCuts.released_fg_attest r.2 hs ho hm
  refine ⟨pre, post, hsplit, he, haw, ?_⟩
  intro L
  let P := protoOf (epbsFamily ep) r.1
  let nd := r.2.stateBefore j v
  let start : CallLog.EngineNode ep r.1 := ⟨P.clock nd.st t (mempool r.2.inbox v t), nd.seen⟩
  let mid := (CallLog.runDutiesLog r.2 v start pre).1.1
  have hstate := congrArg (fun x => x.1.st) (CallLog.runDutiesLog_state r.2 v start pre)
  have hmid : mid.st = L :=
    hstate.trans (congrArg (fun x => x.1.st) (Family.tickPre_eq r v j t pre)).symm
  have hmida : Calls.AttestsAt mid.st a := hstate.symm ▸ hatt
  obtain ⟨hp, B, Λ, hB, hsign⟩ := Calls.attestsAt_iff.mp hmida
  let ℓ : ACLabel (epbsAC (params mid.st)) := ⟨.toFG, Node.frame mid.st.node, []⟩
  let e : LogEntry (params mid.st) := ⟨.duty .attest, .ac ℓ, mid.st.node.ac,
    (Node.acToFG mid.st.node mid.st.time).1.ac⟩
  have hact : e ∈ (CallLog.actLog mid.st .attest).2 := by
    classical
    simp only [CallLog.actLog, hp, hB, hsign]
    exact List.mem_append_left _ (List.mem_singleton_self _)
  have hduty : e ∈ (CallLog.dutyStepLog r.2 v mid .attest).2 := by
    simp only [CallLog.dutyStepLog, hsel, ↓reduceIte]
    exact List.mem_append_left _ hact
  have hlog : e ∈ (CallLog.runDutiesLog r.2 v start (P.duties t)).2 := by
    change P.duties t = pre ++ .attest :: post at hsplit
    rw [hsplit]
    exact mem_middle_duty _ _ _ _ _ hduty
  have he' : e ∈ eventLog r v j := by
    simp only [eventLog, he, CallLog.tickLog, haw, ↓reduceIte]
    exact List.mem_append_left _ hlog
  obtain ⟨_, _, htime⟩ := Family.nodeStepOn_tickPre r
    ((Family.nodeLift_true _).on fun _ => True).toStep v he haw trivial hsplit trivial
  have hjt : evtTime r j = t := by simp only [evtTime, Model.Run.cutTime, he]; rfl
  refine ⟨B, Λ, ?_, e, he', ℓ, rfl, rfl, ?_, ?_, ?_⟩
  · rw [← hmid]
    exact hsign
  · change Node.frame mid.st.node = Node.frame L.node
    rw [hmid]
  · change mid.st.node.ac = L.node.ac
    rw [hmid]
  · have hm : mid.st.time = t :=
      (congrArg (fun U : Local ep (pubOf r.1) => U.time) hmid).trans htime
    rw [hjt, ← hm]
    exact hB

open Goldilocks in
private theorem outage_store_onBlock_sub {P : Goldilocks.Params} {A : NodeAC P}
    (L : NodeState A) (hr : L.fg.Reachable A.genesisPayload)
    (k : Fin P.n) (t : Time) (B : A.Blk) :
    L.fg.tree ⊆ (Node.onBlock k L t B).1.fg.tree := by
  classical
  unfold Node.onBlock
  split
  · exact Set.Subset.rfl
  · split
    · exact Set.Subset.rfl
    · rename_i st hst
      change L.fg.tree ⊆ st.tree
      rw [(Store.tree_grows _ _ _ _ hr).1 B st hst]
      exact Set.subset_insert _ _

open Goldilocks Model Family in
/-- The signing store embeds in the honest block universe via the same tick's exit cut. -/
private theorem outage_tick_pre_honest (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {t : Time} (he : r.2.events[j]? = some (.tick v t))
    (hon : r.2.point.HonestAt v (evtTime r j)) (awake : r.1.awake v t = true)
    {pre post : List Duty} (hds : (protoOf (epbsFamily ep) r.1).duties t = pre ++ post) :
    (Family.tickPre r v j t pre).1.st.node.fg.tree ⊆ HonestBlocks r := by
  let A := (Family.tickPre r v j t pre).1.st
  have hgrow : NodeStepOn
      (fun x => ∃ w τ o, (r.2.releases w o τ ∨ r.2.receives w o τ) ∧ x ∈ o.parts) (fun _ => True)
      (fun L => A.node.fg.tree ⊆ L.node.fg.tree) := by
    refine ⟨?_, ?_, fun _ _ _ _ h _ _ => h, ?_, ?_, fun _ _ _ _ h _ => h⟩
    · intro L U _ _ h _ hn B hB
      rw [hn]
      exact h hB
    · intro L U _ _ h _ hf _ B hB
      rw [show U.node.fg.tree = L.node.fg.tree from congrArg Store.tree hf]
      exact h hB
    · intro L B hchain _ h _ _
      exact h.trans (outage_store_onBlock_sub L.node (AC.nodeChain_iff.mp hchain).1 L.key L.time B)
    · intro L a hchain _ h _
      change A.node.fg.tree ⊆ (L.node.fg.onAttestation a).tree
      rw [(Store.tree_grows _ _ _ _ (AC.nodeChain_iff.mp hchain).1).2 a]
      exact h
  have hstep := Family.nodeStepOn_tickPost r hgrow v he awake trivial hds
    (show A.node.fg.tree ⊆ A.node.fg.tree from Set.Subset.rfl)
  have hj := Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp he).choose
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  exact fun B hB => ⟨v, j + 1, evtTime r j, hj, hl.cutTime_mono 0 (j + 1) (by omega) hj,
    fun k hk => hl.cutTime_mono (k + 1) (j + 1) hk hj, hon, hstep hB⟩

open Goldilocks Model Family in
/-- Recover the target entry named by an honest released row. Both the entry
and the selected refined source are witnessed in the signing duty's store. -/
theorem outage_attest_entry_source (clean : CleanRun r) {p : Node} {cut : Nat}
    (locks : OutageLiveFastCompatible r p cut) {v : V} {j : Nat} {t : Time}
    (hj : j < cut) (hy : r.2.point.HonestAt v (evtTime r j))
    (hs : r.2.SendsAt v j t) {o : Wire.Object (Fintype.card V)} (ho : o ∈ r.2.releasesAt j)
    {a : FG.Att (Fintype.card V)} (hm : o.msg = .data (.fg a)) :
    ∃ E ∈ HonestBlocks r, E.root = a.T ∧ ∃ x, CompatibleNodes r p x ∧
      RunExtends r ⟨E.root, .pending⟩ x := by
  obtain ⟨pre, post, hsplit, he, haw, B, Λ, hsign, e, hlog, ℓ, hcut, hcall, hframe, _, hB⟩ :=
    outage_attest_logged_entry hs ho hm
  let L := (Family.tickPre r v j t pre).1.st
  have hheld := outage_tick_pre_honest clean.1 he hy haw
    (show (protoOf (epbsFamily ep) r.1).duties t = pre ++ (.attest :: post) from hsplit)
  have htree : ∀ B ∈ (eraseFrame ℓ.frame).tree,
      ∃ C ∈ HonestBlocks r, eraseBlock C = eraseBlock B := by
    rw [hframe]
    rintro _ ⟨C, hC, rfl⟩
    exact ⟨C, hheld hC.1, rfl⟩
  obtain ⟨hBmem, x, hroot, hcompat⟩ :=
    outage_toFG_source_compatible clean locks hj hy hlog hcut hcall htree hB
  rw [hframe] at hBmem
  obtain ⟨C, hC, hCB⟩ := hBmem
  obtain ⟨_, hchain, _⟩ := Family.nodeStepOn_tickPre r
    ((Family.nodeLift_true _).on fun _ => True).toStep v he haw trivial hsplit trivial
  obtain ⟨hr, hbound, _, _⟩ := AC.nodeChain_iff.mp hchain
  have hCr : C.root = B.root := congrArg (·.root) hCB
  have hsign' : L.node.record.createAtt L.key (L.node.fg.σ (L.node.fg.σ C.root).Th) =
      some (a, Λ) := by rw [hCr]; exact hsign
  obtain ⟨E, hE, hEr, hEC, _, _, _, _⟩ := ProtocolBlocks.entry_of_createAtt hr hC.1 hsign'
  have hCx : C.root = x.root := hCr.trans hroot
  have path : Extends ⟨HonestBlocks r, E, ∅⟩ ⟨E.root, .pending⟩ ⟨C.root, .pending⟩ := by
    clear * - hEC hheld hbound
    induction hEC with
    | refl => exact .refl
    | tail _ edge ih =>
      obtain ⟨hP, hQ, hpar⟩ := edge
      obtain ⟨s, hb⟩ := boundTree_iff.mp hbound _ hQ _ hP hpar
      have hn : s ≠ .pending := by rintro rfl; exact hb.2.2
      have h₁ : RefinedEdge ⟨HonestBlocks r, E, ∅⟩ ⟨_, .pending⟩ ⟨_, s⟩ :=
        ⟨_, hheld hP, rfl, Or.inl ⟨rfl, rfl, hn⟩⟩
      exact (ih.tail h₁).tail ⟨_, hheld hP, rfl, Or.inr ⟨rfl, _, hheld hQ, rfl, hb⟩⟩
  refine ⟨E, hheld hE, hEr, x, hcompat, E, hheld hE, ?_⟩
  rw [show x = ⟨C.root, x.status⟩ by rw [hCx]]
  exact path.trans (split_extends (hheld hC.1) .pending x.status (fun h => (h rfl).elim))

open Goldilocks Model in
/-- An honest release strictly before the cut names a compatible pending entry,
whether or not any particular observer has collected the row. -/
theorem outage_released_row_pending_compatible (clean : CleanRun r) {p : Node} {cut : Nat}
    (locks : OutageLiveFastCompatible r p cut) {a : FG.Att (Fintype.card V)} {j : Nat} {t : Time}
    {o : Wire.Object (Fintype.card V)} (hj : j < cut) (hs : r.2.SendsAt (r.2.key a.val) j t)
    (ho : o ∈ r.2.releasesAt j) (hm : o.msg = .data (.fg a))
    (hon : r.2.point.HonestAt (r.2.key a.val) (evtTime r j)) :
    CompatibleNodes r p ⟨a.T, .pending⟩ := by
  obtain ⟨E, _, hE, x, hx, hEx⟩ := outage_attest_entry_source clean locks hj hon hs ho hm
  rw [← hE]
  rcases hx with hpx | hxp
  · exact run_extends_total clean hpx hEx
  · exact Or.inr (hEx.trans hxp)

/-- A non-genesis FG cache has an honest row naming that cache. Honesty is
at the observation time, not the horizon; the quorum is the FG population. -/
theorem outage_cache_honest_row (hout : OutagePolicy r T b₀ b₁) {v : V} {i : Nat} {t : Time}
    (ht : 0 ≤ t) (horizon : t ≤ r.2.horizon) {X : Beacon (Fintype.card V)}
    (hX : X = (Reads.atCut r v i).node.fg.J ∨ X = (Reads.atCut r v i).node.fg.F)
    (nonGenesis : X.root ≠ ep.genesisRoot) :
    ∃ Z ∈ (Reads.atCut r v i).node.fg.tree, ∃ a ∈ Z.fgPayload,
      a.T = X.root ∧ r.2.point.HonestAt (r.2.key a.val) t := by
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)).1
  rcases ProtocolBlocks.cache_quorum hr X hX with hg | ⟨Q, hQ, rows⟩
  · exact (nonGenesis hg).elim
  obtain ⟨k, hk, hon⟩ := outage_fg_quorum_honest hout ht horizon Q hQ
  obtain ⟨Z, hZ, a, ha, hak, hax⟩ := rows k hk
  exact ⟨Z, hZ, a, ha, hax, hak.symm ▸ hon⟩

open Goldilocks Model FGProjection.Calls FGProjection.RunCuts in
/-- A row honest at the observation cut was released by its signer before that cut. -/
theorem outage_held_row_released (hv : (epbsSystem ep V).Valid r)
    {v : V} {i : Nat} (hi : i ≤ r.2.events.length) {Z : Beacon (Fintype.card V)}
    (hZ : Z ∈ (Reads.atCut r v i).node.fg.tree) {a : Goldilocks.FG.Att (Fintype.card V)}
    (ha : a ∈ Z.fgPayload) (hon : r.2.point.HonestAt (r.2.key a.val) (r.2.cutTime i)) :
    ∃ j < i, ∃ t o, r.2.SendsAt (r.2.key a.val) j t ∧ o ∈ r.2.releasesAt j ∧
      o.msg = .data (.fg a) := by
  have hn : 0 < (pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨v⟩
  obtain ⟨o, ho, x, hx, hxa, hxm⟩ :=
    ((treeFrom_stateBefore r.2 (hn' := hn) i v).prov hZ).attestation ha
  have hsrc : Src r.2 v i x :=
    allParts_iff.mp ((held_iff.mp (held_stateBefore r.2 i v)).1 o ho) x hx
  have honBefore (j : Nat) (hj : j < i) : r.2.key a.val ∉ r.2.faultyAt (evTime r.2 j) := by
    have hk : j < r.2.events.length := hj.trans_le hi
    have he : evTime r.2 j = evtTime r j := by
      rw [evTime_of (List.getElem?_eq_getElem hk)]
      simp only [evtTime, Run.cutTime, List.getElem?_eq_getElem hk]
    rw [he]
    have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
    exact fun hf => hon (r.2.faultyAt_mono (hl.cutTime_mono (j + 1) i hj hi) hf)
  rcases (src_iff r.2).mp hsrc with ⟨j, hj, O, τ, he, hxO⟩ | ⟨j, hj, τ, hs, hxr⟩
  · have hτ : evTime r.2 j = τ := evTime_of he
    obtain ⟨j', hj', t, hsend, hrel⟩ :=
      signed_part_released r.2 hv (Or.inr he) hxO hxa (hτ ▸ honBefore j hj)
    exact ⟨j', hj'.trans_lt hj, t, x, hsend, hrel, hxm⟩
  · obtain ⟨j', hj', t, hsend, hrel⟩ := signed_part_released r.2 hv (Or.inl ⟨hs, hxr⟩)
      (Model.Obj.Contains.refl x) hxa (sendsAt_time r.2 hs ▸ honBefore j hj)
    exact ⟨j', hj'.trans_lt hj, t, x, hsend, hrel, hxm⟩

open Goldilocks Model in
/-- A cache quorum contains a good row if non-good honest rows were released
in the observation lookback and every row of a retained holder is good.
The row predicate can use historical source provenance, not just the cache root. -/
theorem outage_cache_has_good_row (hv : (epbsSystem ep V).Valid r)
    (hout : OutagePolicy r T b₀ b₁) {v : V} {i : Nat} (hi : i ≤ r.2.events.length)
    {X : Beacon (Fintype.card V)}
    (hX : X = (Reads.atCut r v i).node.fg.J ∨ X = (Reads.atCut r v i).node.fg.F)
    (nonGenesis : X.root ≠ ep.genesisRoot) {Good : FG.Att (Fintype.card V) → Prop} :
    let t := r.2.cutTime i
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    (∀ Y ∈ (Reads.atCut r v i).node.fg.tree, ∀ a ∈ Y.fgPayload, a.T = X.root →
      r.2.key a.val ∈ (r.2.point.retain t).readyAt c t → Good a) →
    (∀ Y ∈ (Reads.atCut r v i).node.fg.tree, ∀ a ∈ Y.fgPayload, a.T = X.root →
      ¬ Good a → r.2.point.HonestAt (r.2.key a.val) t →
      ∀ j < i, ∀ u o, r.2.SendsAt (r.2.key a.val) j u → o ∈ r.2.releasesAt j →
        o.msg = .data (.fg a) → max 0 (t - η) ≤ u) →
    ∃ Y ∈ (Reads.atCut r v i).node.fg.tree, ∃ a ∈ Y.fgPayload, a.T = X.root ∧ Good a := by
  classical
  intro t η c holder stale
  let R := (r.2.point.retain t).readyAt c t
  let A := (r.2.point.retain t).awakeIn (max 0 (t - η)) t
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)).1
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  rcases ProtocolBlocks.cache_quorum hr X hX with hg | ⟨Q, hQ, rows⟩
  · exact (nonGenesis hg).elim
  by_contra! hbad
  have charged : Q.map r.2.key.toEmbedding ⊆ R ∪ A ∪ r.2.point.faultyAt t := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hx
    by_cases hf : r.2.key k ∈ r.2.point.faultyAt t
    · exact Finset.mem_union_right _ hf
    obtain ⟨Y, hY, a, ha, rfl, hT⟩ := rows k hk
    obtain ⟨j, hj, u, o, hs, ho, hm⟩ := outage_held_row_released hv hi hY ha hf
    obtain ⟨_, _, _, he, haw, _⟩ := outage_attest_logged_entry hs ho hm
    have ht : evtTime r j = u := by simp only [evtTime, Model.Run.cutTime, he, Model.Event.time]
    have hu : u ≤ t := ht ▸ laws.cutTime_mono (j + 1) i hj hi
    have haA : r.2.key a.val ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u,
      stale Y hY a ha hT (hbad Y hY a ha hT) hf j hj u o hs ho hm, hu, hf, haw⟩
    exact Finset.mem_union_left _ (Finset.mem_union_right _ haA)
  obtain ⟨k, hk, hR⟩ := outage_fg_quorum_holder_of_charged hout
    (laws.cutTime_mono 0 i (Nat.zero_le i) hi) (laws.cutTime_le_horizon i hi) Q hQ charged
  obtain ⟨Y, hY, a, ha, rfl, hT⟩ := rows k hk
  exact hbad Y hY a ha hT (holder Y hY a ha hT hR)

open Goldilocks Model in
/-- Every held row honest at this cut names a PENDING entry comparable to the
protected line. This applies to progress rows as well as cache quorum rows. -/
theorem outage_held_row_pending_compatible (clean : CleanRun r) {p : Node} {v : V}
    {i : Nat} (hi : i ≤ r.2.events.length) (locks : OutageLiveFastCompatible r p i)
    {Z : Beacon (Fintype.card V)} (hZ : Z ∈ (Reads.atCut r v i).node.fg.tree)
    {a : FG.Att (Fintype.card V)} (ha : a ∈ Z.fgPayload)
    (hon : r.2.point.HonestAt (r.2.key a.val) (r.2.cutTime i)) :
    CompatibleNodes r p ⟨a.T, .pending⟩ := by
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r clean.1
  obtain ⟨j, hj, t, o, hs, ho, hm⟩ := outage_held_row_released clean.1 hi hZ ha hon
  have hjh : r.2.point.HonestAt (r.2.key a.val) (evtTime r j) :=
    fun hf => hon (r.2.faultyAt_mono (hl.cutTime_mono (j + 1) i hj hi) hf)
  exact outage_released_row_pending_compatible clean locks hj hs ho hm hjh

open Goldilocks Model in
/-- Even a row first held during this event was signed before the event: it
cannot be collected from the later attest duty. The outer induction's lock
compatibility through the pre-event cut is enough for the call store. -/
theorem outage_replayed_row_pending_compatible (clean : CleanRun r) {p : Node} {v : V}
    {i q : Nat} (hi : i + 1 ≤ r.2.events.length) (locks : OutageLiveFastCompatible r p i)
    {Z : Beacon (Fintype.card V)} (hZ : Z ∈ (fgBeforeCall r v i q).tree)
    {a : FG.Att (Fintype.card V)} (ha : a ∈ Z.fgPayload)
    (hon : r.2.point.HonestAt (r.2.key a.val) (r.2.cutTime (i + 1))) :
    CompatibleNodes r p ⟨a.T, .pending⟩ := by
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r clean.1
  have hn : 0 < (pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨v⟩
  have hheld := (fgBeforeCall_tree_bounds v i q).2 hZ
  obtain ⟨j, hj, t, o, hs, ho, hm⟩ := held_att_released_before_of_cut clean.1 hn hi hheld ha hon
  have hjh : r.2.point.HonestAt (r.2.key a.val) (evtTime r j) :=
    fun hf => hon (r.2.faultyAt_mono (hl.cutTime_mono (j + 1) (i + 1) (by omega) hi) hf)
  exact outage_released_row_pending_compatible clean locks hj hs ho hm hjh

open Goldilocks Model in
/-- A non-genesis justified or finalized root is the entry named by an honest
attestation from before the cut, below that duty's compatible refined source. -/
theorem outage_cache_entry_source (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁)
    {p : Node} {v : V} {i : Nat} (hi : i ≤ r.2.events.length)
    (locks : OutageLiveFastCompatible r p i) {X : Beacon (Fintype.card V)}
    (hX : X = (Reads.atCut r v i).node.fg.J ∨ X = (Reads.atCut r v i).node.fg.F)
    (nonGenesis : X.root ≠ ep.genesisRoot) :
    ∃ E ∈ HonestBlocks r, E.root = X.root ∧ ∃ x, CompatibleNodes r p x ∧
      RunExtends r ⟨E.root, .pending⟩ x := by
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r clean.1
  obtain ⟨Z, hZ, a, ha, hT, hon⟩ := outage_cache_honest_row hout
    (hl.cutTime_mono 0 i (Nat.zero_le i) hi) (hl.cutTime_le_horizon i hi) hX nonGenesis
  obtain ⟨j, hj, t, o, hs, ho, hm⟩ := outage_held_row_released clean.1 hi hZ ha hon
  have hjh : r.2.point.HonestAt (r.2.key a.val) (evtTime r j) :=
    fun hf => hon (r.2.faultyAt_mono (hl.cutTime_mono (j + 1) i hj hi) hf)
  obtain ⟨E, hE, hET, hx⟩ := outage_attest_entry_source clean locks hj hjh hs ho hm
  exact ⟨E, hE, hET.trans hT, hx⟩

/-- Cache compatibility at PENDING follows from the historical live-lock invariant.
It does not assert that a FULL ancestor is still viable in the current FG frame. -/
theorem outage_cache_pending_compatible (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁)
    {p : Node} {v : V} {i : Nat} (hi : i ≤ r.2.events.length)
    (locks : OutageLiveFastCompatible r p i) {X : Beacon (Fintype.card V)}
    (hX : X = (Reads.atCut r v i).node.fg.J ∨ X = (Reads.atCut r v i).node.fg.F)
    (nonGenesis : X.root ≠ ep.genesisRoot) : CompatibleNodes r p ⟨X.root, .pending⟩ := by
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r clean.1
  obtain ⟨Z, hZ, a, ha, hT, hon⟩ := outage_cache_honest_row hout
    (hl.cutTime_mono 0 i (Nat.zero_le i) hi) (hl.cutTime_le_horizon i hi) hX nonGenesis
  exact hT ▸ outage_held_row_pending_compatible clean hi locks hZ ha hon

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
