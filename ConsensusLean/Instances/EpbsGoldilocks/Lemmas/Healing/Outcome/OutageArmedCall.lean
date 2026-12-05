module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.OutageCallDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.DomainLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.LockComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy

/-! # The armed node at an actual AC call of the outage

At each logged AC call of an event that holds the retargeted seed lock at `x` with `a ⪯ x`,
either the post-event finalized root covers `a`, or `a` is above the call frame's finalized
root, in that frame, in the call's AC domain, and the lock target `x` is rooted in the frame
(`outage_armed_call`). This is the per-call premise of the outage lock carry.

The finalized root of the call frame is comparable with `a` (a narrow input). When it is above
`a`, it is below the post-event finalized root (`fgBeforeCall_F_anc`). Otherwise the lock
target's block is held by the replayed store (`entry_lock_held`) and above its root, so `a`'s
block lies between them. Viability on that line comes from the honest FG rows being comparable
with `a` (`outage_fg_viable_at_call`, the outage fault bound). Two inputs of the domain stay
named premises: the payload readiness of a FULL `a` that is itself the lock target (the FULL
nodes strictly below the target leave by FULL edges of the replayed store, ready in the call's
pre-state, `precall_full_ready`), and, for a non-PENDING `a`, its stopping witness (a viable head,
or a viable child binding `a`'s status). -/

public section

namespace Consensus.EpbsGoldilocks

open Family Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

private theorem eraseBlock_root_eq {n : Nat} (B : Beacon n) : (eraseBlock B).root = B.root := by
  cases B; rfl

/-- **Every lock target of a logged call's pre-state is held by the replayed store** before
the call: true at the start of the event (the node chain), kept by FG entries (the store only
grows) and by AC calls (which add only targets rooted in their frame, `AC.step_targets`). -/
theorem entry_lock_held (hv : (epbsSystem ep V).Valid r) (y : V) (j : Nat) :
    ∀ (p : Nat) (e : LogEntry (params (Reads.atCut r y j))), (eventLog r y j)[p]? = some e →
      ∀ l ∈ e.acPre.locks, ∃ X ∈ (fgBeforeCall r y j p).tree, X.root = l.target.root := by
  have h0 : fgBeforeCall r y j 0 = (Reads.atCut r y j).node.fg := by simp [fgBeforeCall]
  refine (eventLog_locks_forward (y := y) (j := j)
    (P := fun p ls => ∀ l ∈ ls, ∃ X ∈ (fgBeforeCall r y j p).tree, X.root = l.target.root)
    ?_ ?_).2
  · rw [h0]
    exact (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).2.2.1
  · intro p e he hpre l hl
    have hmono := (fgBeforeCall_mono (r := r) y j (Nat.le_succ p)).1
    cases hc : e.cut with
    | fg f =>
      rw [eventLog_fg_locks (List.mem_of_getElem? he) hc] at hl
      obtain ⟨X, hX, hXr⟩ := hpre l hl
      exact ⟨X, hmono hX, hXr⟩
    | ac ℓ =>
      obtain ⟨self, hstep⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hc
      have hr := reachable_fgBeforeCall (r := r) y j p
      have hf : ℓ.frame = (fgBeforeCall r y j p).toFrame := acCall_frame_eq_replay he hc
      have hR : ∀ X ∈ (eraseFrame ℓ.frame).tree,
          ∃ Y ∈ (fgBeforeCall r y j (p + 1)).tree, Y.root = X.root := by
        rw [hf]
        rintro _ ⟨Q, hQ, rfl⟩
        exact ⟨Q, hmono hQ.1, (eraseBlock_root_eq Q).symm⟩
      have hFt : (eraseFrame ℓ.frame).F ∈ (eraseFrame ℓ.frame).tree := hf ▸ AC.erase_F_mem hr
      have h := AC.step_targets (t := evtTime r j)
        (R := fun ρ => ∃ Y ∈ (fgBeforeCall r y j (p + 1)).tree,
          Y.root = ρ) hR hFt
        (fun l hl => let ⟨X, hX, hXr⟩ := hpre l hl; ⟨X, hmono hX, hXr⟩) self ℓ.call
      rw [hstep] at h
      exact h l hl

private theorem readyPayload_mono {n : Nat} {C : Beacon n} {A B : State n}
    (h : ReadyPayload C A.holds A.sampled id) (he : ∀ x ∈ A.envelopes, x ∈ B.envelopes)
    (ho : ∀ x ∈ A.observations, x ∈ B.observations) : ReadyPayload C B.holds B.sampled id :=
  let ⟨P, ⟨u, hu⟩, hb, ⟨w, hw⟩⟩ := h
  ⟨P, ⟨u, he _ hu⟩, hb, ⟨w, ho _ hw⟩⟩

/-- **A FULL edge of the store replayed to a logged call has its payload ready in the call's
pre-state.** A child stored at the start of the event had its parent's payload ready there
(`full_parent_ready`); a child accepted earlier in the event had it ready at its accepting
entry (`acceptLog_event`); either way the payload pools are kept to the call
(`payload_before_entry`, `payload_entry_mono`). -/
theorem precall_full_ready (hv : (epbsSystem ep V).Valid r) {y : V} {j p : Nat}
    {e : LogEntry (params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {B C : Beacon (Fintype.card V)} (hB : B ∈ (fgBeforeCall r y j p).tree)
    (hC : C ∈ (fgBeforeCall r y j p).tree) (hp : C.parent = some B.root)
    (hf : C.acPayload.parentPayload = some B.acPayload.bid.digest) :
    ReadyPayload B e.acPre.holds e.acPre.sampled id := by
  have hjl : j < r.2.events.length := by
    by_contra hn
    have : eventLog r y j = [] := by
      simp [eventLog, List.getElem?_eq_none_iff.mpr (show r.2.events.length ≤ j by omega)]
    rw [this] at he; cases he
  obtain ⟨hsubj1, -⟩ := fgBeforeCall_F_anc (r := r) y p (Nat.lt_succ_self j)
  have hr1 := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))).1
  have hinj1 := (Goldilocks.Store.accepted_tree _ _ _ _ hr1).2.1.1
  by_cases hCj : C ∈ (Reads.atCut r y j).node.fg.tree
  · -- stored at the start of the event
    have hrj := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).1
    obtain ⟨X, hX, hXr⟩ := Store.parent_held hrj hCj hp
    have hXB : X = B :=
      hinj1 (hsubj1 ((fgBeforeCall_tree_bounds (r := r) y j p).1 hX)) (hsubj1 hB) hXr
    subst hXB
    have hready := full_parent_ready hv hjl.le hCj hp hX hf
    obtain ⟨h1, h2⟩ := payload_before_entry hv y j p e he
    exact readyPayload_mono hready h1 h2
  · -- accepted earlier in the event
    obtain ⟨e', he', hc', ρ, C0, hp0, hC0, hr0⟩ :=
      Family.acceptLog_iff.mp (Family.acceptLog_event hv y j) C (hsubj1 hC) hCj
    have hρ : ρ = B.root := Option.some.inj (hp0.symm.trans hp)
    subst hρ
    have hC0B : C0 = B := Option.some.inj (hC0.symm.trans (hsubj1 hB))
    subst hC0B
    obtain ⟨p', hp'⟩ := List.mem_iff_getElem?.mp he'
    have hle : p' ≤ p := by
      by_contra hlt
      have hacc := fgBeforeCall_of_accepted_block hp' hc'
      obtain ⟨-, -, hnone, -⟩ := Goldilocks.Store.onBlock_fields hacc
      have hCp' := (fgBeforeCall_mono (r := r) y j (show p ≤ p' by omega)).1 hC
      have : (fgBeforeCall r y j p').blocks C.root = some C := hCp'
      rw [hnone] at this; cases this
    obtain ⟨h1, h2⟩ := payload_entry_mono hv y j hp' p e he hle
    exact readyPayload_mono (hr0 hf) h1 h2

private theorem readyPayload_erase {n : Nat} {B : Beacon n} {A : State n}
    (h : ReadyPayload B A.holds A.sampled id) :
    ReadyPayload (eraseBlock B) (eraseState A).holds (eraseState A).sampled id := by
  obtain ⟨P, h1, ⟨b1, b2, b3, b4⟩, h3⟩ := h
  exact ⟨P, h1, ⟨b1, b2, b3.trans (eraseBlock_root_eq B).symm, b4⟩, h3⟩

/-- A FULL node of the call frame with a refined descendant leaves by a FULL edge of the
replayed store, so its payload is ready in the call's pre-state (`precall_full_ready`). -/
private theorem full_edge_ready (hv : (epbsSystem ep V).Valid r) {y : V} {j p : Nat}
    {e : LogEntry (params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : ACLabel (epbsAC (params (Reads.atCut r y j)))} (hc : e.cut = .ac ℓ)
    {B : Beacon (Fintype.card V)} (hB : B ∈ (eraseFrame ℓ.frame).tree) {z : Node}
    (hpath : Extends (eraseFrame ℓ.frame) ⟨B.root, .full⟩ z) (hne : (⟨B.root, .full⟩ : Node) ≠ z) :
    ReadyPayload B (eraseState e.acPre).holds (eraseState e.acPre).sampled id := by
  have hr := reachable_fgBeforeCall (r := r) y j p
  have hf : ℓ.frame = (fgBeforeCall r y j p).toFrame := acCall_frame_eq_replay he hc
  have hΦ : eraseFrame ℓ.frame = eraseFrame (fgBeforeCall r y j p).toFrame := congrArg eraseFrame hf
  have hRoot : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (eraseFrame ℓ.frame).tree := by
    rw [hΦ]; exact AC.erase_injOn hr
  rcases Relation.ReflTransGen.cases_head hpath with heq | ⟨w, edge, -⟩
  · exact absurd heq hne
  obtain ⟨B', hB', hB'r, e1 | ⟨-, C, hC, -, hbind⟩⟩ := edge
  · exact absurd e1.1 (by simp)
  obtain rfl : B' = B := hRoot hB' hB hB'r
  obtain ⟨Bs, hBs, rfl⟩ : ∃ Bs ∈ (fgBeforeCall r y j p).toFrame.tree, eraseBlock Bs = B' := by
    rw [hΦ] at hB'; exact hB'
  obtain ⟨Cs, hCs, rfl⟩ : ∃ Cs ∈ (fgBeforeCall r y j p).toFrame.tree, eraseBlock Cs = C := by
    rw [hΦ] at hC; exact hC
  have hbind' : ChildBinds Bs Cs .full := hbind
  exact readyPayload_erase (precall_full_ready hv he hBs.1 hCs.1 hbind'.1 hbind'.2.2)

/-- **The call's readiness of the FULL nodes at or below a node `a`**, given the readiness of a
terminal FULL `a` alone (`hTop`): every strict FULL ancestor of `a` in the call frame leaves by
a FULL edge of the replayed store (`precall_full_ready`). -/
theorem armed_call_ready (hv : (epbsSystem ep V).Valid r) {y : V} {j p : Nat}
    {e : LogEntry (params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : ACLabel (epbsAC (params (Reads.atCut r y j)))} (hc : e.cut = .ac ℓ) {a : Node}
    (hTop : let Φ := eraseFrame ℓ.frame
      a.status = .full → ∀ B ∈ Φ.tree, B.root = a.root →
        ReadyPayload B (eraseState e.acPre).holds (eraseState e.acPre).sampled id) :
    let Φ := eraseFrame ℓ.frame
    ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ a →
      ReadyPayload B (eraseState e.acPre).holds (eraseState e.acPre).sampled id := by
  intro Φ B hB hpath
  by_cases heq : (⟨B.root, .full⟩ : Node) = a
  · exact hTop (by rw [← heq]) B hB (by rw [← heq])
  · exact full_edge_ready hv he hc hB hpath heq

/-- **No readiness premise below a strictly higher node**: when `a` has a refined descendant
`x ≠ a` in the call frame (such as the held lock target), every FULL node at or below `a`,
`a` included, leaves by a FULL edge of the replayed store. -/
theorem armed_call_ready_below (hv : (epbsSystem ep V).Valid r) {y : V} {j p : Nat}
    {e : LogEntry (params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : ACLabel (epbsAC (params (Reads.atCut r y j)))} (hc : e.cut = .ac ℓ) {a x : Node}
    (hax : Extends (eraseFrame ℓ.frame) a x) (hne : a ≠ x) :
    let Φ := eraseFrame ℓ.frame
    ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ a →
      ReadyPayload B (eraseState e.acPre).holds (eraseState e.acPre).sampled id := by
  intro Φ B hB hpath
  by_cases heq : (⟨B.root, .full⟩ : Node) = a
  · subst heq
    exact full_edge_ready hv he hc hB hax hne
  · exact full_edge_ready hv he hc hB hpath heq

/-- Run ancestry restricted to a replayed call frame (the argument of the outage lock carry's
call extension): a path to a node rooted in the frame, from a node rooted there or from the
frame's finalized root, is a path of the frame. -/
private theorem call_extends (clean : CleanRun r)
    {y : V} {j p : Nat} {e : LogEntry (params (Reads.atCut r y j))}
    {ℓ : ACLabel (epbsAC (params (Reads.atCut r y j)))}
    (he : (eventLog r y j)[p]? = some e) (hℓ : e.cut = .ac ℓ) (hj : HonestCut r y (j + 1))
    {a b : Node} (hb : ∃ B ∈ (eraseFrame ℓ.frame).tree, B.root = b.root)
    (hab : RunExtends r a b) (source : (∃ B ∈ (eraseFrame ℓ.frame).tree, B.root = a.root) ∨
      RunExtends r ⟨ℓ.frame.F.root, .pending⟩ a) :
    Extends (eraseFrame ℓ.frame) a b := by
  let st := fgBeforeCall r y j p
  have hr := reachable_fgBeforeCall (r := r) y j p
  have hf : ℓ.frame = st.toFrame := acCall_frame_eq_replay he hℓ
  rw [hf] at hb source ⊢
  have honest {B : Beacon (Fintype.card V)} (hB : B ∈ st.tree) :=
    store_honest_erased clean.1 hj ((fgBeforeCall_tree_bounds y j p).2 hB)
  obtain ⟨G, _, hpath⟩ := hab
  have h := extends_pullback (Φ := ⟨HonestBlocks r, G, ∅⟩)
    (Ψ := ⟨eraseBlock '' st.tree, eraseBlock st.F, ∅⟩) ?_ ?_ ?_ hpath
  · have ha : ∃ B ∈ (eraseFrame st.toFrame).tree, B.root = a.root := by
      rcases source with ha | ⟨F, _, hFa⟩
      · exact ha
      obtain ⟨_, ⟨E, hE, rfl⟩, hDr⟩ := h.2
      have hsub : st.tree ⊆ HonestBlocks r := fun E hE => (honest hE).2 ▸ (honest hE).1
      obtain ⟨W, hW, hWr, hFW⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩)
        (honestBlocks_root_inj clean) (hsub (Goldilocks.Store.cache_invariants _ _ _ _ hr).1) hFa
      have hWE := honestBlocks_root_inj clean hW (hsub hE) (hWr.trans hDr.symm)
      subst W
      have hFE := ProtocolBlocks.anc_of_anc_universe hr (honestBlocks_coherent clean) hsub hFW hE
      exact ⟨eraseBlock E, ⟨E, ⟨hE, hFE⟩, rfl⟩, hDr⟩
    refine (extends_transport ?_ ?_ ha h.1).1
    · intro X hX Y hY hXY
      obtain ⟨X, hX, rfl⟩ := hX
      obtain ⟨Y, hY, rfl⟩ := hY
      exact honestBlocks_root_inj clean (honest hX).1 (honest hY.1).1 hXY
    · rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ hp
      exact ⟨Y, ⟨hY, hX.2.tail ⟨hX.1, hY, hp⟩⟩, rfl⟩
  · rintro X hX _ ⟨Y, hY, rfl⟩ hXY
    exact honestBlocks_root_inj clean hX (honest hY).1 hXY
  · rintro _ ⟨Y, hY, rfl⟩ X hX hp
    obtain ⟨D, hD, hDr⟩ := Store.parent_held hr hY hp
    exact ⟨D, hD, honestBlocks_root_inj clean (honest hD).1 hX hDr⟩
  · obtain ⟨_, ⟨B, hB, rfl⟩, hBr⟩ := hb
    exact ⟨eraseBlock B, ⟨B, hB.1, rfl⟩, hBr⟩

open Classical in
/-- **The armed node at a logged AC call of the outage.** For a logged AC call of `y` at event
`j` holding the retargeted seed lock at `x`, with `a ⪯ x`: the post-event finalized root covers
`a`, or `a` is above the call frame's finalized root (in the run and in the frame), in the
call's AC domain, and `x` is rooted in the frame. Inputs beyond the run: the honest FG rows of
the replayed store are comparable with `a` (`hrows`, supplied by the outer lock induction), the
call frame's finalized root is comparable with `a` (`hF`), the readiness of a FULL `a` that is
itself the lock target (`hReady`; below a strictly higher target the replayed store supplies it,
`armed_call_ready_below`), and the stopping witness of a non-PENDING `a` (`hTop`). -/
theorem outage_armed_call (clean : CleanRun r) {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) {y : V} {j : Nat} (hj : HonestCut r y (j + 1))
    {a : Node} {seed : Lock} (p : Nat) (e : LogEntry (params (Reads.atCut r y j)))
    (he : (eventLog r y j)[p]? = some e)
    (ℓ : ACLabel (epbsAC (params (Reads.atCut r y j)))) (hc : e.cut = .ac ℓ)
    (x : Node) (hax : RunExtends r a x) (hx : { seed with target := x } ∈ e.acPre.locks)
    (hrows : ∀ Y ∈ (fgBeforeCall r y j p).tree, ∀ row ∈ Y.fgPayload,
      r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (j + 1)) →
      CompatibleNodes r a ⟨row.T, .pending⟩)
    (hF : CompatibleNodes r a ⟨ℓ.frame.F.root, .pending⟩)
    (hReady : let Φ := eraseFrame ℓ.frame
      a = x → a.status = .full → ∀ B ∈ Φ.tree, B.root = a.root →
        ReadyPayload B (eraseState e.acPre).holds (eraseState e.acPre).sampled id)
    (hTop : let Φ := eraseFrame ℓ.frame
      a.status ≠ .pending → ∀ B ∈ Φ.tree, B.root = a.root →
        B ∈ Φ.viableHeads ∨ ∃ C ∈ Φ.viableTree Φ.tree, ChildBinds B C a.status) :
    let sp := params (Reads.atCut r y j)
    let Φ := eraseFrame ℓ.frame
    RunExtends r a ⟨(Reads.atCut r y (j + 1)).node.fg.F.root, .pending⟩ ∨
      (RunExtends r ⟨ℓ.frame.F.root, .pending⟩ a ∧
        Extends Φ ⟨Φ.F.root, .pending⟩ a ∧ AC.domain sp (eraseState e.acPre) Φ Φ.tree a ∧
        ∃ B ∈ Φ.tree, B.root = x.root) := by
  intro sp Φ
  let st := fgBeforeCall r y j p
  have hr := reachable_fgBeforeCall (r := r) y j p
  have hf : ℓ.frame = st.toFrame := acCall_frame_eq_replay he hc
  have hsub : st.tree ⊆ HonestBlocks r := fun _ h =>
    store_subset_honestBlocks clean.1 hj.1 hj.2 ((fgBeforeCall_tree_bounds y j p).2 h)
  have hFst : st.F ∈ st.tree := (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  have hFroot : ℓ.frame.F.root = st.F.root := by rw [hf]; rfl
  rcases hF with haF | hFa
  · -- the call frame's root is above `a`, and below the post-event root
    left
    obtain ⟨hst, hanc⟩ := fgBeforeCall_F_anc (r := r) y p (Nat.lt_succ_self j)
    have hn := Family.nodeChain_atCut r y (j + 1)
    have hHon : (Reads.atCut r y (j + 1)).node.fg.tree ⊆ HonestBlocks r := fun _ h =>
      store_subset_honestBlocks clean.1 hj.1 hj.2 h
    have hFj : (Reads.atCut r y (j + 1)).node.fg.F ∈ (Reads.atCut r y (j + 1)).node.fg.tree :=
      (Goldilocks.Store.cache_invariants _ _ _ _ (AC.nodeChain_iff.mp hn).1).1
    have hstep : RunExtends r ⟨st.F.root, .pending⟩
        ⟨(Reads.atCut r y (j + 1)).node.fg.F.root, .pending⟩ :=
      ⟨_, hHon hFj, honest_extends_of_anc hn hHon ⟨_, hFj, rfl, hanc⟩ _⟩
    rw [hFroot] at haF
    exact runExtends_trans haF hstep
  right
  rw [hFroot] at hFa
  -- the lock target's block is held and above the root
  obtain ⟨X, hX, hXr⟩ := entry_lock_held clean.1 y j p e he _ hx
  have hinj := honestBlocks_root_inj clean
  have hcoh := honestBlocks_coherent clean
  obtain ⟨G, hG, hFx⟩ := runExtends_trans hFa hax
  obtain ⟨X', hX', hX'r, hFX'⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G, ∅⟩) hinj
    (hsub hFst) hFx
  obtain rfl : X = X' := (hinj hX' (hsub hX) (hX'r.trans hXr.symm)).symm
  have hFX := ProtocolBlocks.anc_of_anc_universe hr hcoh hsub hFX' hX
  -- `a`'s block lies between them
  obtain ⟨G', hG', hFa'⟩ := hFa
  obtain ⟨Ta, hTa, hTar, hFTa⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G', ∅⟩) hinj
    (hsub hFst) hFa'
  obtain ⟨G'', hG'', hax'⟩ := hax
  have hax'' : Extends ⟨HonestBlocks r, G'', ∅⟩ ⟨Ta.root, a.status⟩ x := by
    rw [hTar]; exact hax'
  obtain ⟨X'', hX'', hX''r, hTaX⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G'', ∅⟩) hinj hTa
    hax''
  obtain rfl : X = X'' := (hinj hX'' (hsub hX) (hX''r.trans hXr.symm)).symm
  have hTaX' := ProtocolBlocks.anc_of_anc_universe hr hcoh hsub hTaX hX
  have hTast : Ta ∈ st.tree := anc_mem_left hTaX' hX
  have hFTa' := ProtocolBlocks.anc_of_anc_universe hr hcoh hsub hFTa hTast
  have haΦ : ∃ B ∈ Φ.tree, B.root = a.root := by
    rw [show Φ = eraseFrame st.toFrame from congrArg eraseFrame hf]
    exact ⟨eraseBlock Ta, ⟨Ta, ⟨hTast, hFTa'⟩, rfl⟩, (eraseBlock_root_eq Ta).trans hTar⟩
  have hxΦ : ∃ B ∈ Φ.tree, B.root = x.root := by
    rw [show Φ = eraseFrame st.toFrame from congrArg eraseFrame hf]
    exact ⟨eraseBlock X, ⟨X, ⟨hX, hFX⟩, rfl⟩, (eraseBlock_root_eq X).trans hXr⟩
  have hFa_run : RunExtends r ⟨ℓ.frame.F.root, .pending⟩ a := by
    rw [hFroot]; exact ⟨G', hG', hFa'⟩
  have hFΦ : ∃ B ∈ Φ.tree, B.root = (⟨Φ.F.root, .pending⟩ : Node).root := by
    refine ⟨Φ.F, ?_, rfl⟩
    rw [show Φ = eraseFrame st.toFrame from congrArg eraseFrame hf]
    exact AC.erase_F_mem hr
  have hΦF : Φ.F.root = ℓ.frame.F.root := eraseBlock_root_eq _
  have hLocal : Extends Φ ⟨Φ.F.root, .pending⟩ a := by
    rw [hΦF]
    exact call_extends clean he hc hj haΦ hFa_run (Or.inr ⟨G', hG', .refl⟩)
  -- the domain: viability on the line from the root to `a`'s block
  have hFrame : Φ = eraseFrame st.toFrame := congrArg eraseFrame hf
  have hRoot : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) Φ.tree :=
    hFrame.symm ▸ AC.erase_injOn hr
  have hRooted : ∀ B ∈ Φ.tree, Φ.Anc Φ.F B := by
    rw [hFrame]
    rintro _ ⟨B, hB, rfl⟩
    have hFB := hB.2
    clear hB
    apply anc_erase (Φ := st.toFrame)
    induction hFB with
    | refl => exact .refl
    | tail hFY hYC ih => exact ih.tail ⟨⟨hYC.1, hFY⟩, ⟨hYC.2.1, hFY.tail hYC⟩, hYC.2.2⟩
  have hbx : eraseBlock Ta ∈ Φ.viableTree Φ.tree :=
    outage_fg_viable_at_call clean hout he hc hj hTast hTar hTast hFTa' .refl hrows
  have hxb : a.root = (eraseBlock Ta).root := ((eraseBlock_root_eq Ta).trans hTar).symm
  have hReady' : ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ a →
      ReadyPayload B (eraseState e.acPre).holds (eraseState e.acPre).sampled id := by
    by_cases hxa : a = x
    · exact armed_call_ready clean.1 he hc (hReady hxa)
    · exact armed_call_ready_below clean.1 he hc
        (call_extends clean he hc hj hxΦ ⟨G'', hG'', hax'⟩ (Or.inl haΦ)) hxa
  have hDom := AC.domain_on_line_tree (sp := sp) (A := eraseState e.acPre) hRoot hRooted hbx hxb
    hReady' (fun hs => hTop hs _ hbx.1 hxb.symm) a .refl
  exact ⟨hFa_run, hLocal, hDom, hxΦ⟩

end Consensus.EpbsGoldilocks

end
