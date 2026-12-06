module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries

/-! # FULL payload readiness at logged calls -/

public section

namespace Consensus.EpbsGoldilocks

open Family Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

private theorem eraseBlock_root_eq {n : Nat} (B : Beacon n) : (eraseBlock B).root = B.root := by
  cases B; rfl

/-- A logged pre-state's locks name blocks held by the replayed store. AC calls add
only targets rooted in their frame, and the intervening FG entries grow the store. -/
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

/-- Readiness persists when the envelope and sample pools grow. -/
theorem readyPayload_mono {n : Nat} {C : Beacon n} {A B : State n}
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

/-- Erasing a block and state keeps the payload readiness witness. -/
theorem readyPayload_erase {n : Nat} {B : Beacon n} {A : State n}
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

end Consensus.EpbsGoldilocks

end
