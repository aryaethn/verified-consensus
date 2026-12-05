module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledEvent
import ConsensusLean.Lemmas.Model.Candidates

/-! # Final events

The engine steps of an event after its last outbox-draining duty keep a final node final: the
records of the drained candidates and of the gossip. -/

public section

namespace Consensus.EpbsGoldilocks.Family

open Wire Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **A selected draining duty** whose act leaves a final node with safe candidates leaves, after
its records, a final node. -/
theorem dutyStep_final (r : (epbsSystem ep V).Run) (v : V) {s : Nat}
    (nd : Model.Node (protoOf (epbsFamily ep) r.1)) (d : Duty)
    (hk : r.2.ownKey v ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).role d))
    (hF : FinalOK s (Family.act nd.st d).1)
    (hc : ∀ c ∈ (Family.act nd.st d).2, DrainCand (Family.act nd.st d).1 c.1) :
    FinalOK s (r.2.dutyStep v nd d).1.st := by
  rw (config := {transparency := .default}) [r.2.dutyStep_eq]
  simp only [hk, ↓reduceIte]
  refine final_releaseAll r v s _ _ hF fun o ho => ?_
  obtain ⟨m, cs, hmc, -, -, rfl⟩ := r.2.mem_signedCandidate.mp ho
  exact (hc (m, cs) hmc).finalCand

/-- **Gossip records keep a final node final.** -/
theorem gossip_final (r : (epbsSystem ep V).Run) (v : V) {s : Nat}
    (nd : Model.Node (protoOf (epbsFamily ep) r.1)) (t : Time) (hF : FinalOK s nd.st) :
    FinalOK s (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd
      (gossipCandidates (protoOf (epbsFamily ep) r.1) nd.st t)).1.st := by
  refine final_releaseAll r v s _ _ hF fun o ho => ?_
  obtain ⟨mc, hmc, rfl⟩ := mem_gossipCandidates.mp ho
  change mc ∈ (if nd.st.relay.isEmpty then [] else [(.data .forwarded, nd.st.relay)]) at hmc
  split at hmc
  · cases hmc
  · rw [List.mem_singleton.mp hmc]
    exact finalCand_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))

variable {p : Model.Public}

/-- A time of slot `s` is before the start of slot `s + 1`. -/
theorem lt_slotStart (L : Local ep p) {t : Time} {s : Nat} (h : (params L).slot t = s) :
    t < 4 * p.ΔAC * (s + 1 : Nat) := by
  by_contra hc
  rw [not_lt] at hc
  have hΔ := p.ΔAC_pos
  have h1 : ((s + 1 : Nat) : Int) ≤ 4 * p.ΔAC * (s + 1 : Nat) := by
    have h3 : (1 : Int) ≤ p.ΔAC := Int.lt_iff_add_one_le.mp hΔ
    have : (1 : Int) ≤ 4 * p.ΔAC :=
      le_trans h3 (le_mul_of_one_le_left (le_of_lt hΔ) (by decide))
    have h0 : (0 : Int) ≤ ((s + 1 : Nat) : Int) := by omega
    exact le_mul_of_one_le_left h0 this
  have h2 : ((s + 1 : Nat) : Int) ≤ t := le_trans h1 hc
  have hle : s + 1 ≤ (params L).slot t := by
    apply Nat.le_findGreatest
    · omega
    · change 4 * p.ΔAC * ((s + 1 : Nat) : Int) ≤ t
      exact hc
  omega

/-- A final node satisfies the lifted lock-slot invariant at its clock. -/
theorem invG_of_final {s : Nat} {L : Local ep p} (h : FinalOK s L) :
    InvG (fun _ => True) (fun t => t < 4 * p.ΔAC * (s + 1 : Nat))
      (fun L : Local ep p => AC.LockSlot (sp := params L) s L.node) L := by
  obtain ⟨-, -, -, -, hs, hn, hl⟩ := finalOK_iff.mp h
  exact invG_iff.mpr ⟨⟨⟨hl, hn⟩, seenOk_iff.mpr ⟨fun _ _ => trivial, fun _ _ _ _ => trivial⟩⟩,
    lt_slotStart L hs⟩

theorem good_of_final {s : Nat} {L : Local ep p} (h : FinalOK s L) : Good L := by
  obtain ⟨ho, hq, -⟩ := finalOK_iff.mp h
  exact good_iff.mpr ⟨Or.inl hq, oB_iff.mpr fun c hc => by rw [ho] at hc; cases hc⟩

/-- **A delivery ends final** from a node with an empty inbox and outbox whose release stays
quiet at the delivery's time. -/
theorem deliver_final (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r) (v : V)
    (nd : Model.Node (protoOf (epbsFamily ep) r.1)) (o : (protoOf (epbsFamily ep) r.1).Object)
    (t : Time)
    {s : Nat} (hs : (params nd.st).slot t = s) (hin : nd.st.inbox = [])
    (hob : nd.st.outbox = []) (hq : QuietRelease { nd.st with time := t })
    (hps : PendSlot { nd.st with time := t }) (hh : Headers nd.st)
    (hn : AC.NodeChain (sp := params nd.st) nd.st.node)
    (hl : AC.LockSlot (sp := params nd.st) s nd.st.node)
    (hG₀ : nd.st.time < 4 * r.1.ΔAC * (s + 1 : Nat)) :
    FinalOK s (r.2.deliver nd v o t).1.st := by
  have H := (lockSlot_lift (ep := ep) (p := Model.pubOf r.1) (fun _ => True) s).toStep
  rw (config := {transparency := .default}) [r.2.deliver_eq]
  apply gossip_final
  change FinalOK s (r.2.runDuties v _ [.receive t, .release]).1.st
  rw (config := {transparency := .default}) [r.2.runDuties_cons, r.2.runDuties_cons,
    r.2.runDuties_nil]
  dsimp only
  set nd₁ : Model.Node (protoOf (epbsFamily ep) r.1) :=
    ⟨(protoOf (epbsFamily ep) r.1).process nd.st o (digests r.2.hash o), nd.seen ++ [o]⟩
  have hkL : r.2.ownKey v ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).role (.receive t)) := by
    change r.2.ownKey v ∈ r.2.sel .localDuty
    rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
    exact Finset.mem_univ _
  have hkB : r.2.ownKey v ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).role .release) := by
    change r.2.ownKey v ∈ r.2.sel .builder
    rw [show r.2.sel .builder = Finset.univ from hv.selValid .builder]
    exact Finset.mem_univ _
  have hI₁ : InvG (fun _ => True) (fun t => t < 4 * r.1.ΔAC * (s + 1 : Nat))
      (fun L : Local ep (Model.pubOf r.1) => AC.LockSlot (sp := params L) s L.node) nd₁.st :=
    invG_iff.mpr ⟨⟨⟨hl, hn⟩, seenOk_iff.mpr ⟨fun _ _ => trivial, fun _ _ _ _ => trivial⟩⟩, hG₀⟩
  obtain ⟨hF₁, hc₁⟩ := receive_final (L := nd₁.st) (o := o) (ds := digests r.2.hash o) H hI₁
    (lt_slotStart nd.st hs) (by change nd.st.inbox ++ _ = _; rw [hin]; rfl) hob
    (QuietRelease.of_inputs hq rfl rfl rfl rfl rfl rfl rfl) (hh.of_eq rfl rfl)
    (hps.of_sub (fun _ h => h) rfl) hs
  have hF₂ := dutyStep_final r v nd₁ (.receive t) hkL hF₁ hc₁
  obtain ⟨hF₃, hc₃⟩ := release_final H (invG_of_final hF₂) (good_of_final hF₂)
    (finalOK_iff.mp hF₂).2.2.1 (finalOK_iff.mp hF₂).2.2.2.1 (finalOK_iff.mp hF₂).2.2.2.2.1
  exact dutyStep_final r v _ .release hkB hF₃ hc₃

end Consensus.EpbsGoldilocks.Family

end
