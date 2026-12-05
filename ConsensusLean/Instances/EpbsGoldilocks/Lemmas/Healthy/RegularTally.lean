module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Reads
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  {r : (epbsSystem ep V).Run}

/-- The regular tally precedes any walk tally from the simultaneous PTC vote.
It uses the unrestricted held set but only the early support set. -/
theorem AC.tick_regular_tally {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {s : Nat} (self : Fin sp.n)
    (hjoin : joined sp A t) (hslot : sp.slot t = s + 1)
    (ht : t = sp.ts (sp.slot t) + 2 * sp.Δ) :
    let q : Tally sp.n := ⟨.regular, Φ, t, s, {A.headView Φ s ⊤ with support :=
      (A.headView Φ s (Goldilocks.AC.ETime.of (sp.ts s + 2 * sp.Δ))).support}, none, none, none⟩
    ∃ qs, (tick sp A Φ t self).1.tallies = qs ++ q :: A.tallies := by
  classical
  intro q
  have hhead : t ≠ sp.ts (sp.slot t) + sp.Δ := by
    have hΔ : 0 < sp.Δ := sp.toParams.hΔ
    intro he
    have he' : sp.Δ + sp.Δ = sp.Δ := by
      simpa only [two_mul] using add_left_cancel (ht.symm.trans he)
    exact (ne_of_gt (lt_add_of_pos_right _ hΔ)) he'
  have hreg : (regular sp A Φ t s).tallies = q :: A.tallies := by
    unfold regular
    dsimp only
    split
    · rfl
    · simp only [record]
      split_ifs <;> rfl
  unfold tick
  rw [ite_eq_right (not_not_intro hjoin), ite_eq_right hhead, ite_eq_left ht, hslot]
  simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
  split
  · have ⟨w, hw⟩ : ∃ w, (walk sp (regular sp A Φ t s) Φ t false true).1.tallies =
        w :: (regular sp A Φ t s).tallies := ⟨_, rfl⟩
    refine ⟨[w], ?_⟩
    change (walk sp (regular sp A Φ t s) Φ t false true).1.tallies = _
    rw [hw, hreg, List.singleton_append]
  · exact ⟨[], hreg⟩

/-- The native regular tick contributes its exact tally to the event's read list,
not just to the AC state at the first call. -/
theorem regularTally_mem_talliesAt (hv : (epbsSystem ep V).Valid r) {y : V} {j s : Nat} {t : Time}
    (he : r.2.events[j]? = some (.tick y t))
    (hj : AC.joined (Family.params (Reads.atCut r y j)) (Reads.atCut r y j).node.ac t)
    (hs : (Family.params (Reads.atCut r y j)).slot t = s + 1)
    (ht : let sp := Family.params (Reads.atCut r y j); t = sp.ts (sp.slot t) + 2 * sp.Δ) :
    let L := Reads.atCut r y j
    let sp := Family.params L
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    let q : Tally sp.n := ⟨.regular, Φ, t, s, {A.headView Φ s ⊤ with support :=
      (A.headView Φ s (Goldilocks.AC.ETime.of (sp.ts s + 2 * sp.Δ))).support}, none, none, none⟩
    q ∈ Reads.talliesAt r y j := by
  intro L sp A Φ q
  let pre := (Family.tickPre r y j t []).1.st
  let post := {pre with node := (Goldilocks.Node.acCall pre.key pre.node t .tick).1}
  obtain ⟨_, inp, hnode⟩ := Family.tickPre_nil r y j t
  change pre.node = {L.node with ac := {L.node.ac with input := inp}} at hnode
  have hjoin : AC.joined sp (eraseState pre.node.ac) t := by rw [hnode]; exact hj
  have hstart : ∃ qs, post.node.ac.tallies = qs ++ q :: L.node.ac.tallies := by
    have h := AC.tick_regular_tally (A := eraseState pre.node.ac)
      (Φ := eraseFrame (Goldilocks.Node.frame pre.node)) pre.key (t := t) (s := s) hjoin hs ht
    change ∃ qs, (AC.tick sp (eraseState pre.node.ac) (eraseFrame (Goldilocks.Node.frame pre.node))
      t pre.key).1.tallies = qs ++ q :: L.node.ac.tallies
    rw [hnode] at h ⊢
    exact h
  have hawake := hv.tick_awake y t (List.mem_of_getElem? he)
  have hpost : Compat.WMoved r post (Reads.atCut r y (j + 1)) :=
    Family.nodeStepOn_tickCall r hv (Compat.wMoved_step r post _ (fun _ => True)) y he hawake
      trivial Compat.wMoved_refl
  obtain ⟨after, ha, _⟩ := Compat.wMoved_iff.mp hpost
  obtain ⟨before, hb⟩ := hstart
  have h : (Reads.atCut r y (j + 1)).node.ac.tallies =
      (after ++ before ++ [q]) ++ (Reads.atCut r y j).node.ac.tallies := by
    rw [ha, hb]
    simp only [List.append_assoc, List.singleton_append, L]
  exact (mem_talliesAt_of_append h).mpr (List.mem_append_right _ (List.mem_singleton_self q))

end Consensus.EpbsGoldilocks

end
