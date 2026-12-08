module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.MarkerClocks
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Epochs
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Finality
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.StoredClock
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Faithful entry clocks on honest reads

Every entry of an honest reader's final log is owned by a block of the reader's own store
(`read_entry_stamp`): its entry time is that block's slot time, which is not after the cut;
its epoch is the policy epoch of the block's slot; and a handoff's finalized epoch is at most
its epoch, since the replay's finalized slot is at most its tip slot. With the public epoch
formula this gives `faithful_stamps`. -/

namespace Consensus.Goldilocks.Dynasty.Binding
open Consensus Shape Goldilocks.AsChainShape

/-- An element of a flattened list sits at an occurrence of one source element. -/
private theorem flatMap_split {α β : Type} (f : α → List β) :
    ∀ (l : List α) (pre post : List β) (e : β), l.flatMap f = pre ++ e :: post →
      ∃ before x after j, l = before ++ x :: after ∧
        pre.length = (before.flatMap f).length + j ∧ (f x)[j]? = some e
  | [], pre, post, e, h => by simp at h
  | x :: l, pre, post, e, h => by
    rw [List.flatMap_cons, List.append_eq_append_iff] at h
    rcases h with ⟨a, rfl, hr⟩ | ⟨c, hx, he⟩
    · obtain ⟨before, y, after, j, rfl, hj, hy⟩ := flatMap_split f l a post e hr
      exact ⟨x :: before, y, after, j, rfl,
        by rw [List.flatMap_cons, List.length_append, List.length_append, hj]; omega, hy⟩
    · cases c with
      | nil =>
        simp only [List.append_nil, List.nil_append] at hx he
        obtain ⟨before, y, after, j, rfl, hj, hy⟩ := flatMap_split f l [] post e he.symm
        simp only [List.length_nil] at hj
        exact ⟨x :: before, y, after, j, rfl,
          by rw [List.flatMap_cons, List.length_append, hx]; omega, hy⟩
      | cons d c =>
        obtain ⟨rfl, -⟩ := List.cons_eq_cons.mp (he.trans (List.cons_append ..))
        exact ⟨[], x, l, pre.length, rfl, by simp, by simp [hx]⟩

set_option backward.isDefEq.respectTransparency false in
/-- **The block owning an honest read entry.** Each entry of an honest reader's final log at
a bounded cut is owned by a stored block of slot `s`: its entry time is the slot time of `s`,
which is at most the cut time; its epoch is the policy epoch of `s`; and a handoff's finalized
epoch is at most its epoch. -/
theorem read_entry_stamp (S : Setup) (P : ∀ n, PolicyConfig n)
    {V : Type} [Fintype V] [DecidableEq V]
    (hm : Monotone (P (Fintype.card V)).epochOf)
    (r : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (g : Out) (v : V) (i : Nat) (hi : i ≤ r.2.events.length)
    (hh : r.2.point.HonestAt v (r.2.cutTime i))
    {pre post : Valset.CommittedLog} {e : Valset.Entry}
    (he : (AsChainShape.interface S P).finalLog r g v i = pre ++ e :: post) :
    ∃ s : Nat,
      (AsChainShape.interface S P).entryTime r
          ((AsChainShape.interface S P).readChain r g v i) pre.length =
        (S.params (Model.pubOf r.1) hn).toParams.slotTime s ∧
      (S.params (Model.pubOf r.1) hn).toParams.slotTime s ≤ r.2.cutTime i ∧
      e.epoch = (P (Fintype.card V)).epochOf s ∧
      (match e with | .handoff t f => f ≤ t | _ => True) := by
  classical
  let D := AsChainShape.decoder S P r
  obtain ⟨c, hc, hrep, hl, hg, hmem⟩ := readChain_held S _ r hn g v i
  have hlog : (AsChainShape.interface S P).finalLog r g v i =
      (c.map (·.root)).flatMap D.entries := by
    change (AsChainShape.readChain S _ r g v i).flatMap D.entries = _
    rw [hc]
  rw [hlog] at he
  obtain ⟨before, x, after, j, hroots, hj, hx⟩ := flatMap_split D.entries _ pre post e he
  obtain ⟨c₁, rest, rfl, rfl, hrest⟩ := List.map_eq_append_iff.mp hroots
  obtain ⟨X, c₂, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp hrest
  obtain ⟨B, hB, rfl⟩ := hmem _ (List.mem_append_right _ List.mem_cons_self)
  have hgen : B.root ≠ S.genesisRoot := hg _ (List.mem_append_right _ List.mem_cons_self)
  have hfields := decoder_fields S P r hn hv hcol v i hi hh hB
  have hjl : j < (D.entries B.root).length := (List.getElem?_eq_some_iff.mp hx).1
  refine ⟨B.slot, ?_, Simulation.stored_slotTime_le_cutTime S _ r.2 hn hv v hi hB hgen, ?_⟩
  · have hread : (AsChainShape.interface S P).readChain r g v i =
        c₁.map (·.root) ++ (Store.blockView AsChainShape.encodeAC B).root :: c₂.map (·.root) := by
      change AsChainShape.readChain S (fun n => (P n).toFGPolicy) r g v i = _
      rw [hc, List.map_append, List.map_cons]
    rw [hread, hj]
    refine (entry_clocks S P r _ _ _ j hjl).1.trans ?_
    rw [AsChainShape.blockTime, dite_eq_left hn]
    exact congrArg _ hfields.2.1
  have hemem : e ∈ D.entries B.root := List.mem_of_getElem? hx
  simp only [Valset.Decoder.entries, List.mem_append, List.mem_map] at hemem
  rcases hemem with ⟨tx, -, rfl⟩ | ⟨⟨h, f⟩, hmk, rfl⟩
  · refine ⟨?_, trivial⟩
    change D.epochOf (D.slot _) = _
    rw [hfields.2.1]
    rfl
  · -- the marker of the owning block, from its replay
    have hmk : D.marker (Store.blockView AsChainShape.encodeAC B).root = some (h, f) :=
      Option.mem_toList.mp hmk
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hrep
    obtain ⟨t, ht⟩ := replay_prefix_success _ hw
      (show (c₁ ++ [Store.blockView AsChainShape.encodeAC B]).IsPrefix
        (c₁ ++ Store.blockView AsChainShape.encodeAC B :: c₂) from ⟨c₂, by simp⟩)
    have ht' := ht
    rw [replay_append, Option.bind_eq_some_iff] at ht'
    obtain ⟨u, hu, hut⟩ := ht'
    have hl' : ParentLinked S.genesisRoot (c₁ ++ [Store.blockView AsChainShape.encodeAC B]) :=
      ((parentLinked_append _ _ _).mp (by simpa using hl)).1
    have hg' : ∀ Y ∈ c₁ ++ [Store.blockView AsChainShape.encodeAC B], Y.root ≠ S.genesisRoot :=
      fun Y hY => hg Y (by simp at hY ⊢; tauto)
    have hm' : ∀ y ∈ c₁ ++ [Store.blockView AsChainShape.encodeAC B],
        ∃ B' ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
          Store.blockView AsChainShape.encodeAC B' = y :=
      fun y hy => hmem y (by simp at hy ⊢; tauto)
    have hdec := decoder_marker S P r hn hv hcol v i hi hh hu hut hl' hg' hm'
    rw [hmk] at hdec
    split_ifs at hdec with hdyn
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hdec)
    have happ := replay_app_epoch _ (P _).toFGPolicy ht
    have hfr := held_freshRoots S _ r hn hv hcol v i hi hh ht hl' hg' hm'
    have hle := replay_finalized_le _ ht hfr
    have hslots := replay_app_slots _ (P _).toFGPolicy ht
      (fun X hX Y hY => List.inj_on_of_nodup_map ((freshRoots_iff _ _).mp hfr).1 hX hY) hg'
    have hF : t.cfg.app.slots t.F = t.slots t.F := by
      rcases replay_finalized_block _ ht hfr with ⟨hF, h0⟩ | ⟨X, hX, hXF, hs⟩
      · rw [h0, hF]; exact hslots.1
      · rw [hs, ← hXF]; exact hslots.2 X hX
    have hts := (stateTransition_latest _ hut).2
    refine ⟨happ.1, ?_⟩
    change t.cfg.app.finalizedEpoch ≤ t.cfg.app.epoch
    rw [happ.1, happ.2]
    exact hm (hF ▸ hle.trans hts.le)

set_option backward.isDefEq.respectTransparency false in
/-- **Faithful entry clocks.** On a valid run without a hash collision, every entry of an
honest reader's final log has its entry time inside its stamped epoch and not after the cut,
a handoff's finalized epoch is at most its epoch, and earlier entries have no later epoch. -/
theorem faithful_stamps (S : Setup) (A : Consensus.Goldilocks.ContractAssumptions S)
    {V : Type} [Fintype V] [DecidableEq V]
    (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V)
    (K : DynamicContract S A) (H : DynamicPremises S A V cfg C K)
    (M : Valset.Policy (Valset.Slot V)) (hM : M ∈ C.supports)
    (r : (WSys (AsChainShape.goldilocks S (fun n => (cfg.policies M n).toFGPolicy)) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision) :
    Valset.FaithfulStamps (WSys (AsChainShape.goldilocks S
        (fun n => (cfg.policies M n).toFGPolicy)) V)
      (AsChainShape.interface S (cfg.policies M)) K.service r := by
  intro g v i hi hh pre e post hsplit
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hm := epoch_mono S A cfg C K H M hM
  obtain ⟨s, hτ, hcut, hep, hf⟩ :=
    read_entry_stamp S (cfg.policies M) hm r hn hv hcol g v i hi hh hsplit
  have hord := read_epochs_ordered S (cfg.policies M) hm r hv hcol g v i hi
  rw [hsplit, List.pairwise_append] at hord
  have hthrough : Valset.EpochsThrough pre e.epoch :=
    fun a ha => hord.2.2 a ha e List.mem_cons_self
  rw [H.epoch M hM s] at hep
  have hE := K.service.epochDuration_pos
  have hlo : e.epoch * K.service.epochDuration ≤ 4 * s := by
    rw [hep]; exact Nat.div_mul_le_self _ _
  have hhi : 4 * s < (e.epoch + 1) * K.service.epochDuration := by
    rw [hep, Nat.add_mul, one_mul, Nat.mul_comm (4 * s / _)]
    have h₁ := Nat.div_add_mod (4 * s) K.service.epochDuration
    have h₂ := Nat.mod_lt (4 * s) hE
    omega
  have hΔ : (0 : Time) < (Model.pubOf r.1).ΔAC := by
    have := (Model.pubOf r.1).ΔAC_pos; linarith
  have hslot : (S.params (Model.pubOf r.1) hn).toParams.slotTime s =
      (((4 * s : Nat) : Time)) * (Model.pubOf r.1).ΔAC := by
    change 4 * (Model.pubOf r.1).ΔAC * (s : Time) = _
    push_cast; ring
  have hlo' : (((e.epoch * K.service.epochDuration : Nat) : Time)) * (Model.pubOf r.1).ΔAC ≤
      (S.params (Model.pubOf r.1) hn).toParams.slotTime s := by
    rw [hslot]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hΔ.le
  have hhi' : (S.params (Model.pubOf r.1) hn).toParams.slotTime s <
      ((((e.epoch + 1) * K.service.epochDuration : Nat) : Time)) * (Model.pubOf r.1).ΔAC := by
    rw [hslot]; exact mul_lt_mul_of_pos_right (by exact_mod_cast hhi) hΔ
  cases e with
  | request x t =>
    exact ⟨hτ ▸ hlo', hτ ▸ hhi', hτ ▸ hcut, trivial, hthrough⟩
  | handoff t f =>
    exact ⟨hτ ▸ hlo', hτ ▸ hhi', hτ ▸ hcut, hf, hthrough⟩

end Consensus.Goldilocks.Dynasty.Binding
end
