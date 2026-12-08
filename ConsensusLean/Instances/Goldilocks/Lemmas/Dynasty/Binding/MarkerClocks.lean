module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Decoder
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Metadata
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.PolicyReplay
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Markers
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Finality
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Reads

/-! # Decoder clocks at a held handoff marker

A chain held by an honest node has fresh roots (`held_freshRoots`). At a handoff marker
of such a chain, the decoder reports the marker with the post-marker epochs, the marker's
block time is its slot time, and the finalized-prefix time of the marker is at least the
slot time of the finalized block of the post-marker replay (`held_marker_clocks`). Composed with
`marker_of_two_advances`: a held chain whose height advances at `Y₂` with finalized slot at
least the slot of an earlier block `Y₁` commits a handoff entry whose entry time and
finalized-entry time are at least the slot time of `Y₁`'s finalized slot
(`held_handoff_entry`). The interface's read chain at any cut is the root list of the
reader's own stored chain (`readChain_held`), so the same entry is in the reader's final log,
with the clocks read on the read chain (`read_handoff_entry`). The `_root` forms also name the
marker block, and on the dynamic adapter's interface the entry's handoff epoch `f` is its
finalized epoch (`read_handoff_live_entry`), which is the entry `HandoffLive` asks for. -/

public section
namespace Consensus.Goldilocks.Dynasty.Binding
open Consensus Shape Goldilocks.AsChainShape

/-- A chain held by an honest node, parent-linked from genesis and avoiding genesis, has
distinct roots: honest stores determine blocks by their roots. -/
theorem held_freshRoots (S : Setup) (P : ∀ n, Valset.FGPolicy n)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S P) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length)
    (hh : r.2.point.HonestAt v (r.2.cutTime i))
    {c : List (FGBlock (Fintype.card V))} {s : ChainState (Fintype.card V) (PolicyApp (P _))}
    (hr : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (P _) } c = some s)
    (hl : ParentLinked S.genesisRoot c) (hg : ∀ B ∈ c, B.root ≠ S.genesisRoot)
    (hm : ∀ x ∈ c, ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
      Store.blockView AsChainShape.encodeAC B = x) :
    FreshRoots { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (P _) } c := by
  have ha := held_chains_auth S P r hn hv hcol v v i i hi hi hh hh hl hl
    (fun X hX => (List.mem_append.mp hX).elim (hg X) (hg X)) hm hm
  exact freshRoots_of_replay _ hr
    (fun B hB C hC => ha.2.2.2 B (List.mem_append_left _ hB) C (List.mem_append_left _ hC)) hg

/-- **Decoder clocks at a held marker.** The decoder reports the marker with the
post-marker epochs; the marker's block time is its slot time; and the time of the last
root of its finalized prefix is at least the slot time of the post-marker finalized
block, which is its own slot time when that block is not genesis. -/
theorem held_marker_clocks (S : Setup) (P : ∀ n, PolicyConfig n)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length)
    (hh : r.2.point.HonestAt v (r.2.cutTime i))
    {c pre : List (FGBlock (Fintype.card V))} {M : FGBlock (Fintype.card V)}
    {a b : ChainState (Fintype.card V) (PolicyApp (P _).toFGPolicy)}
    (hM : MarkerAt { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } c pre M a b)
    (hl : ParentLinked S.genesisRoot c) (hg : ∀ B ∈ c, B.root ≠ S.genesisRoot)
    (hm : ∀ x ∈ c, ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
      Store.blockView AsChainShape.encodeAC B = x) :
    (AsChainShape.decoder S P r).marker M.root =
        some (b.cfg.app.epoch, b.cfg.app.finalizedEpoch) ∧
      AsChainShape.blockTime S P r M.root =
        (S.params (Model.pubOf r.1) hn).toParams.slotTime M.slot ∧
      (S.params (Model.pubOf r.1) hn).toParams.slotTime (b.slots b.F) ≤
        AsChainShape.blockTime S P r
          ((AsChainShape.finalizedPrefix S (fun n => (P n).toFGPolicy) r M.root).getLastD
            S.genesisRoot) := by
  obtain ⟨⟨suf, rfl⟩, hs, ht, hd⟩ := (markerAt_iff _ _ _ _ _ _).mp hM
  have hl' : ParentLinked S.genesisRoot (pre ++ [M]) :=
    ((parentLinked_append _ _ _).mp hl).1
  have hg' : ∀ B ∈ pre ++ [M], B.root ≠ S.genesisRoot :=
    fun B hB => hg B (List.mem_append_left _ hB)
  have hm' : ∀ x ∈ pre ++ [M], ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
      Store.blockView AsChainShape.encodeAC B = x :=
    fun x hx => hm x (List.mem_append_left _ hx)
  have hfull : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } (pre ++ [M]) = some b := by
    dsimp only [Params.fg] at hs ht ⊢
    rw [replay_append, hs]; exact ht
  have time : ∀ X ∈ pre ++ [M], AsChainShape.blockTime S P r X.root =
      (S.params (Model.pubOf r.1) hn).toParams.slotTime X.slot := by
    intro X hX
    obtain ⟨B, hB, rfl⟩ := hm' X hX
    rw [AsChainShape.blockTime, dite_eq_left hn]
    exact congrArg _ (decoder_fields S P r hn hv hcol v i hi hh hB).2.1
  refine ⟨by simpa [hd] using decoder_marker S P r hn hv hcol v i hi hh hs ht hl' hg' hm',
    time M (by simp), ?_⟩
  have mono := (S.params (Model.pubOf r.1) hn).toParams.slotTime_strictMono.monotone
  rcases replay_finalized_block _ hfull
      (held_freshRoots S _ r hn hv hcol v i hi hh hfull hl' hg' hm') with
    ⟨-, hzero⟩ | ⟨X, hX, hXF, hslot⟩
  · rw [hzero, AsChainShape.blockTime, dite_eq_left hn]
    exact mono (Nat.zero_le _)
  · obtain ⟨ik, he, hc⟩ := firstHolder_chain S _ r hn hv hcol v i hi hh hfull hl' hg' hm'
    obtain ⟨u, w, hdec⟩ := List.append_of_mem hX
    have hfresh := ((freshRoots_iff _ _).mp
      (held_freshRoots S _ r hn hv hcol v i hi hh hfull hl' hg' hm')).1
    rw [hdec, List.map_append, List.map_cons] at hfresh
    have hu : ∀ Y ∈ u, Y.root ≠ X.root := fun Y hY =>
      (List.nodup_append.mp hfresh).2.2 _ (List.mem_map_of_mem hY) _ (by simp)
    have hpre := prefixThrough_capture S.genesisRoot u X w (hg' X hX) hu
    rw [hslot, ← time X hX]
    simp only [AsChainShape.finalizedPrefix, dite_eq_left hn, he]
    dsimp only [Params.fg] at hc hfull ⊢
    rw [hc, hfull]
    have hlast : ((AsChainShape.prefixThrough S.genesisRoot b.F (u ++ X :: w)).map
        (·.root)).getLastD S.genesisRoot = X.root := by
      rw [← hXF, hpre]; simp
    simp only [hdec, Option.map, Option.getD_some]
    exact le_of_eq (congrArg _ hlast.symm)


/-- **A held handoff entry from two finalizing advances, within a longer chain.** As
`held_handoff_entry_root` for a held chain that continues after `Y₂` by `tail`, and the entry
time is at most the slot time of `Y₂`. -/
theorem held_handoff_entry_window (S : Setup) (P : ∀ n, PolicyConfig n)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length)
    (hh : r.2.point.HonestAt v (r.2.cutTime i))
    {pre mid tail : List (FGBlock (Fintype.card V))} {Y₁ Y₂ : FGBlock (Fintype.card V)}
    {s₁ u w : ChainState (Fintype.card V) (PolicyApp (P _).toFGPolicy)}
    (h₁ : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } (pre ++ [Y₁]) = some s₁)
    (hu : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } (pre ++ [Y₁] ++ mid) = some u)
    (h₂ : stateTransition { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } u Y₂ = some w)
    (hadv : u.h < w.h) (hfin : Y₁.slot ≤ w.slots w.F)
    (hl' : ParentLinked S.genesisRoot (pre ++ [Y₁] ++ mid ++ [Y₂] ++ tail))
    (hg' : ∀ B ∈ pre ++ [Y₁] ++ mid ++ [Y₂] ++ tail, B.root ≠ S.genesisRoot)
    (hm' : ∀ x ∈ pre ++ [Y₁] ++ mid ++ [Y₂] ++ tail,
      ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
        Store.blockView AsChainShape.encodeAC B = x)
    {L : List Nat} (hL : (pre ++ [Y₁] ++ mid ++ [Y₂] ++ tail).map (·.root) = L)
    {τ : Time} (hτ : τ ≤ (S.params (Model.pubOf r.1) hn).toParams.slotTime (s₁.slots s₁.F)) :
    ∃ lpre h f lpost, L.flatMap (AsChainShape.decoder S P r).entries =
        lpre ++ Valset.Entry.handoff h f :: lpost ∧
      τ ≤ (AsChainShape.interface S P).entryTime r L lpre.length ∧
      τ ≤ (AsChainShape.interface S P).entryFinalizedTime r L lpre.length ∧
      (AsChainShape.interface S P).entryTime r L lpre.length ≤
        (S.params (Model.pubOf r.1) hn).toParams.slotTime Y₂.slot ∧
      ∃ root ∈ L, (AsChainShape.decoder S P r).marker root = some (h, f) ∧
        (AsChainShape.interface S P).entryFinalizedEpoch r L lpre.length =
          (AsChainShape.decoder S P r).epochOf ((AsChainShape.decoder S P r).slot
            ((AsChainShape.finalizedPrefix S (fun n => (P n).toFGPolicy) r root).getLastD
              S.genesisRoot)) := by
  have hw : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } (pre ++ [Y₁] ++ mid ++ [Y₂]) = some w := by
    dsimp only [Params.fg] at hu h₂ ⊢
    rw [replay_append, hu]; exact h₂
  have hl := ((parentLinked_append _ _ _).mp hl').1
  have hg : ∀ B ∈ pre ++ [Y₁] ++ mid ++ [Y₂], B.root ≠ S.genesisRoot :=
    fun B hB => hg' B (List.mem_append_left _ hB)
  have hm : ∀ x ∈ pre ++ [Y₁] ++ mid ++ [Y₂],
      ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
        Store.blockView AsChainShape.encodeAC B = x :=
    fun x hx => hm' x (List.mem_append_left _ hx)
  obtain ⟨pre', M, a, b, -, hM, -, hfs⟩ := marker_of_two_advances _ h₁ hu h₂ hadv hfin
    (held_freshRoots S _ r hn hv hcol v i hi hh hw hl hg hm)
  obtain ⟨hmk, htime, hfint⟩ := held_marker_clocks S P r hn hv hcol v i hi hh hM hl hg hm
  obtain ⟨⟨suf, hsuf⟩, -, ht, -⟩ := (markerAt_iff _ _ _ _ _ _).mp hM
  change List (FGBlock (Fintype.card V)) at pre' suf
  change FGBlock (Fintype.card V) at M
  change pre' ++ [M] ++ suf = pre ++ [Y₁] ++ mid ++ [Y₂] at hsuf
  have hsub : ∀ x ∈ pre' ++ [M], x ∈ pre ++ [Y₁] ++ mid ++ [Y₂] :=
    fun x hx => hsuf ▸ List.mem_append_left _ hx
  have hfull := markerAt_replay hM
  have hle := replay_finalized_le _ hfull (held_freshRoots S _ r hn hv hcol v i hi hh hfull
    ((parentLinked_append _ _ _).mp (hsuf ▸ hl)).1 (fun B hB => hg B (hsub B hB))
    (fun x hx => hm x (hsub x hx)))
  rw [(stateTransition_latest _ ht).2] at hle
  have mono := (S.params (Model.pubOf r.1) hn).toParams.slotTime_strictMono.monotone
  let D := AsChainShape.decoder S P r
  let reqs := (D.decode (D.input M.root)).map
    fun x => Valset.Entry.request x (D.epochOf (D.slot M.root))
  have hent : D.entries M.root =
      reqs ++ [Valset.Entry.handoff b.cfg.app.epoch b.cfg.app.finalizedEpoch] := by
    simp only [Valset.Decoder.entries, D, reqs, hmk]; rfl
  have hLeq : L = pre'.map (·.root) ++ M.root :: (suf ++ tail).map (·.root) := by
    rw [← hL, ← hsuf]; simp
  obtain ⟨hT, hFE, hFT⟩ := entry_clocks S P r (pre'.map (·.root)) ((suf ++ tail).map (·.root))
    M.root reqs.length (by rw [hent]; simp)
  have hMs : M.slot ≤ Y₂.slot := by
    have := (replay_slots _ hw).1 M (hsuf ▸ List.mem_append_left _
      (List.mem_append_right _ (List.mem_singleton_self _)))
    rwa [(stateTransition_latest _ h₂).2] at this
  refine ⟨(pre'.map (·.root)).flatMap D.entries ++ reqs, b.cfg.app.epoch,
    b.cfg.app.finalizedEpoch, ((suf ++ tail).map (·.root)).flatMap D.entries, ?_, ?_, ?_⟩
  · rw [hLeq, List.flatMap_append, List.flatMap_cons, hent]; simp [D]
  · rw [hLeq, List.length_append, hT, htime]
    exact hτ.trans (mono (hfs.trans hle))
  · refine ⟨by rw [hLeq, List.length_append, hFT]; exact hτ.trans ((mono hfs).trans hfint),
      by rw [hLeq, List.length_append, hT, htime]; exact mono hMs,
      M.root, by rw [hLeq]; simp, hmk, ?_⟩
    rw [hLeq, List.length_append, hFE]


/-- **A held handoff entry from two finalizing advances, with its marker block.** As
`held_handoff_entry`, and the entry is the marker of a root of `L` whose decoder marker carries
the entry's epochs, with the entry's finalized epoch read at that root. -/
theorem held_handoff_entry_root (S : Setup) (P : ∀ n, PolicyConfig n)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length)
    (hh : r.2.point.HonestAt v (r.2.cutTime i))
    {pre mid : List (FGBlock (Fintype.card V))} {Y₁ Y₂ : FGBlock (Fintype.card V)}
    {s₁ u w : ChainState (Fintype.card V) (PolicyApp (P _).toFGPolicy)}
    (h₁ : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } (pre ++ [Y₁]) = some s₁)
    (hu : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } (pre ++ [Y₁] ++ mid) = some u)
    (h₂ : stateTransition { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } u Y₂ = some w)
    (hadv : u.h < w.h) (hfin : Y₁.slot ≤ w.slots w.F)
    (hl : ParentLinked S.genesisRoot (pre ++ [Y₁] ++ mid ++ [Y₂]))
    (hg : ∀ B ∈ pre ++ [Y₁] ++ mid ++ [Y₂], B.root ≠ S.genesisRoot)
    (hm : ∀ x ∈ pre ++ [Y₁] ++ mid ++ [Y₂],
      ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
        Store.blockView AsChainShape.encodeAC B = x)
    {L : List Nat} (hL : (pre ++ [Y₁] ++ mid ++ [Y₂]).map (·.root) = L)
    {τ : Time} (hτ : τ ≤ (S.params (Model.pubOf r.1) hn).toParams.slotTime (s₁.slots s₁.F)) :
    ∃ lpre h f lpost, L.flatMap (AsChainShape.decoder S P r).entries =
        lpre ++ Valset.Entry.handoff h f :: lpost ∧
      τ ≤ (AsChainShape.interface S P).entryTime r L lpre.length ∧
      τ ≤ (AsChainShape.interface S P).entryFinalizedTime r L lpre.length ∧
      ∃ root ∈ L, (AsChainShape.decoder S P r).marker root = some (h, f) ∧
        (AsChainShape.interface S P).entryFinalizedEpoch r L lpre.length =
          (AsChainShape.decoder S P r).epochOf ((AsChainShape.decoder S P r).slot
            ((AsChainShape.finalizedPrefix S (fun n => (P n).toFGPolicy) r root).getLastD
              S.genesisRoot)) := by
  obtain ⟨lpre, h, f, lpost, he, ht, hft, -, hroot⟩ :=
    held_handoff_entry_window S P r hn hv hcol v i hi hh (tail := []) (L := L) h₁ hu h₂ hadv hfin
      (by rwa [List.append_nil]) (by rwa [List.append_nil]) (by rwa [List.append_nil])
      (by rwa [List.append_nil]) hτ
  exact ⟨lpre, h, f, lpost, he, ht, hft, hroot⟩

/-- **A held handoff entry from two finalizing advances.** On a held, parent-linked,
non-genesis chain, a height advance at `Y₂` whose finalized slot reaches the slot of an
earlier block `Y₁` commits a handoff entry in the chain's committed log. Every time at most
the slot time of `Y₁`'s finalized slot is at most that entry's entry time and its
finalized-entry time. -/
theorem held_handoff_entry (S : Setup) (P : ∀ n, PolicyConfig n)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length)
    (hh : r.2.point.HonestAt v (r.2.cutTime i))
    {pre mid : List (FGBlock (Fintype.card V))} {Y₁ Y₂ : FGBlock (Fintype.card V)}
    {s₁ u w : ChainState (Fintype.card V) (PolicyApp (P _).toFGPolicy)}
    (h₁ : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } (pre ++ [Y₁]) = some s₁)
    (hu : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } (pre ++ [Y₁] ++ mid) = some u)
    (h₂ : stateTransition { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } u Y₂ = some w)
    (hadv : u.h < w.h) (hfin : Y₁.slot ≤ w.slots w.F)
    (hl : ParentLinked S.genesisRoot (pre ++ [Y₁] ++ mid ++ [Y₂]))
    (hg : ∀ B ∈ pre ++ [Y₁] ++ mid ++ [Y₂], B.root ≠ S.genesisRoot)
    (hm : ∀ x ∈ pre ++ [Y₁] ++ mid ++ [Y₂],
      ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
        Store.blockView AsChainShape.encodeAC B = x)
    {L : List Nat} (hL : (pre ++ [Y₁] ++ mid ++ [Y₂]).map (·.root) = L)
    {τ : Time} (hτ : τ ≤ (S.params (Model.pubOf r.1) hn).toParams.slotTime (s₁.slots s₁.F)) :
    ∃ lpre h f lpost, L.flatMap (AsChainShape.decoder S P r).entries =
        lpre ++ Valset.Entry.handoff h f :: lpost ∧
      τ ≤ (AsChainShape.interface S P).entryTime r L lpre.length ∧
      τ ≤ (AsChainShape.interface S P).entryFinalizedTime r L lpre.length := by
  obtain ⟨lpre, h, f, lpost, he, ht, hft, -⟩ :=
    held_handoff_entry_root S P r hn hv hcol v i hi hh h₁ hu h₂ hadv hfin hl hg hm hL hτ
  exact ⟨lpre, h, f, lpost, he, ht, hft⟩

/-- The interface's read chain at a cut is the root list of a chain of the reader's own
stored blocks, parent-linked from genesis, avoiding genesis, and replaying. -/
theorem readChain_held (S : Setup) (P : ∀ n, Valset.FGPolicy n)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S P) V).Run) (hn : 1 ≤ Fintype.card V)
    (g : Out) (v : V) (i : Nat) :
    ∃ c : List (FGBlock (Fintype.card V)),
      AsChainShape.readChain S P r g v i = c.map (·.root) ∧
      (replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
        registry := policyRegistry (P _) } c).isSome ∧
      ParentLinked S.genesisRoot c ∧ (∀ B ∈ c, B.root ≠ S.genesisRoot) ∧
      ∀ x ∈ c, ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
        Store.blockView AsChainShape.encodeAC B = x := by
  have hr := Simulation.engine_reachable S P r.2 hn v i
  have key : ∀ root, ∃ c : List (FGBlock (Fintype.card V)),
      (((r.2.stateBefore i v).st.1 hn).fg.chains root).map (·.root) = c.map (·.root) ∧
      (replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
        registry := policyRegistry (P _) } c).isSome ∧
      ParentLinked S.genesisRoot c ∧ (∀ B ∈ c, B.root ≠ S.genesisRoot) ∧
      ∀ x ∈ c, ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
        Store.blockView AsChainShape.encodeAC B = x := fun root =>
    ⟨(((r.2.stateBefore i v).st.1 hn).fg.chains root).map (Store.blockView AsChainShape.encodeAC),
      by rw [List.map_map]; rfl,
      by rw [Option.isSome_iff_exists]; exact ⟨_, Store.chains_replay hr root⟩,
      Store.parentLinked_of_linked AsChainShape.encodeAC (Store.chains_linked hr root),
      held_chain_non_genesis hr root, fun x hx => by
        obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hx
        exact ⟨X, Store.chains_mem hr root X hX, rfl⟩⟩
  simp only [AsChainShape.readChain, dite_eq_left hn]
  exact key _

/-- **A handoff entry in the reader's final log, within a longer read.** As
`read_handoff_entry_root` for a read chain that continues after `Y₂` by `tail`, and the
entry time is at most the slot time of `Y₂`. -/
theorem read_handoff_entry_window (S : Setup) (P : ∀ n, PolicyConfig n)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (g : Out) (v : V) (i : Nat) (hi : i ≤ r.2.events.length)
    (hh : r.2.point.HonestAt v (r.2.cutTime i))
    {pre mid tail : List (FGBlock (Fintype.card V))} {Y₁ Y₂ : FGBlock (Fintype.card V)}
    {s₁ u w : ChainState (Fintype.card V) (PolicyApp (P _).toFGPolicy)}
    (h₁ : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } (pre ++ [Y₁]) = some s₁)
    (hu : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } (pre ++ [Y₁] ++ mid) = some u)
    (h₂ : stateTransition { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } u Y₂ = some w)
    (hadv : u.h < w.h) (hfin : Y₁.slot ≤ w.slots w.F)
    (hread : (pre ++ [Y₁] ++ mid ++ [Y₂] ++ tail).map (·.root) =
      (AsChainShape.interface S P).readChain r g v i)
    (hm : ∀ x ∈ pre ++ [Y₁] ++ mid ++ [Y₂] ++ tail,
      ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
        Store.blockView AsChainShape.encodeAC B = x)
    {τ : Time} (hτ : τ ≤ (S.params (Model.pubOf r.1) hn).toParams.slotTime (s₁.slots s₁.F)) :
    ∃ lpre h f lpost, (AsChainShape.interface S P).finalLog r g v i =
        lpre ++ Valset.Entry.handoff h f :: lpost ∧
      τ ≤ (AsChainShape.interface S P).entryTime r
        ((AsChainShape.interface S P).readChain r g v i) lpre.length ∧
      τ ≤ (AsChainShape.interface S P).entryFinalizedTime r
        ((AsChainShape.interface S P).readChain r g v i) lpre.length ∧
      (AsChainShape.interface S P).entryTime r
          ((AsChainShape.interface S P).readChain r g v i) lpre.length ≤
        (S.params (Model.pubOf r.1) hn).toParams.slotTime Y₂.slot ∧
      ∃ root ∈ (AsChainShape.interface S P).readChain r g v i,
        (AsChainShape.decoder S P r).marker root = some (h, f) ∧
        (AsChainShape.interface S P).entryFinalizedEpoch r
            ((AsChainShape.interface S P).readChain r g v i) lpre.length =
          (AsChainShape.decoder S P r).epochOf ((AsChainShape.decoder S P r).slot
            ((AsChainShape.finalizedPrefix S (fun n => (P n).toFGPolicy) r root).getLastD
              S.genesisRoot)) := by
  obtain ⟨c, hc, -, hl, hg, hm'⟩ := readChain_held S _ r hn g v i
  have hroots : (pre ++ [Y₁] ++ mid ++ [Y₂] ++ tail).map (·.root) = c.map (·.root) :=
    hread.trans hc
  have heq : pre ++ [Y₁] ++ mid ++ [Y₂] ++ tail = c := by
    have hlen : (pre ++ [Y₁] ++ mid ++ [Y₂] ++ tail).length = c.length := by
      simpa only [List.length_map] using congrArg List.length hroots
    refine List.ext_getElem hlen fun n h₁ h₂ => ?_
    obtain ⟨B, hB, hBx⟩ := hm _ (List.getElem_mem h₁)
    obtain ⟨B', hB', hBx'⟩ := hm' _ (List.getElem_mem h₂)
    have hr : B.root = B'.root := by
      have := congrArg (·[n]?) hroots
      simp only [List.getElem?_map, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂,
        Option.map_some, Option.some.injEq] at this
      rw [← hBx, ← hBx'] at this
      exact this
    have hb : ((r.2.stateBefore i v).st.1 hn).fg.blocks B.root = some B' := by
      rw [hr]; exact hB'
    rw [← hBx, ← hBx', Option.some.inj ((show _ = some B from hB).symm.trans hb)]
  rw [← heq] at hl hg
  exact held_handoff_entry_window S P r hn hv hcol v i hi hh h₁ hu h₂ hadv hfin hl hg hm hread hτ

/-- **A handoff entry in the reader's final log, with its marker block.** As
`read_handoff_entry`, and the entry is the marker of a read root whose decoder marker carries
the entry's epochs, with the entry's finalized epoch read at that root. -/
theorem read_handoff_entry_root (S : Setup) (P : ∀ n, PolicyConfig n)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (g : Out) (v : V) (i : Nat) (hi : i ≤ r.2.events.length)
    (hh : r.2.point.HonestAt v (r.2.cutTime i))
    {pre mid : List (FGBlock (Fintype.card V))} {Y₁ Y₂ : FGBlock (Fintype.card V)}
    {s₁ u w : ChainState (Fintype.card V) (PolicyApp (P _).toFGPolicy)}
    (h₁ : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } (pre ++ [Y₁]) = some s₁)
    (hu : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } (pre ++ [Y₁] ++ mid) = some u)
    (h₂ : stateTransition { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } u Y₂ = some w)
    (hadv : u.h < w.h) (hfin : Y₁.slot ≤ w.slots w.F)
    (hread : (pre ++ [Y₁] ++ mid ++ [Y₂]).map (·.root) =
      (AsChainShape.interface S P).readChain r g v i)
    (hm : ∀ x ∈ pre ++ [Y₁] ++ mid ++ [Y₂],
      ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
        Store.blockView AsChainShape.encodeAC B = x)
    {τ : Time} (hτ : τ ≤ (S.params (Model.pubOf r.1) hn).toParams.slotTime (s₁.slots s₁.F)) :
    ∃ lpre h f lpost, (AsChainShape.interface S P).finalLog r g v i =
        lpre ++ Valset.Entry.handoff h f :: lpost ∧
      τ ≤ (AsChainShape.interface S P).entryTime r
        ((AsChainShape.interface S P).readChain r g v i) lpre.length ∧
      τ ≤ (AsChainShape.interface S P).entryFinalizedTime r
        ((AsChainShape.interface S P).readChain r g v i) lpre.length ∧
      ∃ root ∈ (AsChainShape.interface S P).readChain r g v i,
        (AsChainShape.decoder S P r).marker root = some (h, f) ∧
        (AsChainShape.interface S P).entryFinalizedEpoch r
            ((AsChainShape.interface S P).readChain r g v i) lpre.length =
          (AsChainShape.decoder S P r).epochOf ((AsChainShape.decoder S P r).slot
            ((AsChainShape.finalizedPrefix S (fun n => (P n).toFGPolicy) r root).getLastD
              S.genesisRoot)) := by
  obtain ⟨lpre, h, f, lpost, he, ht, hft, -, hroot⟩ :=
    read_handoff_entry_window S P r hn hv hcol g v i hi hh (tail := []) h₁ hu h₂ hadv hfin
      (by rw [List.append_nil]; exact hread) (by rw [List.append_nil]; exact hm) hτ
  exact ⟨lpre, h, f, lpost, he, ht, hft, hroot⟩

/-- **A handoff entry in the reader's final log.** Blocks of the reader's own store whose
roots are the interface's read chain, with a height advance at `Y₂` whose finalized slot
reaches the slot of an earlier block `Y₁`, place a handoff entry in the reader's final log.
Every time at most the slot time of `Y₁`'s finalized slot is at most its entry time and its
finalized-entry time on the read chain. -/
theorem read_handoff_entry (S : Setup) (P : ∀ n, PolicyConfig n)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (g : Out) (v : V) (i : Nat) (hi : i ≤ r.2.events.length)
    (hh : r.2.point.HonestAt v (r.2.cutTime i))
    {pre mid : List (FGBlock (Fintype.card V))} {Y₁ Y₂ : FGBlock (Fintype.card V)}
    {s₁ u w : ChainState (Fintype.card V) (PolicyApp (P _).toFGPolicy)}
    (h₁ : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } (pre ++ [Y₁]) = some s₁)
    (hu : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } (pre ++ [Y₁] ++ mid) = some u)
    (h₂ : stateTransition { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } u Y₂ = some w)
    (hadv : u.h < w.h) (hfin : Y₁.slot ≤ w.slots w.F)
    (hread : (pre ++ [Y₁] ++ mid ++ [Y₂]).map (·.root) =
      (AsChainShape.interface S P).readChain r g v i)
    (hm : ∀ x ∈ pre ++ [Y₁] ++ mid ++ [Y₂],
      ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
        Store.blockView AsChainShape.encodeAC B = x)
    {τ : Time} (hτ : τ ≤ (S.params (Model.pubOf r.1) hn).toParams.slotTime (s₁.slots s₁.F)) :
    ∃ lpre h f lpost, (AsChainShape.interface S P).finalLog r g v i =
        lpre ++ Valset.Entry.handoff h f :: lpost ∧
      τ ≤ (AsChainShape.interface S P).entryTime r
        ((AsChainShape.interface S P).readChain r g v i) lpre.length ∧
      τ ≤ (AsChainShape.interface S P).entryFinalizedTime r
        ((AsChainShape.interface S P).readChain r g v i) lpre.length := by
  obtain ⟨lpre, h, f, lpost, he, ht, hft, -⟩ :=
    read_handoff_entry_root S P r hn hv hcol g v i hi hh h₁ hu h₂ hadv hfin hread hm hτ
  exact ⟨lpre, h, f, lpost, he, ht, hft⟩

/-- **A handoff-window entry from two finalizing advances on a read chain.** As
`read_handoff_live_entry` for a read chain that continues after `Y₂` by `tail`, and the entry
time is at most the slot time of `Y₂`. -/
theorem read_handoff_window_entry {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (cfg : AsChainShape.AdapterConfig V)
    (M : Valset.Policy (Valset.Slot V))
    (r : (WSys (AsChainShape.goldilocks S (fun n => (cfg.policies M n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (g : Out) (v : V) (i : Nat) (hi : i ≤ r.2.events.length)
    (hh : r.2.point.HonestAt v (r.2.cutTime i))
    {pre mid tail : List (FGBlock (Fintype.card V))} {Y₁ Y₂ : FGBlock (Fintype.card V)}
    {s₁ u w : ChainState (Fintype.card V) (PolicyApp (cfg.policies M _).toFGPolicy)}
    (h₁ : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (cfg.policies M _).toFGPolicy } (pre ++ [Y₁]) = some s₁)
    (hu : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (cfg.policies M _).toFGPolicy } (pre ++ [Y₁] ++ mid) = some u)
    (h₂ : stateTransition { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (cfg.policies M _).toFGPolicy } u Y₂ = some w)
    (hadv : u.h < w.h) (hfin : Y₁.slot ≤ w.slots w.F)
    (hread : (pre ++ [Y₁] ++ mid ++ [Y₂] ++ tail).map (·.root) =
      (AsChainShape.interface S (cfg.policies M)).readChain r g v i)
    (hm : ∀ x ∈ pre ++ [Y₁] ++ mid ++ [Y₂] ++ tail,
      ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
        Store.blockView AsChainShape.encodeAC B = x)
    {τ : Time} (hτ : τ ≤ (S.params (Model.pubOf r.1) hn).toParams.slotTime (s₁.slots s₁.F)) :
    ∃ lpre h f lpost, (AsChainShape.interface S (cfg.policies M)).finalLog r g v i =
        lpre ++ Valset.Entry.handoff h f :: lpost ∧
      τ ≤ (AsChainShape.interface S (cfg.policies M)).entryTime r
        ((AsChainShape.interface S (cfg.policies M)).readChain r g v i) lpre.length ∧
      (AsChainShape.interface S (cfg.policies M)).entryTime r
          ((AsChainShape.interface S (cfg.policies M)).readChain r g v i) lpre.length ≤
        (S.params (Model.pubOf r.1) hn).toParams.slotTime Y₂.slot ∧
      f = (AsChainShape.interface S (cfg.policies M)).entryFinalizedEpoch r
        ((AsChainShape.interface S (cfg.policies M)).readChain r g v i) lpre.length ∧
      τ ≤ (AsChainShape.interface S (cfg.policies M)).entryFinalizedTime r
        ((AsChainShape.interface S (cfg.policies M)).readChain r g v i) lpre.length := by
  obtain ⟨lpre, h, f, lpost, he, ht, hft, hub, root, hroot, hmk, hfe⟩ :=
    read_handoff_entry_window S (cfg.policies M) r hn hv hcol g v i hi hh h₁ hu h₂ hadv hfin
      hread hm hτ
  refine ⟨lpre, h, f, lpost, he, ht, hub, ?_, hft⟩
  rw [hfe]
  exact (stamp_exact S cfg M r hv hcol root
    (read_actual_blocks S cfg M r hv hcol g v i hi root hroot) h f hmk).2

/-- **A handoff-live entry from two finalizing advances on a read chain.** On the
dynamic adapter's interface for a supported policy, blocks of the reader's own store whose
roots are its read chain, with a height advance at `Y₂` whose finalized slot reaches the
slot of an earlier block `Y₁`, place a handoff entry `handoff h f` in the reader's final
log, in the form `HandoffLive` asks for: every time at most the slot time of `Y₁`'s
finalized slot is at most the entry's entry time and finalized-entry time, and `f` is the
entry's finalized epoch. -/
theorem read_handoff_live_entry {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (cfg : AsChainShape.AdapterConfig V)
    (M : Valset.Policy (Valset.Slot V))
    (r : (WSys (AsChainShape.goldilocks S (fun n => (cfg.policies M n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (g : Out) (v : V) (i : Nat) (hi : i ≤ r.2.events.length)
    (hh : r.2.point.HonestAt v (r.2.cutTime i))
    {pre mid : List (FGBlock (Fintype.card V))} {Y₁ Y₂ : FGBlock (Fintype.card V)}
    {s₁ u w : ChainState (Fintype.card V) (PolicyApp (cfg.policies M _).toFGPolicy)}
    (h₁ : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (cfg.policies M _).toFGPolicy } (pre ++ [Y₁]) = some s₁)
    (hu : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (cfg.policies M _).toFGPolicy } (pre ++ [Y₁] ++ mid) = some u)
    (h₂ : stateTransition { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (cfg.policies M _).toFGPolicy } u Y₂ = some w)
    (hadv : u.h < w.h) (hfin : Y₁.slot ≤ w.slots w.F)
    (hread : (pre ++ [Y₁] ++ mid ++ [Y₂]).map (·.root) =
      (AsChainShape.interface S (cfg.policies M)).readChain r g v i)
    (hm : ∀ x ∈ pre ++ [Y₁] ++ mid ++ [Y₂],
      ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
        Store.blockView AsChainShape.encodeAC B = x)
    {τ : Time} (hτ : τ ≤ (S.params (Model.pubOf r.1) hn).toParams.slotTime (s₁.slots s₁.F)) :
    ∃ lpre h f lpost, (AsChainShape.interface S (cfg.policies M)).finalLog r g v i =
        lpre ++ Valset.Entry.handoff h f :: lpost ∧
      τ ≤ (AsChainShape.interface S (cfg.policies M)).entryTime r
        ((AsChainShape.interface S (cfg.policies M)).readChain r g v i) lpre.length ∧
      f = (AsChainShape.interface S (cfg.policies M)).entryFinalizedEpoch r
        ((AsChainShape.interface S (cfg.policies M)).readChain r g v i) lpre.length ∧
      τ ≤ (AsChainShape.interface S (cfg.policies M)).entryFinalizedTime r
        ((AsChainShape.interface S (cfg.policies M)).readChain r g v i) lpre.length := by
  obtain ⟨lpre, h, f, lpost, he, ht, -, hf, hft⟩ :=
    read_handoff_window_entry S cfg M r hn hv hcol g v i hi hh (tail := []) h₁ hu h₂ hadv hfin
      (by rw [List.append_nil]; exact hread) (by rw [List.append_nil]; exact hm) hτ
  exact ⟨lpre, h, f, lpost, he, ht, hf, hft⟩

end Consensus.Goldilocks.Dynasty.Binding
end
