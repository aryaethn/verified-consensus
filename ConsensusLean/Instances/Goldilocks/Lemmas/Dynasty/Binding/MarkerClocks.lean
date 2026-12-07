module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Decoder
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Metadata
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.PolicyReplay
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Markers

/-! # Decoder clocks at a held handoff marker

A chain held by an honest node has fresh roots (`held_freshRoots`). At a handoff marker
of such a chain, the decoder reports the marker with the post-marker epochs, the marker's
block time is its slot time, and the finalized-prefix time of the marker is at least the
slot time of the finalized block of the post-marker replay (`held_marker_clocks`). Composed with
`marker_of_two_advances`: a held chain whose height advances at `Y₂` with finalized slot at
least the slot of an earlier block `Y₁` commits a handoff entry whose entry time and
finalized-entry time are at least the slot time of `Y₁`'s finalized slot
(`held_handoff_entry`). -/

public section
namespace Consensus.Goldilocks.Dynasty.Binding
open Consensus Shape Goldilocks.AsChainShape

/-- A chain held by an honest node, parent-linked from genesis and avoiding genesis, has
distinct roots: honest stores determine blocks by their roots. -/
theorem held_freshRoots (S : Setup) (P : ∀ n, Valset.FGPolicy n)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (Sys (AsChainShape.goldilocks S P) V).Run)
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
    (r : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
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


/-- **A held handoff entry from two finalizing advances.** On a held, parent-linked,
non-genesis chain, a height advance at `Y₂` whose finalized slot reaches the slot of an
earlier block `Y₁` commits a handoff entry in the chain's committed log. Every time at most
the slot time of `Y₁`'s finalized slot is at most that entry's entry time and its
finalized-entry time. -/
theorem held_handoff_entry (S : Setup) (P : ∀ n, PolicyConfig n)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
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
  have hw : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } (pre ++ [Y₁] ++ mid ++ [Y₂]) = some w := by
    dsimp only [Params.fg] at hu h₂ ⊢
    rw [replay_append, hu]; exact h₂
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
  have hLeq : L = pre'.map (·.root) ++ M.root :: suf.map (·.root) := by
    rw [← hL, ← hsuf]; simp
  obtain ⟨hT, -, hFT⟩ := entry_clocks S P r (pre'.map (·.root)) (suf.map (·.root)) M.root
    reqs.length (by rw [hent]; simp)
  refine ⟨(pre'.map (·.root)).flatMap D.entries ++ reqs, b.cfg.app.epoch,
    b.cfg.app.finalizedEpoch, (suf.map (·.root)).flatMap D.entries, ?_, ?_, ?_⟩
  · rw [hLeq, List.flatMap_append, List.flatMap_cons, hent]; simp [D]
  · rw [hLeq, List.length_append, hT, htime]
    exact hτ.trans (mono (hfs.trans hle))
  · rw [hLeq, List.length_append, hFT]
    exact hτ.trans ((mono hfs).trans hfint)

end Consensus.Goldilocks.Dynasty.Binding
end
