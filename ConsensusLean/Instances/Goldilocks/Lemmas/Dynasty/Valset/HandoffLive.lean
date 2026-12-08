module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Valset.HandoffLag
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Rows
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.MarkerClocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Endpoint.FinalReads
import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.FinalEntry
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Handoff markers from on-chain fresh finality

A ready reader's final read chain ends at its finalized block, which is a height entry of the
chain (`replay_finalized_entry` on the certifying candidate). Given two blocks `Z₁`, `Z₂` of the
read whose replayed finalized blocks are fresh after `τ` and after `Z₁` respectively, finality
only moves forward along the chain (`replay_finalized_mono`), so the tip's replayed finalized
block reaches `Z₁`, which lies strictly before the tip (`replay_finalized_ne_last`); the replay
half (`read_handoff_live_entry`) then places a handoff entry with both clocks after `τ`
(`read_handoff_of_fresh_final`). Two queries of `OnChainFreshFinal`, at a window's start and
`D` delays later, supply `Z₁` and `Z₂` within the handoff bound (`handoff_live_of_fresh_final`). -/

public section

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape

/-- Two prefixes of a list with distinct keys that end in elements with the same key are the
same prefix. -/
private theorem prefix_eq_of_last_key {α β : Type} (f : α → β) {c p q : List α} {x y : α}
    (hn : (c.map f).Nodup) (hp : p ++ [x] <+: c) (hq : q ++ [y] <+: c) (hxy : f x = f y) :
    p = q ∧ x = y := by
  have key : ∀ {p q : List α} {x y : α}, p ++ [x] <+: c → q ++ [y] <+: c → f x = f y →
      (p ++ [x]).length ≤ (q ++ [y]).length → p = q ∧ x = y := by
    intro p q x y hp hq hxy hle
    have hpq : p ++ [x] <+: q ++ [y] := List.prefix_of_prefix_length_le hp hq hle
    obtain ⟨t, ht⟩ := hpq
    rcases t.eq_nil_or_concat with rfl | ⟨t', z, rfl⟩
    · simpa using ht
    · have hqe : q = p ++ [x] ++ t' ∧ y = z := by
        have := ht
        rw [List.concat_eq_append, ← List.append_assoc] at this
        exact List.append_inj' this rfl |>.imp (·.symm) (fun h => (List.singleton_inj.mp h).symm)
      obtain ⟨rfl, rfl⟩ := hqe
      obtain ⟨s, hs⟩ := hq
      rw [← hs, List.map_append] at hn
      have h2 := hn.of_append_left
      rw [List.map_append, List.nodup_append] at h2
      exact (h2.2.2 (f x) (List.mem_map_of_mem (by simp)) (f y) (by simp) hxy).elim
  rcases le_total (p ++ [x]).length (q ++ [y]).length with h | h
  · exact key hp hq hxy h
  · exact (key hq hp hxy.symm h).imp Eq.symm Eq.symm

/-- Blocks of an honest store that replay from genesis are not genesis: replayed slots are
positive, and the stored block at the genesis root is the genesis block, at slot zero. -/
private theorem held_replay_non_genesis {sp : AC.ACParams} {R : Registry sp.n}
    {st : Store sp.toParams (AC.Payload sp.n) R}
    (hs : Store.Reachable AsChainShape.encodeAC (goldilocksNode sp).genesisPayload st)
    {c : List (FGBlock sp.n)} {s : ChainState sp.n R.App}
    (hc : replay { sp.toParams.fg with registry := R } c = some s)
    (hm : ∀ x ∈ c, ∃ B ∈ st.toStore.tree, Store.blockView AsChainShape.encodeAC B = x) :
    ∀ b ∈ c, b.root ≠ sp.genesisRoot := by
  have pos : ∀ b ∈ c, 0 < b.slot := by
    apply replay_induction _ (P := fun c _ => ∀ b ∈ c, 0 < b.slot) ?_ ?_ hc
    · simp
    · intro pre u b t _ ih ht B hB
      rcases List.mem_append.mp hB with hB | hB
      · exact ih B hB
      · have he := List.mem_singleton.mp hB
        subst B
        have h := (Store.stateTransition_slot ht).2.2
        omega
  intro b hb he
  obtain ⟨B, held, hview⟩ := hm b hb
  have eq := (Store.tree_coherent hs).2.1.1 held (Store.tree_coherent hs).2.2
    (show B.root = sp.genesisRoot from (congrArg (·.root) hview).trans he)
  have hz : b.slot = 0 := by rw [← hview, eq]; rfl
  have := pos b hb
  omega

set_option backward.isDefEq.respectTransparency false in
/-- **A handoff entry from two on-chain fresh blocks of a final read.** Let `Z₁` and `Z₂` be
blocks of a ready reader's final read chain whose replayed finalized blocks have slot time at
least `τ` and at least the slot time of `Z₁`, respectively. Then the reader's final log has a
handoff entry whose entry time and finalized-entry time are at least `τ`, with its finalized
epoch: the marker lies after `Z₁`, up to the read's tip, which is a height entry. -/
theorem read_handoff_of_fresh_final (S : Setup) {V : Type} [Fintype V] [DecidableEq V]
    (cfg : AsChainShape.AdapterConfig V) (M : Valset.Policy (Valset.Slot V))
    (r : (WSys (AsChainShape.goldilocks S (fun n => (cfg.policies M n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length)
    (hh : r.2.point.HonestAt v (r.2.cutTime i)) {τ : Time}
    {pre₁ suf₁ pre₂ suf₂ : List (FGBlock (Fintype.card V))} {Z₁ Z₂ : FGBlock (Fintype.card V)}
    {w₁ w₂ : ChainState (Fintype.card V) (PolicyApp (cfg.policies M _).toFGPolicy)}
    (hr₁ : (pre₁ ++ [Z₁] ++ suf₁).map (·.root) =
      (AsChainShape.interface S (cfg.policies M)).readChain r .finalized v i)
    (hm₁ : ∀ x ∈ pre₁ ++ [Z₁] ++ suf₁, ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
      Store.blockView AsChainShape.encodeAC B = x)
    (hw₁ : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (cfg.policies M _).toFGPolicy } (pre₁ ++ [Z₁]) = some w₁)
    (hτ : τ ≤ (S.params (Model.pubOf r.1) hn).toParams.slotTime (w₁.slots w₁.F))
    (hr₂ : (pre₂ ++ [Z₂] ++ suf₂).map (·.root) =
      (AsChainShape.interface S (cfg.policies M)).readChain r .finalized v i)
    (hm₂ : ∀ x ∈ pre₂ ++ [Z₂] ++ suf₂, ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
      Store.blockView AsChainShape.encodeAC B = x)
    (hw₂ : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (cfg.policies M _).toFGPolicy } (pre₂ ++ [Z₂]) = some w₂)
    (hZ : (S.params (Model.pubOf r.1) hn).toParams.slotTime Z₁.slot ≤
      (S.params (Model.pubOf r.1) hn).toParams.slotTime (w₂.slots w₂.F)) :
    ∃ lpre h f lpost, (AsChainShape.interface S (cfg.policies M)).finalLog r .finalized v i =
        lpre ++ Valset.Entry.handoff h f :: lpost ∧
      τ ≤ (AsChainShape.interface S (cfg.policies M)).entryTime r
        ((AsChainShape.interface S (cfg.policies M)).readChain r .finalized v i) lpre.length ∧
      f = (AsChainShape.interface S (cfg.policies M)).entryFinalizedEpoch r
        ((AsChainShape.interface S (cfg.policies M)).readChain r .finalized v i) lpre.length ∧
      τ ≤ (AsChainShape.interface S (cfg.policies M)).entryFinalizedTime r
        ((AsChainShape.interface S (cfg.policies M)).readChain r .finalized v i) lpre.length := by
  classical
  have mono := (S.params (Model.pubOf r.1) hn).toParams.slotTime_strictMono.monotone
  have hs := Simulation.engine_reachable S (fun n => (cfg.policies M n).toFGPolicy) r.2 hn v i
  obtain ⟨read, hreadDef⟩ : ∃ read : List (FGBlock (Fintype.card V)),
      read = (((r.2.stateBefore i v).st.1 hn).fg.chains
        ((r.2.stateBefore i v).st.1 hn).fg.F.root).map
        (Store.blockView AsChainShape.encodeAC) := ⟨_, rfl⟩
  have hread : read.map (·.root) =
      (AsChainShape.interface S (cfg.policies M)).readChain r .finalized v i := by
    change _ = AsChainShape.readChain S _ r .finalized v i
    simp only [AsChainShape.readChain, dite_eq_left hn, hreadDef]
    rw [List.map_map]; rfl
  have hmem : ∀ x ∈ read, ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
      Store.blockView AsChainShape.encodeAC B = x := by
    intro x hx
    rw [hreadDef] at hx
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hx
    exact ⟨X, Store.chains_mem hs _ X hX, rfl⟩
  have hng : ∀ b ∈ read, b.root ≠ S.genesisRoot := by
    rw [hreadDef]; exact Binding.held_chain_non_genesis hs _
  have hlink : ParentLinked S.genesisRoot read := by
    rw [hreadDef]
    exact Store.parentLinked_of_linked AsChainShape.encodeAC (Store.chains_linked hs _)
  have time : ∀ Y ∈ read, AsChainShape.blockTime S (cfg.policies M) r Y.root =
      (S.params (Model.pubOf r.1) hn).toParams.slotTime Y.slot := by
    intro Y hY
    obtain ⟨B, hB, rfl⟩ := hmem Y hY
    rw [AsChainShape.blockTime, dite_eq_left hn]
    exact congrArg _ (Binding.decoder_fields S (cfg.policies M) r hn hv hcol v i hi hh hB).2.1
  -- both blocks lie on the read
  have heq : ∀ {c : List (FGBlock (Fintype.card V))}, c.map (·.root) = read.map (·.root) →
      (∀ x ∈ c, ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
        Store.blockView AsChainShape.encodeAC B = x) → c = read := by
    intro c hroots hc
    have hlen : c.length = read.length := by
      simpa only [List.length_map] using congrArg List.length hroots
    refine List.ext_getElem hlen fun n h₁ h₂ => ?_
    obtain ⟨B, hB, hBx⟩ := hc _ (List.getElem_mem h₁)
    obtain ⟨B', hB', hBx'⟩ := hmem _ (List.getElem_mem h₂)
    have hr : B.root = B'.root := by
      have := congrArg (·[n]?) hroots
      simp only [List.getElem?_map, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂,
        Option.map_some, Option.some.injEq] at this
      rw [← hBx, ← hBx'] at this
      exact this
    have hb : ((r.2.stateBefore i v).st.1 hn).fg.blocks B.root = some B' := by
      rw [hr]; exact hB'
    rw [← hBx, ← hBx', Option.some.inj ((show _ = some B from hB).symm.trans hb)]
  have hc₁ := heq (hr₁.trans hread.symm) hm₁
  have hc₂ := heq (hr₂.trans hread.symm) hm₂
  obtain ⟨pre, Y₂, hsplit⟩ : ∃ pre Y₂, read = pre ++ [Y₂] := by
    rcases read.eq_nil_or_concat with h | ⟨pre, Y₂, h⟩
    · rw [← hc₁] at h; simp at h
    · exact ⟨pre, Y₂, by simpa using h⟩
  have hY₂F : Y₂.root = ((r.2.stateBefore i v).st.1 hn).fg.F.root := by
    have last := Store.chains_last hs (Store.cache_invariants hs).1
    change (((r.2.stateBefore i v).st.1 hn).fg.chains
      ((r.2.stateBefore i v).st.1 hn).fg.F.root).getLast?.getD _ =
      ((r.2.stateBefore i v).st.1 hn).fg.F at last
    have hlastR : read.getLast? = some Y₂ := by rw [hsplit]; simp
    rw [hreadDef, List.getLast?_map] at hlastR
    cases hc : (((r.2.stateBefore i v).st.1 hn).fg.chains
        ((r.2.stateBefore i v).st.1 hn).fg.F.root).getLast? with
    | none => simp [hc] at hlastR
    | some YC =>
      simp only [hc, Option.map_some, Option.some.injEq] at hlastR
      rw [hc, Option.getD_some] at last
      rw [← hlastR, last]; rfl
  have hg : ((r.2.stateBefore i v).st.1 hn).fg.F.root ≠ S.genesisRoot :=
    hY₂F ▸ hng Y₂ (by rw [hsplit]; simp)
  -- the reader's finalized block is a height entry of its read
  obtain ⟨c, sc, hc, hcF, hpc, -, hcl, hcm⟩ :=
    final_read_candidate S (fun n => (cfg.policies M n).toFGPolicy) r hn v i hv hcol hi hh hg
  rw [← hreadDef] at hpc
  have hcg := held_replay_non_genesis hs hc hcm
  have hcf := Binding.held_freshRoots S _ r hn hv hcol v i hi hh hc hcl hcg hcm
  obtain ⟨pre', B, suf', u, w, hcd, hu, hw, huw, hB⟩ :=
    replay_finalized_entry _ hc (by rw [hcF]; exact hg)
  obtain ⟨rfl, rfl⟩ := prefix_eq_of_last_key (·.root) ((freshRoots_iff _ _).mp hcf).1
    (hsplit ▸ hpc) ⟨suf', by rw [hcd]⟩ (hY₂F.trans (hB.trans hcF).symm)
  have hrw : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (cfg.policies M _).toFGPolicy } read = some w := by
    rw [hsplit, replay_append, hu]; exact hw
  have hrf := Binding.held_freshRoots S _ r hn hv hcol v i hi hh hrw hlink hng hmem
  have hinj : ∀ B ∈ read, ∀ C ∈ read, B.root = C.root → B = C :=
    fun B hB C hC => List.inj_on_of_nodup_map ((freshRoots_iff _ _).mp hrf).1 hB hC
  -- the tip's on-chain finalized block reaches `Z₁`
  have hmono : w₂.slots w₂.F ≤ w.slots w.F := by
    apply replay_finalized_mono _ hw₂ (d := suf₂)
    · rw [hc₂]; exact hrw
    · rw [hc₂]; exact hrf
  have hfin : Z₁.slot ≤ w.slots w.F :=
    ((S.params (Model.pubOf r.1) hn).toParams.slotTime_strictMono.le_iff_le.mp hZ).trans hmono
  -- `Z₁` lies strictly before the tip
  have hne : w.F ≠ Y₂.root :=
    replay_finalized_ne_last _ (by rw [← hsplit]; exact hrw) (hsplit ▸ hrf)
  have hZpos : 0 < Z₁.slot := by
    rw [replay_append, Option.bind_eq_some_iff] at hw₁
    obtain ⟨_, _, h⟩ := hw₁
    have := ((stateTransition_eq_some _).mp h).1.1
    omega
  have hlt : w.slots w.F < Y₂.slot := by
    have hus := ((stateTransition_eq_some _).mp hw).1.1
    rcases replay_finalized_block _ hrw hrf with ⟨-, h0⟩ | ⟨X, hX, hXF, hXs⟩
    · omega
    · rw [hXs]
      rw [hsplit] at hX
      rcases List.mem_append.mp hX with hX | hX
      · exact lt_of_le_of_lt ((replay_slots _ hu).1 X hX) hus
      · exact absurd (hXF.symm.trans (congrArg (·.root) (List.mem_singleton.mp hX))) hne
  obtain ⟨mid, hpre⟩ : ∃ mid : List (FGBlock (Fintype.card V)), pre = pre₁ ++ [Z₁] ++ mid := by
    have hd₁ := hc₁.trans hsplit
    rcases suf₁.eq_nil_or_concat with rfl | ⟨mid, Z, rfl⟩
    · rw [List.append_nil] at hd₁
      obtain ⟨-, hZY⟩ := List.append_inj' hd₁ rfl
      rw [List.singleton_inj.mp hZY] at hfin
      omega
    · rw [List.concat_eq_append, ← List.append_assoc] at hd₁
      exact ⟨mid, (List.append_inj' hd₁ rfl).1.symm⟩
  -- the replay half
  subst hpre
  exact Binding.read_handoff_live_entry S cfg M r hn hv hcol .finalized v i hi hh hw₁ hu hw huw
    hfin (by rw [← hsplit]; exact hread) (by rw [← hsplit]; exact hmem) hτ

set_option backward.isDefEq.respectTransparency false in
/-- **Handoff liveness from on-chain fresh finality.** If final reads carry on-chain fresh
finality within `D` delays of a query, `R` delays before the reader's cut, and `D + R` is at
most the handoff bound, every supported policy's handoff markers recur at the advertised
interval: two queries, at the window's start and `D` delays later, give the two fresh blocks
of `read_handoff_of_fresh_final`. -/
theorem handoff_live_of_fresh_final {S : Setup} {A : ContractAssumptions S} {V : Type}
    [Fintype V] [DecidableEq V] {cfg : AsChainShape.AdapterConfig V}
    {C : Valset.Advertisement V} {K : DynamicContract S A}
    (D R : {X : ℕ+ // DeepAdmits S A X} → Nat) (hF : OnChainFreshFinal S A V cfg C K D R)
    (hb : ∀ idx, D idx + R idx ≤ handoffBound S A idx) (H : DynamicPremises S A V cfg C K)
    (M : Valset.Policy (Valset.Slot V)) (hM : M ∈ C.supports) :
    Valset.HandoffLive (WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V)
      ((AsChainShape.dynamicAdapter S cfg C).interface M)
      (shapeProgress (Shape.unweighted ((AsChainShape.dynamicAdapter S cfg C).shape M)) V)
      K.toCapabilityContract.base K.service := by
  intro g hg idx gst r hvalid hA
  by_cases hex : (WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).Excuse r
  · exact Or.inr hex
  left
  have hq := ((onChainFreshFinal_iff S A V cfg C K D R).mp hF H M hM gst idx r hvalid
    hA).resolve_right hex
  beta_reduce at hq
  change some Out.finalized = some g at hg
  obtain rfl := Option.some.inj hg
  intro k v i hk hi hheal hwin hready
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hint : ((D idx + R idx : Nat) : Time) ≤ (K.service.handoffInterval idx : Time) := by
    exact_mod_cast (hb idx).trans (H.handoff idx)
  have hΔ := ((WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).pt r).env.ΔAC_pos
  generalize ((WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).pt r).env.ΔAC = Δ
    at hq hwin hΔ
  generalize ((WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).trace r).cutTime k = t₁
    at hheal hwin ⊢
  have hmul := mul_le_mul_of_nonneg_right hint hΔ.le
  push_cast at hmul
  have hD : (0 : Time) ≤ (D idx : Time) * Δ := by positivity
  have hR : (0 : Time) ≤ (R idx : Time) * Δ := by positivity
  obtain ⟨pre₁, suf₁, Z₁, w₁, hr₁, hm₁, hw₁, hτ₁, hZ₁⟩ :=
    hq hn v i t₁ hheal hi (by linarith) hready
  obtain ⟨pre₂, suf₂, Z₂, w₂, hr₂, hm₂, hw₂, hτ₂, -⟩ :=
    hq hn v i (t₁ + (D idx : Time) * Δ) (by linarith) hi (by linarith) hready
  exact read_handoff_of_fresh_final S cfg M r hn hvalid hex v i hi hready.1 hr₁ hm₁ hw₁ hτ₁
    hr₂ hm₂ hw₂ (hZ₁.trans hτ₂)

end Consensus.Goldilocks.Dynasty

end
