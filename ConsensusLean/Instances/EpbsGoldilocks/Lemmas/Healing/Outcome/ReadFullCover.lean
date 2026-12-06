module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadFullAnchor
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Lemmas.Model.Laws

/-! # An optimistic writer's three-quarter set covers a later read of its own slot

An honest node `y` that optimistically selected `w` at event `e` (slot `m`) counted three quarters
of the committee as actual signers above `w` (`optimistic_quorum_at_call`). At a later cut `k` of
`y` with no restart in between, each such signer's ballot is still in `y`'s pool, and its target
block, receipts and envelope are still held, so it is held and supported in `y`'s full slot-`m`
view over the cut's frame, above `⟨X, FULL⟩` for any `X` of that frame with `⟨X, FULL⟩ ⪯ w`.
Equivocators among them are not horizon-honest, fewer than half of the committee, so the set is a
carried cover of the committee (`optimistic_cover_at_read`), the input of
`outputHead_full_of_older_cover` when the read's latest view is the slot-`m` batch. -/

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- Refined paths of the erased frame are paths of the raw frame (as
`SleepyRows/AnchorCompare.lean`'s `extends_raw_of_erase`). -/
private theorem extends_raw_of_erase' {n : Nat} {Φ : Frame n} {x y : Node}
    (hxy : Extends (eraseFrame Φ) x y) : Extends Φ x y := by
  induction hxy with
  | refl => exact .refl
  | tail _ he ih =>
    refine ih.tail ?_
    obtain ⟨_, ⟨B, hB, rfl⟩, hr, hc⟩ := he
    refine ⟨B, hB, hr, ?_⟩
    rcases hc with hc | ⟨hp, _, ⟨C, hC, rfl⟩, hCr, hbind⟩
    · exact Or.inl hc
    · exact Or.inr ⟨hp, C, hC, hCr, hbind⟩

open Classical in
/-- **The optimistic writer's three-quarter set is a carried cover at a later read of its
own node.** -/
theorem optimistic_cover_at_read (clean : CleanRun r) {y : V} {e p k : Nat} (hek : e < k)
    (hk : HonestCut r y k) (hye : r.2.point.HonestAt y (r.2.cutTime (e + 1)))
    (hno : ∀ j', e < j' → j' < k → ∀ w, r.2.events[j']? ≠ some (.restart y w))
    {en : LogEntry (params (Reads.atCut r y e))}
    {ℓ : Goldilocks.ACLabel (epbsAC (params (Reads.atCut r y e)))} {U : State (Fintype.card V)}
    (he : (eventLog r y e)[p]? = some en) (hc : en.cut = .ac ℓ)
    (hU : OptimisticInput en ℓ (evtTime r e) U) {w : Node}
    (hsel : let sp := params (Reads.atCut r y e)
      let t := evtTime r e
      Confirmation.optimisticSelect sp (eraseFrame ℓ.frame) t (AC.joined sp U t)
        (AC.veto sp U (eraseFrame ℓ.frame) t) (U.headView (eraseFrame ℓ.frame) (sp.slot t) ⊤)
        = some w)
    {X : Beacon (Fintype.card V)} (hxw : RunExtends r ⟨X.root, .full⟩ w)
    (hX : X ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree)
    (hhalf : 2 * ((r.2.sel (.c1 ((params (Reads.atCut r y e)).slot (evtTime r e)))).filter
      fun i => ¬ r.2.point.HonestAt (r.2.key i) r.2.horizon).card <
        min (Fintype.card V) ep.headSeats) :
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    let m := (params (Reads.atCut r y e)).slot (evtTime r e)
    let W := L.node.ac.headView Φ m ⊤
    ∃ S K : Finset (Fin (Fintype.card V)), S ⊆ K ∧ W.participants ⊆ K ∧
      (∀ i ∈ S, 1 < (W.held.filter fun v => v.signer = i).card ∨
        ∃ v ∈ W.held, v.signer = i ∧ v ∈ W.support ∧ Extends Φ ⟨X.root, .full⟩ v.target) ∧
      K.card + (S.filter fun i => 1 < (W.held.filter fun v => v.signer = i).card).card <
        2 * S.card := by
  intro L Φ m W
  have hv := clean.1
  have hel : e < r.2.events.length :=
    (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
  obtain ⟨q', hq', -, hk', -, -, hqs, -, -, hquo⟩ := optimistic_quorum_at_call hv he hc hU hsel
  set S := Confirmation.actual q'.frame {q'.heads with held := q'.heads.support} w with hSdef
  let K := r.2.sel (.c1 m)
  have hopt := AC.optTally_iff.mp (optimistic_event hv y hq' hk')
  have hrec := (optReceipts_iff _ _ _).mp (optimistic_tally_receipts r hv hq') hk'
  have hno' : ∀ j', e + 1 ≤ j' → j' < k → ∀ w, r.2.events[j']? ≠ some (.restart y w) :=
    fun j' h1 h2 => hno j' (by omega) h2
  have hhor : r.2.cutTime k ≤ r.2.horizon := by
    exact ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon
      k hk.1
  have hcoh := heldBlocks_coherent hv clean.2
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  have hsubk := store_subset_honestBlocks hv hk.1 hk.2
  have hsube := store_subset_honestBlocks hv (Nat.succ_le_of_lt hel) hye
  -- each actual signer's ballot is held and supported at the read, above `⟨X, FULL⟩`
  have good : ∀ i ∈ S, ∃ v ∈ W.held, v.signer = i ∧ v ∈ W.support ∧
      Extends Φ ⟨X.root, .full⟩ v.target ∧ ∃ u, (v, u) ∈ (Reads.atCut r y (e + 1)).node.ac.heads ∧
        v.slot = m := by
    intro i hi
    obtain ⟨b, hb, rfl, hwb, -⟩ := Compat.mem_actual hi
    change b ∈ q'.heads.support at hb
    obtain ⟨u, hu, hbs⟩ := hopt.2.2 b hb
    have hbm : b.slot = m := hbs.trans hqs
    have hbk := Family.heads_persist hv y (Nat.succ_le_of_lt hek) hno' _ hu
    obtain ⟨⟨B₁, hB₁, hB₁r, hB₁s, hB₁p⟩, ⟨B₂, u₂, hB₂, hB₂r⟩, hfull⟩ := hrec b hb
    obtain ⟨T, hT, rfl⟩ := (tally_frame_retained r.2 hv y e hel q' hq').2 hB₁
    have hTk := store_tree_mono_le (Nat.succ_le_of_lt hek) hk.1 hT
    have hxb : RunExtends r ⟨X.root, .full⟩ b.target :=
      runExtends_trans hxw (runExtends_of_tally hv hel hye hq' hwb)
    -- `T` is above `X`, so in the read's frame
    obtain ⟨G, -, hext⟩ := runExtends_iff.mp hxb
    obtain ⟨C, hC, hCr, hXC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G, ∅⟩) hinj
      (hsubk hX.1) hext
    obtain rfl : C = T := hinj hC (hsube hT) (hCr.trans hB₁r.symm)
    have hXT := store_anc_of_held_anc hcoh (Goldilocks.Anc.mono honestBlocks_subset_held hXC) hTk
    have hTΦ : C ∈ Φ.tree := ⟨hTk, hX.2.trans hXT⟩
    have h2 := frame_extends_of_runExtends hinj (reachable_atCut y k) hsubk
      ⟨eraseBlock X, ⟨X, hX, rfl⟩, rfl⟩ ⟨eraseBlock C, ⟨C, hTΦ, rfl⟩, hB₁r⟩ hxb
    set T' := C with hT'
    have hT' : T' ∈ Φ.tree := hTΦ
    have hZr : T'.root = b.target.root := hB₁r
    have hsup : b ∈ W.support := by
      refine mem_headView_top_support.mpr ⟨⟨u, hbk, hbm⟩, headStamp_lt_iff_parts.mpr
        ⟨⟨T', hT', hZr, hB₁s, hB₁p⟩, ?_, fun hf => ?_⟩⟩
      · rcases hB₂ with hB₂ | hB₂
        · exact ⟨B₂, u₂, Family.blocks_persist hv y (Nat.succ_le_of_lt hek) hB₂, hB₂r,
            WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)⟩
        · exact ⟨eraseBlock B₂, u₂, Family.blocks_persist hv y (Nat.succ_le_of_lt hek) hB₂,
            hB₂r, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)⟩
      · obtain ⟨E, uE, hE, B₃, w₃, hB₃, hB₃r, hbind⟩ := hfull hf
        refine ⟨E, uE, envelopes_persist hv y (Nat.succ_le_of_lt hek) hk.1 _ hE,
          WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _), ?_⟩
        rcases hB₃ with hB₃ | hB₃
        · exact ⟨B₃, w₃, Family.blocks_persist hv y (Nat.succ_le_of_lt hek) hB₃, hB₃r, hbind⟩
        · exact ⟨eraseBlock B₃, w₃, Family.blocks_persist hv y (Nat.succ_le_of_lt hek) hB₃,
            hB₃r, hbind⟩
    exact ⟨b, (Finset.mem_filter.mp hsup).1, rfl, hsup, extends_raw_of_erase' h2, u, hu, hbm⟩
  -- seats
  have seatedK : ∀ (v : HeadVote (Fintype.card V)) u j',
      (v, u) ∈ (Reads.atCut r y j').node.ac.heads →
      v.slot = m → v.signer ∈ K := by
    intro v u j' hm hs
    have h := (Compat.seated_iff.mp (Compat.seated_atCut hv y j')).2 _ hm
    rwa [hs] at h
  have hSK : S ⊆ K := by
    intro i hi
    obtain ⟨v, -, rfl, -, -, u, hu, hvm⟩ := good i hi
    exact seatedK v u (e + 1) hu hvm
  have hVK : W.participants ⊆ K := by
    intro i hi
    obtain ⟨v, hv', rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨u, hu, hvm⟩ := AC.mem_headView_held hv'
    exact seatedK v u k hu hvm
  -- equivocators are faulty seats
  generalize hFdef : ((r.2.sel (.c1 m)).filter
    fun i => ¬ r.2.point.HonestAt (r.2.key i) r.2.horizon) = F at hhalf
  have hEq : ∀ i ∈ S, 1 < (W.held.filter fun v => v.signer = i).card → i ∈ F := by
    intro i hiS h2
    rw [← hFdef]
    refine Finset.mem_filter.mpr ⟨hSK hiS, fun hh => ?_⟩
    obtain ⟨c₁, hc₁, c₂, hc₂, h12⟩ := Finset.one_lt_card.mp h2
    obtain ⟨hc₁, hk₁⟩ := Finset.mem_filter.mp hc₁
    obtain ⟨hc₂, hk₂⟩ := Finset.mem_filter.mp hc₂
    obtain ⟨u₁, hu₁, hs₁⟩ := AC.mem_headView_held hc₁
    obtain ⟨u₂, hu₂, hs₂⟩ := AC.mem_headView_held hc₂
    have hon : ∀ c : HeadVote (Fintype.card V), c.signer = i →
        r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime k) := fun c hc =>
      fun hf => hh (r.2.point.faultyAt_mono hhor (hc ▸ hf))
    obtain ⟨j₁, -, he₁⟩ := pool_ballot_emitted hv hk.1 hu₁ (hon c₁ hk₁)
    obtain ⟨j₂, -, he₂⟩ := pool_ballot_emitted hv hk.1 hu₂ (hon c₂ hk₂)
    exact h12 (honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) c₁ c₂ j₁ j₂ he₁ he₂
      (hk₁.trans hk₂.symm) (hs₁.trans hs₂.symm))
  have hcard : K.card = min (Fintype.card V) ep.headSeats := by
    have h := (show r.2.ExecutionValid from hv).selValid (.c1 m)
    change K.card = min ep.headSeats (Fintype.card V) at h
    rw [h, min_comm]
  have hquo' : 3 * min (Fintype.card V) ep.headSeats ≤ 4 * S.card := hquo
  rw [← hcard] at hquo' hhalf
  have hfin : K.card + F.card < 2 * S.card := by omega
  refine ⟨S, K, hSK, hVK, fun i hi => ?_, ?_⟩
  · obtain ⟨v, hv', hvi, hsup, hext, -⟩ := good i hi
    exact Or.inr ⟨v, hv', hvi, hsup, hext⟩
  · refine lt_of_le_of_lt (Nat.add_le_add_left (Finset.card_le_card fun i hi => ?_) _) hfin
    obtain ⟨hiS, h2⟩ := Finset.mem_filter.mp hi
    exact hEq i hiS h2

end Consensus.EpbsGoldilocks

end
