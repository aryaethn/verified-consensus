module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastThrough
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CoverThrough
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusDrained
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarryLater
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HonestCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Run wrappers for the refined and optimistic origins of the cast walk-through

Proposition (2) of the start-prefix pair, at run level, for two origins of the proposer's anchor:

- `cast_through_refined_run`: a FULL or EMPTY lock target, with the status carry discharged by
  Refined's `statusCarry_all_of_drained_admissible` (a high lock family in a drained admissible
  run).
- `cast_through_quorum_run`: the target of an honest optimistic read of the previous slot. Its
  three-quarter quorum (`optimistic_quorum`) is relayed into the cast views
  (`optSupporters_in_cast_views`); the views' participants are seats, and an equivocating
  participant is not honest at the horizon (`views_honest_unique`), so under the committee bound
  `walk_through_of_quorum` applies. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- The participants of an honest cast's views are seats of the previous slot's committee. -/
private theorem castViews_participants_seated (hv : (epbsSystem ep V).Valid r)
    {a : HeadVote (Fintype.card V)} {j : Nat} {q : Tally (Fintype.card V)}
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A) :
    (AC.views (Family.params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time
      false).participants ⊆ r.2.sel (.c1 (a.slot - 1)) := by
  classical
  intro k hk
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨-, -, has, -, -, -, -, hAH, -⟩ := castState_iff.mp hA
  obtain ⟨hs, hsrc⟩ := views_held_slot hc
  have seat := fun x u (hu : (x, u) ∈ A.heads) =>
    (Compat.seated_iff.mp (Compat.seated_atCut hv (r.2.key a.signer) (j + 1))).2 _ (hAH hu)
  rw [← has] at hs
  rcases hsrc with ⟨u, hu⟩ | hcnt | ⟨x, hx, y, hy, -, hxs, -, hxk, -⟩
  · rw [← hs]; exact seat c u hu
  · obtain ⟨⟨c', u⟩, hu, rfl⟩ := List.mem_map.mp hcnt
    rw [← hs]; exact seat _ u hu
  · obtain ⟨⟨x', ux⟩, hux, rfl⟩ := List.mem_map.mp hx
    rw [← hs, ← hxs, ← hxk]; exact seat x' ux hux

open Classical in
/-- **The optimistic origin at run level.** Let `q'` be an honest optimistic read of slot
`a.slot - 1` confirming `x₀` (by `v₀` at event `j'`), above an honest block `P` of the root of
`y₀` with `RunExtends r y₀ x₀`; let `a` be an honest HEAD cast at event `j` by `z` with tally `q`,
cast state `A` and recorded walk domain `(aq, dq)`, under `NetService r g z` with
`g ≤ ts(a.slot - 1)` and the committee bound at `a.slot - 1`. For `P`'s block `b` in the cast frame,
every `x` between `aq` and `⟨b, PENDING⟩` is below the raw cast walk head, given the walk domain on
the way and older splits. -/
theorem cast_through_quorum_run (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {A : State (Fintype.card V)} (hCS : CastState r (r.2.key a.signer) j q a A)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) {b : Beacon (Fintype.card V)}
    (hb : b ∈ q.frame.tree) (hbr : b.root = P.root) (ha1 : 1 ≤ a.slot)
    (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat))
    (hF : 2 * ((r.2.sel (.c1 (a.slot - 1))).filter
      (fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon)).card <
      min (Fintype.card V) ep.headSeats)
    {v₀ : V} {j' : Nat} (hj'l : j' < r.2.events.length)
    (hv₀ : r.2.point.HonestAt v₀ (r.2.cutTime (j' + 1)))
    {q' : Tally (Fintype.card V)} (hq' : q' ∈ Reads.talliesAt r v₀ j')
    (hk' : q'.kind = .optimistic) (hqs : q'.slot = a.slot - 1)
    {y₀ x₀ : Node} (hPy : P.root = y₀.root) (hyx : RunExtends r y₀ x₀)
    (hconf : Compat.Confirms (Family.params (Reads.atCut r v₀ j')) q' x₀)
    {aq : Node} {dq : Node → Prop} (hqd : q.walkDomain = some (aq, dq))
    (hTree : q.frame.tree.Finite) {x : Node} {bx : Beacon (Fintype.card V)}
    (hbx : bx ∈ q.frame.tree) (hxb : x.root = bx.root) (hax : Extends q.frame aq x)
    (hxy : Extends q.frame x ⟨b.root, .pending⟩)
    (hDom : ∀ B C st, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C st →
      Extends q.frame aq ⟨B.root, st⟩ → Extends q.frame ⟨C.root, .pending⟩ x →
      dq ⟨C.root, .pending⟩ ∧ dq ⟨B.root, st⟩ ∧
        B.slot + 2 ≤ (Family.params (Reads.atCut r (r.2.key a.signer) j)).slot q.time)
    (hHere : x.status ≠ .pending → dq x ∧
      bx.slot + 2 ≤ (Family.params (Reads.atCut r (r.2.key a.signer) j)).slot q.time) :
    Extends q.frame x (AC.walk (Family.params (Reads.atCut r (r.2.key a.signer) j)) A q.frame
      q.time false).2.1 := by
  have hcs := castState_iff.mp hCS
  have hRoot := hcs.2.2.2.2.2.1
  have hA := hcs.2.2.2.2.2.2.1
  have hV := (walk_head_eq hA hqd).1
  set M := AC.views (Family.params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time false
  have hT : ∀ c ∈ optimisticSupporters q' x₀, c.signer ∈ M.participants ∧
      ((c ∈ M.held ∧ c ∈ M.support ∧ Extends q.frame ⟨b.root, .pending⟩ c.target) ∨
        1 < (M.held.filter fun v : HeadVote (Fintype.card V) => v.signer = c.signer).card) :=
    optSupporters_in_cast_views hv hnc hnet ha hjz hq hqa hqh hCS hP hb hbr ha1 hg hj'l
      hv₀ hq' hk' hqs hPy hyx hconf
  have hq3 := (optimistic_quorum hk' hconf).1
  have hsub := castViews_participants_seated hv hCS
  have hcard : (r.2.sel (.c1 (a.slot - 1))).card = min (Fintype.card V) ep.headSeats := by
    have h := (show r.2.ExecutionValid from hv).selValid (.c1 (a.slot - 1))
    change (r.2.sel (.c1 (a.slot - 1))).card = min ep.headSeats (Fintype.card V) at h
    rw [h, min_comm]
  have hP' : M.participants.card ≤ min (Fintype.card V) ep.headSeats :=
    hcard ▸ Finset.card_le_card hsub
  -- equivocating participants are faulty seats
  have hEsub : (M.participants.filter fun k =>
      1 < (M.held.filter fun (w : HeadVote (Fintype.card V)) => w.signer = k).card) ⊆
      (r.2.sel (.c1 (a.slot - 1))).filter
        (fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon) := by
    intro k hk
    obtain ⟨hp, hlt⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨hsub hp, fun hh => ?_⟩
    obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := Finset.one_lt_card.mp hlt
    obtain ⟨hc₁, hk₁⟩ := Finset.mem_filter.mp hc₁
    obtain ⟨hc₂, hk₂⟩ := Finset.mem_filter.mp hc₂
    exact hne (views_honest_unique hv ha hCS hc₁ hc₂ (hk₂.trans hk₁.symm) (hk₁ ▸ hh)).symm
  have hEq := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Finset.card_le_card hEsub)) hF
  rw [← hV] at hT hP' hEq
  exact walk_through_of_quorum hA hqd hTree hRoot hbx hxb hax hxy (optimisticSupporters q' x₀)
    hT hq3 hP' hEq hDom hHere

/-- **The refined origin at run level.** `cast_through_refined` with its status carry discharged
by `statusCarry_all_of_drained_admissible` for a lock family `Q` holding the proposer's anchor
lock `L` (FULL or EMPTY target): a high family in a drained admissible run, with Refined's named
inputs. -/
theorem cast_through_refined_run (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail) {Q : Lock → Nat → Prop} (hC : RefinedCountedBefore r Q)
    (hS : RefinedSameSlot r Q) (hQc : StatusCutSource r Q) {σ : Nat}
    (hFσ : CommitteeHonestHalf r σ) (hσ : ∀ L n, Q L n → σ ≤ L.slot)
    {H : Nat} (hAtt : AttSourcedByLock r Q H)
    (hQh : ∀ l n, Q l n → HighAt r H l.target.root) (hH1 : 1 ≤ H)
    (hDomIn : StatusDomainInput r Q z)
    (hSlow : SlowFirstRead r Q z) (hFastIn : StatusFirstCountFast r Q z)
    (hQg : ∀ L n, Q L n → g ≤ 4 * r.1.ΔAC * L.slot)
    (hQz : ∀ L n, Q L n → r.2.cutTime n ≤ z)
    (hBAQ : ∀ L n, Q L n → r.2.cutTime n ≤ z → ∀ b j', EmittedAt r b j' →
      r.2.cutTime (j' + 1) ≤ z → L.slot < b.slot → BallotAbove r L.target.root b)
    (hFBQ : ∀ L n, Q L n → ∀ v j s, L.slot < s → r.2.point.HonestAt v (r.2.cutTime (j + 1)) →
      ∀ a j', EmittedAt r a j' → a.slot = s → ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (j + 1)).node.fg.F B)
    {y : V} {i : Nat} (hi : i < r.2.events.length)
    (hy : r.2.point.HonestAt y (r.2.cutTime (i + 1))) {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y i) {a : HeadVote (Fintype.card V)}
    (ha : q.emittedHead = some a) (hk : q.kind = .voter) (hs1 : 1 ≤ q.slot)
    (hg : g ≤ 4 * r.1.ΔAC * (q.slot - 1 : Nat)) (hdz : 4 * r.1.ΔAC * q.slot + 3 * r.1.ΔAC ≤ z)
    (hFB : ∀ c j, EmittedAt r c j → c.slot = q.slot →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = c.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y (i + 1)).node.fg.F B)
    (hShape : ∀ c j, EmittedAt r c j → c.slot = q.slot →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = c.target.root →
        B.slot ≤ c.slot ∧ (B.slot = c.slot → c.target.status = .pending))
    {A : State (Fintype.card V)} (hA : WalkInput (Family.params (Reads.atCut r y i)) q false A)
    {aq : Node} {dq : Node → Prop} (hqd : q.walkDomain = some (aq, dq))
    (hTree : q.frame.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) q.frame.tree)
    {L : Lock} {n : Nat} (hL : Q L n) (hst : L.target.status ≠ .pending)
    (hLs : L.slot < q.slot)
    {b : Beacon (Fintype.card V)} (hb : b ∈ q.frame.tree) (hxb : L.target.root = b.root)
    (hax : Extends q.frame aq L.target)
    (hDom : ∀ B C st, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C st →
      Extends q.frame aq ⟨B.root, st⟩ → Extends q.frame ⟨C.root, .pending⟩ L.target →
      dq ⟨C.root, .pending⟩ ∧ dq ⟨B.root, st⟩ ∧
        B.slot + 2 ≤ (Family.params (Reads.atCut r y i)).slot q.time)
    (hHere : dq L.target ∧ b.slot + 2 ≤ (Family.params (Reads.atCut r y i)).slot q.time) :
    Extends q.frame L.target
      (AC.walk (Family.params (Reads.atCut r y i)) A q.frame q.time false).2.1 := by
  have hCarryAll := statusCarry_all_of_drained_admissible hv hnc hD hAdm hC hS hQc hFσ hσ hAtt
    hQh hH1 hDomIn hSlow hFastIn hQg hQz hBAQ hFBQ
  refine cast_through_refined hv hnc hD hi hy hq ha hk hs1 hg hdz hFB hShape hA hqd hTree hRoot
    hL hst hLs hCarryAll (fun c j hc hcs _ => ?_) hb hxb hax hDom hHere
  have hjz : r.2.cutTime (j + 1) ≤ z := by
    have h := (emittedAt_time hv hc).2
    rw [hcs] at h
    linarith [r.1.ΔAC_pos]
  exact hBAQ L n hL (hQz L n hL) c j hc hjz (hcs ▸ hLs)

/-- **The honest ballot carry of a non-high fast lock** (the refined case included), from
Refined's `fastLock_runExtends_of_seed`: for the slot-`b.slot` proposal `b` and a fast lock of
slot at least `b.slot - k`, not high, held at an honest cut before `ts(b.slot)`, every
horizon-honest ballot of slot `b.slot - 1` extends the lock's target. -/
theorem honestCarry_of_fast_nonhigh (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {H : Nat} {b : Beacon (Fintype.card V)}
    (hF : CommitteeHonestHalf r (b.slot - ep.k)) (hseed : SeedCarry r H (b.slot - ep.k) b)
    {v : V} {n : Nat} (hn : n ≤ r.2.events.length) (hvn : r.2.point.HonestAt v (r.2.cutTime n))
    (hts : r.2.cutTime n < slotStart r b.slot)
    {l : Lock} (hl : l ∈ (Reads.atCut r v n).node.ac.locks) (hf : l.fast = true)
    (hk : b.slot - ep.k ≤ l.slot) (hlow : ¬ HighAt r H l.target.root) (hkpos : 0 < ep.k)
    (hb : 0 < b.slot) :
    ∀ c j, EmittedAt r c j → c.slot = b.slot - 1 →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → RunExtends r l.target c.target := by
  intro c j hc hcs hch
  refine (fastLock_runExtends_of_seed hv hnc hF hseed hn hvn hts hl hf hk hlow).2 c j hc hch
    (emittedAt_seated hv hc) (by omega) ?_
  have h := (emittedAt_time hv hc).2
  have hΔ := r.1.ΔAC_pos
  rw [hcs] at h
  change r.2.cutTime (j + 1) < 4 * r.1.ΔAC * (b.slot : Int)
  have : ((b.slot - 1 : Nat) : Int) = (b.slot : Int) - 1 := by omega
  rw [this] at h
  nlinarith


/-- **The honest ballot carry of a slow source lock in a drained run.** SC's `ballotAbove_of_slow`
gives the beacon carry and, for a FULL or EMPTY target not high at the reset height,
`slowStatus_of_not_high` the status; a high refined target takes the status carry of a high family
(`hHigh`, Refined's `statusCarry_all` conclusion for `L`). -/
theorem honestCarry_of_slow_drained (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u σ : Nat}
    (hD : DrainedAt ep r g aR u z) (hσ : (aR / (4 * r.1.ΔAC)).toNat + ep.k + 5 ≤ σ)
    {L : Lock} {n : Nat} (hL : SourceLock r σ L n) (hnz : r.2.cutTime n ≤ z)
    (hf : L.fast = false) {s : Nat} (hLs : L.slot < s)
    (hjz : ∀ c j, EmittedAt r c j → c.slot = s → r.2.cutTime (j + 1) ≤ z)
    (hHigh : L.target.status ≠ .pending → HighAt r (resetHeight r g) L.target.root →
      ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → L.slot < b.slot →
        RunExtends r L.target b.target) :
    ∀ c j, EmittedAt r c j → c.slot = s →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → RunExtends r L.target c.target :=
  honestCarry_of_slow hv hnc hLs (ballotAbove_of_slow hv hnc hD hσ hL hnz hf)
    (fun hst => by
      by_cases hH : HighAt r (resetHeight r g) L.target.root
      · exact hHigh hst hH
      · exact slowStatus_of_not_high hv hnc hD hσ hL hnz hf hH) hjz

end Consensus.EpbsGoldilocks

end
