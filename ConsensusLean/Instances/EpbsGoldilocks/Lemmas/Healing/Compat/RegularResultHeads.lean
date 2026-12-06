module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PreBaseTip
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadsAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Viability
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadProtection
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTallyNative
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The regular result of an opened slot has an honest majority (`RegularResultMajority`)

After the drain, every honest HEAD of an honestly opened slot `s` targets the opening
`⟨Q, PENDING⟩` (lane A's `heads_target_proposal_of_drained`), an honest strict majority of the
slot's seats cast (`opening_directional_majority`), and each of them has a unique early
supporting HEAD in every regular tally of slot `s` at a node whose finalized block is below `Q`
(`openingTally_supporters_of_majority`). So the regular update of slot `s` confirms exactly
`⟨Q, PENDING⟩`, with the premises of `regularLock_of_majority` (`RegularMajority`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- A supporting HEAD's target is rooted in the frame (as ReadProtection's private
`batch_root_of_support`). -/
private theorem root_of_support {n s : Nat} {A : State n} {Φ : Frame n}
    {a : HeadVote n} {cut : Goldilocks.AC.ETime} (ha : a ∈ (A.headView Φ s cut).support) :
    ∃ B ∈ Φ.tree, B.root = a.target.root := by
  classical
  unfold State.headView Pool.read at ha
  have ht := (Finset.mem_filter.mp ha).2
  unfold State.headStamp at ht
  split at ht
  · rename_i h
    obtain ⟨B, hB, hr, _, _⟩ := h
    exact ⟨B, hB, hr⟩
  · exact (not_top_lt ht).elim

set_option backward.isDefEq.respectTransparency false in
/-- **The regular result of an opened slot is its opening, with an honest majority.** At an
honest node's tick `a` at time `t` (by `z`) running the regular update of slot `s ≥ u` in a run
drained at `u`, with `Q` an honest proposal of slot `s` above the node's finalized block after the
tick, a regular tally of that tick confirming `w` has `w = ⟨Q, PENDING⟩` and `RegularMajority` for
it in the tick's pre-state and frame. -/
theorem regularMajority_of_opening [Nonempty V] (hclean : CleanRun r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Admissible ep r avail) {v : V} {a : Nat} {t : Time} {s : Nat}
    (hev : r.2.events[a]? = some (.tick v t)) (hvt : r.2.point.HonestAt v t)
    (hslot : (Family.params (Reads.atCut r v a)).slot t = s + 1) (htz : t ≤ z)
    {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hQs : Q.slot = s)
    (hu : u ≤ s)
    (hFQ : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (a + 1)).node.fg.F Q)
    {p : Nat} {e : LogEntry (Family.params (Reads.atCut r v a))}
    (he : (eventLog r v a)[p]? = some e) {q : Tally (Fintype.card V)}
    (hq : q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length))
    (hk : q.kind = .regular) {w : Node}
    (hw : Confirmation.getConfirmation q.frame q.slot q.heads = some w) :
    w = ⟨Q.root, .pending⟩ ∧
      RegularMajority (Family.params (Reads.atCut r v a))
        (eraseState { (Reads.atCut r v a).node.ac with
          input := Blocks.encodeTxs (Model.mempool r.2.inbox v t) })
        (eraseFrame (Goldilocks.Node.frame (Reads.atCut r v a).node)) s w := by
  classical
  have hv := hclean.1
  have hnc := hclean.2
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  let sp := Family.params (Reads.atCut r v a)
  let A := eraseState { (Reads.atCut r v a).node.ac with
    input := Blocks.encodeTxs (Model.mempool r.2.inbox v t) }
  let Φ := eraseFrame (Goldilocks.Node.frame (Reads.atCut r v a).node)
  -- the tally is the tick's native regular tally of slot `s`
  have hqi : q ∈ Reads.talliesAt r v a :=
    (mem_talliesAt_iff hv).mpr ⟨p, e, he, (tallyDelta_eq e).symm ▸ hq⟩
  obtain ⟨t', s', hev', -, hst, hph, hqe⟩ := regularTally_native
    (by simpa only [tallyDelta_eq] using (mem_talliesAt_iff hv (q := q)))
    (fun he' _ hc' => eventLog_ac_step r hv he' hc') hqi hk
  have ht't : t' = t := by
    have h := hev'.symm.trans hev
    simp only [Option.some.injEq, Model.Event.tick.injEq] at h
    exact h.2
  subst t'
  have hs's : s' = s := by omega
  subst s'
  have hqs : q.slot = s := by rw [hqe]
  have hta : t = 4 * r.1.ΔAC * s + 6 * r.1.ΔAC := by
    rw [hst] at hph
    change t = 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) + 2 * r.1.ΔAC at hph
    push_cast at hph
    linarith
  -- the opening and its HEADs
  have hdr : drainTime ep r aR ≤ u := hD.2.2.2.2.1
  have hu0 : 0 < u := by unfold drainTime at hdr; omega
  have hQpos : 0 < Q.slot := by omega
  have hQH : Q ∈ HonestBlocks r := honestProposal_mem_honestBlocks hv hnc hQ hQpos
  have hHTP : HeadsTargetProposal r Q :=
    heads_target_proposal_of_drained hv hnc hD hAdm hQ (hQs ▸ hu) (by
      change 4 * r.1.ΔAC * (Q.slot : Int) + 2 * r.1.ΔAC ≤ z
      rw [hQs]; linarith)
  have hg1 : g ≤ slotStart r (Q.slot - 1) := by
    have h := gst_le_of_drained hD
    have hk2 := ep.two_le_k
    change g ≤ 4 * r.1.ΔAC * ((Q.slot - 1 : Nat) : Int)
    have h2 : ((u - ep.k : Nat) : Int) ≤ ((Q.slot - 1 : Nat) : Int) := by
      exact_mod_cast (by omega : u - ep.k ≤ Q.slot - 1)
    nlinarith
  obtain ⟨H, hHs, hcard, hHm⟩ := opening_directional_majority hclean hD hQH hQpos hg1 (by
      change 4 * r.1.ΔAC * (Q.slot : Int) + r.1.ΔAC ≤ z
      rw [hQs]; linarith)
    (fun b j hb hbs _ => headsTargetProposal_iff.mp hHTP b j hb hbs)
  rw [hQs] at hHs hcard
  have hH : ∀ k ∈ H, r.2.point.HonestAt (r.2.key k) r.2.horizon ∧
      ∃ j, EmittedAt r ⟨k, s, ⟨Q.root, .pending⟩⟩ j := by
    intro k hk
    obtain ⟨hon, b, j, hbk, hbs, hbe, -⟩ := hHm k hk
    refine ⟨hon, j, ?_⟩
    have hbt := headsTargetProposal_iff.mp hHTP b j hbe hbs
    obtain ⟨bk, bs, bt⟩ := b
    simp only at hbk hbs hbt
    subst hbk hbt
    rw [← hQs, ← hbs]
    exact hbe
  have hcoh := heldBlocks_coherent hv hnc
  have same : ∀ D ∈ HonestBlocks r, D.root = Q.root → D = Q := fun D hD hr =>
    hcoh.1 (honestBlocks_subset_held hD) (honestBlocks_subset_held hQH) hr
  have hcut : r.2.cutTime (a + 1) = t := by simp only [Model.Run.cutTime, hev]; rfl
  obtain ⟨hsize, hpart, hsupp⟩ := openingTally_supporters_of_majority hv hnc hD.2.2.2.1.1 hqi hk
    hqs (hcut ▸ hvt) (by
      have h := gst_le_of_drained hD
      have h2 : ((u - ep.k : Nat) : Int) ≤ (s : Int) := by exact_mod_cast (by omega : u - ep.k ≤ s)
      nlinarith) (by linarith)
    (fun D hD hr => (same D hD hr) ▸ hFQ) (fun D hD hr => (same D hD hr) ▸ hQs) hH
  rw [hqe] at hpart hsupp
  rw [hqe] at hw
  -- the frame
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v a)).1
  have hfin : Φ.tree.Finite := AC.erase_finite hr
  have hroot : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) Φ.tree := AC.erase_injOn hr
  have hHne : H.Nonempty := Finset.card_pos.mp (by
    have := Finset.card_le_card hHs
    omega)
  obtain ⟨m, hm⟩ := hHne
  obtain ⟨b0, -, -, hb0sup, hb0t, -⟩ := hsupp m hm
  obtain ⟨Bx, hBx, hBxr⟩ := root_of_support hb0sup
  rw [hb0t] at hBxr
  have hcand : Confirmation.Candidate Φ s ⟨Q.root, .pending⟩ := by
    obtain ⟨C, hC, rfl⟩ := hBx
    exact ⟨eraseBlock C, ⟨C, hC, rfl⟩, anc_erase (Goldilocks.Anc.restrict .refl hC.2), hBxr,
      Or.inl rfl⟩
  have hgen : Q.root ≠ sp.genesisRoot := by
    obtain ⟨o, _, item, _, _, hp⟩ := hQ.1.2
    rw [hp]
    change Wire.taggedRoot ep.genesisRoot (r.2.hash item) ≠ ep.genesisRoot
    unfold Wire.taggedRoot
    split <;> omega
  have hsd : 2 * (r.2.sel (.c1 s) \ H).card < (r.2.sel (.c1 s)).card := by
    have h1 := Finset.card_le_card hHs
    have h2 : (r.2.sel (.c1 s) \ H).card = (r.2.sel (.c1 s)).card - H.card :=
      Finset.card_sdiff_of_subset hHs
    omega
  have hRM : RegularMajority sp A Φ s ⟨Q.root, .pending⟩ := regularMajority_iff.mpr
    ⟨hfin, hroot, hcand, hgen, r.2.sel (.c1 s), H, hHs, hsize, hsd, hpart, hsupp⟩
  obtain ⟨hfin', hroot', hcand', hgen', seats, H', hsub', hsize', hmaj', hpart', hsupp'⟩ :=
    regularMajority_iff.mp hRM
  have hconf := (regularLock_of_majority (t := t) hfin' hroot' hcand' hgen' hsub' hsize' hmaj'
    hpart' hsupp').1
  have hwQ : w = ⟨Q.root, .pending⟩ := Option.some.inj (hw.symm.trans hconf)
  subst hwQ
  exact ⟨rfl, hRM⟩

/-- **Every honest HEAD of slot `s` targets `x`** (emitted by a seat honest at its cast,
`EmittedAt`); `HeadsTargetProposal` for an arbitrary node. -/
def HeadsTargetNode (r : (epbsSystem ep V).Run) (s : Nat) (x : Node) : Prop :=
  ∀ b j, EmittedAt r b j → b.slot = s → b.target = x

theorem headsTargetNode_iff {s : Nat} {x : Node} : HeadsTargetNode r s x ↔
    ∀ b j, EmittedAt r b j → b.slot = s → b.target = x := Iff.rfl

/-- **Every honest HEAD of slot `s` extends `x`** in the run's honest tree. -/
def HeadsExtendNode (r : (epbsSystem ep V).Run) (s : Nat) (x : Node) : Prop :=
  ∀ b j, EmittedAt r b j → b.slot = s → RunExtends r x b.target

theorem headsExtendNode_iff {s : Nat} {x : Node} : HeadsExtendNode r s x ↔
    ∀ b j, EmittedAt r b j → b.slot = s → RunExtends r x b.target := Iff.rfl

/-- **The honest deadline HEADs of an empty slot after the drain agree.** In a run drained at
`u`, for a slot `s ≥ u` whose HEAD window ends by `z` and of which no honest node holds a block,
every honest HEAD of `s` (all cast at the slot's HEAD deadline) targets one node `x`, whose block
is of an earlier slot. -/
theorem empty_slot_heads_agree_of_drained [Nonempty V] (hclean : CleanRun r) {g aR z : Time}
    {u : Nat} (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Admissible ep r avail) {s : Nat} (hu : u ≤ s)
    (hz : slotStart r s + 2 * r.1.ΔAC ≤ z) (hempty : ∀ B ∈ HonestBlocks r, B.slot ≠ s) :
    ∃ x, HeadsTargetNode r s x ∧ ∀ B ∈ HonestBlocks r, B.root = x.root → B.slot < s := by
  sorry

/-- **Named input: a regular result after the reset is of a drained, honestly opened slot.** At
an honest node's tick in `(resetCut, d]` whose regular update of slot `s` returns a high `w`, the
slot is at or after the drained slot `u`, has an honest proposal `Q`, and `Q` is above the node's
finalized block after the tick. -/
def RegularResultOpened (r : (epbsSystem ep V).Run) (g d : Time) (u : Nat) : Prop :=
  ∀ v a t s w, r.2.events[a]? = some (.tick v t) → r.2.point.HonestAt v t →
    resetCut r g < t → t ≤ d → (Family.params (Reads.atCut r v a)).slot t = s + 1 →
    HighAt r (resetHeight r g) w.root →
    (∃ p : Nat, ∃ e : LogEntry (Family.params (Reads.atCut r v a)),
      (eventLog r v a)[p]? = some e ∧ ∃ ℓ, e.cut = .ac ℓ ∧
      ∃ q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length),
        q.kind = .regular ∧ Confirmation.getConfirmation q.frame q.slot q.heads = some w) →
    u ≤ s ∧ ∃ i Q, HonestProposal r i Q ∧ Q.slot = s ∧
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (a + 1)).node.fg.F Q

theorem regularResultOpened_iff {g d : Time} {u : Nat} : RegularResultOpened r g d u ↔
    ∀ v a t s w, r.2.events[a]? = some (.tick v t) → r.2.point.HonestAt v t →
      resetCut r g < t → t ≤ d → (Family.params (Reads.atCut r v a)).slot t = s + 1 →
      HighAt r (resetHeight r g) w.root →
      (∃ p : Nat, ∃ e : LogEntry (Family.params (Reads.atCut r v a)),
        (eventLog r v a)[p]? = some e ∧ ∃ ℓ, e.cut = .ac ℓ ∧
        ∃ q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length),
          q.kind = .regular ∧ Confirmation.getConfirmation q.frame q.slot q.heads = some w) →
      u ≤ s ∧ ∃ i Q, HonestProposal r i Q ∧ Q.slot = s ∧
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (a + 1)).node.fg.F Q :=
  Iff.rfl

/-- **`RegularResultMajority` through lane A's drained heads** (`regularMajority_of_opening`), for
regular results of drained, honestly opened slots (`RegularResultOpened`). -/
theorem regularResultMajority_of_opened [Nonempty V] (hclean : CleanRun r) {g aR z d : Time}
    {u : Nat} (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Admissible ep r avail) (hdz : d ≤ z) (hO : RegularResultOpened r g d u) :
    RegularResultMajority r g d := by
  refine regularResultMajority_iff.mpr fun v a t s w hev hvt hres htd hslot hH hreg => ?_
  obtain ⟨hu, i, Q, hQ, hQs, hFQ⟩ := regularResultOpened_iff.mp hO v a t s w
    hev hvt hres htd hslot hH hreg
  obtain ⟨p, e, he, -, -, q, hq, hk, hw⟩ := hreg
  exact (regularMajority_of_opening hclean hD hAdm hev hvt hslot (htd.trans hdz) hQ hQs hu hFQ
    he hq hk hw).2

end Consensus.EpbsGoldilocks

end
