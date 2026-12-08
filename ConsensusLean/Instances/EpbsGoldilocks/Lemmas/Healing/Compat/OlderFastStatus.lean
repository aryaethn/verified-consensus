module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ProposerWalk
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Carry
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PayloadReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusReadinessRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc

/-! # The status of an older fast lock is carried to an honest proposal

`OlderFastStatusCarry` (D1's FastLocks.lean; stock `Clean/FastVotes.lean:136-138`, extended from
ballots to proposals): for an honest proposal `b` and a FULL or EMPTY fast lock `l` of slot at
most `b.slot - 2` held at an honest cut before `ts(b.slot)`, `⟨b, PENDING⟩` refines `l.target`.

The proposer's walk (`AC.walk … true`, views of the whole previous slot, unrestricted domain)
ends at or above `l.target` under a cover of `l.target` in its views, an anchor comparable with
`l.target` and `l.target`'s line in its domain (`AC.walk_proposer_cover`); the proposal then
extends the walk head (`proposed_runExtends_of_walk`). The frame-level inputs at the proposal
read are the named input `ProposerStatusCover`; its discharge is the honest previous-slot
ballots held at the proposal (each extending `l.target` by the status carry), the proposal's
lock provenance (for the anchor) and the line's viability and FULL readiness. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Named input: the proposer walk's cover of a node.** At the read of the proposal `C` made at
event `i` (frame `Φ`, state `A`, time `t = ts(C.slot)`), the node `x` with beacon `B` in `Φ`
satisfies `AC.walk_proposer_cover`'s premises: the frame's shape, the slot gaps, a cover of `x`
in the proposer's views, the anchor after the unlock comparable with `x`, and `x`'s line in the
unrestricted domain. -/
def ProposerStatusCover (r : (epbsSystem ep V).Run) (i : Nat) (C : Beacon (Fintype.card V))
    (x : Node) : Prop :=
  let L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)
  let sp := Family.params L
  let A := eraseState L.node.ac
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  let t : Time := 4 * r.1.ΔAC * C.slot
  Φ.tree.Finite ∧ Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree ∧ Φ.F ∈ Φ.tree ∧
    ∃ B ∈ Φ.tree, B.root = x.root ∧ B.slot < sp.slot t ∧
      (x.status ≠ .pending → B.slot + 1 < sp.slot t) ∧
      (∃ S : Finset (Fin sp.n), (∀ k ∈ S, k ∈ (AC.views sp A Φ t true).participants ∧
        (1 < ((AC.views sp A Φ t true).held.filter fun (v : HeadVote sp.n) =>
          v.signer = k).card ∨
          ∃ a ∈ (AC.views sp A Φ t true).held, a.signer = k ∧
            a ∈ (AC.views sp A Φ t true).support ∧ Extends Φ x a.target)) ∧
        ((AC.views sp A Φ t true).participants.filter fun k => k ∉ S ∨
          1 < ((AC.views sp A Φ t true).held.filter fun (v : HeadVote sp.n) =>
            v.signer = k).card).card < S.card) ∧
      (Extends Φ x (AC.anchor sp (AC.unlock sp A Φ t (AC.views sp A Φ t true) (sp.slot t - 1))
          Φ t) ∨
        Extends Φ (AC.anchor sp (AC.unlock sp A Φ t (AC.views sp A Φ t true) (sp.slot t - 1))
          Φ t) x) ∧
      ∀ y, Extends Φ y x → AC.domain sp A Φ Φ.tree y

theorem proposerStatusCover_iff {i : Nat} {C : Beacon (Fintype.card V)} {x : Node} :
    ProposerStatusCover r i C x ↔
    let L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)
    let sp := Family.params L
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    let t : Time := 4 * r.1.ΔAC * C.slot
    Φ.tree.Finite ∧ Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree ∧ Φ.F ∈ Φ.tree ∧
      ∃ B ∈ Φ.tree, B.root = x.root ∧ B.slot < sp.slot t ∧
        (x.status ≠ .pending → B.slot + 1 < sp.slot t) ∧
        (∃ S : Finset (Fin sp.n), (∀ k ∈ S, k ∈ (AC.views sp A Φ t true).participants ∧
          (1 < ((AC.views sp A Φ t true).held.filter fun (v : HeadVote sp.n) =>
            v.signer = k).card ∨
            ∃ a ∈ (AC.views sp A Φ t true).held, a.signer = k ∧
              a ∈ (AC.views sp A Φ t true).support ∧ Extends Φ x a.target)) ∧
          ((AC.views sp A Φ t true).participants.filter fun k => k ∉ S ∨
            1 < ((AC.views sp A Φ t true).held.filter fun (v : HeadVote sp.n) =>
              v.signer = k).card).card < S.card) ∧
        (Extends Φ x (AC.anchor sp (AC.unlock sp A Φ t (AC.views sp A Φ t true) (sp.slot t - 1))
            Φ t) ∨
          Extends Φ (AC.anchor sp (AC.unlock sp A Φ t (AC.views sp A Φ t true) (sp.slot t - 1))
            Φ t) x) ∧
        ∀ y, Extends Φ y x → AC.domain sp A Φ Φ.tree y :=
  Iff.rfl

/-- **An honest proposal refines every node its proposer's walk covers.** -/
theorem runExtends_of_proposerStatusCover (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {i : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hpos : 0 < C.slot) (hCH : C ∈ HonestBlocks r)
    (hcut : HonestCut r (r.2.key C.proposer) i) {x : Node}
    (hP : ProposerStatusCover r i C x) : RunExtends r x ⟨C.root, .pending⟩ := by
  obtain ⟨hTree, hRoot, hF, B, hB, hBr, hBs, hst, ⟨S, hS, hCount⟩, hAnchor, hDom⟩ := hP
  have hx : x = ⟨B.root, x.status⟩ := by cases x; simp only at hBr ⊢; rw [hBr]
  refine proposed_runExtends_of_walk hv hnc hC hpos hCH hcut ⟨B, hB, hBr⟩ ?_
  rw [hx] at hS hAnchor hDom ⊢
  exact AC.walk_proposer_cover hTree hRoot hF hB hBs hst S hS hCount hAnchor hDom

/-- **`OlderFastStatusCarry` from the proposer walk's covers.** For an honest proposal `b` made at
event `i`, if the proposer's walk covers the target of every older FULL or EMPTY fast lock
`OlderFastStatusCarry` ranges over (`ProposerStatusCover`), then `⟨b, PENDING⟩` refines each. -/
theorem olderFastStatusCarry_of_proposer (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {i : Nat} {b : Beacon (Fintype.card V)}
    (hb : Proposed ep r i b) (hpos : 0 < b.slot) (hbH : b ∈ HonestBlocks r)
    (hcut : HonestCut r (r.2.key b.proposer) i)
    (hcover : ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
      r.2.cutTime n < slotStart r b.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
        b.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ b.slot →
        l.target.status ≠ .pending → ProposerStatusCover r i b l.target) :
    OlderFastStatusCarry r b := by
  rw [olderFastStatusCarry_iff]
  intro v n hn hvn hts l hl hf hk h2 hst
  exact runExtends_of_proposerStatusCover hv hnc hb hpos hbH hcut
    (hcover v n hn hvn hts l hl hf hk h2 hst)

/-- **The high-lock restriction of `olderFastStatusCarry_of_proposer`.** Covers are needed only
for locks whose target is high (`HighAt H`): the others are carried by the reset seed
(`fastLocksComparable_of_high`, `fastLock_comparable_of_seed`). The conclusion is
`OlderFastStatusCarry` restricted to high targets. -/
theorem olderFastStatusCarry_high_of_proposer (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {i H : Nat} {b : Beacon (Fintype.card V)}
    (hb : Proposed ep r i b) (hpos : 0 < b.slot) (hbH : b ∈ HonestBlocks r)
    (hcut : HonestCut r (r.2.key b.proposer) i)
    (hcover : ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
      r.2.cutTime n < slotStart r b.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
        b.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ b.slot →
        l.target.status ≠ .pending → HighAt r H l.target.root →
        ProposerStatusCover r i b l.target) :
    ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
      r.2.cutTime n < slotStart r b.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
        b.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ b.slot →
        l.target.status ≠ .pending → HighAt r H l.target.root →
        RunExtends r l.target ⟨b.root, .pending⟩ :=
  fun v n hn hvn hts l hl hf hk h2 hst hH => runExtends_of_proposerStatusCover hv hnc hb hpos hbH
    hcut (hcover v n hn hvn hts l hl hf hk h2 hst hH)

/-! ### The cover from the proposer's honest seats -/

/-- **The proposer walk's cover from a half-committee of honest seats** (frame level). A set `H`
of at least half the committee, each a participant of the proposer's views that equivocates or
holds a supporting ballot above `x`, outnumbering the participants outside it or equivocating,
is both the cover and the unlock's opposition (`unlock_anchor_comparable`): with the recent
stored locks comparable with `x`, the anchor after the unlock is comparable with `x`. -/
theorem AC.proposerCover_of_seats {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    {x : Node} (hFx : Extends Φ ⟨Φ.F.root, .pending⟩ x) (H : Finset (Fin sp.n))
    (hH : sp.committeeSize ≤ 2 * H.card)
    (hSeats : ∀ k ∈ H, k ∈ (AC.views sp A Φ t true).participants ∧
      (1 < ((AC.views sp A Φ t true).held.filter fun (v : HeadVote sp.n) => v.signer = k).card ∨
        ∃ a ∈ (AC.views sp A Φ t true).held, a.signer = k ∧
          a ∈ (AC.views sp A Φ t true).support ∧ Extends Φ x a.target))
    (hLocks : ∀ l ∈ A.locks, sp.slot t - 1 ≤ l.slot → sp.slot t ≤ l.expiry →
      (∃ B ∈ Φ.tree, B.root = l.target.root) → Extends Φ x l.target ∨ Extends Φ l.target x) :
    Extends Φ x (AC.anchor sp (AC.unlock sp A Φ t (AC.views sp A Φ t true) (sp.slot t - 1))
        Φ t) ∨
      Extends Φ (AC.anchor sp (AC.unlock sp A Φ t (AC.views sp A Φ t true) (sp.slot t - 1))
        Φ t) x := by
  refine AC.unlock_anchor_comparable hRoot hFx H hH (fun k hk => ⟨(hSeats k hk).1, ?_⟩) hLocks
  rcases (hSeats k hk).2 with h | ⟨a, -, hak, has, hx⟩
  · exact Or.inl h
  · exact Or.inr ⟨a, has, hak, hx⟩

/-- **The proposer walk's cover from non-equivocating seats** (frame level). A set `H` of
participants of the proposer's views, each holding exactly its one ballot, supporting and above
`x`, inside a seat set of which `H` is a strict majority, is the walk's cover of `x`
(`walk_proposer_cover`'s count: the participants outside `H` are seats outside `H`); with the
recent stored locks comparable with `x` it also gives the anchor comparable with `x`
(`AC.proposerCover_of_seats`). The conclusion is `ProposerStatusCover`'s body. -/
theorem AC.proposerStatusCover_of_seats {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (hF : Φ.F ∈ Φ.tree)
    {x : Node} {B : Beacon sp.n} (hB : B ∈ Φ.tree) (hBr : B.root = x.root)
    (hBs : B.slot < sp.slot t) (hst : x.status ≠ .pending → B.slot + 1 < sp.slot t)
    (hFx : Extends Φ ⟨Φ.F.root, .pending⟩ x) (H seats : Finset (Fin sp.n))
    (hPart : (AC.views sp A Φ t true).participants ⊆ seats) (hHs : H ⊆ seats)
    (hlt : seats.card < 2 * H.card) (hH : sp.committeeSize ≤ 2 * H.card)
    (hSeats : ∀ k ∈ H, k ∈ (AC.views sp A Φ t true).participants ∧
      ((AC.views sp A Φ t true).held.filter fun (v : HeadVote sp.n) => v.signer = k).card ≤ 1 ∧
      ∃ a ∈ (AC.views sp A Φ t true).held, a.signer = k ∧
        a ∈ (AC.views sp A Φ t true).support ∧ Extends Φ x a.target)
    (hLocks : ∀ l ∈ A.locks, sp.slot t - 1 ≤ l.slot → sp.slot t ≤ l.expiry →
      (∃ B ∈ Φ.tree, B.root = l.target.root) → Extends Φ x l.target ∨ Extends Φ l.target x)
    (hDom : ∀ y, Extends Φ y x → AC.domain sp A Φ Φ.tree y) :
    Φ.tree.Finite ∧ Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree ∧ Φ.F ∈ Φ.tree ∧
    ∃ B ∈ Φ.tree, B.root = x.root ∧ B.slot < sp.slot t ∧
      (x.status ≠ .pending → B.slot + 1 < sp.slot t) ∧
      (∃ S : Finset (Fin sp.n), (∀ k ∈ S, k ∈ (AC.views sp A Φ t true).participants ∧
        (1 < ((AC.views sp A Φ t true).held.filter fun (v : HeadVote sp.n) =>
          v.signer = k).card ∨
          ∃ a ∈ (AC.views sp A Φ t true).held, a.signer = k ∧
            a ∈ (AC.views sp A Φ t true).support ∧ Extends Φ x a.target)) ∧
        ((AC.views sp A Φ t true).participants.filter fun k => k ∉ S ∨
          1 < ((AC.views sp A Φ t true).held.filter fun (v : HeadVote sp.n) =>
            v.signer = k).card).card < S.card) ∧
      (Extends Φ x (AC.anchor sp (AC.unlock sp A Φ t (AC.views sp A Φ t true) (sp.slot t - 1))
          Φ t) ∨
        Extends Φ (AC.anchor sp (AC.unlock sp A Φ t (AC.views sp A Φ t true) (sp.slot t - 1))
          Φ t) x) ∧
      ∀ y, Extends Φ y x → AC.domain sp A Φ Φ.tree y := by
  classical
  have hS' : ∀ k ∈ H, k ∈ (AC.views sp A Φ t true).participants ∧
      (1 < ((AC.views sp A Φ t true).held.filter fun (v : HeadVote sp.n) =>
        v.signer = k).card ∨
        ∃ a ∈ (AC.views sp A Φ t true).held, a.signer = k ∧
          a ∈ (AC.views sp A Φ t true).support ∧ Extends Φ x a.target) :=
    fun k hk => ⟨(hSeats k hk).1, Or.inr (hSeats k hk).2.2⟩
  have hsub : ((AC.views sp A Φ t true).participants.filter fun k => k ∉ H ∨
      1 < ((AC.views sp A Φ t true).held.filter fun (v : HeadVote sp.n) =>
        v.signer = k).card) ⊆ seats \ H := by
    intro k hk
    obtain ⟨hkp, hk'⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_sdiff.mpr ⟨hPart hkp, fun hkH => ?_⟩
    rcases hk' with h | h
    · exact h hkH
    · exact absurd h (not_lt.mpr (hSeats k hkH).2.1)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hHs] at hcard
  refine ⟨hTree, hRoot, hF, B, hB, hBr, hBs, hst, ⟨H, hS', by omega⟩, ?_, hDom⟩
  exact AC.proposerCover_of_seats hRoot hFx H hH (fun k hk => hS' k hk) hLocks

/-! ### FULL edges from a counted honest ballot -/

/-- **The FULL edges below an honest ballot's target are honestly admitted and available** by
its caster's next cut (`full_source_evidence`, `admission_of_ready`): the premise `hadm` of
`proposalRead_line_ready` for a node below a counted honest ballot, with `T₀` the cast's time. -/
theorem admission_of_counted (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {avail : PayloadId → Time → Prop}
    (hSS : SampleSound r avail) {a : HeadVote (Fintype.card V)} {ja : Nat}
    (ha : EmittedAt r a ja) {x : Node} (hxa : RunExtends r x a.target)
    {B : Beacon (Fintype.card V)} (hB : B ∈ HonestBlocks r)
    (hBx : RunExtends r ⟨B.root, .full⟩ x) :
    ∃ (P : Envelope (Fintype.card V)) (y : V) (j : Nat) (u : Time), P.Binds B id ∧
      SendOrAdmitAt r y j (.envelope P) ∧ r.2.point.HonestAt y (evtTime r j) ∧
      evtTime r j ≤ r.2.cutTime (ja + 1) ∧ avail (payloadId B) u ∧ u ≤ r.2.cutTime (ja + 1) := by
  have hi : ja < r.2.events.length := emittedAt_lt_length hv ha
  have hvh : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (ja + 1)) := by
    obtain ⟨q₀, hq₀, -, hhon⟩ := emittedAt_iff.mp ha
    exact (tally_frame_retained r.2 (show r.2.ExecutionValid from hv) _ ja hi q₀ hq₀).1 ▸ hhon
  obtain ⟨P, j, u, hP, hs, hyj, hjT, hav, hu⟩ := admission_of_ready hv hSS (Nat.succ_le_of_lt hi)
    hvh (full_source_evidence hv hnc hB ha (runExtends_trans hBx hxa))
  exact ⟨P, _, j, u, hP, hs, hyj, hjT, hav, hu⟩

end Consensus.EpbsGoldilocks

end
