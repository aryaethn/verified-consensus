module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadMajority
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.WalkSpanDomain
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadHeadReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The raw head at a Sleepy read covers a node below an event (one update window)

At a read cut `k` of a reader ready after its slot-`m` update tick and before the next one, a
node `x` of the read frame below an honest event, above the finalized root at the update tick,
with every slot-`(m+1)` honest ballot above it and every resolved split below it older than the
walk's slot, lies below the
raw output head, given the walk's domain at `x` itself. This instantiates the exact replay
`headReadAtCut_extends_of_majority`: the anchor is comparable with `x`
(`anchor_comparable_atCut_raw`), the walk's domain covers the span to `x` (`walkSpan_domain`),
which also gives the held payload at a FULL split, the split slots are below the walk's slot
(`scoreView_eq`), and the score view has an honest majority above `x` (`read_majority`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

open Classical in
/-- **The raw head at a read in the slot-`m` update window covers a node below an event.** -/
theorem headRead_extends_of_update_window (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    (hsafe : ∀ i x y, i ≤ r.2.events.length → EventWithin r i x → EventWithin r i y →
      CompatibleNodes r x y)
    {y : V} {g m k : Nat} {u : Time}
    (hk : r.2.events[g]? = some (.tick y (updateTime r m))) (hy : ReadyRead ep r y u)
    (hdu : updateTime r m ≤ u) (hud : u ≤ updateTime r m + 4 * r.1.ΔAC)
    (hjoin : AC.joined (Family.params (Reads.atCut r y g)) (eraseState (Reads.atCut r y g).node.ac)
      (updateTime r m))
    (hgk : g < k) (hkl : k ≤ r.2.events.length) (hku : r.2.cutTime k ≤ u)
    {x c : Node} (hcE : EventWithin r k c) (hxc : RunExtends r x c)
    (hFg : RunExtends r ⟨(Reads.atCut r y g).node.fg.F.root, .pending⟩ x)
    (hxΦ : ∃ X ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, X.root = x.root)
    (hsplit : ∀ C ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, ∀ st, st ≠ .pending →
      Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) ⟨C.root, st⟩ x →
      C.slot < (Family.params (Reads.atCut r y k)).slot (Reads.atCut r y k).time)
    (hheads : ∀ (a : HeadVote (Fintype.card V)) (j : Nat), EmittedAt r a j → a.slot = m + 1 →
      RunExtends r x a.target)
    (htime : updateTime r m ≤ (Reads.atCut r y k).time ∧
      (Reads.atCut r y k).time < updateTime r m + 4 * r.1.ΔAC)
    (hterm : let L := Reads.atCut r y k
      let Φ := Goldilocks.Node.frame L.node
      AC.domain (Family.params L) L.node.ac Φ Φ.tree x) :
    Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) x (headReadAtCut r y k) := by
  let L := Reads.atCut r y k
  let sp := Family.params L
  let Φ := Goldilocks.Node.frame L.node
  have hcut : HonestCut r y k := ⟨hkl, fun hf => hy.2.2.1 (r.2.faultyAt_mono hku hf)⟩
  obtain ⟨-, hR, -, -⟩ := rawFrame_wellFormed r y k
  have hdom := walkSpan_domain hrun hfr hsafe hcut hcE hxc (AC.anchor sp L.node.ac Φ L.time) hterm
  obtain ⟨hW, hs⟩ := scoreView_eq (sp := sp) L.node.ac Φ (t := L.time) (m := m)
    (by
      have : sp.ts ((m + 1 : Nat) : Int) + 2 * sp.Δ = updateTime r m := by
        change 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) + 2 * r.1.ΔAC = _
        unfold updateTime; push_cast; linarith
      rw [this]; exact htime.1)
    (by
      have : sp.ts ((m + 2 : Nat) : Int) + 2 * sp.Δ = updateTime r m + 4 * r.1.ΔAC := by
        change 4 * r.1.ΔAC * ((m + 2 : Nat) : Int) + 2 * r.1.ΔAC = _
        unfold updateTime; push_cast; linarith
      rw [this]; exact htime.2)
  refine headReadAtCut_extends_of_majority ⟨anchor_comparable_atCut_raw r hrun hsvc hfr hsafe
    hcut le_rfl hkl hxΦ hcE hxc L.time, hdom, fun C hC st hst hac hcx => ?_, ?_⟩
  · -- the split is older than the walk's slot, and a FULL split's payload is held
    refine ⟨hsplit C hC st hst hcx, fun _ hfull => ?_⟩
    subst hfull
    obtain ⟨B, hB, hBr, hcase⟩ := hdom _ hac hcx
    rcases hcase with hp | ⟨hready, -⟩
    · simp at hp
    obtain ⟨P, hP, hPB, -⟩ := hready rfl
    obtain rfl : B = C := hR (Goldilocks.Frame.viableTree_subset hB) hC hBr
    exact ⟨P, hP, hPB⟩
  · -- an honest majority above `x` in the score view
    obtain ⟨Hs, hHs, hmaj, hvote⟩ :=
      read_majority hrun hsvc hk hy hdu hud hjoin hgk hkl hku hFg hxΦ hheads
    rw [hW]
    refine ⟨Hs, hHs, ?_, fun v hv => ?_⟩
    · change (State.headView (Reads.atCut r y k).node.ac
        (Goldilocks.Node.frame (Reads.atCut r y k).node) (m + 1) ⊤).participants.card <
          2 * Hs.card
      have := Finset.card_sdiff_add_card_eq_card hHs
      omega
    · obtain ⟨a, ha, hav, huniq, hsup, hext⟩ := hvote v hv
      exact ⟨a, ha, hav, hsup, hext, huniq⟩

/-- **The raw head covers a node below an event under an unexpired lock above it** (the lock
route, for a record whose own lock is still stored, such as a same-slot optimistic
selection). Let the reader hold a lock `l₀`, unexpired at the read clock and rooted in the
frame, whose target is above a frame node `x` below an honest event, with `x` in the walk's
domain. The deepest domain clip of `l₀` is live and above `x` (`AC.exists_live`); the anchor is
comparable with `x` (`anchor_comparable_atCut_raw`), so it is above `x`
(`AC.extends_anchor_of_comparable`), and the output head is above the anchor. -/
theorem headRead_extends_of_lock (hrun : SleepyRun r) (hsvc : ACServiceBefore r r.2.horizon)
    (hfr : AnchoredFrames r)
    (hsafe : ∀ i x y, i ≤ r.2.events.length → EventWithin r i x → EventWithin r i y →
      CompatibleNodes r x y)
    {y : V} {k : Nat} (hcut : HonestCut r y k) {x c : Node} (hcE : EventWithin r k c)
    (hxc : RunExtends r x c)
    (hxΦ : ∃ X ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, X.root = x.root)
    {l₀ : Lock}
    (hlock : let L := Reads.atCut r y k
      let Φ := Goldilocks.Node.frame L.node
      l₀ ∈ L.node.ac.locks ∧ (Family.params L).slot L.time ≤ l₀.expiry ∧
        (∃ C ∈ Φ.tree, C.root = l₀.target.root) ∧ Extends Φ x l₀.target)
    (hterm : let L := Reads.atCut r y k
      let Φ := Goldilocks.Node.frame L.node
      AC.domain (Family.params L) L.node.ac Φ Φ.tree x) :
    Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) x (headReadAtCut r y k) := by
  obtain ⟨hTree, hR, hF, -⟩ := rawFrame_wellFormed r y k
  obtain ⟨hl₀, hexp, hroot, hxl⟩ := hlock
  obtain ⟨l, hl, -, -, -, hxl'⟩ := AC.exists_live hTree hR hl₀ hexp hroot hterm hxl
  exact (AC.extends_anchor_of_comparable hTree hR (anchor_comparable_atCut_raw r hrun hsvc hfr
    hsafe hcut le_rfl hcut.1 hxΦ hcE hxc (Reads.atCut r y k).time) hl hxl').trans
    (outputHead_extends_anchor hF)

end Consensus.EpbsGoldilocks

end
