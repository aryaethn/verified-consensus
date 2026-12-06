module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCastService

/-! # An honestly named old-slot entry above the origin was held early, by regime

For an early restored cast, indexed by the height of `P`'s block `Bx` (adversarial notes §80j):
at `h(Bx) = hmax − 2` the named entry is current-slot or was held by an honest node by
`ts s + 2Δ`; at `h(Bx) ≤ hmax − 3` a current-slot block of the store is viable and above `Bx`
(the caster's own head, by the height bound off `Bx`'s line).

At a restored cast of slot `s + 1` (caster `y`, event `i`, entry `p`), take `P`'s block `Bx`
not viable in the call store, and the entry `E ⪰ Bx` of the height below the top, viable and
named by an honest row of the call store. If `E` is not a current-slot block, some honest node
held `E` by `ts s + 2Δ` (adversarial notes §80e, C-inv's refutation of the timeout run). Post-stop
service then relays `E` into `y`'s store before the freeze `ts s + 3Δ`.

The slot-`s` votes enter as `scored`: every honest slot-`(s + 1)` cast's scored declaration has
its participants split into `H` and fewer `O`, and each `H`-signed held ballot is an honest
emission by `ts s + Δ` above `P` (from the restored slot's holder casts and the outage counts).

Why: an honest row naming `E` has an honest supporter `b` with `E ⪯ b.target`. If no honest node
held `E` by `ts s + 2Δ`, `b` is a slot-`(s + 1)` cast after that time. Every honest caster holding
`E`'s line has the store's justification at most `E`'s parent and the honest slot-`s` targets (all
`⪰ P`, a strict majority of the participants) at height `hmax − 2`, viable heads; the head walk
leaves a viable head only for a current-slot child or a majority, and `E`'s line is old-slot with
a faulty-only score. So no honest walk reaches `E`, a contradiction. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

open Classical in
/-- **An honestly named entry above the origin's block is current-slot or was held by
`ts s + 2Δ`.** -/
theorem restored_named_entry_held_early {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {avail : PayloadId → Time → Prop} (adm : Admissible ep r avail) {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) (pre : ACServiceBefore r b₀) (post : PostStopService r b₁)
    {v : HeadVote (Fintype.card V)} {i p s : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i)
    (hqv : q.emittedHead = some v) (cast : HonestHeadAt r (r.2.key v.signer) i p v)
    (slot : v.slot = s + 1)
    (awake : r.2.point.AwakeOnClosed (r.2.key v.signer) (4 * r.1.ΔAC * s) (evtTime r i))
    (restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC) {P : Node}
    (early : evtTime r i < 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC)
    (rowsAll : ∀ x n p', HonestCut r x (n + 1) →
      ∀ Y ∈ (fgBeforeCall r x n p').tree, ∀ row ∈ Y.fgPayload,
        r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (n + 1)) →
        CompatibleNodes r P ⟨row.T, .pending⟩)
    (scored : ∀ (w : HeadVote (Fintype.card V)) (k : Nat) (qw : Tally (Fintype.card V)),
      qw ∈ Reads.talliesAt r (r.2.key w.signer) k → qw.emittedHead = some w → w.slot = s + 1 →
      ∃ H O : Finset (Fin (Fintype.card V)), O.card < H.card ∧
        qw.heads.participants ⊆ H ∪ O ∧
        ∀ c ∈ qw.heads.held, c.signer ∈ H → ∃ m, EmittedAt r c m ∧
          RunExtends r P c.target ∧ evtTime r m ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (floor : RunExtends r ⟨(fgBeforeCall r (r.2.key v.signer) i p).F.root, .pending⟩ P)
    {Bx : Beacon (Fintype.card V)}
    (hBx : Bx ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree) (hBxr : Bx.root = P.root)
    (hBxv : ¬ (fgBeforeCall r (r.2.key v.signer) i p).IsViable Bx)
    {E : Beacon (Fintype.card V)} (hE : E ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree)
    (hBxE : (fgBeforeCall r (r.2.key v.signer) i p).Anc Bx E)
    (hEv : (fgBeforeCall r (r.2.key v.signer) i p).IsViable E)
    (hEh : ((fgBeforeCall r (r.2.key v.signer) i p).σ E.root).h + 1 =
      (fgBeforeCall r (r.2.key v.signer) i p).hmax)
    (hETh : ((fgBeforeCall r (r.2.key v.signer) i p).σ E.root).Th = E.root)
    (named : ∃ Y ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree, ∃ row ∈ Y.fgPayload,
      r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (i + 1)) ∧ row.T = E.root) :
    let sp := Family.params (Reads.atCut r (r.2.key v.signer) i)
    E.slot = sp.slot q.time ∨
      (∃ x k, k ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime k) ∧
        E ∈ (Reads.atCut r x k).node.fg.tree ∧ r.2.cutTime k ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC) ∨
      ((fgBeforeCall r (r.2.key v.signer) i p).σ Bx.root).h + 3 ≤
          (fgBeforeCall r (r.2.key v.signer) i p).hmax ∧
        ∃ C ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree,
          (fgBeforeCall r (r.2.key v.signer) i p).Anc (fgBeforeCall r (r.2.key v.signer) i p).F C ∧
          C.slot = sp.slot q.time ∧ (fgBeforeCall r (r.2.key v.signer) i p).IsViable C ∧
          (fgBeforeCall r (r.2.key v.signer) i p).Anc Bx C := by
  sorry

end Consensus.EpbsGoldilocks.Correct

end
