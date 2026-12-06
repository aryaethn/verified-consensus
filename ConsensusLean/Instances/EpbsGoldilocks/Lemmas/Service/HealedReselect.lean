module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SelectionStableProof
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead

/-! # A recent optimistic writer's lock survives the reader's pre-cutoff calls

An honest reader `y` writes, at its AC call `p` of event `e` in slot `m`, the optimistic selection
`q` above a high node `x` held in its store, and so stores a fast seed of slot `m` above `x`. Every
later call of `y` before the optimistic cutoff `ts(m) + 2Δ` runs optimistic selection first and
writes `⟨sel, m, fast⟩` in front of the live locks; `x` keeps at least three quarters of the
committee in the growing slot-`m` view, there is no veto, and no node incomparable with `x` has
three quarters, so each re-selection is above `x` (`reselect_of_select`). A HEAD attempt of
a reader outside the slot's committee passes the locks through `live` without selecting; it runs
at most once in the slot (`voted` is set before the committee check), and for that call the live
projection keeps a lock above `x` (`hclip`, the clip premise of `AC.lockP_step`). So at every
later cut up to `k` a slot-`m` lock above `x` is stored (`recentHealedLock_of_pre_cutoff`). -/

public section

namespace Consensus.EpbsGoldilocks

open Family Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **The recent optimistic writer's slot-`m` lock above `x` survives to every pre-cutoff cut.** -/
theorem recentHealedLock_of_pre_cutoff (clean : CleanRun r) {g aR z : Time} {u : Nat}
    (drained : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Admissible ep r avail) {y : V} {e k p : Nat}
    {en : LogEntry (params (Reads.atCut r y e))}
    {ℓ : ACLabel (epbsAC (params (Reads.atCut r y e)))}
    {U : State (Fintype.card V)} {x q : Node}
    (hek : e < k) (hk : HonestCut r y k) (hkz : r.2.cutTime k ≤ z)
    (he : (eventLog r y e)[p]? = some en) (hc : en.cut = .ac ℓ)
    (hcut : resetCut r g < evtTime r e)
    (hU : OptimisticInput en ℓ (evtTime r e) U)
    (hsel : Confirmation.optimisticSelect (params (Reads.atCut r y e))
      (eraseFrame ℓ.frame) (evtTime r e) (AC.joined (params (Reads.atCut r y e)) U (evtTime r e))
      (AC.veto (params (Reads.atCut r y e)) U (eraseFrame ℓ.frame) (evtTime r e))
      (U.headView (eraseFrame ℓ.frame)
        ((params (Reads.atCut r y e)).slot (evtTime r e)) ⊤) = some q)
    (hxq : RunExtends r x q) (hHigh : HighAt r (resetHeight r g) x.root)
    {X : Beacon (Fintype.card V)} (hX : X ∈ (fgBeforeCall r y e p).tree) (hXr : X.root = x.root)
    (hFX : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y k).node.fg.F X)
    (hXk : X ∈ (Reads.atCut r y k).node.fg.tree)
    (hseed : let m := (params (Reads.atCut r y e)).slot (evtTime r e)
      ∃ seed ∈ (Reads.atCut r y (e + 1)).node.ac.locks, seed.slot = m ∧ m + 2 ≤ seed.expiry ∧
        RunExtends r x seed.target)
    (hclip : let m := (params (Reads.atCut r y e)).slot (evtTime r e)
      ∀ j, e < j → j < k → ∀ (p' : Nat) (en' : LogEntry (params (Reads.atCut r y j)))
        (ℓ' : ACLabel (epbsAC (params (Reads.atCut r y j)))),
        (eventLog r y j)[p']? = some en' → en'.cut = .ac ℓ' →
        ¬ en'.acPre.mayHead m →
        AC.joined (params (Reads.atCut r y j)) (eraseState en'.acPre) (evtTime r j) →
        evtTime r j ≤ (params (Reads.atCut r y j)).ts m + (params (Reads.atCut r y j)).Δ →
        en'.acPre.voted ≠ m →
        ∀ A' : State (params (Reads.atCut r y j)).n, AC.GrowsPayload (eraseState en'.acPre) A' →
          (∃ l ∈ A'.locks, l.slot = m ∧ m ≤ l.expiry ∧ RunExtends r x l.target ∧
            ∃ B ∈ (eraseFrame ℓ'.frame).tree, B.root = l.target.root) →
          ∃ l ∈ AC.live (params (Reads.atCut r y j)) A' (eraseFrame ℓ'.frame) (evtTime r j),
            l.slot = m ∧ m ≤ l.expiry ∧ RunExtends r x l.target)
    (hpre : ∀ j, e < j → j < k → r.2.events[j]?.map (·.node) = some y →
      evtTime r j < 4 * r.1.ΔAC * ((params (Reads.atCut r y e)).slot (evtTime r e) : Nat) +
        2 * r.1.ΔAC) :
    let m := (params (Reads.atCut r y e)).slot (evtTime r e)
    ∃ l ∈ (Reads.atCut r y k).node.ac.locks, l.slot = m ∧ m ≤ l.expiry ∧
      RunExtends r x l.target := by
  sorry

end Consensus.EpbsGoldilocks

end
