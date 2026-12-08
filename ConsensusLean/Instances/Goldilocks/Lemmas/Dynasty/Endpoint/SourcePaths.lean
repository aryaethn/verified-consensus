module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.PolicyReplay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Endpoint.PathSnapshots
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Events
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Endpoint.CountedReceipts
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Replay

public section
namespace Consensus.Goldilocks.Dynasty

private theorem captured_prefix_replay (gp : FGParams)
    {c d : List (FGBlock gp.n)} {p : Snapshot (Fin gp.n)}
    (ha : OuterAuthenticated gp c d) (hp : Captured gp c p) :
    ∃ s, replay gp (AsChainShape.prefixThrough gp.genesis p.captureRoot c) = some s ∧
      s.L = p.captureRoot ∧ (AsChainShape.prefixThrough gp.genesis p.captureRoot c).IsPrefix c := by
  rcases hp with (rfl | rfl) | ⟨pre, B, suf, s, t, rfl, hs, ht, hd, rfl⟩
  · refine ⟨initial gp, ?_, rfl, ?_⟩ <;>
      simp [AsChainShape.prefixThrough, initial, FG.ChainState.init, replay]
  · refine ⟨initial gp, ?_, rfl, ?_⟩ <;>
      simp [AsChainShape.prefixThrough, initial, FG.ChainState.init, replay]
  · have hb : B.root ≠ gp.genesis := ha.2.2.1 B (by simp)
    have hpre : ∀ X ∈ pre, X.root ≠ B.root := by
      intro X hX he
      have eq := ha.2.2.2 X (by simp [hX]) B (by simp) he
      have bound := (replay_slots gp hs).1 X hX
      have advance := (Store.stateTransition_slot ht).2.2
      rw [eq] at bound
      omega
    have hroot : t.cfg.next.captureRoot = B.root := by
      obtain ⟨_, rfl⟩ := (stateTransition_eq_some gp).mp ht
      dsimp only at hd ⊢
      unfold rotate at hd ⊢
      split_ifs at hd ⊢
      · rfl
      · exact (Nat.lt_irrefl _ hd).elim
    rw [hroot, Binding.prefixThrough_capture gp.genesis pre B suf hb hpre]
    exact ⟨t, by rw [replay_append, hs]; exact ht,
      (stateTransition_latest gp ht).1, ⟨suf, by simp⟩⟩

/-- A snapshot captured on both authenticated histories has exactly the same
concrete capture prefix, not merely the same vector of weights. -/
theorem captured_prefix_eq (gp : FGParams)
    {c d : List (FGBlock gp.n)} {p : Snapshot (Fin gp.n)}
    (ha : OuterAuthenticated gp c d) (pc : Captured gp c p) (pd : Captured gp d p) :
    AsChainShape.prefixThrough gp.genesis p.captureRoot c =
      AsChainShape.prefixThrough gp.genesis p.captureRoot d := by
  obtain ⟨s, hs, sl, sc⟩ := captured_prefix_replay gp ha pc
  obtain ⟨t, ht, tl, td⟩ := captured_prefix_replay gp (outerAuthenticated_symm gp ha) pd
  exact (replay_same_tip gp hs ht (outerAuthenticated_prefix gp ha sc td)
    (sl.trans tl.symm)).1

/-- Source identities on two authenticated histories share both capture ledger
and committed log; only their enclosing candidate chain can differ. -/
theorem captured_source_eq (base : FG.FGParams) (P : Valset.FGPolicy base.n)
    {c d : List (FGBlock base.n)} {p : Snapshot (Fin base.n)}
    (ha : OuterAuthenticated ⟨base, policyRegistry P⟩ c d)
    (pc : Captured ⟨base, policyRegistry P⟩ c p)
    (pd : Captured ⟨base, policyRegistry P⟩ d p) :
    (AsChainShape.source base P c p).ledger = (AsChainShape.source base P d p).ledger ∧
      (AsChainShape.source base P c p).log = (AsChainShape.source base P d p).log := by
  have he := captured_prefix_eq ⟨base, policyRegistry P⟩ ha pc pd
  dsimp only [AsChainShape.source]
  rw [he]
  exact ⟨rfl, rfl⟩

/-- Restriction to an authenticated prefix changes a source's enclosing chain,
but preserves its capture ledger and log whenever that snapshot is on the prefix. -/
theorem captured_source_prefix (base : FG.FGParams) (P : Valset.FGPolicy base.n)
    {chain pre other : List (FGBlock base.n)} {p : Snapshot (Fin base.n)}
    (ha : OuterAuthenticated ⟨base, policyRegistry P⟩ chain other)
    (hpre : pre.IsPrefix chain)
    (hc : Captured ⟨base, policyRegistry P⟩ chain p)
    (hp : Captured ⟨base, policyRegistry P⟩ pre p) :
    (AsChainShape.source base P chain p).ledger =
      (AsChainShape.source base P pre p).ledger ∧
    (AsChainShape.source base P chain p).log =
      (AsChainShape.source base P pre p).log := by
  have self : OuterAuthenticated ⟨base, policyRegistry P⟩ chain chain := by
    refine ⟨ha.1, ha.1, ?_, ?_⟩
    · intro B hB
      exact ha.2.2.1 B (List.mem_append_left _
        ((List.mem_append.mp hB).elim id id))
    · intro B hB C hC eq
      exact ha.2.2.2 B (List.mem_append_left _
        ((List.mem_append.mp hB).elim id id)) C
        (List.mem_append_left _ ((List.mem_append.mp hC).elim id id)) eq
  exact captured_source_eq base P
    (outerAuthenticated_prefix _ self List.prefix_rfl hpre) hc hp

/-- Resolving the roots of an actual held chain recovers precisely its concrete
blocks. Collision freedom is used here, not to manufacture read provenance. -/
theorem resolve_held_chain (S : Goldilocks.AsChainShape.Setup)
    (P : ∀ n, Valset.FGPolicy n) {V : Type} [Fintype V] [DecidableEq V]
    (run : (Shape.WSys (AsChainShape.goldilocks S P) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hcol : ¬ run.2.HashCollision) (v : V) (i : Nat)
    (hi : i ≤ run.2.events.length) (hh : run.2.point.HonestAt v (run.2.cutTime i))
    (chain : List (FGBlock (Fintype.card V)))
    (held : ∀ b ∈ chain, ∃ B ∈ (Simulation.stateAt S P run.2 hn v i).fg.toStore.tree,
      Store.blockView AsChainShape.encodeAC B = b) :
    AsChainShape.resolveChain S P run hn (chain.map (·.root)) = some chain := by
  unfold AsChainShape.resolveChain
  induction chain with
  | nil => rfl
  | cons b chain ih =>
    obtain ⟨B, hB, he⟩ := held b List.mem_cons_self
    have hb := Binding.heldBlock_eq S P run hn hv hcol v i hi hh hB
    have root : B.root = b.root := congrArg (·.root) he
    rw [root] at hb
    simp only [List.map_cons, List.mapM_cons, hb, Option.map_some, he]
    rw [ih (fun x hx => held x (List.mem_cons_of_mem b hx))]
    rfl

/-- A counted test on the resolved read authenticates a path source on that
read itself, rather than on a later finality certificate candidate. -/
theorem counted_source_onReadPath (S : Goldilocks.AsChainShape.Setup)
    (P : ∀ n, Valset.FGPolicy n) {V : Type} [Fintype V] [DecidableEq V]
    (run : (Shape.WSys (AsChainShape.goldilocks S P) V).Run)
    (hn : 1 ≤ Fintype.card V) (g : Goldilocks.AsChainShape.Out) (v : V) (i : Nat)
    (chain : List (FGBlock (Fintype.card V)))
    (resolved : chain =
      let node := (run.2.stateBefore i v).st.1 hn
      let tip := match g with
        | .finalized => node.fg.F
        | .confirmed => (goldilocksNode (S.params (Model.pubOf run.1) hn)).confirmed
            node.envelope.node.ac node.fg.toStore.toFrame node.envelope.now
      (node.fg.chains tip.root).map (Store.blockView AsChainShape.encodeAC))
    {j : Nat} {c : Cfg (Fintype.card V) (policyRegistry (P _)).App}
    {votes : Finset (Fin (Fintype.card V))} {candidate}
    (hc : CountedAt { (S.params (Model.pubOf run.1) hn).toParams.fg with
      registry := policyRegistry (P _) } chain j c votes candidate)
    (p : Snapshot (Fin (Fintype.card V))) (hp : Uses c p) :
    AsChainShape.onReadPath S P run g v i
      (AsChainShape.reindexSource run.2.key
        (AsChainShape.source (S.params (Model.pubOf run.1) hn).toParams.fg
          (P _) chain p)) := by
  rw [AsChainShape.onReadPath, dite_eq_left hn]
  subst chain
  exact ⟨p, rfl, Or.inr ⟨j, c, votes, candidate, hc, hp⟩⟩

/-- A source used by an actual consumed receipt inherits the operational event
binding. This does not assume the receipt passed or accepted the current read. -/
theorem consumed_source_bound (S : Goldilocks.AsChainShape.Setup) (A : ContractAssumptions S)
    (V : Type) [Fintype V] [DecidableEq V]
    (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V)
    (K : DynamicContract S A) (hC : K.advertisement V = some C)
    (M : Valset.Policy (Valset.Slot V)) (hM : M ∈ C.supports)
    (run : (Shape.WSys (AsChainShape.goldilocks S
      (fun n => (cfg.policies M n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (v : V) (i : Nat)
    (r : AsChainShape.Receipt (S.params (Model.pubOf run.1) hn)
      (policyRegistry (cfg.policies M _).toFGPolicy))
    (hr : r ∈ (Simulation.stateAt S (fun n => (cfg.policies M n).toFGPolicy) run.2 hn
      v (i + 1)).consumed.drop (Simulation.stateAt S
        (fun n => (cfg.policies M n).toFGPolicy) run.2 hn v i).consumed.length)
    (hv : (Shape.WSys (AsChainShape.goldilocks S
      (fun n => (cfg.policies M n).toFGPolicy)) V).Valid run ∧
      ¬ (Shape.WSys (AsChainShape.goldilocks S
        (fun n => (cfg.policies M n).toFGPolicy)) V).Excuse run)
    (p : Snapshot (Fin (Fintype.card V)))
    (hp : p = r.test.previous ∨ p = r.test.current) :
    Valset.Bound M (AsChainShape.interface S (cfg.policies M)) run
      (AsChainShape.reindexSource run.2.key
        (AsChainShape.source (S.params (Model.pubOf run.1) hn).toParams.fg
          (cfg.policies M _).toFGPolicy r.candidate p)) := by
  have he := Simulation.receipt_engine_event S (fun n => (cfg.policies M n).toFGPolicy)
    run hn v i r hr
  have bounds := Binding.event_bounds S A V cfg C K hC M hM run v (i + 1) _ hv he
  rcases hp with rfl | rfl
  · exact bounds.1
  · exact bounds.2

end Consensus.Goldilocks.Dynasty
end
