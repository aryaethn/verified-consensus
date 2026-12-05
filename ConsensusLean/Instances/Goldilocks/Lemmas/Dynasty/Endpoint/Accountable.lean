module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Endpoint.FinalReads
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Reads
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Rows

public section
namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape
open Consensus.Goldilocks.Dynasty.Simulation (stateAt)

/-- A source on an exact honest stored read is bound by the policy's capture
laws, independently of any bundled execution-binding theorem. -/
theorem final_read_source_bound {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V)
    (A : ContractAssumptions S) (K : DynamicContract S A) (hC : K.advertisement V = some C)
    (M : Valset.Policy (Valset.Slot V)) (hM : M ∈ C.supports)
    (run : (Sys (AsChainShape.goldilocks S
      (fun n => (cfg.policies M n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (v : V) (i : Nat) (hi : i ≤ run.2.events.length)
    (hh : run.2.point.HonestAt v (run.2.cutTime i))
    (p : Snapshot (Fin (Fintype.card V)))
    (hp : Captured { (S.params (Model.pubOf run.1) hn).toParams.fg with
      registry := policyRegistry (cfg.policies M _).toFGPolicy }
      (((stateAt S (fun n => (cfg.policies M n).toFGPolicy) run.2 hn v i).fg.chains
        (stateAt S (fun n => (cfg.policies M n).toFGPolicy) run.2 hn v i).fg.F.root).map
          (Store.blockView AsChainShape.encodeAC)) p) :
    Valset.Bound M (AsChainShape.interface S (cfg.policies M)) run
      (AsChainShape.reindexSource run.2.key
        (AsChainShape.source (S.params (Model.pubOf run.1) hn).toParams.fg
          (cfg.policies M _).toFGPolicy
          (((stateAt S (fun n => (cfg.policies M n).toFGPolicy) run.2 hn v i).fg.chains
            (stateAt S (fun n => (cfg.policies M n).toFGPolicy) run.2 hn v i).fg.F.root).map
              (Store.blockView AsChainShape.encodeAC)) p)) := by
  let P := fun n => (cfg.policies M n).toFGPolicy
  let st := (stateAt S P run.2 hn v i).fg
  let chain := (st.chains st.F.root).map (Store.blockView AsChainShape.encodeAC)
  have hs := Simulation.engine_reachable S P run.2 hn v i
  have hr := Store.chains_replay hs st.F.root
  have hl := Store.parentLinked_of_linked AsChainShape.encodeAC (Store.chains_linked hs st.F.root)
  have hg := Binding.held_chain_non_genesis hs st.F.root
  have held : ∀ b ∈ chain, ∃ B ∈ st.toStore.tree,
      Store.blockView AsChainShape.encodeAC B = b := by
    intro b hb
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hb
    exact ⟨B, Store.chains_mem hs st.F.root B hB, rfl⟩
  have hu : (chain.map (·.root)).Nodup := by
    have unique : ∀ B ∈ chain, ∀ D ∈ chain, B.root = D.root → B = D := by
      have auth := Binding.held_chains_auth S P run hn hv hcol v v i i hi hi hh hh
        hl hl (by intro b hb; exact hg b ((List.mem_append.mp hb).elim id id)) held held
      intro B hB D hD eq
      exact auth.2.2.2 B (List.mem_append_left _ hB) D (List.mem_append_left _ hD) eq
    apply replay_induction _ (P := fun c _ =>
      (∀ B ∈ c, ∀ D ∈ c, B.root = D.root → B = D) → (c.map (·.root)).Nodup)
      (by simp) ?_ hr unique
    intro pre s B t hp ih ht auth
    rw [List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨ih (fun X hX Y hY => auth X (List.mem_append_left _ hX)
      Y (List.mem_append_left _ hY)), by simp, ?_⟩
    intro root hroot other hB he
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hroot
    have eq := auth X (List.mem_append_left _ hX) B (by simp)
      (he.trans (List.mem_singleton.mp hB))
    have bound := (replay_slots _ hp).1 X hX
    have advance := (Store.stateTransition_slot ht).2.2
    rw [eq] at bound
    omega
  obtain ⟨binding⟩ := K.serviceBinding V C hC M hM
  have heq := cfg.policy_eq M
  let Q : (cfg.policies M (Fintype.card V)).policy.Serves := heq.symm ▸ C.serves M hM
  have bind : Valset.ServiceBinding (cfg.policies M (Fintype.card V)).policy Q K.service := by
    have transport : ∀ (N : Valset.Policy (Valset.Slot V)) (h : N = M),
        Valset.ServiceBinding N (h.symm ▸ C.serves M hM) K.service := by
      intro N h
      subst N
      exact binding
    exact transport _ heq
  have result := Binding.source_bound S (cfg.policies M) run hn hv hcol v i hi hh
    Q K.service bind (heq.symm ▸ C.admissible M hM) hr hl hg hu held p hp (by
      simp only [AsChainShape.interface, AsChainShape.authentic, dite_eq_left hn]
      exact ⟨chain, ⟨v, i, hi, hh, Or.inl ⟨st.F.root, rfl⟩⟩,
        hl, Option.isSome_iff_exists.mpr ⟨_, hr⟩, p, hp, rfl⟩)
  simpa only [heq] using result

/-- A counted opening on a stored read supplies an earlier concrete event with
the same snapshot and capture log, although its candidate is only a prefix. -/
theorem final_read_opening_event {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (cfg : AsChainShape.AdapterConfig V)
    (M : Valset.Policy (Valset.Slot V))
    (run : (Sys (AsChainShape.goldilocks S
      (fun n => (cfg.policies M n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (v : V) (i : Nat) (hi : i ≤ run.2.events.length)
    (hh : run.2.point.HonestAt v (run.2.cutTime i))
    {j : Nat} {s : ChainState (Fintype.card V) (PolicyApp (cfg.policies M _).toFGPolicy)}
    {votes : Finset (Fin (Fintype.card V))} {candidate}
    (p : Snapshot (Fin (Fintype.card V)))
    (hc : CountedAt { (S.params (Model.pubOf run.1) hn).toParams.fg with
      registry := policyRegistry (cfg.policies M _).toFGPolicy }
      (((stateAt S (fun n => (cfg.policies M n).toFGPolicy) run.2 hn v i).fg.chains
        (stateAt S (fun n => (cfg.policies M n).toFGPolicy) run.2 hn v i).fg.F.root).map
          (Store.blockView AsChainShape.encodeAC)) j s.cfg votes candidate)
    (hp : Uses s.cfg p) :
    let src := AsChainShape.reindexSource run.2.key
      (AsChainShape.source (S.params (Model.pubOf run.1) hn).toParams.fg
        (cfg.policies M _).toFGPolicy
        (((stateAt S (fun n => (cfg.policies M n).toFGPolicy) run.2 hn v i).fg.chains
          (stateAt S (fun n => (cfg.policies M n).toFGPolicy) run.2 hn v i).fg.F.root).map
            (Store.blockView AsChainShape.encodeAC)) p)
    ∃ c e, c ≤ i ∧ e ∈ (AsChainShape.interface S (cfg.policies M)).events run v c ∧
      e.passed = true ∧ e.candidate = candidate.map (·.root) ∧
      ((e.previous.snapshot = src.snapshot ∧ e.previous.log = src.log) ∨
       (e.current.snapshot = src.snapshot ∧ e.current.log = src.log)) := by
  let P := fun n => (cfg.policies M n).toFGPolicy
  let st := (stateAt S P run.2 hn v i).fg
  let chain := (st.chains st.F.root).map (Store.blockView AsChainShape.encodeAC)
  have hs := Simulation.engine_reachable S P run.2 hn v i
  have hl := Store.parentLinked_of_linked AsChainShape.encodeAC (Store.chains_linked hs st.F.root)
  have held : ∀ b ∈ chain, ∃ B ∈ st.toStore.tree,
      Store.blockView AsChainShape.encodeAC B = b := by
    intro b hb
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hb
    exact ⟨B, Store.chains_mem hs st.F.root B hB, rfl⟩
  obtain ⟨k, hk, receipt, hm, hcan, _, hprev, hcur, _, hpass⟩ :=
    Simulation.countedAt_consumed S P run.2 hn v i hc hl held
  have he := Simulation.receipt_engine_event S P run hn v k receipt hm
  refine ⟨k + 1, _, by omega, he, hpass,
    congrArg (List.map (fun b : FGBlock (Fintype.card V) => b.root)) hcan, ?_⟩
  have cap := countedAt_snapshots _ hc
  have orig := Simulation.consumed_origin S P run.2 hn v (k + 1) receipt
    (List.mem_of_mem_drop hm)
  have facts := AsChainShape.receipt_origin_facts orig
  have auth := Binding.held_chains_auth S P run hn hv hcol v v i i hi hi hh hh hl hl
    (by
      intro b hb
      exact Binding.held_chain_non_genesis hs st.F.root b
        ((List.mem_append.mp hb).elim id id)) held held
  have cp := (countedAt_candidate _ hc).1
  have sourceEq : ∀ q, Captured _ chain q → Captured _ candidate q →
      (AsChainShape.source (S.params (Model.pubOf run.1) hn).toParams.fg (P _) chain q).log =
      (AsChainShape.source (S.params (Model.pubOf run.1) hn).toParams.fg
        (P _) receipt.candidate q).log := by
    intro q hq hq'
    rw [hcan]
    exact (captured_source_prefix _ (P _) auth cp hq hq').2
  rcases hp with rfl | rfl
  · refine Or.inl ⟨?_, ?_⟩
    · change receipt.test.previous.reindex run.2.key.symm = s.cfg.previous.reindex _
      rw [hprev]
    · change (AsChainShape.source (S.params (Model.pubOf run.1) hn).toParams.fg
        (P _) receipt.candidate receipt.test.previous).log = _
      rw [hprev]
      exact (sourceEq _ cap.2.2.1 (hcan ▸ hprev ▸ facts.2.2.2.2.2.1)).symm
  · refine Or.inr ⟨?_, ?_⟩
    · change receipt.test.current.reindex run.2.key.symm = s.cfg.current.reindex _
      rw [hcur]
    · change (AsChainShape.source (S.params (Model.pubOf run.1) hn).toParams.fg
        (P _) receipt.candidate receipt.test.current).log = _
      rw [hcur]
      exact (sourceEq _ cap.2.2.2.1 (hcan ▸ hcur ▸ facts.2.2.2.2.2.2.1)).symm

private theorem prefix_of_roots_prefix {n : Nat} {c d : List (FGBlock n)}
    (auth : ∀ B ∈ c, ∀ D ∈ d, B.root = D.root → B = D)
    (hp : c.map (·.root) <+: d.map (·.root)) : c <+: d := by
  induction c generalizing d with
  | nil => exact List.nil_prefix
  | cons B c ih =>
    cases d with
    | nil => simp at hp
    | cons D d =>
      have eq : B.root = D.root := by simpa using List.IsPrefix.head hp
      have bd := auth B (by simp) D (by simp) eq
      subst D
      exact List.cons_prefix_cons.mpr ⟨rfl, ih
        (fun X hX Y hY => auth X (by simp [hX]) Y (by simp [hY]))
        (List.cons_prefix_cons.mp hp).2⟩

set_option backward.isDefEq.respectTransparency false in
/-- Full accountability assembly needs only the two installed-role equations
from consumed tests; predecessor equality is supplied by the concrete decoder. -/
theorem accountable_of_installed_logs {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (A : ContractAssumptions S) (cfg : AsChainShape.AdapterConfig V)
    (C : Valset.Advertisement V) (K : DynamicContract S A)
    (roles : K.advertisement V = some C → ∀ M ∈ C.supports,
      ∀ (r : (Sys (AsChainShape.goldilocks S
        (fun n => (cfg.policies M n).toFGPolicy)) V).Run) v i e,
      (AsChainShape.execution S cfg M).eligibleTest r v i e →
      e.previous.log = (M.installedPair e.preState).previous ∧
      e.current.log = (M.installedPair e.preState).current) :
    Accountable S A V cfg C K := by
  classical
  dsimp only [Accountable, AsChainShape.dynamicAdapter]
  intro hC M hM g hg run valid _
  by_cases collision : run.2.HashCollision
  · exact Or.inr collision
  left
  have hg' : g = .finalized := (Option.some.inj hg).symm
  subst g
  let P := fun n => (cfg.policies M n).toFGPolicy
  let I := AsChainShape.interface (V := V) S (cfg.policies M)
  change Valset.AccountablySafe (Sys (AsChainShape.goldilocks S P) V) M I run
    (1 / 3) .finalized
  intro u i v k hi hk hu hv
  by_cases compatible : Consensus.Compatible
      ((Sys (AsChainShape.goldilocks S P) V).trace run |>.read .finalized u i)
      ((Sys (AsChainShape.goldilocks S P) V).trace run |>.read .finalized v k)
  · exact Or.inl compatible
  right
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  let a := (stateAt S P run.2 hn u i).fg
  let b := (stateAt S P run.2 hn v k).fg
  let left := (a.chains a.F.root).map (Store.blockView AsChainShape.encodeAC)
  let right := (b.chains b.F.root).map (Store.blockView AsChainShape.encodeAC)
  let gp : FGParams := { (S.params (Model.pubOf run.1) hn).toParams.fg with
    registry := policyRegistry (P _) }
  have ha := Simulation.engine_reachable S P run.2 hn u i
  have hb := Simulation.engine_reachable S P run.2 hn v k
  have lu := Store.parentLinked_of_linked AsChainShape.encodeAC (Store.chains_linked ha a.F.root)
  have lv := Store.parentLinked_of_linked AsChainShape.encodeAC (Store.chains_linked hb b.F.root)
  have heldA : ∀ X ∈ left, ∃ B ∈ a.toStore.tree,
      Store.blockView AsChainShape.encodeAC B = X := by
    intro X hX
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hX
    exact ⟨B, Store.chains_mem ha a.F.root B hB, rfl⟩
  have heldB : ∀ X ∈ right, ∃ B ∈ b.toStore.tree,
      Store.blockView AsChainShape.encodeAC B = X := by
    intro X hX
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hX
    exact ⟨B, Store.chains_mem hb b.F.root B hB, rfl⟩
  have auth := Binding.held_chains_auth S P run hn valid collision u v i k hi hk hu hv
    lu lv (by
      intro B hB
      rcases List.mem_append.mp hB with hB | hB
      · exact Binding.held_chain_non_genesis ha a.F.root B hB
      · exact Binding.held_chain_non_genesis hb b.F.root B hB) heldA heldB
  have rootsA : I.readChain run .finalized u i = left.map (·.root) := by
    simp only [I, AsChainShape.interface, AsChainShape.readChain, dite_eq_left hn,
      left, a, List.map_map, Function.comp_def, Store.blockView, Block.fgView]
  have rootsB : I.readChain run .finalized v k = right.map (·.root) := by
    simp only [I, AsChainShape.interface, AsChainShape.readChain, dite_eq_left hn,
      right, b, List.map_map, Function.comp_def, Store.blockView, Block.fgView]
  have ledger : ∀ c d, Consensus.Compatible c d →
      Consensus.Compatible
        ((I.transactions run (c.map (fun x : FGBlock (Fintype.card V) => x.root))).eraseDups)
        ((I.transactions run (d.map (·.root))).eraseDups) := by
    intro c d h
    rcases h with ⟨tail, rfl⟩ | ⟨tail, rfl⟩
    · left
      simp only [List.map_append, I, AsChainShape.interface, List.flatMap_append,
        List.eraseDups_append]
      exact List.prefix_append _ _
    · right
      simp only [List.map_append, I, AsChainShape.interface, List.flatMap_append,
        List.eraseDups_append]
      exact List.prefix_append _ _
  have incompatible : ¬ Consensus.Compatible left right := by
    intro h
    apply compatible
    rw [Binding.read_transactions_all S (cfg.policies M) run valid collision .finalized u i hi,
      Binding.read_transactions_all S (cfg.policies M) run valid collision .finalized v k hk,
      rootsA, rootsB]
    exact ledger left right h
  have gu : a.F.root ≠ S.genesisRoot := by
    intro eq
    apply incompatible
    left
    change (a.chains a.F.root).map _ <+: _
    rw [eq, (Store.genesis_tables ha).1, List.map_nil]
    exact List.nil_prefix
  have gv : b.F.root ≠ S.genesisRoot := by
    intro eq
    apply incompatible
    right
    change (b.chains b.F.root).map _ <+: _
    rw [eq, (Store.genesis_tables hb).1, List.map_nil]
    exact List.nil_prefix
  obtain ⟨j, p, _, capA, capB, _, weight, openA, openB⟩ :=
    final_reads_accountability S P run hn u v i k valid collision hi hk hu hv gu gv incompatible
  let srcA := AsChainShape.reindexSource run.2.key
    (AsChainShape.source (S.params (Model.pubOf run.1) hn).toParams.fg (P _) left p)
  let srcB := AsChainShape.reindexSource run.2.key
    (AsChainShape.source (S.params (Model.pubOf run.1) hn).toParams.fg (P _) right p)
  have ledgerEq := captured_source_eq (S.params (Model.pubOf run.1) hn).toParams.fg
    (P _) auth capA capB
  obtain ⟨preA, BA, sufA, sA, votesA, eqA, _, countA, useA, missingA⟩ := openA
  obtain ⟨preB, BB, sufB, sB, votesB, eqB, _, countB, useB, missingB⟩ := openB
  change left = preA ++ BA :: sufA at eqA
  change right = preB ++ BB :: sufB at eqB
  change ¬ (preA ++ [BA]).IsPrefix right at missingA
  change ¬ (preB ++ [BB]).IsPrefix left at missingB
  have pathA := counted_source_onReadPath S P run hn .finalized u i left (by
    change AsChainShape.resolveChain S P run hn (I.readChain run .finalized u i) = _
    rw [rootsA]
    exact resolve_held_chain S P run hn valid collision u i hi hu left heldA) countA p useA
  have pathB := counted_source_onReadPath S P run hn .finalized v k right (by
    change AsChainShape.resolveChain S P run hn (I.readChain run .finalized v k) = _
    rw [rootsB]
    exact resolve_held_chain S P run hn valid collision v k hk hv right heldB) countB p useB
  refine ⟨srcA, srcB, final_read_source_bound S cfg C A K hC M hM run hn valid collision
    u i hi hu p capA, final_read_source_bound S cfg C A K hC M hM run hn valid collision
    v k hk hv p capB, rfl, ledgerEq.1, rootsA.symm, rootsB.symm, pathA, pathB, ?_, ?_, ?_⟩
  · obtain ⟨c, e, cut, event, passed, candidate, role⟩ :=
      final_read_opening_event S cfg M run hn valid collision u i hi hu p countA useA
    have pair := roles hC M hM run u c e event
    apply opening_event_witness run u i c cut e event
      (Binding.event_predecessor_log S cfg M run valid collision u c e event)
      pair.1 pair.2 passed srcA role _ _ (preA.map (·.root)) BA.root (sufA.map (·.root))
    · rw [rootsA, eqA, List.map_append, List.map_cons]
      rfl
    · simpa only [List.map_append, List.map_singleton] using candidate
    · intro h
      apply missingA
      rw [rootsB] at h
      apply prefix_of_roots_prefix (d := right) ?_
        (by rw [List.map_append, List.map_singleton]; exact h)
      intro B hB D hD eq
      exact auth.2.2.2 B (List.mem_append_left _ ((countedAt_candidate _ countA).1.subset hB))
        D (List.mem_append_right _ hD) eq
  · obtain ⟨c, e, cut, event, passed, candidate, role⟩ :=
      final_read_opening_event S cfg M run hn valid collision v k hk hv p countB useB
    have pair := roles hC M hM run v c e event
    apply opening_event_witness run v k c cut e event
      (Binding.event_predecessor_log S cfg M run valid collision v c e event)
      pair.1 pair.2 passed srcB role _ _ (preB.map (·.root)) BB.root (sufB.map (·.root))
    · rw [rootsB, eqB, List.map_append, List.map_cons]
      rfl
    · simpa only [List.map_append, List.map_singleton] using candidate
    · intro h
      apply missingB
      rw [rootsA] at h
      apply prefix_of_roots_prefix (d := left) ?_
        (by rw [List.map_append, List.map_singleton]; exact h)
      intro B hB D hD eq
      exact auth.2.2.2 B (List.mem_append_right _ ((countedAt_candidate _ countB).1.subset hB))
        D (List.mem_append_left _ hD) eq
  · have evidenceEq : (Finset.univ.filter fun x =>
        (Sys (AsChainShape.goldilocks S P) V).convicts run
          ((Sys (AsChainShape.goldilocks S P) V).view run u i ∪
           (Sys (AsChainShape.goldilocks S P) V).view run v k) x) =
        convicted run.2.Slashable (run.2.ViewIdx u i ∪ run.2.ViewIdx v k) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, convicted]
      change run.2.Slashable {o | (∃ o' ∈ run.2.ViewIdx u i, (⟨run.1, o⟩ :
        (Sys (AsChainShape.goldilocks S P) V).Obs) = ⟨run.1, o'⟩) ∨
        (∃ o' ∈ run.2.ViewIdx v k, (⟨run.1, o⟩ :
        (Sys (AsChainShape.goldilocks S P) V).Obs) = ⟨run.1, o'⟩)} x ↔ _
      simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
      have sets : {o | (∃ o' ∈ run.2.ViewIdx u i, o = o') ∨
          (∃ o' ∈ run.2.ViewIdx v k, o = o')} =
          run.2.ViewIdx u i ∪ run.2.ViewIdx v k := by ext o; simp
      rw [sets]
    change (1 / 3 : ℚ) * (total (Valset.pull run.2.key p.weights) : ℚ) ≤ _
    rw [evidenceEq]
    exact weight

end Consensus.Goldilocks.Dynasty
end
