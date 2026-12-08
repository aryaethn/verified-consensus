module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ScheduledAdmission
import ConsensusLean.Lemmas.Model.DutyFold
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDutiesCuts

public section

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape Blocks
open Consensus.Model (pubOf protoOf)
open Consensus.Goldilocks.Dynasty.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
/-- A released canonical candidate records the native proposal call before its block handler. -/
theorem own_proposal_duty_cuts (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (s : Nat) (hs : 0 < s)
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    (B : Blk (S.params (pubOf E) hn))
    (hcand : rho.signedCandidate v (.propose s hs)
      ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
          (.propose s hs)).2 =
      [blockObj (S.params (pubOf E) hn) B])
    (hg : Model.releasable nd.seen (blockObj (S.params (pubOf E) hn) B) = true ∧
      (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
          E).dependencies.ready
        (Model.closure nd.seen) (blockObj (S.params (pubOf E) hn) B) = true)
    (hparent : B.parent ≠ none)
    (hroot : B.root = taggedRoot S.genesisRoot
      (rho.hash (headerOf (S.params (pubOf E) hn) B))) :
    let post := (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act
      nd.st (.propose s hs)).1.1 hn)
    dutyCuts S epochOf rho hn v nd (.propose s hs) =
      proposalCuts (nd.st.1 hn) ++
        (Node.onBlock AsChainShape.encodeAC post.envelope.self post.node
          post.envelope.now B).2 := by
  classical
  dsimp only
  rw (config := { transparency := .default }) [dutyCuts_eq, ite_eq_left (show rho.ownKey v ∈ rho.sel
    ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).role
        (.propose s hs))
        from hsel)]
  rw (config := { transparency := .default }) [actCuts_propose]
  dsimp only
  rw (config := { transparency := .default }) [hcand, releaseCuts_cons]
  dsimp only
  rw (config := { transparency := .default }) [hg.1, hg.2]
  simp only [Bool.and_self, ↓reduceIte]
  rw (config := { transparency := .default }) [releaseCuts_nil, List.append_nil]
  apply congrArg (proposalCuts (nd.st.1 hn) ++ ·)
  exact own_record_cuts _ B rho.hash hparent hroot

omit [DecidableEq V] in
/-- Successful native proposals retain the actual prefix transaction input. -/
theorem own_proposal_candidate (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (s : Nat) (hs : 0 < s)
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {p : AC.Payload (Fintype.card V)}
    (hp : ((goldilocksNode (S.params (pubOf E) hn)).proposal
      (nd.st.1 hn).node.ac (nd.st.1 hn).fg.toStore.toFrame
      (nd.st.1 hn).envelope.now).2 = some (d, p)) :
    let sp := S.params (pubOf E) hn
    let atts := (nd.st.1 hn).fg.toStore.proposalAttestations d.head
    let h : Blocks.Header Info := ⟨parentRef sp.genesisRoot (some d.head.root), s,
      encodeTxs nd.st.2, encodeInfo atts p⟩
    let B : Blk sp := ⟨taggedRoot sp.genesisRoot (rho.hash h), some d.head.root,
      s, rho.ownKey v, encodeTxs nd.st.2, atts, p⟩
    rho.signedCandidate v (.propose s hs)
      ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
          (.propose s hs)).2 =
      [blockObj sp B] := by
  rw [proposal_candidates S epochOf rho hn v nd s hs hsel]
  unfold NodeAsChainShape.propose
  dsimp only [AsChainShape.adapter]
  rw (config := { transparency := .default }) [hp]
  rfl

omit [DecidableEq V] in
/-- Successful admission places the accepted block immediately after the proposal call. -/
theorem own_proposal_duty_accept (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (s : Nat) (hs : 0 < s)
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    (B : Blk (S.params (pubOf E) hn))
    (hcand : rho.signedCandidate v (.propose s hs)
      ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
          (.propose s hs)).2 =
      [blockObj (S.params (pubOf E) hn) B])
    (hg : Model.releasable nd.seen (blockObj (S.params (pubOf E) hn) B) = true ∧
      (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
          E).dependencies.ready
        (Model.closure nd.seen) (blockObj (S.params (pubOf E) hn) B) = true)
    (hparent : B.parent ≠ none)
    (hroot : B.root = taggedRoot S.genesisRoot
      (rho.hash (headerOf (S.params (pubOf E) hn) B)))
    (ht : B.slot ≤ (S.params (pubOf E) hn).toParams.slotOf (nd.st.1 hn).envelope.now)
    {next : Store (S.params (pubOf E) hn).toParams (AC.Payload (Fintype.card V))
      (canonicalRegistry (Fintype.card V) epochOf)}
    (ha : (nd.st.1 hn).fg.onBlock AsChainShape.encodeAC B = some next) :
    (dutyCuts S epochOf rho hn v nd (.propose s hs))[1]? = some (.fg (.block B true)) := by
  rw [own_proposal_duty_cuts S epochOf rho hn v nd s hs hsel B hcand hg hparent hroot,
    proposalCuts_eq]
  simp only [List.singleton_append, List.getElem?_cons_succ]
  have hfg : (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act
      nd.st (.propose s hs)).1.1 hn).fg = (nd.st.1 hn).fg := by
    dsimp only [protoOf, compiled, compile, withMempool, Shape.unweighted, AsChainShape.goldilocks,
      Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact propose_fg _ _ _ _
  have hnow : (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act
      nd.st (.propose s hs)).1.1 hn).envelope.now = (nd.st.1 hn).envelope.now := by
    dsimp only [protoOf, compiled, compile, withMempool, Shape.unweighted, AsChainShape.goldilocks,
      Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact congrArg Prod.snd (propose_identity _ _ _ _)
  unfold Node.onBlock
  rw [hnow, ite_eq_right (not_lt.mpr ht)]
  have hfg' : (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act
      nd.st (.propose s hs)).1.1 hn).node.fg = (nd.st.1 hn).fg := hfg
  rw [hfg', ha]
  rfl

/-- Separate the scheduled proposal from the leading duties and the remaining tick cuts. -/
theorem scheduled_proposal_cuts_split (hv : rho.ExecutionValid) {v : V} {i s : Nat}
    (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s))) :
    let t := (S.params (pubOf E) hn).ts s
    let clk : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E) :=
      ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
        (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
        (rho.stateBefore i v).seen⟩
    let xs := dutiesCuts S epochOf rho hn v clk
      [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat]
    ∃ ys, engineTickCuts S epochOf rho hn v t (rho.stateBefore i v) =
      xs ++ dutyCuts S epochOf rho hn v (proposalPrefix S epochOf rho v i t) (.propose s
          hs) ++ ys := by
  let t := (S.params (pubOf E) hn).ts s
  have ht : 0 ≤ t := le_trans (Int.natCast_nonneg s)
    (Goldilocks.Simulation.le_slotTime (S.params (pubOf E) hn).toParams s)
  have hslot : (skeleton (pubOf E) S.vote).grid.slotAt? 0 t = some s :=
    (Goldilocks.Simulation.slotAt?_zero_iff _ _ _).mpr
      ((S.params (pubOf E) hn).slotTime_eq s |>.symm |>.trans
        (Goldilocks.Simulation.slotTime_eq S hn s))
  have hd : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties t =
      [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat] ++
        .propose s hs :: [.poll t.toNat, .poll t.toNat] := by
    have hd := Goldilocks.Simulation.duties_eq (E := E) S t ht
    change (skeleton (pubOf E) S.vote).duties t = _ at hd ⊢
    rw [hd]
    dsimp only [Goldilocks.Simulation.dutiesInit]
    simp only [Skeleton.proposeAt, hslot, hs, dite_true]
    rfl
  dsimp only
  rw [engineTickCuts_eq, hv.tick_awake _ _ (List.mem_of_getElem? he),
    ite_eq_left rfl, dutiesGossipCuts_eq, hd]
  dsimp only
  rw [dutiesCuts_append, ← proposalPrefix_eq]
  rw (config := { transparency := .default }) [dutiesCuts_cons S epochOf rho hn v
    (proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)) (.propose s hs)]
  simp only [List.append_assoc]
  exact ⟨_, rfl⟩

/-- Consecutive duty cuts retain their actual source event, with the exact proposal prestate. -/
private theorem scheduled_proposal_accept_index_source (hv : rho.ExecutionValid) {v : V} {i s : Nat}
    (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)))
    (B : Blk (S.params (pubOf E) hn))
    (hc0 : (dutyCuts S epochOf rho hn v
      (proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)) (.propose s hs))[0]? =
      some (.ac ⟨.proposal, ((proposalPrefix S epochOf rho v i
        ((S.params (pubOf E) hn).ts s)).st.1 hn).fg.toStore.toFrame, []⟩))
    (hc1 : (dutyCuts S epochOf rho hn v
      (proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)) (.propose s hs))[1]? =
      some (.fg (.block B true))) :
    ∃ q l, (nativeTrace S epochOf rho hn).CallAt (rho.ownKey v) q (.ac l) ∧
      l.call = .proposal ∧
      (nativeTrace S epochOf rho hn).time q = (S.params (pubOf E) hn).ts s ∧
      (nativeTrace S epochOf rho hn).state (rho.ownKey v) q =
        ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).node ∧
      l.frame = ((proposalPrefix S epochOf rho v i
        ((S.params (pubOf E) hn).ts s)).st.1 hn).fg.toStore.toFrame ∧
      (nativeTrace S epochOf rho hn).CallAt (rho.ownKey v) (q + 1) (.fg (.block B true)) ∧
      (nativeTrace S epochOf rho hn).time (q + 1) = (S.params (pubOf E) hn).ts s ∧
      (nativeTrace S epochOf rho hn).pos (q + 1) ≠ 0 ∧
      (nativeTrace S epochOf rho hn).event (q + 1) = Nat.pair i 0 := by
  let t := (S.params (pubOf E) hn).ts s
  let clk : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
      E) :=
    ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
      (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
      (rho.stateBefore i v).seen⟩
  let xs := dutiesCuts S epochOf rho hn v clk
    [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat]
  let pre := proposalPrefix S epochOf rho v i t
  let l : ACLabel (goldilocksNode (S.params (pubOf E) hn)) :=
    ⟨.proposal, (pre.st.1 hn).fg.toStore.toFrame, []⟩
  obtain ⟨ys, split⟩ := scheduled_proposal_cuts_split S epochOf rho hn hv hs he
  change engineTickCuts S epochOf rho hn v t (rho.stateBefore i v) =
    xs ++ dutyCuts S epochOf rho hn v pre (.propose s hs) ++ ys at split
  have hget (j : Nat) (c : Cut (goldilocksNode (S.params (pubOf E) hn)))
      (hc : (dutyCuts S epochOf rho hn v pre (.propose s hs))[j]? = some c) :
      (timedCutsAt S epochOf rho hn v i)[xs.length + j]? = some (t, c) := by
    rw [timedCutsAt_tick S epochOf rho hn v i t he, split, List.map_append,
      List.map_append, List.append_assoc]
    rw [List.getElem?_append_right (by simp only [List.length_map]; omega)]
    simp only [List.length_map, Nat.add_sub_cancel_left]
    have hj := (List.getElem?_eq_some_iff.mp hc).1
    rw [List.getElem?_append_left (by simpa only [List.length_map] using hj),
      List.getElem?_map, hc]
    rfl
  have hq := hget 0 (.ac l) hc0
  have hk := hget 1 (.fg (.block B true)) hc1
  simp only [Nat.add_zero] at hq
  have aq := nativeTrace_at S epochOf rho hn he hq
  have ak := nativeTrace_at S epochOf rho hn he hk
  refine ⟨nativeCutMap S epochOf rho hn i + xs.length, l, ⟨aq.1, aq.2.2.2.2.1⟩,
    rfl, aq.2.1, ?_, rfl, ?_, ?_⟩
  · have hstate := nativeTrace_state_at S epochOf rho hn he
      (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hq).1)
    dsimp only [Model.Event.node] at hstate
    rw [hstate, timedMicroState_eq, timedNativeState_eq,
      timedCutsAt_tick S epochOf rho hn v i t he, split,
      List.map_append, List.map_append, List.append_assoc,
      ← List.length_map (f := fun c => (t, c)) (as := xs),
      ]
    rw (config := { transparency := .default }) [List.take_left, List.foldl_map]
    have hk : (clk.st.1 hn).envelope.self = rho.ownKey v := self_eq_ownKey S epochOf rho hn v i
    have htclk : (clk.st.1 hn).envelope.now = t := rfl
    have hnode : (clk.st.1 hn).node = (stateAt S epochOf rho hn v i).node := rfl
    have hf := foldl_dutiesCuts S epochOf rho hn v clk
      [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat]
    rw [hk, htclk, hnode, ← proposalPrefix_eq] at hf
    exact hf
  · constructor
    · simpa only [Nat.add_assoc, Model.Event.node] using ak.1
    · simpa only [Nat.add_assoc] using ak.2.2.2.2.1
  · refine ⟨?_, ?_⟩
    · simpa only [Nat.add_assoc] using ak.2.1
    · constructor
      · have hpos := ak.2.2.2.1
        rw [Nat.add_assoc]
        rw [hpos, nativeSegmentStart_eq, he]
        have hpublic : (S.params (pubOf E) hn).toParams.IsPublic
            ((S.params (pubOf E) hn).ts s) := by
          exact ⟨4 * (s : Int), by simp only [AC.ACParams.ts]; ring⟩
        simp only [hpublic, ite_true, Nat.sub_zero]
        omega
      · have hpublic : (S.params (pubOf E) hn).toParams.IsPublic
            ((S.params (pubOf E) hn).ts s) := by
          exact ⟨4 * (s : Int), by simp only [AC.ACParams.ts]; ring⟩
        simpa only [Nat.add_assoc, nativeSegmentStart_eq, he, hpublic, ite_true] using ak.2.2.1

/-- Consecutive duty cuts give consecutive native indices, with the exact proposal prestate. -/
theorem scheduled_proposal_accept_index (hv : rho.ExecutionValid) {v : V} {i s : Nat}
    (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)))
    (B : Blk (S.params (pubOf E) hn))
    (hc0 : (dutyCuts S epochOf rho hn v
      (proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)) (.propose s hs))[0]? =
      some (.ac ⟨.proposal, ((proposalPrefix S epochOf rho v i
        ((S.params (pubOf E) hn).ts s)).st.1 hn).fg.toStore.toFrame, []⟩))
    (hc1 : (dutyCuts S epochOf rho hn v
      (proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)) (.propose s hs))[1]? =
      some (.fg (.block B true))) :
    ∃ q l, (nativeTrace S epochOf rho hn).CallAt (rho.ownKey v) q (.ac l) ∧
      l.call = .proposal ∧
      (nativeTrace S epochOf rho hn).time q = (S.params (pubOf E) hn).ts s ∧
      (nativeTrace S epochOf rho hn).state (rho.ownKey v) q =
        ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).node ∧
      l.frame = ((proposalPrefix S epochOf rho v i
        ((S.params (pubOf E) hn).ts s)).st.1 hn).fg.toStore.toFrame ∧
      (nativeTrace S epochOf rho hn).CallAt (rho.ownKey v) (q + 1) (.fg (.block B true)) ∧
      (nativeTrace S epochOf rho hn).time (q + 1) = (S.params (pubOf E) hn).ts s ∧
      (nativeTrace S epochOf rho hn).pos (q + 1) ≠ 0 := by
  obtain ⟨q, l, hq, hl, ht, hst, hf, hb, hbt, hp, _⟩ :=
    scheduled_proposal_accept_index_source S epochOf rho hn hv hs he B hc0 hc1
  exact ⟨q, l, hq, hl, ht, hst, hf, hb, hbt, hp⟩

/-- A release at this scheduled duty is observed at the next event boundary. -/
theorem scheduled_candidate_observed (hv : rho.ExecutionValid) {v : V} {i s : Nat}
    (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)))
    {o : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (ho : o ∈ (rho.dutyStep v
      (proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)) (.propose s hs)).2) :
    o ∈ rho.Observed := by
  let t := (S.params (pubOf E) hn).ts s
  let clk : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
      E) :=
    ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
      (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
      (rho.stateBefore i v).seen⟩
  have ht : 0 ≤ t := le_trans (Int.natCast_nonneg s)
    (Goldilocks.Simulation.le_slotTime (S.params (pubOf E) hn).toParams s)
  have hslot : (skeleton (pubOf E) S.vote).grid.slotAt? 0 t = some s :=
    (Goldilocks.Simulation.slotAt?_zero_iff _ _ _).mpr
      ((S.params (pubOf E) hn).slotTime_eq s |>.symm |>.trans
        (Goldilocks.Simulation.slotTime_eq S hn s))
  have hd : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties t =
      [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat] ++
        .propose s hs :: [.poll t.toNat, .poll t.toNat] := by
    have hd := Goldilocks.Simulation.duties_eq (E := E) S t ht
    change (skeleton (pubOf E) S.vote).duties t = _ at hd ⊢
    rw [hd]
    dsimp only [Goldilocks.Simulation.dutiesInit]
    simp only [Skeleton.proposeAt, hslot, hs, dite_true]
    rfl
  have hr : o ∈ rho.releasesAt i := by
    simp only [Model.Run.releasesAt, he]
    rw (config := { transparency := .default })
      [rho.tick_of_awake _ v t (hv.tick_awake v t (List.mem_of_getElem? he))]
    change o ∈ (rho.runDuties v clk _).2 ++ _
    apply List.mem_append_left
    rw [hd, rho.runDuties_append]
    apply List.mem_append_right
    rw (config := { transparency := .default }) [rho.runDuties_cons]
    apply List.mem_append_left
    rw [← proposalPrefix_eq]
    exact ho
  refine ⟨v, i + 1, ?_, ?_, rho.mem_viewIdx_iff.mpr
    ⟨i, o, Nat.lt_succ_self _, Or.inl ⟨t, Or.inl he, hr⟩, Model.Obj.Contains.refl _⟩⟩
  · have := (List.getElem?_eq_some_iff.mp he).1
    omega
  · rw [Model.Run.cutTime, he]
    exact hv.honest_only _ (List.mem_of_getElem? he)

/-- A successful honest scheduled proposal has adjacent proposal and acceptance cuts.
The accepted block retains the actual input, payloads and source engine event. -/
theorem scheduled_proposal_accepted_pair_source (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision)
    {v : V} {i s : Nat} (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)))
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    (hh : v ∉ rho.faultyAt ((S.params (pubOf E) hn).ts s))
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {p : AC.Payload (Fintype.card V)}
    (hp : ((goldilocksNode (S.params (pubOf E) hn)).proposal
      ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).node.ac
      ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).fg.toStore.toFrame
      ((S.params (pubOf E) hn).ts s)).2 = some (d, p)) :
    ∃ B q l, (nativeTrace S epochOf rho hn).CallAt (rho.ownKey v) q (.ac l) ∧
      l.call = .proposal ∧
      (nativeTrace S epochOf rho hn).time q = (S.params (pubOf E) hn).ts s ∧
      (nativeTrace S epochOf rho hn).state (rho.ownKey v) q =
        ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).node ∧
      l.frame = ((proposalPrefix S epochOf rho v i
        ((S.params (pubOf E) hn).ts s)).st.1 hn).fg.toStore.toFrame ∧
      (nativeTrace S epochOf rho hn).CallAt (rho.ownKey v) (q + 1) (.fg (.block B true)) ∧
      (nativeTrace S epochOf rho hn).time (q + 1) = (S.params (pubOf E) hn).ts s ∧
      B.slot = s ∧ B.proposer = rho.ownKey v ∧ B.parent = some d.head.root ∧
      B.input = encodeTxs (proposalPrefix S epochOf rho v i
        ((S.params (pubOf E) hn).ts s)).st.2 ∧
      B.fgPayload = ((proposalPrefix S epochOf rho v i
        ((S.params (pubOf E) hn).ts s)).st.1 hn).fg.toStore.proposalAttestations d.head ∧
      B.acPayload = p ∧ B.root = taggedRoot S.genesisRoot
        (rho.hash (headerOf (S.params (pubOf E) hn) B)) ∧
      (nativeTrace S epochOf rho hn).pos (q + 1) ≠ 0 ∧
      (nativeTrace S epochOf rho hn).event (q + 1) = Nat.pair i 0 := by
  let sp := S.params (pubOf E) hn
  let pre := proposalPrefix S epochOf rho v i (sp.ts s)
  let st := pre.st.1 hn
  let atts := st.fg.toStore.proposalAttestations d.head
  let h : Blocks.Header Info := ⟨parentRef sp.genesisRoot (some d.head.root), s,
    encodeTxs pre.st.2, encodeInfo atts p⟩
  let B : Blk sp := ⟨taggedRoot sp.genesisRoot (rho.hash h), some d.head.root,
    s, rho.ownKey v, encodeTxs pre.st.2, atts, p⟩
  have hpnode : (NodeAsChainShape.propose (wireCodec sp S.vote st.envelope.voteIO)
      (AsChainShape.adapter (S.sign (pubOf E)) (S.release (pubOf E))) st s).2 =
      some (parentRef sp.genesisRoot (some d.head.root), encodeInfo atts p,
        payloadObjs atts p) := proposalPrefix_propose_eq S epochOf rho hn hp
  have hg := proposal_guards st (S.sign (pubOf E)) (S.release (pubOf E)) s pre.seen
    (proposalPrefix_published S epochOf rho hn hv v i s) hpnode (rho.ownKey v)
    (encodeTxs pre.st.2)
  have hg' : Model.releasable pre.seen (blockObj sp B) = true ∧
      (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
          E).dependencies.ready
        (Model.closure pre.seen) (blockObj sp B) = true := hg
  have hrel : (rho.dutyStep v pre (.propose s hs)).2 = [blockObj sp B] :=
    proposalPrefix_duty_released S epochOf rho hn hv v i s hs hsel _ _ _ hpnode
  have hobs : blockObj sp B ∈ rho.Observed :=
    scheduled_candidate_observed S epochOf rho hn hv hs he (hrel ▸ List.mem_singleton_self _)
  obtain ⟨next, ha⟩ := scheduled_proposal_admitted S epochOf rho hn hv hcol hs he hsel hh
    hp hobs rfl rfl rfl rfl
  have hp' : ((goldilocksNode sp).proposal st.node.ac st.fg.toStore.toFrame
      st.envelope.now).2 = some (d, p) := by
    rw [proposalPrefix_now S epochOf rho hn]
    exact hp
  have hcand := own_proposal_candidate S epochOf rho hn v pre s hs hsel hp'
  have hparent : B.parent ≠ none := Option.some_ne_none _
  have hroot : B.root = taggedRoot S.genesisRoot (rho.hash (headerOf sp B)) := rfl
  have hc1 := own_proposal_duty_accept S epochOf rho hn v pre s hs hsel B hcand hg'
    hparent hroot (by
      rw [proposalPrefix_now S epochOf rho hn]
      exact (Goldilocks.Simulation.slotOf_slotTime sp.toParams s).ge) ha
  have hc0 : (dutyCuts S epochOf rho hn v pre (.propose s hs))[0]? =
      some (.ac ⟨.proposal, st.fg.toStore.toFrame, []⟩) := by
    rw [own_proposal_duty_cuts S epochOf rho hn v pre s hs hsel B hcand hg' hparent hroot,
      proposalCuts_eq]
    rfl
  obtain ⟨q, l, hq, hl, ht, hst, hf, hk, htk, hpos, hid⟩ :=
    scheduled_proposal_accept_index_source S epochOf rho hn hv hs he B hc0 hc1
  exact ⟨B, q, l, hq, hl, ht, hst, hf, hk, htk, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hpos, hid⟩

/-- A successful honest scheduled proposal has adjacent proposal and acceptance cuts.
The accepted block retains the actual input and both payloads of that proposal. -/
theorem scheduled_proposal_accepted_pair (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {v : V} {i s : Nat} (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)))
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    (hh : v ∉ rho.faultyAt ((S.params (pubOf E) hn).ts s))
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {p : AC.Payload (Fintype.card V)}
    (hp : ((goldilocksNode (S.params (pubOf E) hn)).proposal
      ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).node.ac
      ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).fg.toStore.toFrame
      ((S.params (pubOf E) hn).ts s)).2 = some (d, p)) :
    ∃ B q l, (nativeTrace S epochOf rho hn).CallAt (rho.ownKey v) q (.ac l) ∧
      l.call = .proposal ∧
      (nativeTrace S epochOf rho hn).time q = (S.params (pubOf E) hn).ts s ∧
      (nativeTrace S epochOf rho hn).state (rho.ownKey v) q =
        ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).node ∧
      l.frame = ((proposalPrefix S epochOf rho v i
        ((S.params (pubOf E) hn).ts s)).st.1 hn).fg.toStore.toFrame ∧
      (nativeTrace S epochOf rho hn).CallAt (rho.ownKey v) (q + 1) (.fg (.block B true)) ∧
      (nativeTrace S epochOf rho hn).time (q + 1) = (S.params (pubOf E) hn).ts s ∧
      B.slot = s ∧ B.proposer = rho.ownKey v ∧ B.parent = some d.head.root ∧
      B.input = encodeTxs (proposalPrefix S epochOf rho v i
        ((S.params (pubOf E) hn).ts s)).st.2 ∧
      B.fgPayload = ((proposalPrefix S epochOf rho v i
        ((S.params (pubOf E) hn).ts s)).st.1 hn).fg.toStore.proposalAttestations d.head ∧
      B.acPayload = p ∧ B.root = taggedRoot S.genesisRoot
        (rho.hash (headerOf (S.params (pubOf E) hn) B)) ∧
      (nativeTrace S epochOf rho hn).pos (q + 1) ≠ 0 := by
  obtain ⟨B, q, l, hq, hl, ht, hst, hf, hk, htk, hs, hpr, hpar, hin, hatts, hac,
      hroot, hpos, _⟩ := scheduled_proposal_accepted_pair_source S epochOf rho hn hv hcol hs he
          hsel hh hp
  exact ⟨B, q, l, hq, hl, ht, hst, hf, hk, htk, hs, hpr, hpar, hin, hatts, hac, hroot, hpos⟩

end Consensus.Goldilocks.Dynasty

end
