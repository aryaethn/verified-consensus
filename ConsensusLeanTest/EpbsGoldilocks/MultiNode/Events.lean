module
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.Admit

@[expose] public section

/-! # The two-node run: the events

The initial state of either node satisfies the invariant (`inv_init`), and a tick without a bid or
a proposal keeps it (`Inv.tick_basic`). The special events: `k1`'s tick of time `2` releases `oBid`
and records its own offer (`tick_offer`); the delivery of `oBid` to `k0` makes it hold `bid1`
(`deliver_bid`). -/

namespace Consensus.EpbsGoldilocks.MultiNode

open Goldilocks Kit Model

variable {b : Bid pub2.n} {it : Wire.Item pub2.n} {T : Time} {R : Req}

/-- No requirement. -/
def R0 : Req := {}

theorem inv_init (b : Bid pub2.n) (it : Wire.Item pub2.n) (v : V2) :
    Inv b it (base2.ownKey v) false 0 (Rs R0 (base2.initWorld v).seen) (base2.initWorld v).st where
  key := rfl
  now := rfl
  item := by simp
  clean := ⟨fun _ he => absurd he List.not_mem_nil, fun _ he => absurd he List.not_mem_nil,
    fun _ he => absurd he List.not_mem_nil, fun _ _ hv => absurd hv (Finset.notMem_empty _),
    fun _ he => absurd he List.not_mem_nil⟩
  fg0 _ := rfl
  fg1 := by simp
  blocks e he := Or.inl (List.mem_singleton.1 he)
  locks _ := rfl
  votes0 _ _ he := absurd he List.not_mem_nil
  time := by simp
  pending := rfl
  inbox := rfl
  seen _ he := absurd he List.not_mem_nil
  relay _ he := absurd he List.not_mem_nil
  outbox _ he := absurd he List.not_mem_nil
  rt := rfl
  obsT _ he := absurd he List.not_mem_nil
  obs _ he := absurd he List.not_mem_nil
  env _ he := absurd he List.not_mem_nil
  envSnap _ he := absurd he List.not_mem_nil
  envT := le_rfl
  envLe _ he := absurd he List.not_mem_nil
  stamped _ he := absurd he List.not_mem_nil
  released0 _ := rfl
  res0 _ := rfl
  pk := rfl
  offers _ he := absurd he List.not_mem_nil
  offered _ he := absurd he List.not_mem_nil
  reqFix _ he := absurd he List.not_mem_nil
  reqB _ he := absurd he List.not_mem_nil
  reqO _ he := absurd he List.not_mem_nil
  reqE _ he := absurd he List.not_mem_nil
  reqOffers _ he := absurd he List.not_mem_nil
  reqOffered _ he := absurd he List.not_mem_nil
  reqSeen _ he := absurd he List.not_mem_nil
  syncS _ he := absurd he List.not_mem_nil
  syncR _ he := absurd he List.not_mem_nil
  syncO _ he := absurd he List.not_mem_nil
  wrappers := fun _ h => absurd h List.not_mem_nil
  forwards := fun _ h => absurd h List.not_mem_nil

/-! ## Duties -/

theorem duties_plain (t : Nat) (ht : t = 0 ∨ t = 1 ∨ t = 3 ∨ t = 5) :
    P2.duties ((t : Nat) : Int) =
      [.tick (t : Int), .receive (t : Int), .release, .attest, .retry] := by
  rcases ht with rfl | rfl | rfl | rfl <;> rfl

theorem duties2 :
    P2.duties ((2 : Nat) : Int) = [.tick 2, .offer 1, .receive 2, .release, .attest, .retry] := rfl

theorem duties4 :
    P2.duties ((4 : Nat) : Int) =
      [.tick 4, .propose 1, .receive 4, .release, .attest, .retry] := rfl

theorem mem5 {α : Type} {d a b c e f : α} (h : d ∈ [a, b, c, e, f]) :
    d = a ∨ d = b ∨ d = c ∨ d = e ∨ d = f := by
  simpa using h

theorem mem6 {α : Type} {d a b c e f g : α} (h : d ∈ [a, b, c, e, f, g]) :
    d = a ∨ d = b ∨ d = c ∨ d = e ∨ d = f ∨ d = g := by
  simpa using h

theorem not_sel_propose : base2.ownKey 1 ∉ base2.sel (P2.role (.propose 1)) := fun h =>
  k0_ne_k1 (Finset.mem_singleton.1 h).symm

/-- Without its own bid or proposal, every selected duty of node `v` keeps the invariant. -/
theorem hds_basic {ph : Bool} {v : V2} {t : Nat} (ht5 : t ≤ 5) (h2 : t = 2 → v = 0)
    (h4 : t = 4 → v = 1) (hs0 : ph = false → sp2.slot t = 0 ∨ (t : Int) = 4) :
    ∀ d ∈ P2.duties t, base2.ownKey v ∈ base2.sel (P2.role d) → ∀ (R' : Req) (L : Loc),
      Inv b it (base2.ownKey v) ph t R' L →
      Inv b it (base2.ownKey v) ph t R' (P2.act L d).1 ∧ OutGood b it ph R' (P2.act L d).2 := by
  have hs0' : ph = false → sp2.slot ((t : Nat) : Int) = 0 ∨ ((t : Nat) : Int) = 4 := hs0
  intro d hd hk R' L hL
  have hplain :
      d = .tick (t : Int) ∨ d = .receive (t : Int) ∨ d = .release ∨ d = .attest ∨ d = .retry →
      Inv b it (base2.ownKey v) ph t R' (P2.act L d).1 ∧ OutGood b it ph R' (P2.act L d).2 := by
    rintro (rfl | rfl | rfl | rfl | rfl)
    · exact hL.act_tick hs0'
    · exact hL.act_receive
    · exact hL.act_release
    · exact hL.act_attest
    · exact hL.act_retry
  rcases (show t = 0 ∨ t = 1 ∨ t = 3 ∨ t = 5 ∨ t = 2 ∨ t = 4 by omega) with
    ht | ht | ht | ht | ht | ht
  · rw [ht, duties_plain 0 (by simp)] at hd; subst ht; exact hplain (mem5 hd)
  · rw [ht, duties_plain 1 (by simp)] at hd; subst ht; exact hplain (mem5 hd)
  · rw [ht, duties_plain 3 (by simp)] at hd; subst ht; exact hplain (mem5 hd)
  · rw [ht, duties_plain 5 (by simp)] at hd; subst ht; exact hplain (mem5 hd)
  · subst ht
    obtain rfl := h2 rfl
    rw [duties2] at hd
    rcases mem6 hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hplain (Or.inl rfl)
    · refine hL.act_offer fun hv => absurd hv ?_
      rw [hL.key]
      change ¬ (ep2.bidValue (base2.ownKey 0).val ≤ ep2.collateral (base2.ownKey 0).val)
      decide
    · exact hplain (Or.inr (Or.inl rfl))
    · exact hplain (Or.inr (Or.inr (Or.inl rfl)))
    · exact hL.act_attest
    · exact hL.act_retry
  · subst ht
    obtain rfl := h4 rfl
    rw [duties4] at hd
    rcases mem6 hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hplain (Or.inl rfl)
    · exact absurd hk not_sel_propose
    · exact hplain (Or.inr (Or.inl rfl))
    · exact hplain (Or.inr (Or.inr (Or.inl rfl)))
    · exact hL.act_attest
    · exact hL.act_retry

/-- A tick of node `v` without its own bid or proposal keeps the invariant. -/
theorem Inv.tick_basic {ph : Bool} {v : V2} {nd : Model.Node P2}
    (h : Inv b it (base2.ownKey v) ph T (Rs R nd.seen) nd.st) {t : Nat} (ht5 : t ≤ 5)
    (h2 : t = 2 → v = 0) (h4 : t = 4 → v = 1) (hT : T ≤ t)
    (hph : ph = true → 4 ≤ (t : Time) ∧ (t : Time) ≤ 5)
    (hs0 : ph = false → sp2.slot t = 0 ∨ (t : Int) = 4) :
    Inv b it (base2.ownKey v) ph t (Rs R (base2.tick nd v t).1.seen) (base2.tick nd v t).1.st ∧
      ∀ o ∈ (base2.tick nd v t).2, ObjGood b it ph o :=
  h.tick hT hph hs0 (hds_basic ht5 h2 h4 hs0)

/-- As `Inv.tick_basic`, recording the snapshot of the held envelopes after the clock. -/
theorem Inv.tick_basic_snap {ph : Bool} {v : V2} {nd : Model.Node P2}
    (h : Inv b it (base2.ownKey v) ph T (Rs R nd.seen) nd.st) {t : Nat} (ht5 : t ≤ 5)
    (h2 : t = 2 → v = 0) (h4 : t = 4 → v = 1) (hT : T ≤ t)
    (hph : ph = true → 4 ≤ (t : Time) ∧ (t : Time) ≤ 5)
    (hs0 : ph = false → sp2.slot t = 0 ∨ (t : Int) = 4) :
    Inv b it (base2.ownKey v) ph t (Rs {R with envT := (t : Time), envs := nd.st.node.ac.envelopes}
        (base2.tick nd v t).1.seen) (base2.tick nd v t).1.st ∧
      ∀ o ∈ (base2.tick nd v t).2, ObjGood b it ph o :=
  h.tick_snap hT hph hs0 (hds_basic ht5 h2 h4 hs0)

/-! ## The bid: `k1`'s tick of time `2` -/

theorem act_offer1 (hk : L1t.key = k1) :
    Family.act L1t (.offer 1) = ({L1t with offered := (bid1, L1t.node.ac.input) :: L1t.offered},
      [(.data (.ac (.bid bid1)), [])]) := by
  have hv : ep2.bidValue L1t.key.val ≤ ep2.collateral L1t.key.val := by rw [hk]; decide
  simp only [Family.act, hv, ↓reduceIte]
  rfl

theorem act_offer1' {nd : Model.Node P2} (hnd : nd.st = L1t) (hk : L1t.key = k1) :
    P2.act nd.st (.offer 1) = ({L1t with offered := (bid1, L1t.node.ac.input) :: L1t.offered},
      [(.data (.ac (.bid bid1)), [])]) := by
  obtain ⟨st, seen⟩ := nd
  subst hnd
  exact act_offer1 hk

theorem signed_bid :
    base2.signedCandidate 1 (.offer 1) [(Msg.data (Wire.Body.ac (Message.bid bid1)), [])] =
      [oBid] := by
  rfl

/-- The offer duty of `k1` at time `2` releases `oBid`. -/
theorem dutyStep_offer {nd : Model.Node P2} (hnd : nd.st = L1t) (hk : L1t.key = k1) :
    oBidE ∈ (base2.dutyStep 1 nd (.offer 1)).2 := by
  have hsel : base2.ownKey 1 ∈ base2.sel (P2.role (.offer 1)) := Finset.mem_univ _
  erw [Run.dutyStep_eq, ite_eq_left_of_eq_true _ _ (eq_true hsel), act_offer1' hnd hk]
  dsimp only
  erw [signed_bid]
  simp only [Model.releaseAll]
  erw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  exact List.mem_cons_self

theorem sel_local {v : V2} {d : P2.Duty}
    (hd : P2.role d = .localDuty ∨ P2.role d = .builder ∨ P2.role d = .fg) :
    base2.ownKey v ∈ base2.sel (P2.role d) := by
  rcases hd with hd | hd | hd <;> rw [hd] <;> exact Finset.mem_univ _

/-- `k1`'s tick of time `2`: it bids `bid1`, releasing `oBid`, and records its own offer. -/
theorem tick_offer (h : Inv bid1 it k1 false 1 (Rs R (runA.stateBefore 5 1).seen)
      (runA.stateBefore 5 1).st) :
    Inv bid1 it k1 false 2 (Rs {R with offered := (bid1, bid1.digest) :: R.offered}
        (base2.tick (runA.stateBefore 5 1) 1 (2 : Nat)).1.seen)
      (base2.tick (runA.stateBefore 5 1) 1 (2 : Nat)).1.st ∧
    (∀ o ∈ (base2.tick (runA.stateBefore 5 1) 1 (2 : Nat)).2, ObjGood bid1 it false o) ∧
    oBidE ∈ (base2.tick (runA.stateBefore 5 1) 1 (2 : Nat)).2 := by
  have hs0 : false = false → sp2.slot ((2 : Nat) : Int) = 0 ∨ ((2 : Nat) : Int) = 4 :=
    fun _ => Or.inl (by decide)
  rw [Run.tick_of_awake _ _ _ _ rfl, duties2]
  erw [Run.runDuties_cons, Run.runDuties_cons, Run.runDuties_cons, Run.runDuties_cons,
    Run.runDuties_cons, Run.runDuties_cons, Run.runDuties_nil]
  have h0 : Inv bid1 it k1 false 2 (Rs R nd1c.seen) nd1c.st := h.clock (by decide) (by simp)
  obtain ⟨h1, g1⟩ := Inv.dutyStep (v := 1) (d := .tick ((2 : Nat) : Int)) hs0 (fun _ => h0)
    (fun _ => h0.act_tick hs0)
  have hkey : L1t.key = k1 := h1.key
  obtain ⟨h2, g2⟩ := Inv.dutyStep (v := 1) (d := .offer 1)
    (R := {R with offered := (bid1, bid1.digest) :: R.offered}) hs0
    (fun hk => absurd (sel_local (Or.inr (Or.inl rfl))) hk) (fun _ => by
      have hA := h1.act_offer (s := 1) (fun _ => rfl)
      have hmem : (bid1, bid1.digest) ∈
          (P2.act (base2.dutyStep 1 nd1c (.tick ((2 : Nat) : Int))).1.st (.offer 1)).1.offered := by
        erw [act_offer1' rfl hkey]; exact List.mem_cons_self
      exact ⟨hA.1.addOffered hmem, hA.2⟩)
  obtain ⟨h3, g3⟩ := Inv.dutyStep (v := 1) (d := .receive ((2 : Nat) : Int)) hs0 (fun _ => h2)
    (fun _ => h2.act_receive)
  obtain ⟨h4, g4⟩ := Inv.dutyStep (v := 1) (d := .release) hs0 (fun _ => h3)
    (fun _ => h3.act_release)
  obtain ⟨h5, g5⟩ := Inv.dutyStep (v := 1) (d := .attest) hs0 (fun _ => h4)
    (fun _ => h4.act_attest)
  obtain ⟨h6, g6⟩ := Inv.dutyStep (v := 1) (d := .retry) hs0 (fun _ => h5)
    (fun _ => h5.act_retry)
  obtain ⟨h7, g7⟩ := Inv.releaseAll hs0 _ _ _ h6.gossip h6
  have hb := dutyStep_offer (nd := (base2.dutyStep 1 nd1c (.tick ((2 : Nat) : Int))).1) rfl hkey
  refine ⟨h7, fun o ho => ?_, ?_⟩
  · simp only [List.append_nil, List.mem_append] at ho
    rcases ho with (ho | ho | ho | ho | ho | ho) | ho
    · exact g1 o ho
    · exact g2 o ho
    · exact g3 o ho
    · exact g4 o ho
    · exact g5 o ho
    · exact g6 o ho
    · exact h6.gossip o (g7 o ho)
  · simp only [List.append_nil, List.mem_append]
    exact Or.inl (Or.inr (Or.inl hb))

/-! ## Delivered data -/

/-- Processing a data object that carries nothing: one admission and one builder step. -/
theorem process_single (L : Loc) {o : Wire.Object pub2.n} (hc : o.carried = [])
    (ds : List (Wire.Item pub2.n × Nat)) {m : Wire.Body pub2.n} (hm : o.msg = .data m)
    (hp : (Family.release (Family.ingest L o ds)).pending = []) :
    Family.process L o ds = Family.release (Family.ingest L o ds) := by
  have hn : Family.noteProposals L [o] ds = L := by
    simp only [Family.noteProposals, List.foldl_cons, List.foldl_nil, hm]
    cases o.auth with
    | none => rfl
    | signed _ r => cases r <;> rfl
  unfold Family.process
  rw [Obj.parts_eq, hc]
  simp only [List.flatMap_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.foldl_cons, List.foldl_nil]
  rw [hn, hp]
  rfl


/-- The delivery of `oBid` to `k0` at time `2`: it then holds `bid1`, and has seen `oBid`. -/
theorem deliver_bid {nd : Model.Node P2} (h : Inv bid1 it k0 false 2 (Rs R nd.seen) nd.st)
    (hn : oBidE ∉ closure nd.seen) (hbk : bid1.builder = k1) :
    Inv bid1 it k0 false 2 (Rs {R with offers := bid1 :: R.offers, seen := oBid :: R.seen}
        (base2.deliver nd 0 oBidE ((2 : Nat) : Int)).1.seen)
      (base2.deliver nd 0 oBidE ((2 : Nat) : Int)).1.st ∧
    ∀ o ∈ (base2.deliver nd 0 oBidE ((2 : Nat) : Int)).2, ObjGood bid1 it false o := by
  have hs0 : false = false → sp2.slot ((2 : Nat) : Int) = 0 ∨ ((2 : Nat) : Int) = 4 :=
    fun _ => Or.inl (by decide)
  have hgood : ObjGood bid1 it false oBid :=
    objGood_mk ⟨trivial, (fun P hP => by cases hP), (fun _ v hv => by cases hv),
      (fun x hx => by cases hx; rfl), fun p hp => by cases hp⟩ (fun i hi => by cases hi)
      (fun o ho => by cases ho)
  have hL0 := h.atDelivery (o := oBidE) le_rfl (by simp)
  have hU := hL0.process hgood (parts_mem_closure nd.seen _) (digests_ok oBidE) hs0
  have hns : oBid ∉ (deliveryState nd.st ((2 : Nat) : Int)).seen := fun hm => hn (h.syncS _ hm)
  obtain ⟨hseen, hac⟩ := ingest_data (L := deliveryState nd.st ((2 : Nat) : Int)) hns
    (Family.not_futureSlot_of_msg _ (by simp [oBid]) (by simp [oBid]) (by simp [oBid])) rfl
    (show Obj.auth oBid = _ by rw [hbk]; rfl) (digests (P := P2) hash2 oBidE)
  have hI := (hL0.ingest hgood (parts_mem_closure nd.seen _ _ (Obj.Contains.refl _))
    (digests_ok oBidE) hs0).release
  have hpr := process_single (deliveryState nd.st ((2 : Nat) : Int)) (o := oBid) rfl
    (digests (P := P2) hash2 oBidE) rfl hI.pending
  refine Inv.deliver_of h.inbox hs0 ?_
  refine (hU.addOffer ?_).addSeen ?_
  · erw [hpr, release_node, hac]; exact bid_mem_step _ _ _ _ _
  · erw [hpr, release_seen, hseen]; exact List.mem_cons_self

end Consensus.EpbsGoldilocks.MultiNode
