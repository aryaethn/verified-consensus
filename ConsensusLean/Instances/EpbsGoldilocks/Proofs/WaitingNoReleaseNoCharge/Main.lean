module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Economics
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ReleaseCounts
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
public import ConsensusLean.Lemmas.Model.Protection

public section

/-! # Waiting builder: eventual signatures below payment -/

namespace Consensus.EpbsGoldilocks

open Classical in
/-- Key erasure and timely ingress put the honest part of every eventual certificate in
the builder's cutoff view. Once that view is below release, even all cutoff faults cannot
take the eventual certificate to payment. -/
theorem eventual_keys_below_payment {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {B : Beacon (Fintype.card V)}
    {v : V} {deadline cutoff : Time}
    (herase : HeadKeysErased ep r B.slot deadline)
    (hingress : TimelyIngress ep r B v deadline cutoff) :
    let seats := r.2.sel (.c1 B.slot)
    let f := (seats.map r.2.key.toEmbedding ∩ r.2.faultyAt deadline).card
    5 * f < seats.card → (heldHeads ep r v cutoff B).card < releaseCount seats.card →
    (eventualKeys ep r B).card ≤ releaseCount seats.card - 1 + f ∧
      releaseCount seats.card - 1 + f < paymentCount seats.card := by
  intro seats f hf hbelow
  let keys := eventualKeys ep r B
  let honest := fun k => r.2.point.HonestAt (r.2.key k) deadline
  have hhonest : (keys.filter honest).card ≤ (heldHeads ep r v cutoff B).card := by
    apply Finset.card_le_card
    intro k hk
    obtain ⟨hk, hhon⟩ := Finset.mem_filter.mp hk
    obtain ⟨_, a, hslot, hroot, rfl, hdisclosed⟩ := Finset.mem_filter.mp hk
    obtain ⟨o, τ, htime, hrelease, hbacked⟩ := herase a hslot hhon hdisclosed
    exact hingress a hslot hroot hhon o τ htime hrelease hbacked
  have hfaulty : (keys.filter fun k => ¬ honest k).card ≤ f := by
    rw [← Finset.card_map r.2.key.toEmbedding]
    apply Finset.card_le_card
    intro w hw
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨hk, hbad⟩ := Finset.mem_filter.mp hk
    have hseat : k ∈ seats := (Finset.mem_filter.mp hk).1
    have hbad' : r.2.key k ∈ r.2.faultyAt deadline := by
      simpa only [honest, EnvPoint.HonestAt, Model.Run.point, not_not] using hbad
    exact Finset.mem_inter.mpr ⟨Finset.mem_map_of_mem _ hseat, hbad'⟩
  have hpartition := Finset.card_filter_add_card_filter_not (s := keys) honest
  change keys.card ≤ releaseCount seats.card - 1 + f ∧ _
  exact ⟨by omega, (release_payment_margins hf).2.2.2⟩

open Classical in
private theorem ledgerFold_spent_source {n : Nat}
    (opening : Fin n → Int) (signed : Envelope n → Prop) (committee : Nat → Finset (Fin n))
    (verified : HeadVote n → Prop) (evidence : Nat → List (PaymentEvidence n))
    (chain : List (Beacon n × Status)) (bid : Bid n)
    (h : bid ∈ (ledgerFold opening signed id committee verified evidence chain).spent) :
    ∃ B, B.acPayload.bid = bid ∧
      (((B, .full) ∈ chain ∧ FullHeld signed id B) ∨
       ((B, .empty) ∈ chain ∧ ∃ C status, (C, status) ∈ chain ∧
        ∃ e ∈ evidence C.root, e.root = B.root ∧
          paymentCount (committee B.slot).card ≤
            (exactSigners B (committee B.slot) verified e.votes).card)) := by
  let source := fun (B : Beacon n) =>
    ((B, .full) ∈ chain ∧ FullHeld signed id B) ∨
    ((B, .empty) ∈ chain ∧ ∃ C status, (C, status) ∈ chain ∧
      ∃ e ∈ evidence C.root, e.root = B.root ∧
        paymentCount (committee B.slot).card ≤
          (exactSigners B (committee B.slot) verified e.votes).card)
  let inv := fun (L : Ledger n) =>
    (bid ∈ L.spent → ∃ B, B.acPayload.bid = bid ∧ source B) ∧
    ∀ B ∈ L.emptyBids, (B, .empty) ∈ chain
  have pay (L : Ledger n) (B : Beacon n) (hL : inv L) (hs : source B) : inv (L.pay B) := by
    simp only [Ledger.pay]
    split
    · exact hL
    · refine ⟨?_, hL.2⟩
      intro hb
      rcases Finset.mem_insert.mp hb with he | hb
      · exact ⟨B, he.symm, hs⟩
      · exact hL.1 hb
  have fold : inv (ledgerFold opening signed id committee verified evidence chain) := by
    unfold ledgerFold
    apply List.foldlRecOn (motive := inv)
    · simp [inv]
    · rintro L hL ⟨C, status⟩ hC
      dsimp only
      let eligible := fun (B : Beacon n) => B.slot < C.slot ∧ C.slot ≤ B.slot + 2 ∧
        (committee B.slot).Nonempty ∧ ∃ e ∈ evidence C.root, e.root = B.root ∧
          paymentCount (committee B.slot).card ≤
            (exactSigners B (committee B.slot) verified e.votes).card
      have carrier :
          inv (L.emptyBids.foldl (fun acc B => if eligible B then acc.pay B else acc) L) := by
        apply List.foldlRecOn (motive := inv) _ _ hL
        intro acc hacc B hB
        split
        · rename_i he
          exact pay acc B hacc (Or.inr ⟨hL.2 B hB, C, status, hC, he.2.2.2⟩)
        · exact hacc
      cases status
      · exact carrier
      · dsimp only
        split
        · exact pay _ C carrier (Or.inl ⟨hC, by assumption⟩)
        · exact carrier
      · exact ⟨carrier.1, fun B hB => (List.mem_cons.mp hB).elim (· ▸ hC) (carrier.2 B)⟩
  exact fold.1 h

private theorem mem_refinedPath {n : Nat} (blocks : List (Beacon n)) (tip : Node)
    (unique : ∀ B ∈ blocks, ∀ C ∈ blocks, B.root = C.root → B = C) :
    (∀ x ∈ refinedPath blocks tip, x.1 ∈ blocks) ∧
    ((refinedPath blocks tip).map fun x => x.1.slot).Nodup := by
  classical
  unfold refinedPath
  have go (k : Nat) (x : Node) :
      (∀ y ∈ refinedPath.collect blocks k x, y.1 ∈ blocks) ∧
      ((refinedPath.collect blocks k x).map fun y => y.1.slot).Nodup ∧
      (∀ B, blocks.find? (fun C => C.root == x.root) = some B →
        ∀ y ∈ refinedPath.collect blocks k x, y.1.slot ≤ B.slot) := by
    induction k generalizing x with
    | zero => simp [refinedPath.collect]
    | succ k ih =>
      simp only [refinedPath.collect]
      split
      · simp
      rename_i B hB
      let step := B.parent.bind fun p => blocks.find? (fun C => C.root == p && C.slot < B.slot)
      cases hp : step with
      | none =>
        simp only [show B.parent.bind _ = none from hp, List.nil_append, List.mem_singleton,
          List.map_cons, List.map_nil, List.nodup_singleton, hB, Option.some.injEq, true_and]
        exact ⟨fun _ h => h.symm ▸ List.mem_of_find?_eq_some hB, by rintro _ rfl _ rfl; rfl⟩
      | some C =>
        have hparent : ∃ p, B.parent = some p ∧
            blocks.find? (fun D => D.root == p && D.slot < B.slot) = some C := by
          cases he : B.parent <;> simp [step, he] at hp ⊢
          exact hp
        obtain ⟨p, _, hC⟩ := hparent
        have htest := List.find?_some hC
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htest
        have hc : blocks.find? (fun D => D.root == C.root) = some C := by
          cases hf : blocks.find? (fun D => D.root == C.root) with
          | none =>
            have hn := List.find?_eq_none.mp hf C (List.mem_of_find?_eq_some hC)
            simp at hn
          | some D =>
            have hr : D.root = C.root := by simpa using List.find?_some hf
            exact congrArg some (unique D (List.mem_of_find?_eq_some hf) C
              (List.mem_of_find?_eq_some hC) hr)
        let parent : Node := ⟨C.root,
          if B.acPayload.parentPayload = some C.acPayload.bid.digest then .full else .empty⟩
        obtain ⟨hm, hn, hb⟩ := ih parent
        simp only [show B.parent.bind _ = some C from hp, List.mem_append, List.mem_singleton,
          List.map_append, List.map_cons, List.map_nil, hB, Option.some.injEq]
        exact ⟨fun y hy => hy.elim (hm y) (fun h => h.symm ▸ List.mem_of_find?_eq_some hB),
          List.nodup_append.mpr ⟨hn, List.nodup_singleton _, by
            intro a ha b hb' he
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
            have hlt := (hb C hc y hy).trans_lt htest.2
            exact hlt.ne (he.trans (List.mem_singleton.mp hb'))⟩,
          by rintro _ rfl y (hy | rfl); exacts [(hb C hc y hy).trans htest.2.le, le_rfl]⟩
  exact ⟨(go _ _).1, (go _ _).2.1⟩

open Model in
theorem disclosed_source {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {o : Wire.Object (Fintype.card V)}
    {v : V} (hv : (epbsSystem ep V).Valid r) (honest : r.2.point.HonestAt v r.2.horizon)
    (hs : r.2.signerOf o = some v)
    (hm : ∃ w t outer, (r.2.releases w outer t ∨ r.2.receives w outer t) ∧ o ∈ outer.parts) :
    ∃ i t, r.2.SendsAt v i t ∧ o ∈ r.2.releasesAt i := by
  obtain ⟨w, t, outer, hcomm, hpart⟩ := hm
  have seen : o ∈ r.2.ViewIdx w r.2.events.length := by
    apply r.2.mem_viewIdx_iff.mpr
    rcases hcomm with ⟨i, hi, ho⟩ | ⟨i, hi⟩
    · have hlt : i < r.2.events.length := by
        rcases hi with h | ⟨_, h⟩ <;> exact (List.getElem?_eq_some_iff.mp h).1
      exact ⟨i, outer, hlt, Or.inl ⟨t, hi, ho⟩, hpart⟩
    · exact ⟨i, outer, (List.getElem?_eq_some_iff.mp hi).1, Or.inr ⟨t, hi⟩, hpart⟩
  have htime := ((sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon
    r.2.events.length (Nat.le_refl _)
  have hh : v ∉ r.2.faultyAt (r.2.cutTime r.2.events.length) :=
    fun hf => honest (r.2.faultyAt_mono htime hf)
  obtain ⟨i, _, t', hsend, ho⟩ := r.2.signed_seen_released hv (Nat.le_refl _)
    (r.2.viewIdx_closure seen) hh hs
  exact ⟨i, t', hsend, ho⟩

open Model in
/-- A binding envelope disclosed by a waiting builder would require a qualifying
release check for the same wire proposal. -/
theorem no_disclosed_envelope_of_no_release_check {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {B : Beacon (Fintype.card V)}
    (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    (hB : WireProposal ep r B) (hwaiting : Waiting ep r B)
    (hcheck : ∀ i < r.2.events.length,
      ∀ q ∈ Reads.releaseChecksAt r (r.2.key B.acPayload.bid.builder) i,
        q.time ≤ 4 * r.1.ΔAC * B.slot + r.1.ΔAC + min r.1.ΔAC (ep.builderDelay : Time) →
        q.slot = B.slot → q.root = B.root →
        q.signers.card < releaseCount (r.2.sel (.c1 B.slot)).card) :
    ¬ ∃ P : Envelope (Fintype.card V), P.Binds B id ∧ Disclosed ep r (.envelope P) := by
  rintro ⟨P, ⟨hkey, _, hroot, _⟩, w, u, outer, hcomm, x, hx, hm, ha⟩
  have hs : r.2.signerOf x = some (r.2.key B.acPayload.bid.builder) := by
    change x.auth = .signed P.signer .builder at ha
    have hs' : x.signer? = some P.signer := by
      unfold Obj.signer?
      rw [ha]
    exact (congrArg (Option.map r.2.key) hs').trans (congrArg (fun k => some (r.2.key k)) hkey)
  obtain ⟨i, t, hsends, hrel⟩ := disclosed_source hv hwaiting.2.2.2.2 hs ⟨w, u, outer, hcomm, hx⟩
  have hsx : r.2.releases (r.2.key B.acPayload.bid.builder) x t := ⟨i, hsends, hrel⟩
  obtain ⟨C, hC, _, _, hr, j, hj, q, hq, hqr, hqs, hqual⟩ :=
    Family.released_envelope_check r _ x t P hm hsx
  have he := Family.wire_proposal_unique r hv hnc hC hB (hr.trans hroot)
  subst C
  obtain ⟨ht, hn⟩ := hqual (hkey.symm ▸ hwaiting.1.symm) (hkey.symm ▸ hwaiting.2.1)
  have hcard := hv.selValid (.c1 B.slot)
  change (r.2.sel (.c1 B.slot)).card = min ep.headSeats (Fintype.card V) at hcard
  rw [min_comm, ← hcard] at hn
  exact (hcheck j hj q hq (hqs ▸ ht) hqs hqr).not_ge hn

private theorem eq_of_mem_of_nodup_map {α β : Type} {xs : List α} {f : α → β}
    (h : (xs.map f).Nodup) {x y : α} (hx : x ∈ xs) (hy : y ∈ xs) (he : f x = f y) :
    x = y := by
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with hx | hx <;> rcases List.mem_cons.mp hy with hy | hy
    · exact hx.trans hy.symm
    · have hmem : f y ∈ xs.map f := List.mem_map_of_mem hy
      exact (h.1 ((hx.symm ▸ he) ▸ hmem)).elim
    · have hmem : f x ∈ xs.map f := List.mem_map_of_mem hx
      exact (h.1 ((hy.symm ▸ he) ▸ hmem)).elim
    · exact ih h.2 hx hy

private theorem mem_chain_same_bid {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} (r : (epbsSystem ep V).Run) (w : V) (i : Nat) (o : Output)
    {x y : Beacon (Fintype.card V) × Status}
    (hx : x ∈ Family.chain (Reads.atCut r w i) o)
    (hy : y ∈ Family.chain (Reads.atCut r w i) o)
    (he : x.1.acPayload.bid = y.1.acPayload.bid) : x = y := by
  let L := Reads.atCut r w i
  let tip : Node := match o with
    | .confirmed => AC.refinedTip (Family.params L) L.node.ac (Goldilocks.Node.frame L.node) L.time
    | .finalized => ⟨L.node.fg.F.root, .pending⟩
  have h := Family.retained_headers r w i
  have hp := mem_refinedPath (L.node.ac.blocks.map Prod.fst) tip h.2
  have hc : Family.chain L o = refinedPath (L.node.ac.blocks.map Prod.fst) tip := by
    cases o <;> rfl
  rw [hc] at hx hy
  have hslot := (h.1 _ (hp.1 _ hx)).trans
    ((congrArg Bid.slot he).trans (h.1 _ (hp.1 _ hy)).symm)
  exact eq_of_mem_of_nodup_map hp.2 hx hy hslot

/-- A debit for a bid on the canonical read must come from its own FULL or EMPTY edge,
not from a different root sharing that bid. -/
theorem not_paidOn_of_no_settlement {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {B : Beacon (Fintype.card V)}
    {w : V} {u : Time} {o : Output}
    (henv : ¬ FullHeld (localAt ep r w u).node.ac.holds id B)
    (hcount : ∀ votes,
      (exactSigners B (r.2.sel (.c1 B.slot))
        (fun a => Family.backed (localAt ep r w u).seen (.head a)) votes).card <
      paymentCount (r.2.sel (.c1 B.slot)).card) : ¬ PaidOn ep r w u o B := by
  intro ⟨⟨status, hB⟩, hspent⟩
  let i := ((epbsSystem ep V).trace r).endCut u
  let L := localAt ep r w u
  let evidence := fun root => L.certificates.filterMap fun (carrier, e) =>
    if carrier = root then some e else none
  obtain ⟨C, hbid, hfull | hempty⟩ := ledgerFold_spent_source (fun k => ep.collateral k.val)
    L.node.ac.holds (fun s => r.2.sel (.c1 s)) (fun a => Family.backed L.seen (.head a))
    evidence (Family.chain L o) B.acPayload.bid hspent
  · have he := mem_chain_same_bid r w i o hfull.1 hB hbid
    have hc : C = B := congrArg Prod.fst he
    exact henv (hc ▸ hfull.2)
  · obtain ⟨hC, _, _, _, e, _, _, hq⟩ := hempty
    have he : C = B := congrArg Prod.fst (mem_chain_same_bid r w i o hC hB hbid)
    subst C
    exact (hcount e.votes).not_ge hq

open Classical in
/-- A carrier can only use signatures disclosed in the run, regardless of which node
reads the ledger or when it reads. -/
theorem exactSigners_le_eventualKeys {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} (r : (epbsSystem ep V).Run) (w : V) (i : Nat)
    (B : Beacon (Fintype.card V)) (votes : Finset (HeadVote (Fintype.card V))) :
    exactSigners B (r.2.sel (.c1 B.slot)) (fun a => Family.backed (Reads.atCut r w i).seen
      (.head a)) votes ⊆ eventualKeys ep r B := by
  intro k hk
  obtain ⟨hseat, a, _, hseen, hkey, hslot, hroot⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨hseat, a, hslot, hroot, hkey, Family.seen_disclosed r w i hseen⟩

/-- Once an eventual certificate is below payment, a debit can only come from a
binding envelope disclosed in the run. -/
theorem not_paidOn_of_no_full_envelope {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {B : Beacon (Fintype.card V)}
    {w : V} {u : Time} {o : Output}
    (hpayment : (eventualKeys ep r B).card < paymentCount (r.2.sel (.c1 B.slot)).card)
    (henv : ¬ ∃ P, P.Binds B id ∧ Disclosed ep r (.envelope P)) : ¬ PaidOn ep r w u o B := by
  refine not_paidOn_of_no_settlement ?_ ?_
  · rintro ⟨P, hP, hbind⟩
    exact henv ⟨P, hbind, Family.held_envelope_disclosed r w _ hP⟩
  · intro votes
    exact (Finset.card_le_card (exactSigners_le_eventualKeys r w _ B votes)).trans_lt hpayment

/-- The remaining cutoff coverage bound suffices for both settlement routes. -/
theorem waiting_no_release_no_charge_of_cutoff {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} (hcutoff : ∀ (r : (epbsSystem ep V).Run), (epbsSystem ep V).Valid r →
      ¬ (epbsSystem ep V).Excuse r → ∀ B, WireProposal ep r B → Waiting ep r B →
      let cutoff := 4 * r.1.ΔAC * B.slot + r.1.ΔAC + min r.1.ΔAC (ep.builderDelay : Time)
      let v := r.2.key B.acPayload.bid.builder
      let n := (r.2.sel (.c1 B.slot)).card
      0 < n → (∀ i < r.2.events.length, ∀ q ∈ Reads.releaseChecksAt r v i,
        q.time ≤ cutoff → q.slot = B.slot → q.root = B.root → q.signers.card < releaseCount n) →
      (heldHeads ep r v cutoff B).card < releaseCount n) :
    WaitingNoReleaseNoCharge ep (V := V) := by
  intro r hv hnc B hB Δ deadline cutoff v n f hwaiting herase hf hingress hcheck
  have hbelow := hcutoff r hv hnc B hB hwaiting (by omega) hcheck
  obtain ⟨hevent, hpay⟩ := eventual_keys_below_payment herase hingress hf hbelow
  have henv := no_disclosed_envelope_of_no_release_check hv hnc hB hwaiting hcheck
  exact ⟨henv, hevent, hpay, fun _ _ _ _ =>
    not_paidOn_of_no_full_envelope (hevent.trans_lt hpay) henv⟩

/-- Without a qualifying check, a waiting builder cannot settle by either route. -/
theorem waiting_no_release_no_charge {V : Type} [Fintype V] [DecidableEq V]
    (ep : EpbsParams) : WaitingNoReleaseNoCharge ep (V := V) :=
  waiting_no_release_no_charge_of_cutoff fun r hv hnc _ hB hw =>
    Family.heldHeads_below_release r hv hnc hB hw

end Consensus.EpbsGoldilocks

end
