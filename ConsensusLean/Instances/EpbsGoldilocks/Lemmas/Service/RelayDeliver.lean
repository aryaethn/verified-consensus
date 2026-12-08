module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.NetDeliver
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OwnCarriedRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WrapRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnBlock
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.FG.Delivery
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Linarith

public section

/-! # Relay row from a delivery start

The block row of `NetService` (`served_ancestor`, `netService_block`) with the regime replaced by
two delivery facts about one reader `y` and one start `a`: every honest non-attestation release at
a time in `[0, a]` is held by `y` at `a + Δ − 1` with no wake after the receipt, and every honest
send or admission of an envelope by `a` reaches a message call of `y` by `a + Δ − 1`. The reader
is awake on `[a, a + Δ]`. Both facts hold under any `Delivers` deadline `max a g + Δ − 1` for
`a ≥ g` (synchrony is `g = 0`), so the row serves the Sleepy, pre-stop and post-stop regimes. -/

namespace Consensus.EpbsGoldilocks

open Family Wire Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

section Relay

variable {r : (epbsSystem ep V).Run}

open Family Model in
/-- **The envelope reaches the reader by `a + Δ − 1`.** A message call of `y` on an envelope
stores it (or finds it stored), with a stamp at most the call's time. -/
theorem envelope_stored_of_call (hv : (epbsSystem ep V).Valid r) {x : V} {i : Nat}
    {P : Envelope (Fintype.card V)} (hs : SendOrAdmitAt r x i (.envelope P))
    {y : V} {k' : Nat} (hcall : MsgCallAt r y k' (.envelope P)) :
    ∃ u ≤ evtTime r k', (P, u) ∈ (Reads.atCut r y r.2.events.length).node.ac.envelopes := by
  obtain ⟨ℓ, ⟨hk'l, e, he, hecut⟩, hℓ⟩ := hcall
  have hE : EnvEntry P e := envEntry_iff.mpr ⟨ℓ, hecut, hℓ⟩
  obtain ⟨t, hev⟩ := sends_iff.mp (sends_of_entry he (fun h => h.env P hE))
  have ht0 : 0 ≤ t := by
    rcases hev with hev | ⟨o, hev⟩ <;>
      exact (hv.in_horizon _ (List.mem_of_getElem? hev)).1
  obtain ⟨u, hu⟩ := ((HeadFrame.event y ht0 hev).ehit P e he hE).resolve_right
    (envelope_root_ne_of_sendOrAdmit hv hs)
  have hm := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  obtain ⟨i₀, hi₀, hcut, -⟩ := envelope_receipt_cut r.2 hv y (by omega) hu
  have hu' : u ≤ evtTime r k' := by
    have hcut' : r.2.cutTime i₀ = u := hcut
    rw [← hcut']
    have hk1 : k' + 1 ≤ r.2.events.length := by omega
    exact hm.cutTime_mono i₀ (k' + 1) hi₀ hk1
  exact ⟨u, hu', envelope_mono r.2 hv y (by omega) le_rfl hu⟩

/-- **Reader sample before `a + Δ`.** The acceptor of a child binding its parent `C` FULL holds a
binding envelope, sent or admitted by the acceptance; the reader stores it by `a + Δ − 1`, and
`ServiceR`'s reader clause at `t = w = a` (the reader awake on `[a, a + Δ]`) gives a cut before
`a + Δ` with the envelope and a sample of `C`'s payload. -/
theorem reader_sample_before_from (hv : (epbsSystem ep V).Valid r)
    {avail : PayloadId → Time → Prop} (hadm : Relayed r avail) {y : V} {a : Time}
    (henv : ∀ x' i' P, r.2.point.HonestAt x' (evtTime r i') →
      SendOrAdmitAt r x' i' (.envelope P) → evtTime r i' ≤ a →
      ∃ k', MsgCallAt r y k' (.envelope P) ∧ evtTime r k' ≤ a + r.1.ΔAC - 1)
    (hawake : r.2.point.AwakeOnClosed y a (a + r.1.ΔAC))
    (hhon : r.2.point.HonestAt y (a + r.1.ΔAC)) (hH : a + r.1.ΔAC ≤ r.2.horizon)
    {x : V} {i : Nat} {D C : Beacon (Fintype.card V)} {ρ : Nat}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hA : AcceptAt r x i D) (hia : evtTime r i ≤ a)
    (hp : D.parent = some ρ)
    (hC : (Reads.atCut r x (i + 1)).node.fg.blocks ρ = some C)
    (hf : D.acPayload.parentPayload = some C.acPayload.bid.digest) :
    ∃ P : Envelope (Fintype.card V), P.Binds C id ∧ ∃ i' ≤ r.2.events.length,
      r.2.cutTime i' < a + r.1.ΔAC ∧
      (∃ u, (P, u) ∈ (Reads.atCut r y i').node.ac.envelopes) ∧
      ∃ receipt ≤ r.2.cutTime i',
        (payloadId C, receipt) ∈ Reads.samples (Reads.atCut r y i').node.ac := by
  classical
  have hτ0 := evtTime_nonneg hv i
  have hil : i < r.2.events.length := hA.1
  -- the envelope at the reader by `a + Δ − 1`
  obtain ⟨P, hP, hb, ts, hts⟩ := full_parent_ready_of_accept hv hA hp hC hf
  obtain ⟨i', hi', hs⟩ := Family.envelope_admitted hv x hP
  have hle : evtTime r i' ≤ evtTime r i := evtTime_mono hv (by omega) hil
  obtain ⟨k', hcall, hk'⟩ := henv x i' P (honestAt_of_le hle hx) hs (hle.trans hia)
  obtain ⟨u, hu, hfin⟩ := envelope_stored_of_call hv hs hcall
  -- availability of `C`'s payload at `a`
  have hsamp : (payloadId C, ts) ∈ Reads.samples (Reads.atCut r x (i + 1)).node.ac := by
    rw [payloadId_of_binds hb, envelopePayload_eq]
    exact hts
  have hav := hadm.2 x (i + 1) hil hx _ _ hsamp
  have hts_le : ts ≤ evtTime r i := sample_time_le_cut r.2 hv x hil hsamp
  have hah : a ≤ r.2.horizon := by linarith [r.1.ΔAC_pos]
  have hava : avail (payloadId C) a := hadm.1.1 _ _ _ hav (hts_le.trans hia) hah
  -- the first receipt of `P` in the final-cut envelope list
  let S : Finset Time :=
    (((Reads.atCut r y r.2.events.length).node.ac.envelopes.filter (·.1 = P)).map Prod.snd).toFinset
  have huS : u ∈ S := by
    simp only [S, List.mem_toFinset, List.mem_map, List.mem_filter]
    exact ⟨(P, u), ⟨hfin, by simp⟩, rfl⟩
  have hne : S.Nonempty := ⟨u, huS⟩
  set e₀ := S.min' hne with he₀
  have he₀S : e₀ ∈ S := S.min'_mem hne
  have hheld : (P, e₀) ∈ (Reads.atCut r y r.2.events.length).node.ac.envelopes := by
    simp only [S, List.mem_toFinset, List.mem_map, List.mem_filter] at he₀S
    obtain ⟨⟨P'', e⟩, ⟨hx', hP''⟩, rfl⟩ := he₀S
    simp only [decide_eq_true_eq] at hP''
    subst hP''
    exact hx'
  have hfirst : ∀ τ, (P, τ) ∈ (Reads.atCut r y r.2.events.length).node.ac.envelopes → e₀ ≤ τ := by
    intro τ hτ
    apply S.min'_le
    simp only [S, List.mem_toFinset, List.mem_map, List.mem_filter]
    exact ⟨(P, τ), ⟨hτ, by simp⟩, rfl⟩
  have he₀u : e₀ ≤ u := S.min'_le u huS
  have hpt : max a a = a := max_self a
  have ha0 : 0 ≤ a := hτ0.trans hia
  obtain ⟨i'', hi'', -, hlt, henv', receipt, hrec, hs'⟩ :=
    sample_before_of_service hadm.1 hb hava ha0 hheld hfirst
      (by rw [hpt]; linarith) (by rw [hpt]; exact hH) (by rw [hpt]; exact hhon)
      (by rw [hpt]; exact hawake)
  rw [hpt] at hlt
  exact ⟨P, hb, i'', hi'', hlt, ⟨e₀, henv'⟩, receipt, hrec, hs'⟩

/-- **Every ancestor of an honest acceptance by `a` is in the reader's tree at an event at or
after `a + Δ` that follows every event before `a + Δ`.** Strong induction on the slot of an
ancestor `C` of `B` in the acceptor's tree, as `served_ancestor`; a restart between the receipt and
`m` would be a wake before `a + Δ`, after the receipt. -/
theorem served_ancestor_from (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {avail : PayloadId → Time → Prop} (hadm : Relayed r avail)
    (hnw : NewWrapperReleased r) (hop : OwnPartsNow r) (hsn : SeenNotFuture r)
    {y : V} {a : Time}
    (hheld : ∀ x' (O : (Model.protoOf (epbsFamily ep) r.1).Object) τ', r.2.releases x' O τ' →
      r.2.point.HonestAt x' τ' → ¬ (Model.protoOf (epbsFamily ep) r.1).isFGAtt O → 0 ≤ τ' →
      τ' ≤ a → CommLog.Held r.2.point r.2.log y O (a + r.1.ΔAC - 1))
    (henv : ∀ x' i' P, r.2.point.HonestAt x' (evtTime r i') →
      SendOrAdmitAt r x' i' (.envelope P) → evtTime r i' ≤ a →
      ∃ k', MsgCallAt r y k' (.envelope P) ∧ evtTime r k' ≤ a + r.1.ΔAC - 1)
    (hawake : r.2.point.AwakeOnClosed y a (a + r.1.ΔAC))
    {x : V} {i : Nat} (hx : r.2.point.HonestAt x (evtTime r i)) (hil : i < r.2.events.length)
    (hia : evtTime r i ≤ a) {B : Beacon (Fintype.card V)}
    {j : Nat} (hy : r.2.point.HonestAt y (evtTime r j)) (hjl : j < r.2.events.length)
    (hd : a + r.1.ΔAC ≤ evtTime r j)
    (hFB : Anc (FGProjection.RunCuts.HeldBlocks r) (Reads.atCut r y j).node.fg.F B)
    {m : Nat} (hmj : m ≤ j) (hm : a + r.1.ΔAC ≤ evtTime r m)
    (hfirst : ∀ k < m, evtTime r k < a + r.1.ΔAC) :
    ∀ s (C : Beacon (Fintype.card V)), C.slot = s → C ∈ (Reads.atCut r x (i + 1)).node.fg.tree →
      Anc (FGProjection.RunCuts.HeldBlocks r) C B → C ∈ (Reads.atCut r y m).node.fg.tree := by
  classical
  have hU := FGProjection.RunCuts.held_coherent r hv hnc
    (S := FGProjection.RunCuts.HeldBlocks r) (fun _ h => h)
  have held : ∀ {w k} {X : Beacon (Fintype.card V)}, X ∈ (Reads.atCut r w k).node.fg.tree →
      X ∈ FGProjection.RunCuts.HeldBlocks r :=
    fun h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨_, _, h⟩
  have hml : m < r.2.events.length := by omega
  have hjh : evtTime r j ≤ r.2.horizon :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon (j+1) hjl
  have hyD : r.2.point.HonestAt y (a + r.1.ΔAC) := honestAt_of_le hd hy
  have hΔ := r.1.ΔAC_pos
  -- an event before `a + Δ` is before `m`
  have before_m : ∀ {k}, k < r.2.events.length → evtTime r k < a + r.1.ΔAC → k < m := by
    intro k hk hlt
    by_contra hkm
    have := evtTime_mono hv (Nat.le_of_not_lt hkm) hk
    linarith
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro C hCs hCx hCB
  -- genesis is in every tree
  rcases tree_first x hCx with hC0 | ⟨iC, hiC, hn1, hn2⟩
  · have hb0 : (Reads.atCut r y 0).node.fg.blocks C.root = some C := hC0
    exact fg_blocks_mono hv y (Nat.zero_le m) hb0
  obtain ⟨hAC, -⟩ := new_block hv x hn1 hn2
  have hiCl : iC < r.2.events.length := hAC.1
  have hτC : evtTime r iC ≤ evtTime r i := evtTime_mono hv (by omega) hil
  have hxC : r.2.point.HonestAt x (evtTime r iC) := honestAt_of_le hτC hx
  have hτC0 := evtTime_nonneg hv iC
  have hCt : C ∈ (Reads.atCut r x (iC + 1)).node.fg.tree := accept_tree hv hAC
  -- publication of the acceptor's wrapper
  obtain ⟨O, hO, hs, hnf, hsig, o, ho, hio⟩ := acceptance_publication hv hnw hxC hAC
  obtain ⟨it, key, sl, hmsgo, hauth, hchk, hbeacon⟩ := (CallLog.itemOf_iff _ _ _).mp hio
  -- the parent, consistent with `C`
  obtain ⟨P, hPb, hcons⟩ := (treeConsistent_iff _).mp (treeConsistent_atCut r x (iC + 1))
    C.root C hCt _ (show C.parent = some (parentRoot ep.genesisRoot it.parent) by
      rw [← hbeacon]; rfl)
  have hPr : P.root = parentRoot ep.genesisRoot it.parent :=
    Goldilocks.Store.Reachable.blocks_root (reachable_atCut x (iC + 1)) hPb
  have hPt : P ∈ (Reads.atCut r x (iC + 1)).node.fg.tree := by
    change (Reads.atCut r x (iC + 1)).node.fg.blocks P.root = some P
    rw [hPr]; exact hPb
  have hpar : C.parent = some P.root := by rw [hPr, ← hbeacon]; rfl
  have hPC : P.slot < C.slot := hU.2 P (held hPt) C (held hCt) hpar
  have hPB : Anc (FGProjection.RunCuts.HeldBlocks r) P B :=
    Relation.ReflTransGen.head ⟨held hPt, held hCt, hpar⟩ hCB
  have hPy : P ∈ (Reads.atCut r y m).node.fg.tree :=
    ih P.slot (hCs ▸ hPC) P rfl (held_atCut_mono x (by omega) hPt) hPB
  -- the reader holds the wrapper by `a + Δ − 1`, with no wake after the receipt
  obtain ⟨t', ht', hsr, hwake⟩ :=
    hheld x O _ ⟨iC, hs, hO⟩ hxC hnf hτC0 (hτC.trans hia)
  rcases hsr with ⟨k, hsk, hOk⟩ | ⟨k0, hek⟩
  · -- the reader released it itself: it is the acceptor
    have hyx : y = x := by
      rcases release_signer hsk hOk with h | h <;> rw [hsig] at h
      · cases h
      · exact (r.2.key.symm.injective (Option.some.inj h)).symm
    subst hyx
    have hiCm : iC < m := before_m hiCl (by linarith)
    exact held_atCut_mono y (by omega) hCt
  have hk0t : evtTime r k0 = t' := evtTime_of_getElem hek
  have hk0l : k0 < r.2.events.length := (List.getElem?_eq_some_iff.mp hek).1
  have hk0m : k0 < m := before_m hk0l (by rw [hk0t]; linarith)
  -- the item is tracked from the receipt to `m`
  have hnfut := not_futureSlot_of_released hv hop hsn hxC hs hO hsig (Or.inl ho) hek
  have hslot : it.slot ≤ (params (Reads.atCut r y k0)).slot t' := by
    by_contra hlt
    exact hnfut (Or.inr (Or.inr ⟨it, hmsgo, Nat.lt_of_not_le hlt⟩))
  have hT0 := tracked_of_deliver hv hek hmsgo
    (Model.Obj.Contains.step ho (Model.Obj.Contains.refl o)) hslot
  have hnr : ∀ l, k0 + 1 ≤ l → l < m → ∀ t, r.2.events[l]? ≠ some (.restart y t) := by
    intro l h1 h2 t hl
    have hll : l < r.2.events.length := (List.getElem?_eq_some_iff.mp hl).1
    have hkey := List.pairwise_iff_getElem.mp hv.sorted k0 l hk0l hll (by omega)
    rw [(List.getElem?_eq_some_iff.mp hek).2, (List.getElem?_eq_some_iff.mp hl).2] at hkey
    have htt : t' < t := by
      rcases hkey with h | ⟨-, h⟩
      · exact h
      · simp [Model.Event.phase] at h
    have hmem : Model.Event.restart y t ∈ r.2.events := List.mem_of_getElem? hl
    have hwk := (hv.restart_at_wake y t hmem).2
    have htl : evtTime r l = t := evtTime_of_getElem hl
    have := hfirst l h2
    refine hwake t htt ?_ hwk
    rw [← htl]; unfold Time at *; omega
  have hTm := tracked_persist hv y hmsgo (by omega) hT0 hnr
  -- the parent is stored at the reader at `m`, with its payload ready if bound FULL
  have hPm : (Reads.atCut r y m).node.fg.blocks (parentRoot ep.genesisRoot it.parent) = some P :=
    hPr ▸ hPy
  have hpp : C.acPayload.parentPayload = it.header.parentPayload := by rw [← hbeacon]; rfl
  have hready : it.header.parentPayload = some P.acPayload.bid.digest →
      ReadyPayload P (Reads.atCut r y m).node.ac.holds (Reads.atCut r y m).node.ac.sampled
        id := by
    intro hf
    obtain ⟨Q, hb, i', hi'l, hlt, ⟨u, hu⟩, receipt, -, hsm⟩ :=
      reader_sample_before_from hv hadm henv hawake hyD (hd.trans hjh) hxC hAC
        (hτC.trans hia) hpar (hPr ▸ hPb) (hpp.trans hf)
    have hi'm : i' ≤ m := by
      by_contra hn
      have h1 : r.2.cutTime (m + 1) ≤ r.2.cutTime i' :=
        ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
        (m + 1) i' (by omega) hi'l
      have h2 : r.2.cutTime (m + 1) = evtTime r m := rfl
      linarith
    refine ⟨Q, ⟨u, envelope_mono r.2 hv y hi'm hml.le hu⟩, hb, receipt, ?_⟩
    have := samples_mono r.2 y hi'm hsm
    rw [payloadId_of_binds hb, envelopePayload_eq] at this
    exact this
  have hseen := seen_of_tracked_ready hv y m hmsgo hTm hPm
    (by rw [← hbeacon] at hPC; exact hPC) hready
  -- the event that first saw the item logged a block call on `C`, or found it stored
  have h0 : o ∉ (Reads.atCut r y 0).seen := by
    have : (Reads.atCut r y 0).seen = [] := rfl
    rw [this]; exact List.not_mem_nil
  obtain ⟨l, hlm, hl0, hl1⟩ := exists_first_step (P := fun k => o ∈ (Reads.atCut r y k).seen) h0
    hseen
  have hparent : ∀ P', (Reads.atCut r y (l + 1)).node.fg.blocks
      (parentRoot ep.genesisRoot it.parent) = some P' →
      it.header.parentPayload = none ∨
        it.header.parentPayload = some P'.acPayload.bid.digest := by
    intro P' hP'
    have hP'r := Goldilocks.Store.Reachable.blocks_root (reachable_atCut y (l + 1)) hP'
    have hP't : P' ∈ (Reads.atCut r y (l + 1)).node.fg.tree := by
      change (Reads.atCut r y (l + 1)).node.fg.blocks P'.root = some P'
      rw [hP'r]; exact hP'
    obtain rfl : P' = P := hU.1 (held hP't) (held hPt) (hP'r.trans hPr.symm)
    rw [← hpp]
    exact (consistentWith_iff (p := Model.pubOf r.1) C P').mp hcons
  have hlog := ((CallLog.itemLogged_iff _ _ _ _).mp (eventLog_itemLogged r y l)).2 o hl1 hl0
    it key sl hmsgo hauth hchk hparent
  rw [hbeacon] at hlog
  have hCl : C ∈ (Reads.atCut r y (l + 1)).node.fg.tree := by
    rcases hlog with ⟨X, hX⟩ | ⟨e, he, acc, hce⟩
    · have hXr := Goldilocks.Store.Reachable.blocks_root (reachable_atCut y (l + 1)) hX
      have hXt : X ∈ (Reads.atCut r y (l + 1)).node.fg.tree := by
        change (Reads.atCut r y (l + 1)).node.fg.blocks X.root = some X
        rw [hXr]; exact hX
      obtain rfl : X = C := hU.1 (held hXt) (held hCt) hXr
      exact hXt
    · obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp he
      obtain ⟨-, e₀, he₀, hc₀⟩ := hAC
      obtain ⟨p₀, hp₀⟩ := List.mem_iff_getElem?.mp he₀
      exact tree_of_logged_call hv hnc hp₀ hc₀ hp hce (by omega) hCB hFB
  exact held_atCut_mono y (by omega) hCl

/-- A deadline is at least its start plus the delay. -/
theorem le_deadline (y : V) (k : Nat) (τ δ : Time) : τ + δ ≤ deadline r y k τ δ := by
  unfold deadline
  cases lastRestart r y k with
  | none => exact le_rfl
  | some w => simp only [Option.elim_some]; linarith [le_max_left τ w]

/-- **A restart at or before a cut bounds the cut's deadline from below.** -/
theorem restart_le_deadline (hv : (epbsSystem ep V).Valid r) {y : V} {k j : Nat}
    (hR : RestartAt r y k) (hkj : k ≤ j) (τ δ : Time) :
    evtTime r k + δ ≤ deadline r y j τ δ := by
  classical
  have hl : lastRestart r y k = some (evtTime r k) := by
    unfold lastRestart
    rw [List.range_succ, List.filter_append]
    simp [hR]
  have h1 : evtTime r k + δ ≤ deadline r y k τ δ := by
    unfold deadline; rw [hl]; simp only [Option.elim_some]
    linarith [le_max_right τ (evtTime r k)]
  exact h1.trans (deadline_mono hv hkj τ δ)

/-- **A call cut whose deadline has passed is a tick or delivery of the node**: a restart event's
deadline is after the restart. -/
theorem reader_event_of_deadline (hv : (epbsSystem ep V).Valid r) {y : V} {k : Nat} {τ : Time}
    (hne : eventLog r y k ≠ []) (hd : deadline r y k τ r.1.ΔAC ≤ evtTime r k) :
    ∃ t, r.2.events[k]? = some (.tick y t) ∨ ∃ o, r.2.events[k]? = some (.deliver y o t) := by
  cases hev : r.2.events[k]? with
  | none => simp [eventLog, hev] at hne
  | some ev =>
    cases ev with
    | tick v t =>
      by_cases h : y = v
      · subst h; exact ⟨t, Or.inl rfl⟩
      · simp [eventLog, hev, h] at hne
    | deliver v o t =>
      by_cases h : y = v
      · subst h; exact ⟨t, Or.inr ⟨o, rfl⟩⟩
      · simp [eventLog, hev, h] at hne
    | restart v t =>
      by_cases h : y = v
      · subst h
        exfalso
        have := restart_le_deadline hv (atCut_succ_restart y hev).2.1 le_rfl τ r.1.ΔAC
        linarith [r.1.ΔAC_pos]
      · simp [eventLog, hev, h] at hne

/-- Honest envelope sends and admissions by a start `a ≥ g` reach a message call of every reader
awake on `[a, a + Δ]` by `a + Δ − 1`, for deadlines up to `cut`. Supplied by the message row of a
`Delivers` deadline `max a g + Δ − 1`. -/
def EnvelopeCalls (r : (epbsSystem ep V).Run) (g cut : Time) : Prop :=
  ∀ x i P y a, r.2.point.HonestAt x (evtTime r i) → SendOrAdmitAt r x i (.envelope P) →
    evtTime r i ≤ a → g ≤ a → a + r.1.ΔAC - 1 ≤ cut → a + r.1.ΔAC ≤ r.2.horizon →
    r.2.point.HonestAt y (a + r.1.ΔAC) → r.2.point.AwakeOnClosed y a (a + r.1.ΔAC) →
    ∃ k, MsgCallAt r y k (.envelope P) ∧ evtTime r k ≤ a + r.1.ΔAC - 1

theorem envelopeCalls_iff (r : (epbsSystem ep V).Run) (g cut : Time) : EnvelopeCalls r g cut ↔
    ∀ x i P y a, r.2.point.HonestAt x (evtTime r i) → SendOrAdmitAt r x i (.envelope P) →
      evtTime r i ≤ a → g ≤ a → a + r.1.ΔAC - 1 ≤ cut → a + r.1.ΔAC ≤ r.2.horizon →
      r.2.point.HonestAt y (a + r.1.ΔAC) → r.2.point.AwakeOnClosed y a (a + r.1.ΔAC) →
      ∃ k, MsgCallAt r y k (.envelope P) ∧ evtTime r k ≤ a + r.1.ΔAC - 1 := Iff.rfl

/-- `EnvelopeCalls` from a `Delivers` deadline that is `a + Δ − 1` for starts `a ≥ g`
(`msgCall_of_delivers`). -/
theorem envelopeCalls_of_delivers (hv : (epbsSystem ep V).Valid r) {g cut : Time}
    {dl dlF : Time → Time} (hdel : r.2.log.Delivers r.2.point dl dlF cut)
    (hdl : ∀ a, g ≤ a → dl a = a + r.1.ΔAC - 1) : EnvelopeCalls r g cut := by
  intro x i P y a hx hs hia hga hcut hhor hy hawake
  have hΔ : (1 : Time) ≤ r.1.ΔAC := r.1.ΔAC_pos
  have h := hdl a hga
  exact h ▸ msgCall_of_delivers hv hdel hx hs hia (by rw [h]; linarith) (by rw [h]; exact hcut)
    (by rw [h]; exact (show a + r.1.ΔAC - 1 ≤ r.2.horizon by linarith))
    (by rw [h]; exact honestAt_of_le (by linarith) hy)
    (by rw [h]; exact fun v h1 h2 => hawake v h1 (by linarith))

/-- **An honest acceptance is in the reader's tree by its deadline.** At a call cut `k` of `y`
whose deadline `D = max eff w + Δ` (`w` the last restart) has passed, `B` above the reader's
finalized block is in the tree at an event `m ≤ k` after every event before `D`. The reader has
been awake since `max eff w` (`awake_since_of_sends`), so the delivery facts of
`served_ancestor_from` hold at the start `D − Δ`. -/
theorem tree_by_deadline (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {avail : PayloadId → Time → Prop} (hadm : Relayed r avail) {g cut : Time}
    {dl dlF : Time → Time} (hdel : r.2.log.Delivers r.2.point dl dlF cut)
    (hdl : ∀ a, g ≤ a → dl a = a + r.1.ΔAC - 1) (henv : EnvelopeCalls r g cut)
    {x : V} {i : Nat} {B : Beacon (Fintype.card V)} (hx : r.2.point.HonestAt x (evtTime r i))
    (hA : AcceptAt r x i B) {eff : Time} (hie : evtTime r i ≤ eff) (hge : g ≤ eff)
    {y : V} {k : Nat} (hy : r.2.point.HonestAt y (evtTime r k)) (hne : eventLog r y k ≠ [])
    (hdk : deadline r y k eff r.1.ΔAC ≤ evtTime r k)
    (hcut : deadline r y k eff r.1.ΔAC - 1 ≤ cut)
    (hFB : Anc (FGProjection.RunCuts.HeldBlocks r) (Reads.atCut r y k).node.fg.F B) :
    ∃ m ≤ k, B ∈ (Reads.atCut r y m).node.fg.tree ∧
      ∀ k' < m, evtTime r k' < deadline r y k eff r.1.ΔAC := by
  classical
  obtain ⟨t, hev⟩ := reader_event_of_deadline hv hne hdk
  have hkl : k < r.2.events.length := by
    rcases hev with h | ⟨o, h⟩ <;> exact (List.getElem?_eq_some_iff.mp h).1
  have hkt : evtTime r k = t := by
    rcases hev with h | ⟨o, h⟩ <;> exact evtTime_of_getElem h
  have hil : i < r.2.events.length := hA.1
  have hτ0 := evtTime_nonneg hv i
  have hkh : evtTime r k ≤ r.2.horizon :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon (k+1) hkl
  set a := deadline r y k eff r.1.ΔAC - r.1.ΔAC with ha
  have hD : deadline r y k eff r.1.ΔAC = a + r.1.ΔAC := (sub_add_cancel _ _).symm
  have hea : eff ≤ a := by have := le_deadline (r := r) y k eff r.1.ΔAC; linarith
  have ha0 : 0 ≤ a := hτ0.trans (hie.trans hea)
  have hga : g ≤ a := hge.trans hea
  rw [hD] at hdk hcut ⊢
  have hawk : r.2.point.AwakeOnClosed y a t := (awake_since_of_sends hv hev ha0
    (fun k' hk' u hu => by
      have := restart_le_deadline hv (atCut_succ_restart y hu).2.1 hk'.le eff r.1.ΔAC
      rw [hD, evtTime_of_getElem hu] at this
      simp only [Model.Event.time] at this
      linarith)).2
  have hawake : r.2.point.AwakeOnClosed y a (a + r.1.ΔAC) :=
    fun v h1 h2 => hawk v h1 (h2.trans (hkt ▸ hdk))
  have hyD : r.2.point.HonestAt y (a + r.1.ΔAC) := honestAt_of_le hdk hy
  have hheld : ∀ x' (O : (Model.protoOf (epbsFamily ep) r.1).Object) τ', r.2.releases x' O τ' →
      r.2.point.HonestAt x' τ' → ¬ (Model.protoOf (epbsFamily ep) r.1).isFGAtt O → 0 ≤ τ' →
      τ' ≤ a → CommLog.Held r.2.point r.2.log y O (a + r.1.ΔAC - 1) := by
    intro x' O τ' hs hx' hnf _ hτ'
    have h := hdel.msgs x' O τ' hs hx' hnf y a hτ' (by rw [hdl a hga]; exact hcut)
      (by rw [hdl a hga]; exact (show a + r.1.ΔAC - 1 ≤ r.2.horizon by linarith))
      (by rw [hdl a hga]; exact honestAt_of_le (by linarith) hyD)
      (by rw [hdl a hga]; exact fun v h1 h2 => hawake v h1 (by linarith))
    rwa [hdl a hga] at h
  have henv' : ∀ x' i' P, r.2.point.HonestAt x' (evtTime r i') →
      SendOrAdmitAt r x' i' (.envelope P) → evtTime r i' ≤ a →
      ∃ k', MsgCallAt r y k' (.envelope P) ∧ evtTime r k' ≤ a + r.1.ΔAC - 1 :=
    fun x' i' P hx' hs hia => (envelopeCalls_iff r g cut).mp henv x' i' P y a hx' hs hia hga
      hcut (hdk.trans hkh) hyD hawake
  have hex : ∃ k', a + r.1.ΔAC ≤ evtTime r k' := ⟨k, hdk⟩
  let m := Nat.find hex
  have hm : a + r.1.ΔAC ≤ evtTime r m := Nat.find_spec hex
  have hmk : m ≤ k := Nat.find_min' hex hdk
  have hfirst : ∀ k' < m, evtTime r k' < a + r.1.ΔAC := fun k' hk' =>
    not_le.mp (Nat.find_min hex hk')
  have hnw : NewWrapperReleased r := (newWrapperReleased_iff r).mpr (new_wrapper_released hv)
  have hop : OwnPartsNow r := (ownPartsNow_iff r).mpr (Family.released_signed_parts_now hv)
  have hsn : SeenNotFuture r := (seenNotFuture_iff r).mpr (Family.seen_not_future hv)
  refine ⟨m, hmk, ?_, hfirst⟩
  exact served_ancestor_from hv hnc hadm hnw hop hsn hheld henv' hawake hx hil
    (hie.trans hea) hy hkl hdk hFB hmk hm hfirst B.slot B rfl (accept_tree hv hA) .refl

/-- **Relay row from a `Delivers` deadline `a + Δ − 1` for starts `a ≥ g`.** An honest
acceptance of `B` at `τ`, a start `eff ≥ max τ g`, and a reader call `(j, q)` at or after its
deadline with `B` above the call's finalized block: `B` was accepted at an earlier entry before
that entry's deadline. The first acceptance `k₀` is before `j` (`tree_by_deadline` at `j`); were
it at or after its own deadline, `tree_by_deadline` at `k₀` would put `B` in the tree before
`k₀`. -/
theorem acceptedBy_of_delivers (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {avail : PayloadId → Time → Prop} (hadm : Relayed r avail) {g cut : Time}
    {dl dlF : Time → Time} (hdel : r.2.log.Delivers r.2.point dl dlF cut)
    (hdl : ∀ a, g ≤ a → dl a = a + r.1.ΔAC - 1) (henv : EnvelopeCalls r g cut)
    {x : V} {i : Nat} {B : Beacon (Fintype.card V)} (hx : r.2.point.HonestAt x (evtTime r i))
    (hA : AcceptAt r x i B) {eff : Time} (hie : evtTime r i ≤ eff) (hge : g ≤ eff)
    {y : V} {j q : Nat} (hy : r.2.point.HonestAt y (evtTime r j))
    (hq : q < (eventLog r y j).length)
    (hdj : deadline r y j eff r.1.ΔAC ≤ evtTime r j)
    (hcut : deadline r y j eff r.1.ΔAC - 1 ≤ cut)
    (hanc : Anc (HonestBlocks r) (fgBeforeCall r y j q).F B) :
    AcceptedBy r y j q eff B := by
  classical
  have held : ∀ {w k} {X : Beacon (Fintype.card V)}, X ∈ (Reads.atCut r w k).node.fg.tree →
      X ∈ FGProjection.RunCuts.HeldBlocks r :=
    fun h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨_, _, h⟩
  have hne : eventLog r y j ≠ [] := List.ne_nil_of_length_pos (by omega)
  -- the reader's pre-event finalized block is below the call's
  have hFBq : Anc (FGProjection.RunCuts.HeldBlocks r) (fgBeforeCall r y j q).F B :=
    Anc.mono (fun X (hX : X ∈ HonestBlocks r) => by
      obtain ⟨w, k, _, _, _, _, _, hX⟩ := hX
      exact FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, k, hX⟩) hanc
  have h0 : fgBeforeCall r y j 0 = (Reads.atCut r y j).node.fg := by simp [fgBeforeCall]
  have hmono := fgBeforeCall_mono (r := r) y j (Nat.zero_le q)
  rw [h0] at hmono
  have hbd := fgBeforeCall_tree_bounds (r := r) y j q
  have hFBj : Anc (FGProjection.RunCuts.HeldBlocks r) (Reads.atCut r y j).node.fg.F B :=
    (Anc.mono (fun _ h => held (hbd.2 h)) hmono.2).trans hFBq
  obtain ⟨m, hmj, hBm, -⟩ := tree_by_deadline hv hnc hadm hdel hdl henv hx hA hie hge hy hne
    hdj hcut hFBj
  rcases tree_first y hBm with hB0 | ⟨k₀, hk₀m, h1, h2⟩
  · exfalso
    have hb0 : (Reads.atCut r x 0).node.fg.blocks B.root = some B := hB0
    exact acceptAt_root_new hA B (fg_blocks_mono hv x (Nat.zero_le i) hb0)
  have hA₀ : AcceptAt r y k₀ B := (new_block hv y h1 h2).1
  have hk₀j : k₀ < j := by omega
  have htime : evtTime r k₀ < deadline r y k₀ eff r.1.ΔAC := by
    by_contra hlate
    have hk₀l : k₀ < r.2.events.length := hA₀.1
    have hjl : j < r.2.events.length := by
      by_contra hn
      exact hne (by simp [eventLog, List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hn)])
    obtain ⟨-, e₀, he₀, -⟩ := hA₀
    have hFk : Anc (FGProjection.RunCuts.HeldBlocks r) (Reads.atCut r y k₀).node.fg.F B := by
      have hF := fgBeforeCall_F_anc (r := r) y 0 hk₀j
      have h0' : fgBeforeCall r y k₀ 0 = (Reads.atCut r y k₀).node.fg := by simp [fgBeforeCall]
      rw [h0'] at hF
      exact (Anc.mono (fun _ h => held h) hF.2).trans hFBj
    obtain ⟨m', hm'k, hBm', -⟩ := tree_by_deadline hv hnc hadm hdel hdl henv hx hA hie hge
      (honestAt_of_le (evtTime_mono hv hk₀j.le hjl) hy) (List.ne_nil_of_mem he₀)
      (not_lt.mp hlate) ((sub_le_sub_right (deadline_mono hv hk₀j.le _ _) 1).trans hcut) hFk
    exact h1 (held_atCut_mono y hm'k hBm')
  obtain ⟨-, e, he, hce⟩ := hA₀
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp he
  exact ⟨k₀, p, e, Or.inl hk₀j, hp, hce, htime⟩

/-- **The relay row of `ACServiceBefore` from synchrony up to `b`** (`g = 0`, `eff = τ`). -/
theorem acRelay_of_syncUntil (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {avail : PayloadId → Time → Prop} (hadm : Relayed r avail) {b : Time}
    (hsync : r.2.log.SyncUntil r.2.point b) :
    ∀ x i B, r.2.point.HonestAt x (evtTime r i) → AcceptAt r x i B →
    0 ≤ evtTime r i → ∀ y j q, r.2.point.HonestAt y (evtTime r j) →
    q < (eventLog r y j).length →
    deadline r y j (evtTime r i) r.1.ΔAC ≤ b → deadline r y j (evtTime r i) r.1.ΔAC ≤ evtTime r j →
    Anc (HonestBlocks r) (fgBeforeCall r y j q).F B →
    AcceptedBy r y j q (evtTime r i) B :=
  fun _ _ _ hx hA hτ _ _ _ hy hq hb hdj hanc =>
    acceptedBy_of_delivers hv hnc hadm hsync (fun _ _ => rfl)
      (envelopeCalls_of_delivers hv hsync fun _ _ => rfl) hx hA le_rfl hτ hy hq hdj
      (by linarith) hanc

end Relay

end Consensus.EpbsGoldilocks

end
