module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ReceiptTiming
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.SourceRelease
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedBlockValidity
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Participation
import ConsensusLean.Lemmas.Model.Credentials
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Deadline

public section

/-! # Native available-chain message service

Source processing and recursive receipt timing use the actual registry-indexed
execution, without replaying the stock finality gadget.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

/-- Recursive receipt service covers forwarded votes as well as direct votes.
The actual receipt clock preserves the source lower bound and strict deadline. -/
theorem received_message_cut_before_reader (hv : rho.ExecutionValid)
    {v : V} {i j : Nat} {o : Wire (Fintype.card V) S.vote} {t τ : Time}
    (he : rho.events[i]? = some (.deliver v o t)) {m : AC.Vote (Fintype.card V)}
    (hm : ∃ l, .ac l ∈ visitCuts (stateAt S P rho hn v i).envelope.voteIO
      (Model.digests rho.hash o) (stateAt S P rho hn v i) o ∧ l.call = .message m)
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hreader : (nativeACTrace S P rho hn).CallAt (rho.ownKey v) j l)
    (htime : t < (nativeACTrace S P rho hn).time j)
    (hsource : τ ≤ t) (hbudget : t < τ + (S.params (pubOf E) hn).Δ) :
    ∃ k ≤ j, τ ≤ (nativeACTrace S P rho hn).time k ∧
      (nativeACTrace S P rho hn).ProcessAt (rho.ownKey v) k m ∧
      (nativeACTrace S P rho hn).time k <
        (nativeACTrace S P rho hn).deadline (rho.ownKey v) k τ := by
  have hr := (nativeACTrace_callAt S P rho hn _ _ _).mp hreader
  obtain ⟨r, q, e, her, hj, hjt, _, _⟩ := nativeTrace_time_event S P rho hn hv hr.2
  have hir : i < r := event_before_of_time_lt S P rho hv he her (by
    simpa only [nativeACTrace_time_eq, hjt, Model.Event.time] using htime)
  obtain ⟨k, _, hk, hp, ht⟩ := received_message_cut_processAt S P rho hn he hm
  rw [receipt_clock_eq S P rho hn hv he] at ht
  refine ⟨k, (hk.trans_le (nativeCutMap_mono S P rho hn hir)).le.trans
    (hj ▸ Nat.le_add_right _ _), ht.symm ▸ hsource, hp, ?_⟩
  apply (ht.symm ▸ hbudget).trans_le
  unfold ACTrace.deadline
  cases (nativeACTrace S P rho hn).lastWake (rho.ownKey v) k with
  | bot => exact le_rfl
  | coe w => exact add_le_add (le_max_left τ w) le_rfl

/-- A non-restart native admission has an actual message or emission source.
An accepted block cannot create an unrelated AC vote. -/
theorem nativeACTrace_sendOrAdmit_source {x : Fin (Fintype.card V)} {i : Nat}
    {m : AC.Vote (Fintype.card V)}
    (hs : (nativeACTrace S P rho hn).SendOrAdmit x i m) :
    ∃ l, (nativeACTrace S P rho hn).CallAt x i l ∧
      (l.call = .message m ∨ ∃ e ∈ l.emits, e.msg = m) := by
  obtain ⟨l, hc, hm⟩ := hs
  refine ⟨l, hc, ?_⟩
  rcases hm with he | ⟨hne, hold, hnew⟩
  · exact Or.inr he
  · have step := nativeACTrace_exec S P rho hn hc.2
    rw [hc.1] at step
    change m ∉ ((nativeACTrace S P rho hn).state x i).pool m.slot at hold
    change m ∈ ((nativeACTrace S P rho hn).post i).pool m.slot at hnew
    have source := Compose.step_pool_insertion_source
      (sp := S.params (pubOf E) hn) (FGP := List (FG.Att (Fintype.card V))) x
      ((nativeACTrace S P rho hn).state x i) l.frame
      ((nativeACTrace S P rho hn).time i) l.call hne m hold
      (show m ∈ ((goldilocksNode (S.params (pubOf E) hn)).step x
        ((nativeACTrace S P rho hn).state x i) l.frame
        ((nativeACTrace S P rho hn).time i) l.call).1.pool m.slot from by
          rw [step]
          exact hnew)
    rw [step] at source
    exact source

/-- A source already processes its own send or fresh admission at the source
cut. No network delivery or later release is needed for this recipient. -/
theorem nativeACTrace_sendOrAdmit_self {x : Fin (Fintype.card V)} {i j : Nat}
    {m : AC.Vote (Fintype.card V)}
    (hs : (nativeACTrace S P rho hn).SendOrAdmit x i m) (hij : i ≤ j) :
    ∃ k ≤ j, (nativeACTrace S P rho hn).time i ≤ (nativeACTrace S P rho hn).time k ∧
      (nativeACTrace S P rho hn).ProcessAt x k m ∧
      (nativeACTrace S P rho hn).time k <
        (nativeACTrace S P rho hn).deadline x k ((nativeACTrace S P rho hn).time i) := by
  refine ⟨i, hij, le_rfl, nativeACTrace_sendOrAdmit_source S P rho hn hs, ?_⟩
  have hb : (nativeACTrace S P rho hn).time i <
      (nativeACTrace S P rho hn).time i + (S.params (pubOf E) hn).Δ :=
    lt_add_of_pos_right _ (S.params (pubOf E) hn).toParams.hΔ
  apply hb.trans_le
  unfold ACTrace.deadline
  cases (nativeACTrace S P rho hn).lastWake x i with
  | bot => exact le_rfl
  | coe w => exact add_le_add (le_max_left _ _) le_rfl

/-- The native reader processes a forwarded vote at the actual receipt time,
under its own verifier; the forwarding node's signature does not replace it. -/
theorem received_voteForward_before_reader (hv : rho.ExecutionValid)
    {v : V} {i j : Nat} {x : Fin (Fintype.card V)} {u t τ : Time}
    {m : AC.Vote (Fintype.card V)} {z : Nat}
    (he : rho.events[i]? = some (.deliver v
      (.mk (.signed x .poll) (.data (.voteForward u (encodeVote m))) [voteObj m z]) t))
    (hc : (stateAt S P rho hn v i).envelope.voteIO.check m.val
      (S.vote.voteRole m.slot) (encodeVote m) z = true)
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hreader : (nativeACTrace S P rho hn).CallAt (rho.ownKey v) j l)
    (htime : t < (nativeACTrace S P rho hn).time j)
    (hsource : τ ≤ t) (hbudget : t < τ + (S.params (pubOf E) hn).Δ) :
    ∃ k ≤ j, τ ≤ (nativeACTrace S P rho hn).time k ∧
      (nativeACTrace S P rho hn).ProcessAt (rho.ownKey v) k m ∧
      (nativeACTrace S P rho hn).time k <
        (nativeACTrace S P rho hn).deadline (rho.ownKey v) k τ := by
  exact received_message_cut_before_reader S P rho hn hv he
    (visitCuts_voteForward_message (sp := S.params (pubOf E) hn)
      (R := policyRegistry (P (Fintype.card V)))
      (stateAt S P rho hn v i).envelope.voteIO _ (stateAt S P rho hn v i)
      x u m z hc) hreader htime hsource hbudget

/-- Native AC acceptance publishes the same block at the same engine event,
directly or through its actual forwarding wrapper. -/
theorem nativeACTrace_acceptance_released (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hc : (nativeACTrace S P rho hn).AcceptAt y k B) :
    ∃ i t, rho.SendsAt (rho.key y) i t ∧
      (nativeACTrace S P rho hn).time k = t ∧
      (blockObj (S.params (pubOf E) hn) B ∈ rho.releasesAt i ∨
        ∃ p : Option (Wire (Fintype.card V) S.vote),
          forwardObj (S.params (pubOf E) hn) y t p B ∈ rho.releasesAt i) := by
  obtain ⟨l, hc, hl⟩ := hc
  have hcn := (nativeACTrace_callAt S P rho hn y k l).mp hc
  obtain ⟨a, hk, ha⟩ := nativeTrace_block_prev S P rho hn hcn hl
  obtain ⟨i, j, e, he, hg, hka, _⟩ := nativeTrace_origin S P rho hn ha.2
  obtain ⟨_, htime, _⟩ := accepted_nativeACTrace_at S P rho hn he hg
  have heq : (nativeTrace S P rho hn).time a =
      (nativeACTrace S P rho hn).time k := by
    rw [hk, hka, Nat.add_assoc]
    exact (nativeTrace_at S P rho hn he hg).2.1.trans htime.symm
  simpa only [heq] using nativeTrace_acceptance_released S P rho hn hv ha

/-- Every actual native emission selects its own signer in the effective
vote role, so the engine issuer supplies its canonical vote token. -/
theorem nativeACTrace_emission_token (hv : rho.ExecutionValid)
    {x : Fin (Fintype.card V)} {k : Nat}
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hc : (nativeACTrace S P rho hn).CallAt x k l) (he : e ∈ l.emits) :
    e.msg.val = x ∧ x ∈ rho.sel (S.vote.voteRole e.msg.slot) ∧
      ∃ z, ownToken (sp := S.params (pubOf E) hn) (binding := S.vote)
        (rho.voteIO (rho.key x)) e.msg = some z := by
  have hstep := nativeACTrace_exec S P rho hn hc.2
  rw [hc.1] at hstep
  have hval : e.msg.val = x := Goldilocks.Simulation.emits_val x
    ((nativeACTrace S P rho hn).state x k) l.frame
    ((nativeACTrace S P rho hn).time k) l.call e (by rw [hstep]; exact he)
  have hmem := Dynasty.nativeACTrace_vote_member S P rho hn hv hc he
  have hsel : x ∈ rho.sel (S.vote.voteRole e.msg.slot) := by
    rwa [((Dynasty.voteK S P rho).bindsSel_iff rho S.vote.voteRole).mp
      (Dynasty.voteK_bindsSel S P rho) e.msg.slot x] at hmem
  refine ⟨hval, hsel, rho.issue (x, S.vote.voteRole e.msg.slot, encodeVote e.msg), ?_⟩
  have ht := rho.voteIO_own_isSome (v := rho.key x) (r := S.vote.voteRole e.msg.slot)
    (by simpa only [Model.Run.ownKey, Equiv.symm_apply_apply] using hsel)
    (encodeVote e.msg)
  change (rho.voteIO (rho.key x)).own (S.vote.voteRole e.msg.slot) (encodeVote e.msg) =
    some (rho.issue (x, S.vote.voteRole e.msg.slot, encodeVote e.msg))
  simpa only [Model.Run.ownKey, Equiv.symm_apply_apply] using ht

end Consensus.Goldilocks.Dynasty.Simulation
end
