module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Participation
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProjectedTrace
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC

public section

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

/-- Pool provenance at the actual flattened indices: a vote was received or
emitted by this reader at an earlier cut. Blocks introduce no pool votes and
restarts erase the pools. No honest-object or FG execution premise is needed. -/
theorem nativeACTrace_pool_source (y : Fin (Fintype.card V)) (i s : Nat)
    (v : AC.Vote (Fintype.card V))
    (hv : v ∈ ((Simulation.nativeACTrace S P rho hn).state y i).pool s) :
    ∃ k < i, ∃ l, (Simulation.nativeACTrace S P rho hn).CallAt y k l ∧
      (l.call = .message v ∨ ∃ e ∈ l.emits, e.msg = v) := by
  induction i with
  | zero =>
    change v ∈ ((Simulation.nativeACTrace S P rho hn).init y).pool s at hv
    rw [nativeACTrace_init_pool] at hv
    cases hv
  | succ i ih =>
    by_cases hc : ∃ l, (Simulation.nativeACTrace S P rho hn).CallAt y i l
    · obtain ⟨l, hc⟩ := hc
      rw [Trace.state_succ_of_call _ hc] at hv
      have he := Simulation.nativeACTrace_exec S P rho hn hc.2
      rw [hc.1] at he
      have hs := AC.step_pool_cap y
        ((Simulation.nativeACTrace S P rho hn).state y i) l.frame
        ((Simulation.nativeACTrace S P rho hn).time i) l.call
        (nativeACTrace_pool_cap S P rho hn y i)
      rw [he] at hs
      have hslot := (hs s).1 v hv
      by_cases hold : v ∈ ((Simulation.nativeACTrace S P rho hn).state y i).pool s
      · obtain ⟨k, hk, l, hc, hsrc⟩ := ih hold
        exact ⟨k, Nat.lt_succ_of_lt hk, l, hc, hsrc⟩
      · have hnr : l.call ≠ .restart := by
          intro hr
          have hp : (Simulation.nativeACTrace S P rho hn).post i =
              (AC.acRestart (S.params (Model.pubOf E) hn) y
                ((Simulation.nativeACTrace S P rho hn).state y i) l.frame
                ((Simulation.nativeACTrace S P rho hn).time i)).1 := by
            exact (congrArg Prod.fst (hr ▸ he)).symm
          rw [hp] at hv
          exact List.not_mem_nil hv
        have hsrc := Compose.step_pool_insertion_source y
          ((Simulation.nativeACTrace S P rho hn).state y i) l.frame
          ((Simulation.nativeACTrace S P rho hn).time i) l.call hnr v
          (hslot ▸ hold) (by rw [he, hslot]; exact hv)
        rw [he] at hsrc
        exact ⟨i, Nat.lt_succ_self i, l, hc, hsrc⟩
    · rw [Trace.state_succ_of_not _ (fun l h => hc ⟨l, h⟩)] at hv
      obtain ⟨k, hk, l, hc, hsrc⟩ := ih hv
      exact ⟨k, Nat.lt_succ_of_lt hk, l, hc, hsrc⟩

/-- Checked-message membership and the installed own-emission gate cover all
native pool votes, including Byzantine signers and post-history cuts. -/
theorem nativeACTrace_pool_member (hv : rho.ExecutionValid)
    (hmsg : ∀ y i l v, (Simulation.nativeACTrace S P rho hn).CallAt y i l →
      l.call = .message v → v.val ∈ (voteK S P rho).committee v.slot)
    (y : Fin (Fintype.card V)) (i s : Nat) (v : AC.Vote (Fintype.card V))
    (hp : v ∈ ((Simulation.nativeACTrace S P rho hn).state y i).pool s) :
    v.val ∈ (voteK S P rho).committee s := by
  have hs := (nativeACTrace_pool_cap S P rho hn y i s).1 v hp
  obtain ⟨k, _, l, hc, hm | ⟨e, he, hev⟩⟩ :=
    nativeACTrace_pool_source S P rho hn y i s v hp
  · exact hs ▸ hmsg y k l v hc hm
  · have hex := Simulation.nativeACTrace_exec S P rho hn hc.2
    rw [hc.1] at hex
    have hsign := AC.step_emission_signer (sp := S.params (Model.pubOf E) hn)
      (FGP := List (FG.Att (Fintype.card V))) y
      ((Simulation.nativeACTrace S P rho hn).state y k) l.frame
      ((Simulation.nativeACTrace S P rho hn).time k) l.call
      (nativeACTrace_frame_ok S P rho hn hc)
      (by rw [Simulation.nativeACTrace_time_eq];
          exact Simulation.nativeTrace_time_nonneg S P rho hn hv k)
      (show e ∈ ((goldilocksNode (S.params (Model.pubOf E) hn)).step y
        ((Simulation.nativeACTrace S P rho hn).state y k) l.frame
        ((Simulation.nativeACTrace S P rho hn).time k) l.call).2 from
          by rw [hex]; exact he)
    have hmem := nativeACTrace_vote_member S P rho hn hv hc he
    rw [← hsign, hev, hs] at hmem
    exact hmem

/-- Received honest-signature provenance extends to every stored honest vote.
Honesty is transported back to the insertion cut, not assumed permanent into
the future. The only missing source is the native message-authentication law. -/
theorem nativeACTrace_pool_vote (hv : rho.ExecutionValid)
    {H : Time → Set (Fin (Fintype.card V))} (hanti : Antitone H)
    (hm : Monotone (Simulation.nativeACTrace S P rho hn).time)
    (hmsg : ∀ y i l v, y ∈ H ((Simulation.nativeACTrace S P rho hn).time i) →
      (Simulation.nativeACTrace S P rho hn).CallAt y i l → l.call = .message v →
      v.val ∈ H ((Simulation.nativeACTrace S P rho hn).time i) →
      ∃ j < i, ∃ e, AC.VoteAt (Simulation.nativeACTrace S P rho hn) v.val j e ∧ e.msg = v)
    (y : Fin (Fintype.card V)) (i s : Nat)
    (hy : y ∈ H ((Simulation.nativeACTrace S P rho hn).time i))
    (v : AC.Vote (Fintype.card V))
    (hp : v ∈ ((Simulation.nativeACTrace S P rho hn).state y i).pool s)
    (hval : v.val ∈ H ((Simulation.nativeACTrace S P rho hn).time i)) :
    ∃ j < i, ∃ e, AC.VoteAt (Simulation.nativeACTrace S P rho hn) v.val j e ∧ e.msg = v := by
  obtain ⟨k, hk, l, hc, hmessage | ⟨e, he, hev⟩⟩ :=
    nativeACTrace_pool_source S P rho hn y i s v hp
  · obtain ⟨j, hj, e, he⟩ := hmsg y k l v (hanti (hm hk.le) hy) hc hmessage
      (hanti (hm hk.le) hval)
    exact ⟨j, hj.trans hk, e, he⟩
  · have hex := Simulation.nativeACTrace_exec S P rho hn hc.2
    rw [hc.1] at hex
    have hsign := AC.step_emission_signer (sp := S.params (Model.pubOf E) hn)
      (FGP := List (FG.Att (Fintype.card V))) y
      ((Simulation.nativeACTrace S P rho hn).state y k) l.frame
      ((Simulation.nativeACTrace S P rho hn).time k) l.call
      (nativeACTrace_frame_ok S P rho hn hc)
      (by rw [Simulation.nativeACTrace_time_eq];
          exact Simulation.nativeTrace_time_nonneg S P rho hn hv k)
      (show e ∈ ((goldilocksNode (S.params (Model.pubOf E) hn)).step y
        ((Simulation.nativeACTrace S P rho hn).state y k) l.frame
        ((Simulation.nativeACTrace S P rho hn).time k) l.call).2 from
          by rw [hex]; exact he)
    have hsign' : v.val = y := hev ▸ hsign
    exact ⟨k, hk, e, hsign'.symm ▸ ⟨l, hc, he⟩, hev⟩

end Consensus.Goldilocks.Dynasty
end
