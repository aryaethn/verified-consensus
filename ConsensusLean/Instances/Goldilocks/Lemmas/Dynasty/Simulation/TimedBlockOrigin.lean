module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedPayload
import Mathlib.Tactic.IntervalCases

public section
namespace Consensus.Goldilocks.Dynasty.Simulation
open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

private def NoBlock {sp : AC.ACParams} (cs : List (Cut (goldilocksNode sp))) : Prop :=
  ∀ l, .ac l ∈ cs → ∀ b, l.call ≠ .block b

private theorem noBlock_append {sp : AC.ACParams}
    {cs ds : List (Cut (goldilocksNode sp))}
    (hc : NoBlock cs) (hd : NoBlock ds) : NoBlock (cs ++ ds) := by
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · exact hc l hl
  · exact hd l hl

private theorem noBlock_nil {sp : AC.ACParams} :
    NoBlock ([] : List (Cut (goldilocksNode sp))) := by
  intro l hl
  cases hl

private theorem noBlock_fg {sp : AC.ACParams} (l : FGLabel sp.toParams (AC.Payload sp.n)) :
    NoBlock [.fg l] := by
  intro l' hl
  cases List.mem_singleton.mp hl

private theorem noBlock_ac {sp : AC.ACParams} (l : ACLabel (goldilocksNode sp))
    (h : ∀ b, l.call ≠ .block b) : NoBlock [.ac l] := by
  intro l' hl
  cases List.mem_singleton.mp hl
  exact h

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

private theorem noBlock_attest (self : Fin sp.n) (st : NodeState (goldilocksNode sp) R)
    (b : (goldilocksNode sp).Blk) : NoBlock (Node.attest self st b).2 := by
  unfold Node.attest
  cases h : st.fg.toStore.attest st.record self b with
  | none => exact noBlock_fg _
  | some a => exact noBlock_fg _

private theorem noBlock_tickCuts (st : AsChainShape.State sp R binding) :
    NoBlock (tickCuts st) := by
  classical
  rw [tickCuts_eq]
  split
  · exact noBlock_ac _ (by intro b h; cases h)
  · exact noBlock_nil

private theorem noBlock_proposalCuts (st : AsChainShape.State sp R binding) :
    NoBlock (proposalCuts st) := by
  rw [proposalCuts_eq]
  exact noBlock_ac _ (by intro b h; cases h)

private theorem noBlock_updateCuts (st : AsChainShape.State sp R binding) :
    NoBlock (updateCuts st) := by
  rw [updateCuts_eq]
  apply noBlock_append (noBlock_ac _ (by intro b h; cases h))
  split
  · exact noBlock_nil
  · exact noBlock_attest _ _ _

private theorem noBlock_updateAdmissions (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) : NoBlock (updateAdmissions release st) := by
  rw [updateAdmissions_eq]
  dsimp only
  split
  · exact noBlock_nil
  · split
    · exact noBlock_nil
    · split
      · exact noBlock_fg _
      · exact noBlock_nil

private theorem noBlock_admissionCuts (as : List (FG.Att sp.n)) :
    NoBlock (admissionCuts as : List (Cut (goldilocksNode sp))) := by
  induction as with
  | nil => rw [admissionCuts_nil]; exact noBlock_nil
  | cons a as ih =>
    rw [admissionCuts_cons]
    exact noBlock_append (cs := [.fg (.attestation a)]) (noBlock_fg _) ih

private theorem noBlock_pollCuts (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) : NoBlock (pollCuts release st) := by
  classical
  rw [pollCuts_eq]
  apply noBlock_append
  · split
    · exact noBlock_admissionCuts _
    · exact noBlock_nil
  · dsimp only
    split
    · exact noBlock_append (noBlock_updateCuts _) (noBlock_updateAdmissions _ _)
    · exact noBlock_nil

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
private theorem actCuts_no_block
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    NoBlock (actCuts S epochOf hn st d) := by
  cases d with
  | propose s hs => rw [actCuts_propose]; exact noBlock_proposalCuts _
  | act s k => rw [actCuts_act]; exact noBlock_nil
  | pollPropose t => rw [actCuts_pollPropose]; exact noBlock_tickCuts _
  | poll t => rw [actCuts_poll]; exact noBlock_pollCuts _ _

omit [DecidableEq V] in
theorem dutyCuts_block_proposal_origin
    (v : V)
        (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
            E))
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (l : ACLabel (goldilocksNode (S.params (pubOf E) hn)))
    (hc : Cut.ac l ∈ dutyCuts S epochOf rho hn v nd d)
    (b : (goldilocksNode (S.params (pubOf E) hn)).Blk) (hb : l.call = .block b) :
    ∃ s hs, d = .propose s hs ∧ rho.ownKey v ∈ rho.sel (.proposer s) ∧
      Cut.ac l ∈ releaseCuts S epochOf rho hn (rho.ownKey v)
        ⟨((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
            d).1,
            nd.seen⟩
        (rho.signedCandidate v d
          ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
              d).2) := by
  classical
  rw [dutyCuts_eq] at hc
  split at hc
  · rename_i hsel
    rcases List.mem_append.mp hc with hc | hc
    · exact (actCuts_no_block S epochOf hn nd.st d l hc b hb).elim
    · obtain ⟨o, ho, post, hp⟩ := releaseCuts_block_origin S epochOf rho hn _ _ _ l hc
      obtain ⟨key, s, h, cs, he⟩ := recordOwnCuts_item_origin post o _ l hp
      obtain ⟨s', hs', hd⟩ := signedCandidate_item_duty S epochOf rho hn v nd d o ho key s h cs he
      refine ⟨s', hs', hd, ?_, hc⟩
      subst d
      exact hsel
  · simp at hc

omit [DecidableEq V] in
theorem dutiesCuts_block_proposal_origin
    (v : V)
        (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
            E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (l : ACLabel (goldilocksNode (S.params (pubOf E) hn)))
    (hc : Cut.ac l ∈ dutiesCuts S epochOf rho hn v nd ds)
    (b : (goldilocksNode (S.params (pubOf E) hn)).Blk) (hb : l.call = .block b) :
    ∃ pre post s hs, ds = pre ++ .propose s hs :: post ∧
      rho.ownKey v ∈ rho.sel (.proposer s) ∧
      Cut.ac l ∈ releaseCuts S epochOf rho hn (rho.ownKey v)
        ⟨((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act
          (rho.runDuties v nd pre).1.st (.propose s hs)).1,
          (rho.runDuties v nd pre).1.seen⟩
        (rho.signedCandidate v (.propose s hs)
          ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act
            (rho.runDuties v nd pre).1.st (.propose s hs)).2) := by
  induction ds generalizing nd with
  | nil => rw [dutiesCuts_nil] at hc; simp at hc
  | cons d ds ih =>
    rw [dutiesCuts_cons] at hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨s, hs, rfl, hsel, hr⟩ :=
        dutyCuts_block_proposal_origin S epochOf rho hn v nd d l hc b hb
      exact ⟨[], ds, s, hs, rfl, hsel, hr⟩
    · obtain ⟨pre, post, s, hs, hd, hsel, hr⟩ := ih _ hc
      refine ⟨d :: pre, post, s, hs, ?_, hsel, ?_⟩
      · rw [hd]; rfl
      · simpa only [rho.runDuties_cons] using hr

omit [DecidableEq V] in
theorem scheduled_proposal_prefix_unique (t : Time) (ht : 0 ≤ t)
    (pre post : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).Duty)
    (s : Nat) (hs : 0 < s)
    (hd : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties t =
      pre ++ .propose s hs :: post) :
    pre = [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat] ∧
      t = (S.params (pubOf E) hn).toParams.slotTime s := by
  change List (ShapeDuty S.vote.Kind) at pre post
  have hds := Goldilocks.Simulation.duties_eq (E := E) S t ht
  change (skeleton (pubOf E) S.vote).duties t = _ at hds hd
  rw [hds] at hd
  rcases Goldilocks.Simulation.Skeleton.proposeAt_cases
      (skeleton (pubOf E) S.vote) t with ⟨hnil, _⟩ | ⟨r, hr, hone, htime⟩
  · simp only [Goldilocks.Simulation.dutiesInit, hnil] at hd
    change ([ShapeDuty.poll t.toNat, .poll t.toNat, .pollPropose t.toNat,
      .poll t.toNat, .poll t.toNat] : List (ShapeDuty S.vote.Kind)) =
        pre ++ .propose s hs :: post at hd
    have hm : .propose s hs ∈ pre ++ .propose s hs :: post :=
      List.mem_append_right _ List.mem_cons_self
    rw (config := { transparency := .default }) [← hd] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hm
  · simp only [Goldilocks.Simulation.dutiesInit, hone] at hd
    change ([ShapeDuty.poll t.toNat, .poll t.toNat, .pollPropose t.toNat,
      .propose r hr, .poll t.toNat, .poll t.toNat] : List (ShapeDuty S.vote.Kind)) =
        pre ++ .propose s hs :: post at hd
    have hg : (pre ++ .propose s hs :: post)[pre.length]? = some (.propose s hs) := by
      rw [List.getElem?_append_right (by omega), Nat.sub_self, List.getElem?_cons_zero]
    rw (config := { transparency := .default }) [← hd] at hg
    have hlen := congrArg List.length hd
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have hl : pre.length < 6 := by omega
    have hp : pre.length = 3 := by
      interval_cases h : pre.length <;>
        simp only [List.getElem?_cons_zero,
          List.getElem?_cons_succ, reduceCtorEq, Option.some.injEq] at hg
      rfl
    have hsr : r = s := by
      simp only [hp, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hg
      exact ShapeDuty.propose.inj hg
    subst r
    refine ⟨?_, ?_⟩
    · have htake := congrArg (List.take pre.length) hd
      rw [List.take_left, hp] at htake
      exact htake.symm
    · exact htime.trans (Goldilocks.Simulation.slotTime_eq S hn s).symm

end Consensus.Goldilocks.Dynasty.Simulation
