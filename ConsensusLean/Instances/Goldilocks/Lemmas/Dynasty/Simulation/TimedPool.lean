module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTrace
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Restart
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Native AC pool invariants and proposal payloads

The invariants use the actual native AC execution, not a local-run or input
validity hypothesis. Proposal payload validity can therefore supply CallOK
without assuming the contract it is used to establish.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

private theorem admitVote_pool_nodup {sp : AC.ACParams} {a : AC.ACState sp.n}
    (h : ∀ s, (a.pool s).Nodup) (t : Time) (v : AC.Vote sp.n) :
    ∀ s, ((AC.admitVote sp a t v).pool s).Nodup := by
  intro s
  unfold AC.admitVote
  split_ifs with h₁
  · exact h s
  · exact h s
  · simp only [AC.pool_append, Function.update_apply]
    split_ifs with hs
    · subst hs
      rw [List.nodup_append_comm]
      exact List.nodup_cons.mpr ⟨fun hv => h₁ (Or.inr (Or.inr hv)), h _⟩
    · exact h s

private theorem step_pool_nodup {sp : AC.ACParams} {FGP : Type}
    (self : Fin sp.n) (a : AC.ACState sp.n) (f : AC.Frm sp.n FGP) (t : Time)
    (c : (AC.goldilocksAC sp FGP).Call) (h : ∀ s, (a.pool s).Nodup) :
    ∀ s, (((AC.goldilocksAC sp FGP).step self a f t c).1.pool s).Nodup := by
  by_cases hc : c = .restart
  · subst c
    change ∀ s, ((AC.acRestart sp self a f t).1.pool s).Nodup
    rw [AC.acRestart_state]
    exact fun _ => List.nodup_nil
  · have hp : AC.VoteClosed (fun a : AC.ACState sp.n => ∀ s, (a.pool s).Nodup) :=
      ⟨fun _ t v h => admitVote_pool_nodup h t v,
        fun a a' he h s => by simpa only [AC.ACState.pool, he] using h s⟩
    exact hp.step self f t hc h

private theorem proposal_payload_valid_of_pool {sp : AC.ACParams} {FGP : Type}
    (a : AC.ACState sp.n) (f : AC.Frm sp.n FGP) (s : Nat)
    (hpool : ∀ s, (∀ m ∈ a.pool s, m.slot = s) ∧
      ∀ x, ((a.pool s).filter (fun m => m.val = x)).dedup.length ≤ 2)
    (hnd : ∀ s, (a.pool s).Nodup)
    {d : DutyHead sp.n FGP (AC.Payload sp.n)} {p : AC.Payload sp.n}
    (hp : (AC.acProposal sp a f (sp.toParams.slotTime s)).2 = some (d, p))
    {b : AC.Blk sp.n FGP} (hs : b.slot = s) (hb : b.acPayload = p) :
    AC.validPayload b := by
  have hslot : sp.slot (sp.toParams.slotTime s) = s := by
    rw [sp.slotTime_eq]
    exact AC.slot_of_mem sp s (by simp [AC.ACParams.ts]) (by
      simp only [AC.ACParams.ts]; push_cast; have := sp.toParams.hΔ; linarith)
  replace hb := hb.trans (AC.acProposal_payload hp)
  rw [hslot] at hb
  have hvotes : AC.declaredHeadVotes b = (a.poolAt ((s : Int) - 1)).filter
      (fun v => a.voteStamp v < ⊤) := by
    simp only [AC.declaredHeadVotes, hb, AC.voteViewList]
  have hsupp : AC.declaredSupportVotes b = (AC.declaredHeadVotes b).filter
      (fun v => AC.resolutionTime a f v < ⊤) := by
    simp only [AC.declaredSupportVotes, AC.declaredHeadVotes, hb, AC.voteViewList]
  have hsub : (AC.declaredHeadVotes b).Sublist (a.pool (s - 1)) := by
    rw [hvotes]
    refine List.filter_sublist.trans ?_
    simp only [AC.ACState.poolAt]
    split_ifs with hneg
    · exact List.nil_sublist _
    · rw [show ((s : Int) - 1).toNat = s - 1 by omega]
  refine ⟨fun v hv => ?_, hsupp ▸ List.filter_sublist, (hnd _).sublist hsub, fun i => ?_⟩
  · rw [hvotes] at hv
    simp only [List.mem_filter, AC.ACState.poolAt] at hv
    split_ifs at hv with hneg
    · simp at hv
    · have := (hpool _).1 v hv.1
      omega
  · have hl := (hsub.filter (fun v => decide (v.val = i))).length_le
    have hd : ((a.pool (s - 1)).filter (fun v => decide (v.val = i))).dedup =
        (a.pool (s - 1)).filter (fun v => decide (v.val = i)) :=
      ((hnd _).filter _).dedup
    exact hl.trans (hd ▸ (hpool _).2 i)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

theorem nativeACTrace_init_pool (y : Fin (Fintype.card V)) (s : Nat) :
    ((nativeACTrace S epochOf rho hn).init y).pool s = [] := by
  rw [nativeACTrace_init_eq, nativeTrace_init_eq]
  change ((rho.initWorld (rho.key y)).st.1 hn).node.ac.pool s = []
  dsimp only [Model.Run.initWorld, protoOf, compiled, compile, withMempool,
    Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
    Goldilocks.NodeAsChainShape.familyOps]
  change ((Goldilocks.AsChainShape.nodeOps (S.params (pubOf E) hn) S.vote
    (S.sign (pubOf E)) (S.release (pubOf E))).init (rho.ownKey (rho.key y))
      (fun r => decide (rho.ownKey (rho.key y) ∈ rho.sel r))
      (rho.voteIO (rho.key y))).node.ac.pool s = []
  dsimp only [Goldilocks.AsChainShape.nodeOps, Goldilocks.Node.initWith]
  rw [VoteBinding.installVote_eq_mayVote]
  rfl

/-- Pool slots and the per-validator capacity hold along native execution,
independently of input payload validity or frame coherence. -/
theorem nativeACTrace_pool_cap (y : Fin (Fintype.card V)) (k : Nat) :
    ∀ s, (∀ m ∈ ((nativeACTrace S epochOf rho hn).state y k).pool s, m.slot = s) ∧
      ∀ x, ((((nativeACTrace S epochOf rho hn).state y k).pool s).filter
        (fun m => m.val = x)).dedup.length ≤ 2 := by
  induction k with
  | zero =>
    intro s
    rw [Trace.state, nativeACTrace_init_pool]
    simp
  | succ k ih =>
    rw [Trace.state]
    split
    · rename_i h
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp h.2
      have he := congrArg Prod.fst (nativeACTrace_exec S epochOf rho hn hl)
      dsimp only at he
      rw [← he, h.1]
      exact AC.step_pool_cap (sp := S.params (pubOf E) hn) y _ _ _ l.call ih
    · exact ih

/-- Native admission and restart preserve duplicate-free pools. -/
theorem nativeACTrace_pool_nodup (y : Fin (Fintype.card V)) (k : Nat) :
    ∀ s, (((nativeACTrace S epochOf rho hn).state y k).pool s).Nodup := by
  induction k with
  | zero => intro s; rw [Trace.state, nativeACTrace_init_pool]; exact List.nodup_nil
  | succ k ih =>
    rw [Trace.state]
    split
    · rename_i h
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp h.2
      have he := congrArg Prod.fst (nativeACTrace_exec S epochOf rho hn hl)
      dsimp only at he
      rw [← he, h.1]
      exact step_pool_nodup (sp := S.params (pubOf E) hn) y _ _ _ l.call ih
    · exact ih

/-- A proposal at a slot time from an actual native AC state carries a
valid payload; no local-run or previous input-validity premise is needed. -/
theorem nativeACTrace_proposal_payload_valid (y : Fin (Fintype.card V)) (k s : Nat)
    (f : (goldilocksNode (S.params (pubOf E) hn)).Frm)
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {p : AC.Payload (Fintype.card V)}
    (hp : ((goldilocksNode (S.params (pubOf E) hn)).proposal
      ((nativeACTrace S epochOf rho hn).state y k) f
      ((S.params (pubOf E) hn).toParams.slotTime s)).2 = some (d, p))
    {b : (goldilocksNode (S.params (pubOf E) hn)).Blk}
    (hs : b.slot = s) (hb : b.acPayload = p) :
    (goldilocksNode (S.params (pubOf E) hn)).validPayload b := by
  exact proposal_payload_valid_of_pool _ f s (nativeACTrace_pool_cap S epochOf rho hn y k)
    (nativeACTrace_pool_nodup S epochOf rho hn y k) hp hs hb

end Consensus.Goldilocks.Dynasty.Simulation
