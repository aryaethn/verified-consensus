module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Economics
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockMove
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RoleRun
import ConsensusLean.Lemmas.Model.Credentials
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Lemmas.Model.View
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # PTC pool ballots have assigned signers

The PTC analogue of `PoolSeats`: every PTC ballot in an honest-run node's pool, at every cut, is
signed by a seat of its slot's PTC committee: a received ballot by its authentic carrier
(`disclosed_ptc_assigned`), the node's own by its PTC permission, which is its seat
(`Family.init`, kept by every call and restart). -/

public section

namespace Consensus.EpbsGoldilocks.Compat

open Goldilocks.AC (ACParams)

section AC

variable {sp : ACParams}

private theorem regular_mayPtc (A : State sp.n) (Φ : Frame sp.n) (t : Time) (s : Nat) :
    (AC.regular sp A Φ t s).mayPtc = A.mayPtc := by
  classical
  unfold AC.regular AC.record
  dsimp only
  split <;> (try split_ifs) <;> rfl

private theorem tryHead_emits_head (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    ∀ e ∈ (AC.tryHead sp A Φ t k).2, ∃ a, e.msg = .head a := by
  classical
  intro e he
  unfold AC.tryHead at he
  dsimp only at he
  split at he
  · cases he
  split at he
  · cases he
  split at he
  · cases he
  rw [List.mem_singleton] at he
  subst he
  exact ⟨_, rfl⟩

/-- **A PTC ballot an AC call emits is the caller's, of a slot it may vote in.** -/
theorem step_ptc_emits (A : State sp.n) (Ψ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (c : (epbsAC sp).Call) :
    ∀ em ∈ ((epbsAC sp).step self A Ψ t c).2, ∀ a, em.msg = .ptc a →
      a.signer = self ∧ A.mayPtc a.slot = true := by
  classical
  intro em hem a hm
  have hhead : ∀ {X : State sp.n}, em ∈ (AC.tryHead sp X (eraseFrame Ψ) t self).2 → False :=
    fun h => by
      obtain ⟨b, hb⟩ := tryHead_emits_head _ _ _ _ em h
      rw [hb] at hm; cases hm
  cases c with
  | tick =>
    change em ∈ (AC.tick sp (eraseState A) (eraseFrame Ψ) t self).2 at hem
    unfold AC.tick at hem
    dsimp only at hem
    split at hem
    · cases hem
    split at hem
    · exact (hhead hem).elim
    split at hem
    · have hU : (if sp.slot t = 0 then eraseState A else
          AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)).mayPtc = A.mayPtc := by
        split
        · rfl
        · exact regular_mayPtc _ _ _ _
      generalize (if sp.slot t = 0 then eraseState A else
        AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)) = U at hU hem
      split at hem
      · rename_i hmay
        obtain rfl := List.mem_singleton.mp hem
        cases hm
        refine ⟨rfl, ?_⟩
        change A.mayPtc (sp.slot t) = true
        rw [← hU]
        simpa using hmay.1
      · cases hem
    · cases hem
  | proposal => cases hem
  | toFG => cases hem
  | restart => cases hem
  | message m => exact (hhead hem).elim
  | block B => exact (hhead hem).elim

/-- **Every AC call but a restart keeps the PTC pool seated**, given a seated received ballot
and PTC permissions only for seats. -/
theorem step_ptcSeated (seats : Nat → Finset (Fin sp.n)) (A : State sp.n) (Ψ : Frame sp.n)
    (t : Time) (self : Fin sp.n) (c : (epbsAC sp).Call) (hc : c ≠ .restart)
    (hmay : ∀ s, A.mayPtc s = true → self ∈ seats s)
    (hA : ∀ e ∈ A.ptc, e.1.signer ∈ seats e.1.slot)
    (hm : ∀ a, c = .message (.ptc a) → a.signer ∈ seats a.slot) :
    ∀ e ∈ ((epbsAC sp).step self A Ψ t c).1.ptc, e.1.signer ∈ seats e.1.slot := by
  obtain ⟨-, hn⟩ := AC.ptc_step A Ψ t self c hc
  intro e he
  by_cases heA : e ∈ A.ptc
  · exact hA e heA
  · obtain ⟨-, -, hcall | ⟨em, hem, hmsg⟩⟩ := hn e he heA
    · exact hm e.1 hcall
    · obtain ⟨hs, hp⟩ := step_ptc_emits A Ψ t self c em hem e.1 hmsg
      rw [hs]
      exact hmay _ hp

end AC

section Run

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **A disclosed PTC ballot has an assigned signer.** -/
theorem disclosed_ptc_assigned {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {a : PtcVote (Fintype.card V)} (hd : Disclosed ep r (.ptc a)) :
    a.signer ∈ r.2.sel (.ptc a.slot) := by
  obtain ⟨v, t, outer, hcomm, x, hx, hm, ha⟩ := hd
  have hauth : x.auth = .signed a.signer (.ptc a.slot) := ha
  have hObs : x ∈ r.2.Observed := Family.observed_of_communicated r hv ⟨v, t, outer, hcomm, hx⟩
  apply r.2.selected_of_observed hv hObs (Model.Obj.Contains.refl _) hauth
  intro b hb
  have hbm := hb.symm.trans hm
  cases hbm
  rfl

/-- PTC permissions only for seats of the node's key, and every pool PTC ballot seated. -/
def PtcSeated (r : (epbsSystem ep V).Run) (L : Local ep (Model.pubOf r.1)) : Prop :=
  (∀ s, L.node.ac.mayPtc s = true → L.key ∈ r.2.sel (.ptc s)) ∧
    ∀ e ∈ L.node.ac.ptc, e.1.signer ∈ r.2.sel (.ptc e.1.slot)

theorem ptcSeated_iff {r : (epbsSystem ep V).Run} {L : Local ep (Model.pubOf r.1)} :
    PtcSeated r L ↔ (∀ s, L.node.ac.mayPtc s = true → L.key ∈ r.2.sel (.ptc s)) ∧
      ∀ e ∈ L.node.ac.ptc, e.1.signer ∈ r.2.sel (.ptc e.1.slot) := Iff.rfl

/-- **`PtcSeated` lifts through node events** but restarts. -/
theorem ptcSeated_step {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (G : Time → Prop) :
    NodeStepOn (fun x => ∃ w τ o, (r.2.releases w o τ ∨ r.2.receives w o τ) ∧ x ∈ o.parts) G
      (PtcSeated r) := by
  have acStep : ∀ (L : Local ep (Model.pubOf r.1)) (nd : Goldilocks.NodeState (epbsAC (params L)))
      (t : Time) (c : (epbsAC (params L)).Call), c ≠ .restart → nd.ac = L.node.ac →
      PtcSeated r L →
      (∀ a, c = .message (.ptc a) → a.signer ∈ r.2.sel (.ptc a.slot)) →
      PtcSeated r {L with node := (Goldilocks.Node.acCall L.key nd t c).1} := by
    intro L nd t c hc hac hq hm
    have h2 := step_ptcSeated (fun s => r.2.sel (.ptc s)) nd.ac
      (Goldilocks.Node.frame nd) t L.key c hc (fun s hs => hq.1 s (hac ▸ hs))
      (fun e he => hq.2 e (hac ▸ he)) hm
    have hr : (Goldilocks.Node.acCall L.key nd t c).1.ac.mayPtc = nd.ac.mayPtc :=
      congrArg Prod.snd (acCall_roles L nd t c)
    refine ⟨fun s hs => hq.1 s ?_, h2⟩
    change (Goldilocks.Node.acCall L.key nd t c).1.ac.mayPtc s = true at hs
    rw [hr, hac] at hs
    exact hs
  refine ⟨fun L U _ _ hq hk hn => ?_, fun L U _ _ hq hk _ ⟨tal, dec, rcp, inp, blk, ha⟩ => ?_,
    fun L m _ hs hq _ hc => acStep L L.node L.time (.message m) nofun rfl hq ?_,
    fun L B _ _ hq _ _ => ?_, fun L a _ _ hq _ => hq,
    fun L t _ _ hq _ => acStep L L.node t .tick nofun rfl hq nofun⟩
  · rw [ptcSeated_iff, hk, hn]; exact hq
  · rw [ptcSeated_iff, hk, ha]; exact hq
  · intro a hma
    obtain rfl : m = .ptc a := Goldilocks.ACInterface.Call.message.inj hma
    rcases hc with ⟨o, ho, hm, ha⟩ | ⟨x, hx⟩
    · obtain ⟨w, τ, O, hO, hoO⟩ := hs o ho
      exact disclosed_ptc_assigned hv ⟨w, τ, O, hO, o, hoO, hm, ha⟩
    · cases hx
  · unfold Goldilocks.Node.onBlock
    split
    · exact hq
    split
    · exact hq
    · rename_i fg' _
      exact acStep L {L.node with fg := fg'} L.time (.block B) nofun rfl hq nofun

/-- **Every PTC pool ballot of every node at every cut has an assigned signer.** -/
theorem ptcSeated_atCut {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) (v : V) :
    ∀ i, PtcSeated r (Reads.atCut r v i) := by
  intro i
  induction i with
  | zero =>
    refine ⟨fun s hs => ?_, fun e he => ?_⟩
    · change decide (r.2.ownKey v ∈ r.2.sel (.ptc s)) = true at hs
      exact of_decide_eq_true hs
    · change e ∈ ([] : List _) at he
      cases he
  | succ j ih =>
    by_cases hr : ∃ t, r.2.events[j]? = some (.restart v t)
    · obtain ⟨t, he⟩ := hr
      obtain ⟨hk, hn⟩ := Compat.atCut_succ_restart he
      refine ⟨fun s hs => ?_, fun e he' => ?_⟩
      · rw [hk]
        rw [hn] at hs
        exact ih.1 s hs
      · rw [hn] at he'
        change e ∈ ([] : List _) at he'
        cases he'
    · exact nodeStepOn_succ r (ptcSeated_step hv fun _ => True) v j
        (fun _ _ _ _ => ⟨trivial, trivial⟩) (fun t h => hr ⟨t, h⟩) ih

end Run

end Consensus.EpbsGoldilocks.Compat

end
