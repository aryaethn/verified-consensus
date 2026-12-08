module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingLeaves
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingRounds
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.ClientSteps

public section

/-! # Client-record agreement on compatible selected sources

Source coverage remains an explicit supplier. These intermediate consumers do
not assert the missing production of high-or-covered sources.
-/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload)

variable {sp : ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
  {horizon : Time} {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  {ownOrigin : Fin sp.n → Nat → AC.Blk sp.n (List (FG.Att sp.n)) → Prop}

/-- Equal-height self-entries on compatible sources have the same root.
Each held observation has its own honesty and horizon bound. -/
theorem selected_entry_root_eq
    (G : Generic.HeldStoreGeometry horizon tr H)
    {y z : Fin sp.n} {i j : Nat} {t u : Time}
    (ht : 0 ≤ t) (htb : t ≤ horizon) (hi : ∀ q < i, tr.time q ≤ t) (hy : y ∈ H t)
    (hu : 0 ≤ u) (hub : u ≤ horizon) (hj : ∀ q < j, tr.time q ≤ u) (hz : z ∈ H u)
    {E F : AC.Blk sp.n (List (FG.Att sp.n))}
    (hE : E ∈ (tr.state y i).fg.tree) (hF : F ∈ (tr.state z j).fg.tree)
    (hEF : Compatible (tr.HonestBlocksAt H) E F)
    (hh : ((tr.state y i).fg.σ E.root).h = ((tr.state z j).fg.σ F.root).h)
    (hET : ((tr.state y i).fg.σ E.root).Th = E.root)
    (hFT : ((tr.state z j).fg.σ F.root).Th = F.root) : E.root = F.root := by
  have along {x w : Fin sp.n} {k l : Nat} {v s : Time}
      (hv : 0 ≤ v) (hvb : v ≤ horizon) (hk : ∀ q < k, tr.time q ≤ v) (hx : x ∈ H v)
      (hs : 0 ≤ s) (hsb : s ≤ horizon) (hl : ∀ q < l, tr.time q ≤ s) (hw : w ∈ H s)
      {B C : AC.Blk sp.n (List (FG.Att sp.n))}
      (hB : B ∈ (tr.state x k).fg.tree) (hC : C ∈ (tr.state w l).fg.tree)
      (ha : Anc (tr.HonestBlocksAt H) B C)
      (he : ((tr.state x k).fg.σ B.root).h = ((tr.state w l).fg.σ C.root).h)
      (hBT : ((tr.state x k).fg.σ B.root).Th = B.root)
      (hCT : ((tr.state w l).fg.σ C.root).Th = C.root) : B.root = C.root := by
    have hac := G.lift_anc w l s hs hsb hl hw B C ha hC
    have hBm : B ∈ (tr.state w l).fg.tree := by
      by_cases heq : B = C
      · exact heq ▸ hC
      · exact (Anc.mem hac heq).1
    have shared := G.shared_state x k v w l s hv hvb hk hx hs hsb hl hw B hB hBm
    have eq := (G.height w l s hs hsb hl hw B C hac).2
      ((congrArg (·.h) shared).symm.trans he).symm
    exact hBT.symm.trans ((congrArg (·.Th) shared).trans (eq.symm.trans hCT))
  rcases hEF with h | h
  · exact along ht htb hi hy hu hub hj hz hE hF h hh hET hFT
  · exact (along hu hub hj hz ht htb hi hy hF hE h hh.symm hFT hET).symm

/-- A recorded target or timeout names the unique self-entry of its height
when actual earlier signing sources are compatible with that entry.
The source compatibility supplier must be discharged before endpoint assembly. -/
theorem selected_record_target_eq
    (G : Generic.HeldStoreGeometry horizon tr H)
    (S : Generic.SelectedSourceCalls tr H horizon)
    (hcoh : Coherent (tr.HonestBlocksAt H))
    (hrun : Consensus.Goldilocks.Growing.LocalRunWith
      law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {y z : Fin sp.n} {i m : Nat} {t u : Time}
    (ht : 0 ≤ t) (htb : t ≤ horizon) (hi : ∀ q < i, tr.time q ≤ t) (hy : y ∈ H t)
    (hu : 0 ≤ u) (hub : u ≤ horizon) (hm : ∀ q < m, tr.time q ≤ u) (hz : z ∈ H u)
    {h r : Nat} {E : AC.Blk sp.n (List (FG.Att sp.n))}
    (hE : E ∈ (tr.state z m).fg.tree)
    (hEh : ((tr.state z m).fg.σ E.root).h = h)
    (hET : ((tr.state z m).fg.σ E.root).Th = E.root)
    (hsources : ∀ k < i, ∀ att, tr.SignAt y k att → att.h = h →
      ∀ C, tr.CallAt y k (.fg (.attest C (some att))) →
        Compatible (tr.HonestBlocksAt H) C E)
    (hr : (tr.state y i).record.target h = some r ∨
      r ∈ (tr.state y i).record.timeout h) : r = E.root := by
  obtain ⟨k, hki, att, hs, hah, har⟩ :=
    (Generic.client_record_origin_with hrun ht hy h r i hi).1 hr
  obtain ⟨C, hc⟩ := hs
  have hkt := hi k hki
  have hyk := hrun.antitone hkt hy
  obtain ⟨j, hjk, hrep, htime, B, hB, hBr, hBC, hBh, hBT⟩ :=
    Generic.selected_sign_from_report_of_geometry G S hrun hyk (hkt.trans htb) hc
  have hyj : y ∈ H (tr.time j) := htime ▸ hyk
  have hBE : Compatible (tr.HonestBlocksAt H) B E := by
    have anc : Anc (tr.HonestBlocksAt H) B C :=
      hBC.mono (fun X hX => ⟨y, j, tr.time j, hrun.time_nonneg j,
        fun q hq => hrun.time_mono hq.le, hyj, hX⟩)
    rcases hsources k hki att ⟨C, hc⟩ hah C hc with hCE | hEC
    · exact Or.inl (anc.trans hCE)
    · exact Anc.total hcoh anc hEC
  have eq := selected_entry_root_eq G (hrun.time_nonneg j)
    (htime.trans_le (hkt.trans htb)) (fun q hq => hrun.time_mono hq.le) hyj
    hu hub hm hz hB hE hBE (hBh.trans (hah.trans hEh.symm)) hBT hET
  exact har.symm.trans (hBr.symm.trans eq)

/-- Compatible earlier sources rule out a timeout at the current signing.
Only recorded targets are needed: a different target is the sole way a
successful height-pair creation can set the timeout flag. -/
theorem selected_timeout_false_of_sign
    (G : Generic.HeldStoreGeometry horizon tr H)
    (S : Generic.SelectedSourceCalls tr H horizon)
    (hcoh : Coherent (tr.HonestBlocksAt H))
    (hrun : Consensus.Goldilocks.Growing.LocalRunWith
      law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {y : Fin sp.n} {k : Nat} {C : AC.Blk sp.n (List (FG.Att sp.n))} {att : FG.Att sp.n}
    (hy : y ∈ H (tr.time k)) (hkb : tr.time k ≤ horizon)
    (hc : tr.CallAt y k (.fg (.attest C (some att))))
    (hsources : ∀ j < k, ∀ a, tr.SignAt y j a → a.h = att.h →
      ∀ B, tr.CallAt y j (.fg (.attest B (some a))) →
        Compatible (tr.HonestBlocksAt H) B C) : att.timeout = false := by
  have ht := hrun.time_nonneg k
  have hle : ∀ q < k, tr.time q ≤ tr.time k := fun q hq => hrun.time_mono hq.le
  obtain ⟨j, rfl, hrep, htime, hfg⟩ := S.source y k C att hy hkb hc
  have hC : C ∈ (tr.state y (j + 1)).fg.tree := by
    rw [hfg]
    exact Generic.selected_report_held_of_geometry G S (hrun.time_nonneg j)
      (htime.trans_le hkb) (fun q hq => hrun.time_mono hq.le) (htime ▸ hy) hrep
  obtain ⟨E, hE, hEr, hEC, hEh, hET⟩ :=
    Generic.selected_signed_entry_of_geometry G hrun hy hkb hc hC
  have hcl := (hrun.cutLaw y (j + 1) _ hc hy).1
  obtain ⟨_, _, hah, haT, _, _, hne, _, htimeout⟩ := FG.Record.createAtt_some hcl
  apply htimeout.mpr
  cases he : (tr.state y (j + 1)).record.target att.h with
  | none => rfl
  | some r =>
    have eq := selected_record_target_eq G S hcoh hrun ht hkb hle hy
      ht hkb hle hy hE hEh hET (fun q hq a hs hah B hb => by
        have hBC := hsources q hq a hs hah B hb
        have anc : Anc (tr.HonestBlocksAt H) E C :=
          hEC.mono (fun X hX => ⟨y, j + 1, tr.time (j + 1), ht, hle, hy, hX⟩)
        rcases hBC with h | h
        · exact Anc.total hcoh h anc
        · exact Or.inr (anc.trans h)) (Or.inl he)
    exact (hne (by rw [he, eq, hEr])).elim

private theorem selected_record_step
    (hrun : Consensus.Goldilocks.Growing.LocalRunWith
      law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {y : Fin sp.n} (i : Nat) (hy : y ∈ H (tr.time i)) :
    (tr.state y (i + 1)).record = (tr.state y i).record ∨
      ∃ att, tr.SignAt y i att ∧
        (tr.state y (i + 1)).record = (tr.state y i).record.recordAtt att := by
  by_cases hc : ∃ c, tr.CallAt y i c
  · obtain ⟨c, hc⟩ := hc
    have hlaw := hrun.cutLaw y i c hc hy
    have hsucc := tr.state_succ_of_call hc
    cases c with
    | ac ell => exact Or.inl (by rw [hsucc]; exact hlaw.2.2.2)
    | fg ell =>
      rcases ell with ⟨B, _ | _⟩ | a' | ⟨C, _ | a'⟩
      · exact Or.inl (by rw [hsucc, hlaw.2])
      · exact Or.inl (by rw [hsucc]; exact hlaw.2.2.2)
      · exact Or.inl (by rw [hsucc]; exact hlaw.2.2)
      · exact Or.inl (by rw [hsucc, hlaw.2])
      · exact Or.inr ⟨a', ⟨C, hc⟩, hsucc ▸ (FG.Record.createAtt_some hlaw.1).2.1⟩
  · exact Or.inl (by rw [tr.state_succ_of_not fun c hc' => hc ⟨c, hc'⟩])

/-- Compatible signing sources leave no recorded timeout at the observed height. -/
theorem selected_timeout_empty_before
    (G : Generic.HeldStoreGeometry horizon tr H)
    (S : Generic.SelectedSourceCalls tr H horizon)
    (hcoh : Coherent (tr.HonestBlocksAt H))
    (hrun : Consensus.Goldilocks.Growing.LocalRunWith
      law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {y : Fin sp.n} {i : Nat} {t : Time}
    (ht : 0 ≤ t) (htb : t ≤ horizon) (hi : ∀ q < i, tr.time q ≤ t) (hy : y ∈ H t)
    {h : Nat}
    (hsources : ∀ k < i, ∀ att, tr.SignAt y k att → att.h = h →
      ∀ C, tr.CallAt y k (.fg (.attest C (some att))) →
        ∀ j < k, ∀ a, tr.SignAt y j a → a.h = att.h →
          ∀ B, tr.CallAt y j (.fg (.attest B (some a))) →
            Compatible (tr.HonestBlocksAt H) B C) :
    (tr.state y i).record.timeout h = ∅ := by
  induction i with
  | zero =>
    rw [Trace.state, hrun.init y (hrun.antitone ht hy)]
    rfl
  | succ i ih =>
    have hi' : ∀ q < i, tr.time q ≤ t := fun q hq => hi q (by omega)
    have hold := ih hi' (fun k hk => hsources k (by omega))
    rcases selected_record_step hrun i (hrun.antitone (hi i (by omega)) hy) with
      he | ⟨att, ⟨C, hc⟩, he⟩
    · rw [he]; exact hold
    rw [he]
    by_cases hah : att.h = h
    · have hfalse := selected_timeout_false_of_sign G S hcoh hrun
        (hrun.antitone (hi i (by omega)) hy) ((hi i (by omega)).trans htb) hc
        (hsources i (by omega) att ⟨C, hc⟩ hah C hc)
      simpa only [FG.Record.recordAtt, hfalse, Bool.false_eq_true, ↓reduceIte] using hold
    · dsimp only [FG.Record.recordAtt]
      split_ifs <;> simpa only [Function.update_of_ne (Ne.symm hah)] using hold

/-- A selected signing agrees with an observed same-height entry on a compatible source. -/
theorem selected_row_target_of_sign
    (G : Generic.HeldStoreGeometry horizon tr H)
    (S : Generic.SelectedSourceCalls tr H horizon)
    (hcoh : Coherent (tr.HonestBlocksAt H))
    (hrun : Consensus.Goldilocks.Growing.LocalRunWith
      law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {z y : Fin sp.n} {j m : Nat} {t : Time}
    {att : FG.Att sp.n} {C T : AC.Blk sp.n (List (FG.Att sp.n))}
    (hz : z ∈ H (tr.time j)) (hjb : tr.time j ≤ horizon)
    (hc : tr.CallAt z j (.fg (.attest C (some att))))
    (ht : 0 ≤ t) (htb : t ≤ horizon) (hm : ∀ q < m, tr.time q ≤ t) (hy : y ∈ H t)
    (hT : T ∈ (tr.state y m).fg.tree)
    (hTe : ((tr.state y m).fg.σ T.root).Th = T.root)
    (hatt : att.h = ((tr.state y m).fg.σ T.root).h)
    (hCT : Compatible (tr.HonestBlocksAt H) C T)
    (hsources : ∀ k < j, ∀ a, tr.SignAt z k a → a.h = att.h →
      ∀ B, tr.CallAt z k (.fg (.attest B (some a))) →
        Compatible (tr.HonestBlocksAt H) B C) :
    att.val = z ∧ att.T = T.root ∧ att.timeout = false := by
  obtain ⟨r, hrj, hrep, htime, E, hE, hEr, hEC, hEh, hET⟩ :=
    Generic.selected_sign_from_report_of_geometry G S hrun hz hjb hc
  have hzr : z ∈ H (tr.time r) := htime ▸ hz
  have hEC' : Anc (tr.HonestBlocksAt H) E C :=
    hEC.mono (fun W hW => ⟨z, r, tr.time r, hrun.time_nonneg r,
      fun q hq => hrun.time_mono hq.le, hzr, hW⟩)
  have hcomp : Compatible (tr.HonestBlocksAt H) E T := by
    rcases hCT with h | h
    · exact Or.inl (hEC'.trans h)
    · exact Anc.total hcoh hEC' h
  have heq := selected_entry_root_eq G (hrun.time_nonneg r)
    (htime.trans_le hjb) (fun q hq => hrun.time_mono hq.le) hzr
    ht htb hm hy hE hT hcomp (hEh.trans hatt) hET hTe
  exact ⟨(FG.Record.createAtt_some (hrun.cutLaw z j _ hc hz).1).1,
    hEr.symm.trans heq, selected_timeout_false_of_sign G S hcoh hrun hz hjb hc hsources⟩

/-- Equal-justification safety identifies a historical lock with any currently
held justification at that height, including pending-pair origins. -/
theorem selected_lock_eq_justified
    (G : Generic.HeldStoreGeometry horizon tr H)
    (S : Generic.SelectedSourceCalls tr H horizon)
    (hrun : Consensus.Goldilocks.Growing.LocalRunWith
      law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {y : Fin sp.n} {i : Nat} {t : Time}
    (ht : 0 ≤ t) (htb : t ≤ horizon) (hi : ∀ q < i, tr.time q ≤ t) (hy : y ∈ H t)
    (hjust : ∀ W ∈ (tr.state y i).fg.tree, ∀ D ∈ (tr.state y i).fg.tree,
      ((tr.state y i).fg.σ W.root).hj = ((tr.state y i).fg.σ D.root).hj →
        ((tr.state y i).fg.σ W.root).J = ((tr.state y i).fg.σ D.root).J)
    {h r : Nat} (hl : (tr.state y i).record.lock h = some r)
    {D : AC.Blk sp.n (List (FG.Att sp.n))} (hD : D ∈ (tr.state y i).fg.tree)
    (hDh : ((tr.state y i).fg.σ D.root).hj = h) :
    r = ((tr.state y i).fg.σ D.root).J := by
  have source : ∀ z k C att, z ∈ H (tr.time k) → tr.time k ≤ horizon →
      tr.CallAt z k (.fg (.attest C (some att))) → C ∈ (tr.state z k).fg.tree := by
    intro z k C att hz hkb hc
    obtain ⟨j, rfl, hrep, htime, hfg⟩ := S.source z k C att hz hkb hc
    rw [hfg]
    exact Generic.selected_report_held_of_geometry G S (hrun.time_nonneg j)
      (htime.trans_le hkb) (fun q hq => hrun.time_mono hq.le) (htime ▸ hz) hrep
  obtain ⟨k, hk, W, hW, hWh, hWr⟩ :=
    Generic.selected_lock_justified_before G hrun source ht htb hi hy hl
  have hWi := G.tree_mono y i t ht htb hi hy k hk.le hW
  have he := G.shared_state y k t y i t ht htb (fun q hq => hi q (hq.trans hk)) hy
    ht htb hi hy W hW hWi
  rw [he] at hWh hWr
  exact hWr.symm.trans (hjust W hWi D hD (hWh.trans hDh.symm))

/-- The selected client signs the exact finality pair of its held entry when
earlier predecessor sources agree and its lock store has justified-root safety. -/
theorem selected_row_of_sign
    (G : Generic.HeldStoreGeometry horizon tr H)
    (S : Generic.SelectedSourceCalls tr H horizon)
    (hcoh : Coherent (tr.HonestBlocksAt H))
    (hrun : Consensus.Goldilocks.Growing.LocalRunWith
      law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {z y : Fin sp.n} {j m : Nat} {t : Time}
    {att : FG.Att sp.n} {C T : AC.Blk sp.n (List (FG.Att sp.n))}
    (hz : z ∈ H (tr.time j)) (hjb : tr.time j ≤ horizon)
    (hc : tr.CallAt z j (.fg (.attest C (some att))))
    (ht : 0 ≤ t) (htb : t ≤ horizon) (hm : ∀ q < m, tr.time q ≤ t) (hy : y ∈ H t)
    (hT : T ∈ (tr.state y m).fg.tree)
    (hTe : ((tr.state y m).fg.σ T.root).Th = T.root)
    (hatt : att.h = ((tr.state y m).fg.σ T.root).h)
    (hCT : Compatible (tr.HonestBlocksAt H) C T)
    (hsources : ∀ k < j, ∀ a, tr.SignAt z k a → a.h = att.h →
      ∀ B, tr.CallAt z k (.fg (.attest B (some a))) →
        Compatible (tr.HonestBlocksAt H) B C)
    (hjust : ∀ W ∈ (tr.state z j).fg.tree, ∀ D ∈ (tr.state z j).fg.tree,
      ((tr.state z j).fg.σ W.root).hj = ((tr.state z j).fg.σ D.root).hj →
        ((tr.state z j).fg.σ W.root).J = ((tr.state z j).fg.σ D.root).J)
    (hprev : ((tr.state y m).fg.σ T.root).previousHeightJustified →
      ∀ k < j, ∀ a, tr.SignAt z k a → a.h = ((tr.state y m).fg.σ T.root).hj →
        ∀ B, tr.CallAt z k (.fg (.attest B (some a))) →
          Compatible (tr.HonestBlocksAt H) B T)
    (hpairs : ((tr.state y m).fg.σ T.root).previousHeightJustified →
      ∀ k < j, ∀ a, tr.SignAt z k a → a.h = ((tr.state y m).fg.σ T.root).hj →
        ∀ B, tr.CallAt z k (.fg (.attest B (some a))) →
          ∀ l < k, ∀ b, tr.SignAt z l b → b.h = a.h →
            ∀ D, tr.CallAt z l (.fg (.attest D (some b))) →
              Compatible (tr.HonestBlocksAt H) D B) :
    att.val = z ∧ att.T = T.root ∧ att.timeout = false ∧
      (((tr.state y m).fg.σ T.root).previousHeightJustified →
        att.fin = some (((tr.state y m).fg.σ T.root).hj,
          ((tr.state y m).fg.σ T.root).J)) := by
  obtain ⟨hv, hroot, htimeout⟩ :=
    selected_row_target_of_sign G S hcoh hrun hz hjb hc ht htb hm hy hT hTe hatt hCT hsources
  have hj0 := hrun.time_nonneg j
  have hjle : ∀ q < j, tr.time q ≤ tr.time j := fun q hq => hrun.time_mono hq.le
  have hC : C ∈ (tr.state z j).fg.tree := by
    obtain ⟨r, rfl, hrep, htime, hfg⟩ := S.source z j C att hz hjb hc
    rw [hfg]
    exact Generic.selected_report_held_of_geometry G S (hrun.time_nonneg r)
      (htime.trans_le hjb) (fun q hq => hrun.time_mono hq.le) (htime ▸ hz) hrep
  obtain ⟨E, hE, hEr, _, _, _⟩ :=
    Generic.selected_signed_entry_of_geometry G hrun hz hjb hc hC
  have he : E = T := hcoh.1 ⟨z, j, tr.time j, hj0, hjle, hz, hE⟩
    ⟨y, m, t, ht, hm, hy, hT⟩ (hEr.trans hroot)
  subst E
  have hshared := G.shared_state z j (tr.time j) y m t hj0 hjb hjle hz ht htb hm hy T hE hT
  have hcl := (hrun.cutLaw z j _ hc hz).1
  obtain ⟨_, _, haT, hfin, _, _⟩ := createAtt_fields hcl
  have hinput : ((tr.state z j).fg.σ C.root).Th = T.root := by
    have hentry := (G.entry z j (tr.time j) hj0 hjb hjle hz C hC).1
    obtain ⟨X, hX, hXr, _, _, hXT⟩ := hentry
    have hh := (Healing.Store.createAtt_eq hcl).2
    change att.T = ((tr.state z j).fg.σ ((tr.state z j).fg.σ C.root).Th).Th at hh
    rw [← hXr] at hh
    exact hXT.symm.trans (hh.symm.trans hroot)
  refine ⟨hv, hroot, htimeout, fun hb => ?_⟩
  rw [hfin, hinput, hshared]
  obtain ⟨J, hJ, hJr, hJT, hcase⟩ := G.J_entry y m t ht htb hm hy T hT
  have hJh : ((tr.state y m).fg.σ J.root).h = ((tr.state y m).fg.σ T.root).hj := by
    rcases hcase with ⟨_, hzero⟩ | ⟨hh, _⟩
    · have hp := hb.1
      rw [hzero] at hp
      omega
    · exact hh
  have hJT' : ((tr.state y m).fg.σ J.root).Th = J.root := by
    rcases hcase with ⟨_, hzero⟩ | ⟨_, hself⟩
    · have hp := hb.1
      rw [hzero] at hp
      omega
    · exact hself
  have hJTg : Anc (tr.HonestBlocksAt H) J T :=
    hJT.mono (fun W hW => ⟨y, m, t, ht, hm, hy, hW⟩)
  have hperm : (tr.state z j).record.permits ((tr.state y m).fg.σ T.root).hj
      ((tr.state y m).fg.σ T.root).J := by
    refine ⟨?_, selected_timeout_empty_before G S hcoh hrun hj0 hjb hjle hz (hpairs hb), ?_⟩
    · cases heq : (tr.state z j).record.target ((tr.state y m).fg.σ T.root).hj with
      | none => exact Or.inl rfl
      | some r =>
        apply Or.inr
        congr 1
        have hr := selected_record_target_eq G S hcoh hrun hj0 hjb hjle hz ht htb hm hy
          hJ hJh hJT' (fun k hk a hs hah B hc => by
            rcases hprev hb k hk a hs hah B hc with h | h
            · exact Anc.total hcoh h hJTg
            · exact Or.inr (hJTg.trans h)) (Or.inl heq)
        exact hr.trans hJr
    · cases heq : (tr.state z j).record.lock ((tr.state y m).fg.σ T.root).hj with
      | none => exact Or.inl rfl
      | some r =>
        exact Or.inr (congrArg some ((selected_lock_eq_justified G S hrun hj0 hjb hjle hz
          hjust heq hE (congrArg (·.hj) hshared)).trans (congrArg (·.J) hshared)))
  unfold FG.Record.finalityPair
  simp only [hb, hperm, ↓reduceIte]

/-- **A record entry at a source height names the entry on every source chain.**
A target, timeout or lock entry at height `h` of an honest selected record names
the root of every self-entry at `h` below a block of `Src`, when `Src` is closed
downwards, pairwise compatible, and contains every report of the recorder by `t`
at height at least `h`. -/
theorem selected_record_entry_eq
    (G : Generic.HeldStoreGeometry horizon tr H)
    (S : Generic.SelectedSourceCalls tr H horizon)
    (hrun : Consensus.Goldilocks.Growing.LocalRunWith
      law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    (Src : AC.Blk sp.n (List (FG.Att sp.n)) → Prop)
    (hdown : ∀ B C, Anc (tr.HonestBlocksAt H) B C → Src C → Src B)
    (hpair : ∀ B C, Src B → Src C → Compatible (tr.HonestBlocksAt H) B C)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht0 : 0 ≤ t) (htb : t ≤ horizon)
    (hle : ∀ q < i, tr.time q ≤ t) (hy : y ∈ H t) {h r : Nat} (h1 : 1 ≤ h)
    (hsrc : ∀ k C, tr.time k ≤ t → Generic.ReportAt tr y k C →
      h ≤ ((tr.state y k).fg.σ C.root).h → Src C)
    (hr : (tr.state y i).record.target h = some r ∨ r ∈ (tr.state y i).record.timeout h ∨
      (tr.state y i).record.lock h = some r)
    {B E : AC.Blk sp.n (List (FG.Att sp.n))} (hB : Src B)
    (hEB : Anc (tr.HonestBlocksAt H) E B) {z : Fin sp.n} {m : Nat} {u : Time}
    (hu : 0 ≤ u) (hub : u ≤ horizon) (hlez : ∀ q < m, tr.time q ≤ u) (hz : z ∈ H u)
    (hE : E ∈ (tr.state z m).fg.tree) (hEh : ((tr.state z m).fg.σ E.root).h = h)
    (hET : ((tr.state z m).fg.σ E.root).Th = E.root) : r = E.root := by
  have hSE := hdown E B hEB hB
  -- the signed entry of a signature by `y` before `i`, with the signature's fields
  have signed : ∀ k < i, ∀ att, tr.SignAt y k att →
      ∃ X ∈ (tr.state y k).fg.tree, X.root = att.T ∧
        ((tr.state y k).fg.σ X.root).h = att.h ∧
        ((tr.state y k).fg.σ X.root).Th = X.root ∧
        att.fin = (tr.state y k).record.finalityPair ((tr.state y k).fg.σ X.root) ∧
        (h ≤ att.h → Src X) := by
    intro k hk att ⟨C, hc⟩
    have hkt := hle k hk
    have hyk := hrun.antitone hkt hy
    have hkb := hkt.trans htb
    have hk0 := hrun.time_nonneg k
    have hpk : ∀ q < k, tr.time q ≤ tr.time k := fun q hq => hrun.time_mono hq.le
    obtain ⟨i', rfl, hrep, htime, hfg⟩ := S.source y _ C att hyk hkb hc
    have hC := Generic.selected_report_held_of_geometry G S (htime ▸ hk0) (htime ▸ hkb)
      (fun q hq => hrun.time_mono hq.le) (htime ▸ hyk) hrep
    have hCk : C ∈ (tr.state y (i' + 1)).fg.tree := hfg ▸ hC
    obtain ⟨⟨X, hX, hXr, hXC, hXh, hXT⟩, _⟩ := G.entry y _ _ hk0 hkb hpk hyk C hCk
    have hcl := (hrun.cutLaw y _ _ hc hyk).1
    change (tr.state y (i' + 1)).record.createAtt y ((tr.state y (i' + 1)).fg.σ
      ((tr.state y (i' + 1)).fg.σ C.root).Th) = some (att, _) at hcl
    obtain ⟨_, _, hah, haT, hfp, _⟩ := FG.Record.createAtt_some hcl
    rw [← hXr] at hah haT hfp
    have hsub : (tr.state y (i' + 1)).fg.tree ⊆ tr.HonestBlocksAt H :=
      fun W hW => ⟨y, i' + 1, tr.time (i' + 1), hk0, hpk, hyk, hW⟩
    refine ⟨X, hX, (haT.trans (hXT.trans hXr.symm)).symm, hah.symm, hXT.trans hXr.symm, hfp, ?_⟩
    intro hha
    apply hdown X C (hXC.mono hsub)
    apply hsrc i' C (htime ▸ hkt) hrep
    rw [← hfg, ← hXh, ← hah]
    exact hha
  have rootEq : ∀ k < i, ∀ X ∈ (tr.state y k).fg.tree, Src X →
      ((tr.state y k).fg.σ X.root).h = h → ((tr.state y k).fg.σ X.root).Th = X.root →
      X.root = E.root := fun k hk X hX hSX hXh hXT =>
    selected_entry_root_eq G (hrun.time_nonneg k) ((hle k hk).trans htb)
      (fun q hq => hrun.time_mono hq.le) (hrun.antitone (hle k hk) hy) hu hub hlez hz
      hX hE (hpair X E hSX hSE) (hXh.trans hEh.symm) hXT hET
  have horig := Generic.client_record_origin_with hrun ht0 hy h r i hle
  rcases or_assoc.symm.mp hr with htarget | hl
  · obtain ⟨k, hk, att, hs, hah, har⟩ := horig.1 htarget
    obtain ⟨X, hX, hXr, hXh, hXT, _, hSX⟩ := signed k hk att hs
    rw [← har, ← hXr]
    exact rootEq k hk X hX (hSX hah.ge) (hXh.trans hah) hXT
  · obtain ⟨k, hk, att, hs, hfin⟩ := horig.2 hl
    obtain ⟨X, hX, _, hXh, _, hfp, hSX⟩ := signed k hk att hs
    have hkt := hle k hk
    have hyk := hrun.antitone hkt hy
    have hpk : ∀ q < k, tr.time q ≤ tr.time k := fun q hq => hrun.time_mono hq.le
    obtain ⟨Z, hZ, hZX, hZr, hZh, hZT⟩ := Generic.selected_finalityPair_entry G
      (hrun.time_nonneg k) (hkt.trans htb) hpk hyk hX (hfp.symm.trans hfin) h1
    have hha : h ≤ att.h := by
      rw [← hXh, ← hZh]
      exact (G.height y k _ (hrun.time_nonneg k) (hkt.trans htb) hpk hyk Z X hZX).1
    have hsub : (tr.state y k).fg.tree ⊆ tr.HonestBlocksAt H :=
      fun W hW => ⟨y, k, tr.time k, hrun.time_nonneg k, hpk, hyk, hW⟩
    rw [← hZr]
    exact rootEq k hk Z hZ (hdown Z X (hZX.mono hsub) (hSX hha)) hZh hZT

/-- A paired selected report yields a signature by its clock, including a
suppressed signing whose target was already recorded, once the reporter's
record lock at the target height is free or names the target. -/
theorem selected_sign_of_report_of_lock
    (G : Generic.HeldStoreGeometry horizon tr H)
    (S : Generic.SelectedSourceCalls tr H horizon)
    (hrun : Consensus.Goldilocks.Growing.LocalRunWith
      law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {z y : Fin sp.n} {r m : Nat} {t : Time}
    {C T : AC.Blk sp.n (List (FG.Att sp.n))}
    (hz : z ∈ H (tr.time r)) (hrb : tr.time r ≤ horizon)
    (hrep : Generic.ReportAt tr z r C)
    {signed : Option (FG.Att sp.n)}
    (hc : tr.CallAt z (r + 1) (.fg (.attest C signed)))
    (htime : tr.time (r + 1) = tr.time r)
    (hfg : (tr.state z (r + 1)).fg = (tr.state z r).fg)
    (ht : 0 ≤ t) (htb : t ≤ horizon) (hm : ∀ q < m, tr.time q ≤ t) (hy : y ∈ H t)
    (hT : T ∈ (tr.state y m).fg.tree)
    (hTe : ((tr.state y m).fg.σ T.root).Th = T.root)
    (hTC : Anc (tr.HonestBlocksAt H) T C)
    (hCh : ((tr.state z r).fg.σ C.root).h = ((tr.state y m).fg.σ T.root).h)
    (hlock : (tr.state z (r + 1)).record.lock ((tr.state y m).fg.σ T.root).h = none ∨
      (tr.state z (r + 1)).record.lock ((tr.state y m).fg.σ T.root).h = some T.root) :
    ∃ j att, tr.SignAt z j att ∧ tr.time j ≤ tr.time r ∧
      att.h = ((tr.state y m).fg.σ T.root).h ∧ att.T = T.root := by
  have hr0 := hrun.time_nonneg r
  have hrle : ∀ q < r, tr.time q ≤ tr.time r := fun q hq => hrun.time_mono hq.le
  have hsle : ∀ q < r + 1, tr.time q ≤ tr.time r := fun q hq => hrun.time_mono (by omega)
  have hz' : z ∈ H (tr.time (r + 1)) := htime ▸ hz
  have hC := Generic.selected_report_held_of_geometry G S hr0 hrb hrle hz hrep
  have hCs : C ∈ (tr.state z (r + 1)).fg.tree := hfg ▸ hC
  have hTCs := G.lift_anc z (r + 1) (tr.time r) hr0 hrb hsle hz T C hTC hCs
  have hTs : T ∈ (tr.state z (r + 1)).fg.tree := by
    by_cases he : T = C
    · exact he ▸ hCs
    · exact (Anc.mem hTCs he).1
  have hshared := G.shared_state z (r + 1) (tr.time r) y m t hr0 hrb hsle hz
    ht htb hm hy T hTs hT
  have hCTh : ((tr.state z (r + 1)).fg.σ C.root).Th = T.root := by
    have he := (G.height z (r + 1) (tr.time r) hr0 hrb hsle hz T C hTCs).2
      (by rw [hfg, hCh, ← hshared, hfg])
    exact he.trans ((congrArg (·.Th) hshared).trans hTe)
  cases signed with
  | some att =>
    have hcl := (hrun.cutLaw z (r + 1) _ hc hz').1
    change (tr.state z (r + 1)).record.createAtt z
      ((tr.state z (r + 1)).fg.σ ((tr.state z (r + 1)).fg.σ C.root).Th) = _ at hcl
    rw [hCTh, hshared] at hcl
    exact ⟨r + 1, att, ⟨C, hc⟩, htime.le, (FG.Record.createAtt_some hcl).2.2.1,
      (FG.Record.createAtt_some hcl).2.2.2.1.trans hTe⟩
  | none =>
    have hcl := (hrun.cutLaw z (r + 1) _ hc hz').1
    change (tr.state z (r + 1)).record.createAtt z
      ((tr.state z (r + 1)).fg.σ ((tr.state z (r + 1)).fg.σ C.root).Th) = none at hcl
    rw [hCTh, hshared] at hcl
    rcases FG.Record.createAtt_eq_none.1 hcl with ⟨hl, hne⟩ | hb
    · rcases hlock with h | h
      · exact (hl h).elim
      · rw [hTe] at hne
        exact (hne h).elim
    · obtain ⟨k, hk, att, hs, hah, haT⟩ :=
        (Generic.client_record_origin_with hrun hr0 hz _ _ (r + 1) hsle).1 hb
      exact ⟨k, att, hs, hsle k hk, hah, haT.trans hTe⟩

/-- A paired selected report yields a signature by its clock, including a
suppressed signing whose target was already recorded. Lock permission follows
from frame kind and justified-root safety, not a row conclusion. -/
theorem selected_sign_of_report
    (G : Generic.HeldStoreGeometry horizon tr H)
    (S : Generic.SelectedSourceCalls tr H horizon)
    (hcoh : Coherent (tr.HonestBlocksAt H))
    (hrun : Consensus.Goldilocks.Growing.LocalRunWith
      law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {z y : Fin sp.n} {r m : Nat} {t : Time}
    {C T : AC.Blk sp.n (List (FG.Att sp.n))}
    (hz : z ∈ H (tr.time r)) (hrb : tr.time r ≤ horizon)
    (hrep : Generic.ReportAt tr z r C)
    {signed : Option (FG.Att sp.n)}
    (hc : tr.CallAt z (r + 1) (.fg (.attest C signed)))
    (htime : tr.time (r + 1) = tr.time r)
    (hfg : (tr.state z (r + 1)).fg = (tr.state z r).fg)
    (ht : 0 ≤ t) (htb : t ≤ horizon) (hm : ∀ q < m, tr.time q ≤ t) (hy : y ∈ H t)
    (hT : T ∈ (tr.state y m).fg.tree)
    (hTe : ((tr.state y m).fg.σ T.root).Th = T.root)
    (hTC : Anc (tr.HonestBlocksAt H) T C)
    (hCh : ((tr.state z r).fg.σ C.root).h = ((tr.state y m).fg.σ T.root).h)
    (hfinal : ∀ W ∈ (tr.state z (r + 1)).fg.tree,
      (tr.state z (r + 1)).fg.hj < ((tr.state z (r + 1)).fg.σ W.root).h →
        (tr.state z (r + 1)).fg.Anc (tr.state z (r + 1)).fg.F W)
    (hjust : ∀ W ∈ (tr.state z (r + 1)).fg.tree,
      ∀ D ∈ (tr.state z (r + 1)).fg.tree,
      ((tr.state z (r + 1)).fg.σ W.root).hj = ((tr.state z (r + 1)).fg.σ D.root).hj →
        ((tr.state z (r + 1)).fg.σ W.root).J = ((tr.state z (r + 1)).fg.σ D.root).J)
    (hkind : (tr.state z (r + 1)).fg.hj < ((tr.state y m).fg.σ T.root).h ∨
      ((tr.state z (r + 1)).fg.hj = ((tr.state y m).fg.σ T.root).h ∧
        (tr.state z (r + 1)).fg.Anc (tr.state z (r + 1)).fg.J C)) :
    ∃ j att, tr.SignAt z j att ∧ tr.time j ≤ tr.time r ∧
      att.h = ((tr.state y m).fg.σ T.root).h ∧ att.T = T.root := by
  have hr0 := hrun.time_nonneg r
  have hsle : ∀ q < r + 1, tr.time q ≤ tr.time r := fun q hq => hrun.time_mono (by omega)
  have hC := Generic.selected_report_held_of_geometry G S hr0 hrb
    (fun q hq => hrun.time_mono hq.le) hz hrep
  have hCs : C ∈ (tr.state z (r + 1)).fg.tree := hfg ▸ hC
  have hTCs := G.lift_anc z (r + 1) (tr.time r) hr0 hrb hsle hz T C hTC hCs
  have hTs : T ∈ (tr.state z (r + 1)).fg.tree := by
    by_cases he : T = C
    · exact he ▸ hCs
    · exact (Anc.mem hTCs he).1
  have hshared := G.shared_state z (r + 1) (tr.time r) y m t hr0 hrb hsle hz
    ht htb hm hy T hTs hT
  have source : ∀ y k C att, y ∈ H (tr.time k) → tr.time k ≤ horizon →
      tr.CallAt y k (.fg (.attest C (some att))) → C ∈ (tr.state y k).fg.tree := by
    intro y k C att hy hkb hc
    obtain ⟨j, rfl, hrep, htime, hfg⟩ := S.source y k C att hy hkb hc
    rw [hfg]
    exact Generic.selected_report_held_of_geometry G S (hrun.time_nonneg j)
      (htime.trans_le hkb) (fun q hq => hrun.time_mono hq.le) (htime ▸ hy) hrep
  have hlock := Generic.selected_lock_free_or_entry_of_frame G hrun hcoh source
    hr0 hrb hsle hz hfinal hjust hCs (by rw [hfg]; exact hCh)
    ((congrArg (·.Th) hshared).trans hTe) (congrArg (·.h) hshared) hTCs hkind
  exact selected_sign_of_report_of_lock G S hrun hz hrb hrep hc htime hfg ht htb hm hy hT
    hTe hTC hCh hlock

/-- A selected report supplies an exact historical row once the actual
signing-cut safety and source comparisons have been produced. -/
theorem selected_row_of_report
    (G : Generic.HeldStoreGeometry horizon tr H)
    (S : Generic.SelectedSourceCalls tr H horizon)
    (hcoh : Coherent (tr.HonestBlocksAt H))
    (hrun : Consensus.Goldilocks.Growing.LocalRunWith
      law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {z y : Fin sp.n} {r m : Nat} {t : Time}
    {C T : AC.Blk sp.n (List (FG.Att sp.n))}
    (hz : z ∈ H (tr.time r)) (hrb : tr.time r ≤ horizon)
    (hrep : Generic.ReportAt tr z r C)
    {signed : Option (FG.Att sp.n)}
    (hc : tr.CallAt z (r + 1) (.fg (.attest C signed)))
    (htime : tr.time (r + 1) = tr.time r)
    (hfg : (tr.state z (r + 1)).fg = (tr.state z r).fg)
    (ht : 0 ≤ t) (htb : t ≤ horizon) (hm : ∀ q < m, tr.time q ≤ t) (hy : y ∈ H t)
    (hT : T ∈ (tr.state y m).fg.tree)
    (hTe : ((tr.state y m).fg.σ T.root).Th = T.root)
    (hTC : Anc (tr.HonestBlocksAt H) T C)
    (hCh : ((tr.state z r).fg.σ C.root).h = ((tr.state y m).fg.σ T.root).h)
    (hfinal : ∀ W ∈ (tr.state z (r + 1)).fg.tree,
      (tr.state z (r + 1)).fg.hj < ((tr.state z (r + 1)).fg.σ W.root).h →
        (tr.state z (r + 1)).fg.Anc (tr.state z (r + 1)).fg.F W)
    (hjust : ∀ j, tr.time j ≤ tr.time r →
      ∀ W ∈ (tr.state z j).fg.tree, ∀ D ∈ (tr.state z j).fg.tree,
      ((tr.state z j).fg.σ W.root).hj = ((tr.state z j).fg.σ D.root).hj →
        ((tr.state z j).fg.σ W.root).J = ((tr.state z j).fg.σ D.root).J)
    (hkind : (tr.state z (r + 1)).fg.hj < ((tr.state y m).fg.σ T.root).h ∨
      ((tr.state z (r + 1)).fg.hj = ((tr.state y m).fg.σ T.root).h ∧
        (tr.state z (r + 1)).fg.Anc (tr.state z (r + 1)).fg.J C))
    (hsources : ∀ j att, tr.SignAt z j att → tr.time j ≤ tr.time r →
      att.h = ((tr.state y m).fg.σ T.root).h →
      ∀ B, tr.CallAt z j (.fg (.attest B (some att))) →
        Compatible (tr.HonestBlocksAt H) B T ∧
        (∀ k < j, ∀ a, tr.SignAt z k a → a.h = att.h →
          ∀ D, tr.CallAt z k (.fg (.attest D (some a))) →
            Compatible (tr.HonestBlocksAt H) D B))
    (hprev : ((tr.state y m).fg.σ T.root).previousHeightJustified →
      ∀ j, tr.time j ≤ tr.time r →
        ∀ k < j, ∀ a, tr.SignAt z k a → a.h = ((tr.state y m).fg.σ T.root).hj →
          ∀ B, tr.CallAt z k (.fg (.attest B (some a))) →
            Compatible (tr.HonestBlocksAt H) B T ∧
            (∀ l < k, ∀ b, tr.SignAt z l b → b.h = a.h →
              ∀ D, tr.CallAt z l (.fg (.attest D (some b))) →
                Compatible (tr.HonestBlocksAt H) D B)) :
    ∃ j att, tr.SignAt z j att ∧ tr.time j ≤ tr.time r ∧ att.val = z ∧
      att.h = ((tr.state y m).fg.σ T.root).h ∧ att.T = T.root ∧ att.timeout = false ∧
      (((tr.state y m).fg.σ T.root).previousHeightJustified →
        att.fin = some (((tr.state y m).fg.σ T.root).hj,
          ((tr.state y m).fg.σ T.root).J)) := by
  obtain ⟨j, att, hs, hjr, hah, _⟩ := selected_sign_of_report G S hcoh hrun hz hrb hrep hc
    htime hfg ht htb hm hy hT hTe hTC hCh hfinal (hjust _ htime.le) hkind
  obtain ⟨B, hb⟩ := hs
  obtain ⟨hBT, hpair⟩ := hsources j att ⟨B, hb⟩ hjr hah B hb
  obtain ⟨hv, hroot, htimeout, hfin⟩ := selected_row_of_sign G S hcoh hrun
    (hrun.antitone hjr hz) (hjr.trans hrb) hb ht htb hm hy hT hTe hah hBT hpair
    (hjust j hjr) (fun hp k hk a ha hah D hd => (hprev hp j hjr k hk a ha hah D hd).1)
    (fun hp k hk a ha hah D hd => (hprev hp j hjr k hk a ha hah D hd).2)
  exact ⟨j, att, ⟨B, hb⟩, hjr, hv, hah, hroot, htimeout, hfin⟩

end Consensus.Goldilocks.Healing.Growing

end
