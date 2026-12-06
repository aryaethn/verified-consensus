module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingLeaves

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

end Consensus.Goldilocks.Healing.Growing

end
