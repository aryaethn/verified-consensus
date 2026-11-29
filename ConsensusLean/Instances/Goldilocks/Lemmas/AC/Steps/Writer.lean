module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Pool
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVoteTransfer
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks AC: the writer's pool holds the voter's slot-`s` votes (A1.2, A1.8 (d))

Under `Sync[t_s, τ]`, every slot-`s` vote that an honest voter `y` of slot `s + 1` holds up to its
vote at `τ ≤ t_s + 5Δ` was admitted (and so forwarded) at a time in `[t_s, τ]`, and an honest
writer `X` whose update of slot `s` runs at `t_s + 6Δ` (joined) processed it before: it is in
`X`'s pool, or `X`'s two-vote cap refused it and the pool holds two distinct votes of its
validator (`writer_poolU`). A slot-`s` vote of `y`'s merged view is in `y`'s pool at the read
point, or is a declared head vote counted there because `y`'s pool holds two distinct votes of its
validator (`merged_declared_backing`); either way `X`'s pool covers it (`writer_merged`, A1.8's
condition (d)). -/

namespace Consensus.Goldilocks.AC

variable {wm : AC.WriteMode}

variable {FGP : Type} {sp : ACParams} {H : Set (Fin sp.n)}
  {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP} {proposer : Nat → Fin sp.n}

/-! ## The AC functions -/

theorem admitVote_restartTime (A : ACState sp.n) (t : Time) (v : Vote sp.n) :
    (admitVote sp A t v).restartTime = A.restartTime := by
  rw [admitVote_state]

private theorem optimistic_restartTime (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    (optimisticConfirmation sp A Φ t).restartTime = A.restartTime := by
  unfold optimisticConfirmation
  split
  · rfl
  · exact (updateLatestConfirmed_keeps _ Φ _).2

/-- `try_vote` with the unlock given keeps the restart time. -/
theorem tryVote_restartTimeWith
    {L : Set Lock} (x : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) : (tryVoteWithM sp wm x L A Φ t).1.restartTime = A.restartTime := by
  unfold tryVoteWithM tryVoteWith
  dsimp only
  split_ifs <;>
    simp only [optimistic_restartTime,
      admitVote_restartTime]

theorem updateConfirmation_restartTime (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time)
    (s : Nat) : (updateConfirmation sp A Φ t s).restartTime = A.restartTime := by
  exact (updateConfirmation_keeps A Φ t s).2

/-- A tick leaves the restart time, with the unlock given. -/
theorem onTick_restartTimeWith
    {L : Set Lock} (x : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) : (acOnTickWithM sp wm x L A Φ t).1.restartTime = A.restartTime := by
  unfold acOnTickWithM
  dsimp only
  split
  · rfl
  · split
    · rw [updateConfirmationM_field ACState.restartTime (fun _ _ => rfl),
        updateConfirmation_restartTime]
      split <;> first | exact tryVote_restartTimeWith (wm := wm) _ _ _ _ | rfl
    · split <;> first | exact tryVote_restartTimeWith (wm := wm) _ _ _ _ | rfl

theorem optimistic_pool (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    (optimisticConfirmation sp A Φ t).pool = A.pool := by
  unfold optimisticConfirmation updateLatestConfirmed
  split
  · rfl
  · split_ifs <;> rfl

/-! ## Over an AC trace -/

/-- An honest vote is cast at most `Δ` after the start of its slot (`try_vote`'s guard), with the
unlock given. -/
private theorem cast_time_leU
    {u : Nat → Set Lock} {ini} (hr : ACLocalRunU wm u H U tr ini) {y : Fin sp.n}
    (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hc : CastAt tr y i ℓ e) : tr.time i ≤ sp.ts (sp.slot (tr.time i)) + sp.Δ := by
  have hv : ∀ (A : ACState sp.n) (t : Time), (tryVoteWithM sp wm y (u i) A ℓ.frame t).2 ≠ [] →
      t ≤ sp.ts (sp.slot t) + sp.Δ := by
    intro A t h
    by_contra ht
    have hguard : ¬ joined sp A t ∨ A.votedSlot = sp.slot t ∨
        sp.ts (sp.slot t) + sp.Δ < t := Or.inr (Or.inr (lt_of_not_ge ht))
    simp only [tryVoteWithM, tryVoteWith, hguard, ite_true] at h
    exact h rfl
  have hΦ : FrameOK ℓ.frame := by
    rcases hr.frameLaw y hy i ℓ hc.1 with ⟨-, Φ₀, -, -, h⟩ | ⟨j, ℓ', -, -, -, h⟩ <;>
      exact h.1.1
  obtain ⟨hc, he⟩ := hc
  have hx := hr.exec i ℓ hc.2 (hc.1 ▸ hy)
  rw [hc.1] at hx
  have hne : (stepWithM sp wm y (u i) (tr.state y i) ℓ.frame (tr.time i)
      ℓ.call).2 ≠ [] := by
    rw [hx]; exact List.ne_nil_of_mem he
  generalize tr.state y i = A at hne
  generalize ℓ.call = c at hne
  cases c with
  | tick =>
    change (acOnTickWithM sp wm y (u i) A ℓ.frame (tr.time i)).2 ≠ [] at hne
    unfold acOnTickWithM at hne
    dsimp only at hne
    split at hne
    · exact absurd rfl hne
    · change (if tr.time i = sp.ts (sp.slot (tr.time i)) + sp.Δ then
        tryVoteWithM sp wm y (u i) A ℓ.frame (tr.time i) else (A, [])).2 ≠ [] at hne
      split at hne
      · exact hv _ _ hne
      · exact absurd rfl hne
  | proposal => exact absurd rfl hne
  | toFG => exact absurd rfl hne
  | message m => exact hv _ _ hne
  | block B => exact hv _ _ hne
  | restart =>
    change (acRestart sp y A ℓ.frame (tr.time i)).2 ≠ [] at hne
    exact absurd ((restart_state sp) FGP y A ℓ.frame (tr.time i) hΦ (hr.time_nonneg i)).1
      hne

/-- A slot-`s` vote forwarded at a time `τ ∈ [t_s, t_s + 5Δ]` is of the slot of every time of
`[τ, τ + Δ)` or the previous one. -/
theorem slot_window_of_forward {s : Nat} {τ τ' : Time} (hτ : 0 ≤ τ) (hsτ : sp.ts s ≤ τ)
    (hττ' : τ ≤ τ') (hτ' : τ' ≤ sp.ts s + 5 * sp.Δ) :
    ∀ t, τ ≤ t → t < τ + sp.Δ → (sp.slot t : Int) - 1 ≤ s ∧ s ≤ sp.slot t := by
  intro t h₁ h₂
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have ht : 0 ≤ t := hτ.trans h₁
  have ha := (ts_le_iff_le_slot sp ht s).1 (hsτ.trans h₁)
  have hb : ¬ ((s + 2 : Nat) : Int) ≤ sp.slot t := fun h => by
    have h' := (ts_le_iff_le_slot sp ht _).2 h
    have h2 : sp.ts ((s + 2 : Nat) : Int) = sp.ts s + 8 * sp.Δ := by
      simp only [ACParams.ts]; push_cast; ring
    rw [h2] at h'; linarith only [h', h₂, hττ', hτ', hΔ]
  omega

/-- The writer's pool covers the voter's pool from `Sync[t_s, τ]` or from the service window up
to the update, with the unlock given. -/
private theorem writer_pool_of_syncU
    {u : Nat → Set Lock} {ini} (hrun : ACRunU wm u proposer tr H U ini) {X : Fin sp.n}
    (hX : X ∈ H) {i₀ s : Nat}
    {ℓX : ACLabel (goldilocksAC sp FGP)} (hupd : UpdateAt tr X i₀ s ℓX) {y : Fin sp.n}
    (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hc : CastAt tr y i ℓ e) (hs : e.msg.slot = s + 1)
    (hsync : SyncAC (goldilocksAC sp FGP) H U (sp.ts s) (tr.time i) tr ∨
      ServiceWindowBefore H U (sp.ts s) (tr.time i₀) tr) {k : Nat}
    (hk : k ≤ i) :
    ∀ v ∈ (tr.state y (k + 1)).pool s, v ∈ (tr.state X i₀).pool s ∨
      v.val ∈ equivocators {w | w ∈ (tr.state X i₀).pool s} := by
  have hr := hrun.localRun
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hts : ∀ m : Nat, sp.ts (m + 1 : Nat) = sp.ts m + 4 * sp.Δ := fun m => by
    simp only [ACParams.ts]; push_cast; ring
  have hts₂ : sp.ts (s + 2 : Nat) = sp.ts s + 8 * sp.Δ := by
    simp only [ACParams.ts]; push_cast; ring
  have hcast : ((s + 1 : Nat) : Int) - 1 = (s : Int) := by push_cast; ring
  obtain ⟨-, hys, hyj, -⟩ := castAt_specU hr hy hc
  have hsi : sp.slot (tr.time i) = s + 1 := by omega
  -- the restarts of the voter up to its vote, and of the writer up to its update, are at or
  -- before `t_s`
  have hrsy : ∀ k ≤ i, tr.RestartAt y k → tr.time k ≤ sp.ts s := by
    have hj' : joined sp (tr.post i) (tr.time i) := by
      unfold joined; rw [restartTime_of_castAtU hr hy hc]; exact hyj
    intro k hk hrk
    have := ((joined_awakeU sp) FGP H U tr hr y hy i ℓ hc.1 hj').2 k hk hrk
    rwa [hsi, hcast] at this
  have hrsX : ∀ k ≤ i₀, tr.RestartAt X k → tr.time k ≤ sp.ts s := by
    obtain ⟨hcX, htick, hti₀, hjX⟩ := hupd
    have he := hr.exec i₀ ℓX hcX.2 (hcX.1 ▸ hX)
    rw [hcX.1, htick] at he
    have hj' : joined sp (tr.post i₀) (tr.time i₀) := by
      have hpost : tr.post i₀ = (acOnTickWithM sp wm X (u i₀)
          (tr.state X i₀) ℓX.frame (tr.time i₀)).1 :=
        (congrArg Prod.fst he).symm
      unfold joined; rw [hpost, onTick_restartTimeWith]; exact hjX
    have hsl : sp.slot (tr.time i₀) = s + 1 := by
      rw [hti₀]
      exact slot_of_mem sp (s + 1) (by rw [hts]; linarith) (by rw [hts₂]; linarith)
    intro k hk hrk
    have := ((joined_awakeU sp) FGP H U tr hr X hX i₀ ℓX hcX hj').2 k hk hrk
    rwa [hsl, hcast] at this
  intro v hv
  have hvs : v.slot = s := state_pool_slotU sp hr hrun.vstart hy (k + 1) s v hv
  rcases pool_originU hr hrun.vstart hy (k + 1) v (hvs ▸ hv) with
    ⟨k', hk', hsend, -, hsl⟩ | ⟨k', hk', ℓk, hck, hrk, -, B, hB, hvB⟩
  · have hsk : sp.ts s ≤ tr.time k' :=
      (ts_le_iff_le_slot sp (hr.time_nonneg k') s).2 (by rw [← hvs]; exact_mod_cast hsl)
    have hti : tr.time i ≤ sp.ts s + 5 * sp.Δ := by
      have := cast_time_leU hr hy hc
      rw [hsi, hts] at this; linarith only [this]
    have hki : tr.time k' ≤ tr.time i := hr.time_mono ((Nat.le_of_lt_succ hk').trans hk)
    have hrs : ∀ k'' ≤ i₀, tr.RestartAt X k'' → tr.time k'' ≤ tr.time k' :=
      fun k'' hk'' hr'' => (hrsX k'' hk'' hr'').trans hsk
    have hdl : tr.time k' + sp.Δ ≤ tr.time i₀ := by
      rw [hupd.2.2.1]; linarith only [hki, hti]
    have hslot : ∀ t, tr.time k' ≤ t → t < tr.time k' + sp.Δ →
        (sp.slot t : Int) - 1 ≤ v.slot ∧ v.slot ≤ sp.slot t := by
      rw [hvs]; exact slot_window_of_forward (hr.time_nonneg k') hsk hki hti
    have hheld := hsync.elim
      (fun h => sync_forwardU hr h hy hsend hsk hki hX hupd.1 hrs hdl hslot)
      (fun h => sync_window_before_forwardU hr h hy hsend hsk hdl hX hupd.1 hrs hdl hslot)
    rwa [hvs] at hheld
  · -- a restart's vote is of a block of slot at most `s`, so of slot below `s`
    have hBv := (frame_validPayloadU sp hr hy hck B hB).1 v hvB
    have hBs := frame_slot_leU sp hr hy hck B hB
    have htk := hrsy k' ((Nat.le_of_lt_succ hk').trans hk) ⟨ℓk, hck, hrk⟩
    have : ¬ ((s + 1 : Nat) : Int) ≤ sp.slot (tr.time k') := fun h => by
      have := (ts_le_iff_le_slot sp (hr.time_nonneg k') _).2 h
      rw [hts] at this; linarith only [this, htk, hΔ]
    clear * - this hBv hBs hvs
    omega

/-- Under `Sync` or a service window from `t_s`, every slot-`s` entry of an honest slot-`(s+1)`
voter's merged view is in the writer `X`'s slot-`s` pool at its update, or its validator equivocates
there, with the unlock given. -/
private theorem writer_merged_of_syncU
    {u : Nat → Set Lock} {ini} (hrun : ACRunU wm u proposer tr H U ini) {X : Fin sp.n}
    (hX : X ∈ H) {i₀ s : Nat}
    {ℓX : ACLabel (goldilocksAC sp FGP)} (hupd : UpdateAt tr X i₀ s ℓX) {y : Fin sp.n}
    (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hc : CastAt tr y i ℓ e) (hs : e.msg.slot = s + 1)
    (hsync : SyncAC (goldilocksAC sp FGP) H U (sp.ts s) (tr.time i) tr ∨
      ServiceWindowBefore H U (sp.ts s) (tr.time i₀) tr) :
    ∀ v ∈ (mergedVoteView sp e.readPoint ℓ.frame (s + 1)).votes, v.slot = s →
      v ∈ (tr.state X i₀).pool s ∨ v.val ∈ equivocators {w | w ∈ (tr.state X i₀).pool s} := by
  intro v hv hvs
  exact merged_declared_at_writer (P := {w | w ∈ (tr.state X i₀).pool s})
    (fun w hw => writer_pool_of_syncU hrun hX hupd hy hc hs hsync le_rfl w
      (readPoint_poolU hrun.localRun hy hc hw).1) hvs hv

/-- **The writer's pool, for the voter's pool**, with the unlock given. -/
theorem writer_poolU
    {u : Nat → Set Lock} {ini} (hrun : ACRunU wm u proposer tr H U ini) {X : Fin sp.n} (hX : X ∈ H)
    {i₀ s : Nat}
    {ℓX : ACLabel (goldilocksAC sp FGP)} (hupd : UpdateAt tr X i₀ s ℓX) {y : Fin sp.n}
    (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hc : CastAt tr y i ℓ e) (hs : e.msg.slot = s + 1)
    (hsync : SyncAC (goldilocksAC sp FGP) H U (sp.ts s) (tr.time i) tr) {k : Nat}
    (hk : k ≤ i) :
    ∀ v ∈ (tr.state y (k + 1)).pool s, v ∈ (tr.state X i₀).pool s ∨
      v.val ∈ equivocators {w | w ∈ (tr.state X i₀).pool s} :=
  writer_pool_of_syncU hrun hX hupd hy hc hs (Or.inl hsync) hk

/-- `writer_merged` with the unlock given. -/
theorem writer_mergedU
    {u : Nat → Set Lock} {ini} (hrun : ACRunU wm u proposer tr H U ini) {X : Fin sp.n} (hX : X ∈ H)
    {i₀ s : Nat}
    {ℓX : ACLabel (goldilocksAC sp FGP)} (hupd : UpdateAt tr X i₀ s ℓX) {y : Fin sp.n}
    (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hc : CastAt tr y i ℓ e) (hs : e.msg.slot = s + 1)
    (hsync : SyncAC (goldilocksAC sp FGP) H U (sp.ts s) (tr.time i) tr) :
    ∀ v ∈ (mergedVoteView sp e.readPoint ℓ.frame (s + 1)).votes, v.slot = s →
      v ∈ (tr.state X i₀).pool s ∨ v.val ∈ equivocators {w | w ∈ (tr.state X i₀).pool s} :=
  writer_merged_of_syncU hrun hX hupd hy hc hs (Or.inl hsync)

/-- **The writer-pool condition** (A1.8 (d)) from `Sync[t_s, τ]`. -/
theorem writer_merged {ini} (hrun : ACRun proposer tr H U ini) {X : Fin sp.n} (hX : X ∈ H)
    {i₀ s : Nat}
    {ℓX : ACLabel (goldilocksAC sp FGP)} (hupd : UpdateAt tr X i₀ s ℓX) {y : Fin sp.n}
    (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hc : CastAt tr y i ℓ e) (hs : e.msg.slot = s + 1)
    (hsync : SyncAC (goldilocksAC sp FGP) H U (sp.ts s) (tr.time i) tr) :
    ∀ v ∈ (mergedVoteView sp e.readPoint ℓ.frame (s + 1)).votes, v.slot = s →
      v ∈ (tr.state X i₀).pool s ∨ v.val ∈ equivocators {w | w ∈ (tr.state X i₀).pool s} :=
  writer_mergedU (hrun := hrun.toU) (X := X) (hX := hX) (i₀ := i₀) (s := s) (ℓX := ℓX)
      (hupd := hupd) (y := y) (hy := hy) (i := i) (ℓ := ℓ) (e := e) (hc := hc) (hs := hs)
          (hsync := hsync)

/-- A1.8 (d) with an inclusive source window and the writer's update cutoff. -/
theorem writer_merged_window_before {ini} (hrun : ACRun proposer tr H U ini) {a b : Time}
    (hsync : ServiceWindowBefore H U a b tr) {X : Fin sp.n} (hX : X ∈ H) {i₀ s : Nat}
    (ha : a ≤ sp.ts s)
    {ℓX : ACLabel (goldilocksAC sp FGP)} (hupd : UpdateAt tr X i₀ s ℓX)
    (hi₀ : tr.time i₀ ≤ b) {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hc : CastAt tr y i ℓ e) (hs : e.msg.slot = s + 1) :
    ∀ v ∈ (mergedVoteView sp e.readPoint ℓ.frame (s + 1)).votes, v.slot = s →
      v ∈ (tr.state X i₀).pool s ∨ v.val ∈ equivocators {w | w ∈ (tr.state X i₀).pool s} := by
  exact writer_merged_of_syncU hrun.toU hX hupd hy hc hs (Or.inr {
    message := fun x hx k m hm h0 z hz j ℓ hc hd ht =>
      hsync.message x hx k m hm (ha.trans h0) z hz j ℓ hc (hd.trans hi₀) ht
    relay := fun x hx k B hB h0 z hz j ℓ hc hd ht hanc =>
      hsync.relay x hx k B hB (ha.trans h0) z hz j ℓ hc (hd.trans hi₀) ht hanc })

end Consensus.Goldilocks.AC

end
