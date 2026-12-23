import OMAStatements.S_mo_422715
import Mathlib

-- Problem: mo-422715
-- Upstream: https://mathoverflow.net/questions/422715
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_422715 in
theorem OMA.solution : type_of% @OMA.S_mo_422715.main := by
  intro B _ _ U α hU _
  have bound (F : ℂ → B) (hf : BddAbove (holderSet U α F))
      {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U) (hp : 0 < ‖x - y‖) (hl : ‖x - y‖ < 1) :
      ‖F x - F y‖ / ‖x - y‖ ^ α ≤ holderSeminorm U α F :=
    le_csSup hf ⟨x, hx, y, hy, hp, hl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro F G hf hg
    have hn (H : ℂ → B) : 0 ≤ holderSeminorm U α H := by
      apply Real.sSup_nonneg
      rintro _ ⟨x, _, y, _, _, _, rfl⟩
      positivity
    rcases (holderSet U α (F + G)).eq_empty_or_nonempty with h | h
    · simpa [holderSeminorm, h] using add_nonneg (hn F) (hn G)
    apply csSup_le h
    rintro _ ⟨x, hx, y, hy, hp, hl, rfl⟩
    refine le_trans ?_ (add_le_add (bound F hf hx hy hp hl) (bound G hg hx hy hp hl))
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, ← add_div]
    exact div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity)
  · intro c F hf
    have he : holderSet U α (c • F) = (fun r => ‖c‖ * r) '' holderSet U α F := by
      ext r
      constructor
      · rintro ⟨x, hx, y, hy, hp, hl, rfl⟩
        refine ⟨_, ⟨x, hx, y, hy, hp, hl, rfl⟩, ?_⟩
        simp only [Pi.smul_apply, ← smul_sub, norm_smul, mul_div_assoc]
      · rintro ⟨_, ⟨x, hx, y, hy, hp, hl, rfl⟩, rfl⟩
        refine ⟨x, hx, y, hy, hp, hl, ?_⟩
        simp only [Pi.smul_apply, ← smul_sub, norm_smul, mul_div_assoc]
    unfold holderSeminorm
    rw [he]
    rcases (holderSet U α F).eq_empty_or_nonempty with h | h
    · simp [h]
    exact (IsLUB.mul_left (norm_nonneg c) (isLUB_csSup h hf)).csSup_eq (h.image _)
  · intro F hf hz z hzU w hwU
    refine hU.isPreconnected.induction₂ (fun x y => F x = F y) ?_
      (fun _ _ _ _ _ _ a b => a.trans b) (fun _ _ _ _ a => a.symm) hzU hwU
    intro x hx
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x zero_lt_one)] with y hy h
    by_cases he : x = y
    · rw [he]
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    have hl : ‖x - y‖ < 1 := by rwa [← dist_eq_norm, dist_comm]
    have hb := (bound F hf hx hy hp hl).trans_eq hz
    exact sub_eq_zero.mp (norm_le_zero_iff.mp
      (by simpa using (div_le_iff₀ (Real.rpow_pos_of_pos hp α)).mp hb))
