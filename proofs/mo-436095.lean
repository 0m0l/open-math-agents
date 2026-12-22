import OMAStatements.S_mo_436095
import Mathlib

open OMA.S_mo_436095 in
theorem OMA.solution : type_of% @OMA.S_mo_436095.main := by
  refine ⟨fun t h _ => by unfold arc chord; linarith [Real.sin_lt h], fun γ T hγ hT => ?_,
    fun a s m hd hs hm => lt_of_not_ge fun h => hs.ne (IsLocalMin.hasDerivAt_eq_zero
      (Filter.Eventually.of_forall fun t => h.trans (hm t)) hd)⟩
  obtain ⟨t, rfl⟩ : ∃ t, t = min 1 (min γ T) / 2 := ⟨_, rfl⟩
  have := min_le_left 1 (min γ T); have := min_le_right 1 (min γ T)
  have := min_le_left γ T; have := min_le_right γ T
  have hp : 0 < min 1 (min γ T) / 2 := by positivity
  refine ⟨_, hp, by linarith, by linarith [Real.pi_gt_three], ?_⟩
  unfold arc chord
  nlinarith [Real.sin_gt_sub_cube hp, mul_le_mul (by linarith : min 1 (min γ T) / 2 ≤ 1/2) (by linarith : min 1 (min γ T) / 2 ≤ γ/2) hp.le (by norm_num)]
