import OMAStatements.S_mo_184228
import Mathlib

/-!
Taking the logarithm of the heat kernel gives `cost t x y = (x - y)² + t log (2 π t)`. With
`K = t log (2 π t)` the triangle-type inequality fails for the points `0, s, 2 s` as soon as
`2 s² > K + C`, which holds for `s = |K + C| + 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_184228.main := by
  have h1 : ∀ t x y : ℝ, 0 < t →
      OMA.S_mo_184228.cost t x y = (x - y) ^ 2 + t * Real.log (2 * Real.pi * t) := by
    intro t x y ht
    have hp : 0 < 2 * Real.pi * t := by positivity
    unfold OMA.S_mo_184228.cost OMA.S_mo_184228.heat
    rw [Real.log_div (Real.exp_pos _).ne' (Real.sqrt_pos.mpr hp).ne', Real.log_exp,
      Real.log_sqrt hp.le]
    linear_combination ((x - y) ^ 2) * (mul_inv_cancel₀ ht.ne')
  refine ⟨h1, fun t ht C => ?_⟩
  obtain ⟨s, hs1, hs2⟩ : ∃ s : ℝ, 1 ≤ s ∧ t * Real.log (2 * Real.pi * t) + C < 2 * s :=
    ⟨|t * Real.log (2 * Real.pi * t) + C| + 1,
      by linarith [abs_nonneg (t * Real.log (2 * Real.pi * t) + C)],
      by linarith [le_abs_self (t * Real.log (2 * Real.pi * t) + C),
        abs_nonneg (t * Real.log (2 * Real.pi * t) + C)]⟩
  have hs3 : s ≤ s ^ 2 := by nlinarith
  refine ⟨0, s, 2 * s, ?_⟩
  rw [h1 t _ _ ht, h1 t _ _ ht, h1 t _ _ ht]
  nlinarith
