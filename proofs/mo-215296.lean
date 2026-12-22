import OMAStatements.S_mo_215296
import Mathlib

/-!
x^2 ± 2rxy + y^2 = (y ± r x)^2 + (1 - r^2) x^2 = (x ± r y)^2 + (1 - r^2) y^2, positive when
x ≠ 0 or y ≠ 0 since 1 - r^2 > 0. The (0,1) entries r and -r differ since r > 0.
Replacing r by -r swaps the two logarithms in D.
-/

theorem OMA.solution : type_of% @OMA.S_mo_215296.main := by
  intro r hr0 hr1
  have hq : 0 < 1 - r ^ 2 := by nlinarith
  have hsq : ∀ z : ℝ, z ≠ 0 → 0 < z ^ 2 :=
    fun z hz => lt_of_le_of_ne (sq_nonneg z) (Ne.symm (pow_ne_zero 2 hz))
  refine ⟨fun x y hxy => ?_, fun x y hxy => ?_, fun h => ?_, ?_⟩
  · rcases hxy with hx | hy
    · nlinarith [sq_nonneg (y + r * x), mul_pos hq (hsq x hx)]
    · nlinarith [sq_nonneg (x + r * y), mul_pos hq (hsq y hy)]
  · rcases hxy with hx | hy
    · nlinarith [sq_nonneg (y - r * x), mul_pos hq (hsq x hx)]
    · nlinarith [sq_nonneg (x - r * y), mul_pos hq (hsq y hy)]
  · have h01 : r = -r := congrFun (congrFun h 0) 1
    linarith
  · unfold OMA.S_mo_215296.D
    rw [sub_neg_eq_add, ← sub_eq_add_neg]
    exact congrArg Real.sqrt (add_comm _ _)
