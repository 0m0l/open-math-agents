import OMAStatements.S_mo_439937
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_439937.main := by
  intro q x hq hx
  have hq0 : (q : ℂ) ≠ 0 := by
    have : q ≠ 0 := by linarith
    exact_mod_cast this
  have h1 : 1 - x ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [← h] at hx
    simp at hx
  constructor
  · have H := (hasSum_geometric_of_norm_lt_one hx).mul_left ((1 - 1 / (q:ℂ)) * x)
    have e : (1 - x / q) / (1 - x) - 1 = (1 - 1 / (q:ℂ)) * x * (1 - x)⁻¹ := by
      field_simp
      ring
    rw [e]
    refine H.congr_fun fun n => ?_
    rw [div_pow, pow_succ (q:ℂ) n, pow_succ x n]
    field_simp
  · refine div_ne_zero ?_ h1
    intro h
    rw [sub_eq_zero, eq_div_iff hq0, one_mul] at h
    rw [← h, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hx
    linarith
