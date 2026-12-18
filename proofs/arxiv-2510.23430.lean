import OMAStatements.S_arxiv_2510_23430
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_23430.main := by
  intro p x y hp hp1 hx hxp hy hxy
  constructor
  · intro z hz
    have hd : (1:ℂ) + y ≠ 0 := by exact_mod_cast (show (1:ℝ) + y ≠ 0 by linarith)
    have hq : ‖(y:ℂ) / (1+y) * z‖ < 1 := by
      rw [norm_mul, norm_div]
      calc
        _ ≤ ‖(y:ℂ)‖ / ‖1+(y:ℂ)‖ * 1 := mul_le_mul_of_nonneg_left hz (by positivity)
        _ < 1 := by
          rw [mul_one, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hy, abs_of_pos (by linarith)]
          exact (div_lt_one (by linarith)).2 (by linarith)
    have hn : 1 - (y:ℂ)/(1+y)*z ≠ 0 := by
      intro h
      rw [show (y:ℂ)/(1+y)*z = 1 by linear_combination -h, norm_one] at hq
      exact lt_irrefl _ hq
    have he : 1 - (y:ℂ)*(z-1) ≠ 0 := by
      intro h
      apply hn
      field_simp [hd]
      linear_combination h
    convert (hasSum_geometric_of_norm_lt_one hq).mul_left (((y:ℂ)-x)*z/(1+y)^2) using 1 <;> try rfl
    · funext m
      simp [OMA.S_arxiv_2510_23430.coeff, mul_pow, div_pow, pow_add]
      field_simp [hd]
    · rw [show 1 - (y:ℂ)/(1+y)*z = (1-y*(z-1))/(1+y) by field_simp [hd]; ring, inv_div]
      field_simp [he, hd, hn]
      ring
      grind
  · intro m
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hxy) (pow_nonneg hy _)) (by positivity)
