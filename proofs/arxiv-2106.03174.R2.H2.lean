import OMAReductions.R_arxiv_2106_03174_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_arxiv_2106_03174_R2.H2 := by
  intro r C D p h hc hd hh hn
  refine Asymptotics.isBigO_iff.mpr ⟨C*D,?_⟩
  filter_upwards [hn,eventually_gt_atTop 0] with n he hp
  obtain ⟨x,hx,heq,hle⟩ := he
  have hx0 := hx.1
  have hn0 : (0:ℝ) < n := by exact_mod_cast hp
  have hc0 : 0 < C := by linarith
  have hu : h x ≤ D * Real.sqrt n := by
    have hu := hh x hx
    have he : x^4 * Real.sqrt n = 1 := by
      have es : (x^4 * Real.sqrt n)^2 = 1 := by
        rw [mul_pow,Real.sq_sqrt hn0.le,← pow_mul]
        exact (mul_comm _ _).trans heq
      nlinarith [show 0 ≤ x^4 * Real.sqrt n by positivity]
    calc
      h x = (x^4 * h x) * Real.sqrt n := by
        rw [show x^4 * h x * Real.sqrt n = h x * (x^4 * Real.sqrt n) by ring, he, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right hu (by positivity)
  have ex : (n:ℝ)^((-3:ℝ)/2) * (n:ℝ)^2 = Real.sqrt n := by
    rw [← Real.rpow_natCast (n:ℝ) 2, ← Real.rpow_add hn0, Real.sqrt_eq_rpow]
    norm_num
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^((-3:ℝ)/2))]
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (n:ℝ)^2)).mp
  calc
    _ ≤ |r|^n * (C * h x) := hle
    _ ≤ |r|^n * (C * (D * Real.sqrt n)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hc0.le) (by positivity)
    _ = _ := by rw [← ex]; ring
