import OMAStatements.S_mo_496406
import Mathlib

open OMA.S_mo_496406

theorem OMA.solution : type_of% @OMA.S_mo_496406.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Hyperbolic translation length formula, distance integral, and power law
    intro l n hl
    have hdet : (hypDiag l).det = 1 := by
      rw [Matrix.det_fin_two]; simp [hypDiag, ← Real.exp_add]
    have htr : (hypDiag l).trace = 2 * Real.cosh (l / 2) := by
      simp [hypDiag, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Real.cosh_eq]; ring
    have hgt2 : 2 < (hypDiag l).trace := by
      rw [htr, Real.cosh_eq]
      have hpos : 0 < (Real.exp (l / 4) - Real.exp (-(l / 4))) ^ 2 := by
        apply sq_pos_of_ne_zero
        have : Real.exp (-(l / 4)) < Real.exp (l / 4) := Real.exp_lt_exp.mpr (by linarith)
        linarith
      have h1 : Real.exp (l / 4) ^ 2 = Real.exp (l / 2) := by rw [sq, ← Real.exp_add]; ring_nf
      have h2 : Real.exp (-(l / 4)) ^ 2 = Real.exp (-(l / 2)) := by rw [sq, ← Real.exp_add]; ring_nf
      have h3 : Real.exp (l / 4) * Real.exp (-(l / 4)) = 1 := by rw [← Real.exp_add]; simp
      nlinarith
    have hint : (∫ y in (1 : ℝ)..(Real.exp l), 1 / y) = l := by
      have h1e : 1 ≤ Real.exp l := Real.one_le_exp hl.le
      have hderiv : ∀ y ∈ Set.uIcc (1 : ℝ) (Real.exp l), HasDerivAt Real.log (1 / y) y := by
        intro y hy
        rw [Set.uIcc_of_le h1e] at hy
        simpa [one_div] using Real.hasDerivAt_log (by linarith [hy.1] : y ≠ 0)
      have hcont : ContinuousOn (fun y : ℝ => 1 / y) (Set.uIcc (1 : ℝ) (Real.exp l)) := by
        rw [Set.uIcc_of_le h1e]
        exact continuousOn_const.div continuousOn_id fun y hy => by linarith [hy.1]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
        Real.log_exp, Real.log_one, sub_zero]
    have hpow : (hypDiag l) ^ n = hypDiag ((n : ℝ) * l) := by
      induction n with
      | zero =>
        ext i j; fin_cases i <;> fin_cases j <;> simp [hypDiag]
      | succ k ih =>
        rw [pow_succ, ih]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [hypDiag, Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add] <;>
          congr 1 <;> push_cast <;> ring
    have htr_pow : ((hypDiag l) ^ n).trace = 2 * Real.cosh ((n : ℝ) * l / 2) := by
      rw [hpow]
      simp [hypDiag, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Real.cosh_eq]; ring
    exact ⟨hdet, htr, hgt2, hint, hpow, htr_pow⟩
  · -- (2) Integer trace gap
    intro A _ hgt; omega
  · -- (3) Sharp systole lower bound 2 log((3 + √5)/2)
    intro l hl hcosh
    set x : ℝ := Real.exp (l / 2) with hx_def
    have hx_ge1 : 1 ≤ x := Real.one_le_exp (by linarith)
    have hinv : Real.exp (-(l / 2)) = x⁻¹ := by rw [Real.exp_neg]
    rw [Real.cosh_eq, ← hx_def, hinv] at hcosh
    have hquad : x ^ 2 - 3 * x + 1 ≥ 0 := by
      have hxpos : 0 < x := by linarith
      have := mul_le_mul_of_nonneg_right hcosh hxpos.le
      field_simp [hxpos.ne'] at this
      nlinarith
    have hsqrt_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hfac : x ^ 2 - 3 * x + 1 = (x - (3 + Real.sqrt 5) / 2) * (x - (3 - Real.sqrt 5) / 2) := by
      nlinarith
    have hroot : (3 + Real.sqrt 5) / 2 ≤ x := by
      by_contra hlt
      push Not at hlt
      have hlo : (3 - Real.sqrt 5) / 2 < 1 := by nlinarith
      nlinarith
    have hlog := Real.log_le_log (by positivity) hroot
    rw [hx_def, Real.log_exp] at hlog
    linarith
  · -- (4) Sharpness and Arnold cat matrix realization
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hsqrt_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hgt1 : 1 < (3 + Real.sqrt 5) / 2 := by nlinarith
    have hlog_pos : 0 < 2 * Real.log ((3 + Real.sqrt 5) / 2) := by
      linarith [Real.log_pos hgt1]
    have hcosh_eq : 2 * Real.cosh (Real.log ((3 + Real.sqrt 5) / 2)) = 3 := by
      have hpos : 0 < (3 + Real.sqrt 5) / 2 := by linarith
      rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hpos]
      field_simp [hpos.ne']; nlinarith
    have hdet : arnoldCat.det = 1 := by rw [Matrix.det_fin_two]; simp [arnoldCat]
    have htr : arnoldCat.trace = 3 := by
      simp [arnoldCat, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    exact ⟨hlog_pos, hcosh_eq, hdet, htr⟩
  · -- (5) Two-sided exponential interval counting bounds
    intro h L δ hh hδ
    have hfac : Real.exp (h * (L + δ)) - Real.exp (h * L) = Real.exp (h * L) * (Real.exp (h * δ) - 1) := by
      rw [mul_add, Real.exp_add]; ring
    have hlo : h * δ * Real.exp (h * L) ≤ Real.exp (h * (L + δ)) - Real.exp (h * L) := by
      rw [hfac]
      have h1 : h * δ + 1 ≤ Real.exp (h * δ) := Real.add_one_le_exp (h * δ)
      nlinarith [Real.exp_pos (h * L)]
    have hhi : h * δ ≤ 1 → Real.exp (h * (L + δ)) - Real.exp (h * L) ≤ 2 * h * δ * Real.exp (h * L) := by
      intro hle1
      rw [hfac]
      have hx0 : 0 ≤ h * δ := mul_nonneg hh.le hδ
      have hconv : Real.exp (h * δ) ≤ 1 + (Real.exp 1 - 1) * (h * δ) := by
        have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
          (by linarith : 0 ≤ 1 - h * δ) hx0 (by ring)
        simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at h
        linarith
      have he1 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      have hsub : Real.exp (h * δ) - 1 ≤ 2 * (h * δ) := by nlinarith
      have := mul_le_mul_of_nonneg_left hsub (Real.exp_pos (h * L)).le
      linarith
    exact ⟨hfac, hlo, hhi⟩
