import OMAStatements.S_mo_252483
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_252483.main := by
  intro t ht v
  unfold OMA.S_mo_252483.circleDiagonal
  have hpi := Real.pi_pos
  have hsum : Summable (fun k : ℤ => Real.exp (-((k : ℝ)^2) / (4*t))) := by
    have := summable_pow_mul_jacobiTheta₂_term_bound 0 (T := 1 / (4 * Real.pi * t)) (by positivity) 0
    refine this.congr fun n => ?_
    simp only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero]
    congr 1
    field_simp
  have hT : 1 < ∑' k : ℤ, Real.exp (-((k : ℝ)^2) / (4*t)) := by
    have h := hsum.sum_le_tsum ({0, 1} : Finset ℤ) (fun i _ => (Real.exp_pos _).le)
    rw [Finset.sum_pair (by norm_num)] at h
    have : 0 < Real.exp (-(((1 : ℤ) : ℝ)^2) / (4*t)) := Real.exp_pos _
    simp only [Int.cast_zero] at h
    norm_num at h
    linarith [Real.exp_pos (-1 / (4 * t))]
  have hI : 0 ≤ ∫ s in (0 : ℝ)..t, (v s)^2 :=
    intervalIntegral.integral_nonneg ht.le (fun u _ => sq_nonneg (v u))
  have he : Real.exp (-(∫ s in (0 : ℝ)..t, (v s)^2) / 4) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have hc : 0 < 1 / Real.sqrt (4 * Real.pi * t) := by positivity
  calc 1 / Real.sqrt (4 * Real.pi * t) * Real.exp (-(∫ s in (0 : ℝ)..t, (v s)^2) / 4)
      ≤ 1 / Real.sqrt (4 * Real.pi * t) * 1 := mul_le_mul_of_nonneg_left he hc.le
    _ < _ := mul_lt_mul_of_pos_left hT hc
