import OMAStatements.S_arxiv_2007_04501
import Mathlib

open Real

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_04501.main := by
  intro φ n x hφ
  have hd : HasDerivAt (OMA.S_arxiv_2007_04501.f φ n)
      ((2 : ℝ) ^ (-(3 / 2 : ℝ) * n) * (deriv φ x * sin (17 / 12 * 2 ^ n * x) +
        φ x * (cos (17 / 12 * 2 ^ n * x) * (17 / 12 * 2 ^ n)))) x := by
    have h1 : HasDerivAt (fun x : ℝ => 17 / 12 * 2 ^ n * x) (17 / 12 * 2 ^ n) x := by
      simpa using (hasDerivAt_id x).const_mul (17 / 12 * (2 : ℝ) ^ n)
    have h2 := (hφ.hasDerivAt.mul h1.sin).const_mul ((2 : ℝ) ^ (-(3 / 2 : ℝ) * n))
    refine (h2.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with y
      simp only [OMA.S_arxiv_2007_04501.f, Pi.mul_apply]; ring
    · ring
  rw [hd.deriv]
  simp only [OMA.S_arxiv_2007_04501.h]
  have e1 : ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
  have e2 : (2 : ℝ) ^ ((3 / 2 : ℝ) * n) * (2 : ℝ) ^ (-(3 / 2 : ℝ) * n) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  have e3 : (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ n = 1 := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    exact inv_mul_cancel₀ (by positivity)
  calc (2 : ℝ) ^ ((3 / 2 : ℝ) * n) * ((12 / 17 * (2 : ℝ) ^ (-(n : ℝ) / 2) * φ x) ^ 2 *
        ((2 : ℝ) ^ (-(3 / 2 : ℝ) * n) * (deriv φ x * sin (17 / 12 * 2 ^ n * x) +
          φ x * (cos (17 / 12 * 2 ^ n * x) * (17 / 12 * 2 ^ n)))))
      = ((2 : ℝ) ^ ((3 / 2 : ℝ) * n) * (2 : ℝ) ^ (-(3 / 2 : ℝ) * n)) *
          ((12 / 17) ^ 2 * ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 * φ x ^ 2 *
            (deriv φ x * sin (17 / 12 * 2 ^ n * x) +
              φ x * (cos (17 / 12 * 2 ^ n * x) * (17 / 12 * 2 ^ n)))) := by ring
    _ = 12 / 17 * φ x ^ 3 * cos (17 / 12 * 2 ^ n * x) * ((2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ n) +
        (12 / 17) ^ 2 * (2 : ℝ) ^ (-(n : ℝ)) * φ x ^ 2 * deriv φ x *
          sin (17 / 12 * 2 ^ n * x) := by rw [e2, e1]; ring
    _ = _ := by rw [e3]; ring
