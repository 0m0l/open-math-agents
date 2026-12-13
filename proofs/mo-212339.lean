import OMAStatements.S_mo_212339
import Mathlib

/-!
Take C = 4^(d/2) * exp (α²/4). The prefactors satisfy (4πt)^(-d/2) = 4^(d/2) (4π(4t))^(-d/2).
By the triangle inequality ‖x - z‖ ≤ ‖y - z‖ + α √t, so ‖x - z‖² ≤ 2‖y - z‖² + 2α²t, which gives
-‖y - z‖²/(4t) ≤ α²/4 - ‖x - z‖²/(16t); exponentiate and multiply.
-/

theorem OMA.solution : type_of% @OMA.S_mo_212339.main := by
  intro d α _
  refine ⟨(4:ℝ) ^ ((d:ℝ) / 2) * Real.exp (α ^ 2 / 4), by positivity, ?_⟩
  intro t ht x y z hyx
  unfold OMA.S_mo_212339.heatKernel
  show (4 * Real.pi * t) ^ (-(d:ℝ) / 2) * Real.exp (-(‖y - z‖ ^ 2) / (4 * t)) ≤
    (4:ℝ) ^ ((d:ℝ) / 2) * Real.exp (α ^ 2 / 4) *
      ((4 * Real.pi * (4 * t)) ^ (-(d:ℝ) / 2) * Real.exp (-(‖x - z‖ ^ 2) / (4 * (4 * t))))
  have hP : 0 < 4 * Real.pi * t := by positivity
  have hpre : (4 * Real.pi * t) ^ (-(d:ℝ) / 2) =
      (4:ℝ) ^ ((d:ℝ) / 2) * (4 * Real.pi * (4 * t)) ^ (-(d:ℝ) / 2) := by
    rw [show 4 * Real.pi * (4 * t) = 4 * (4 * Real.pi * t) by ring,
      Real.mul_rpow (by norm_num) hP.le, ← mul_assoc, ← Real.rpow_add (by norm_num),
      show (d:ℝ) / 2 + -(d:ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
  have hb : ‖x - z‖ ≤ ‖y - z‖ + α * Real.sqrt t := by
    have h := norm_sub_le (y - z) (y - x)
    rw [show (y - z) - (y - x) = x - z by abel] at h
    linarith
  have hs : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hb2 : ‖x - z‖ ^ 2 ≤ 2 * ‖y - z‖ ^ 2 + 2 * α ^ 2 * t := by
    have h1 : ‖x - z‖ ^ 2 ≤ (‖y - z‖ + α * Real.sqrt t) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hb 2
    have h2 : (α * Real.sqrt t) ^ 2 = α ^ 2 * t := by rw [mul_pow, hs]
    nlinarith [sq_nonneg (‖y - z‖ - α * Real.sqrt t)]
  have hexp : Real.exp (-(‖y - z‖ ^ 2) / (4 * t)) ≤
      Real.exp (α ^ 2 / 4) * Real.exp (-(‖x - z‖ ^ 2) / (4 * (4 * t))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hv : ‖y - z‖ ^ 2 / (4 * t) * (4 * t) = ‖y - z‖ ^ 2 :=
      div_mul_cancel₀ _ (by positivity)
    have hu : ‖x - z‖ ^ 2 / (4 * (4 * t)) * (4 * (4 * t)) = ‖x - z‖ ^ 2 :=
      div_mul_cancel₀ _ (by positivity)
    have hv0 : 0 ≤ ‖y - z‖ ^ 2 / (4 * t) := by positivity
    rw [neg_div, neg_div]
    nlinarith [mul_nonneg ht.le hv0, mul_nonneg ht.le (sq_nonneg α)]
  rw [hpre]
  calc (4:ℝ) ^ ((d:ℝ) / 2) * (4 * Real.pi * (4 * t)) ^ (-(d:ℝ) / 2) *
        Real.exp (-(‖y - z‖ ^ 2) / (4 * t))
      ≤ (4:ℝ) ^ ((d:ℝ) / 2) * (4 * Real.pi * (4 * t)) ^ (-(d:ℝ) / 2) *
        (Real.exp (α ^ 2 / 4) * Real.exp (-(‖x - z‖ ^ 2) / (4 * (4 * t)))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (4:ℝ) ^ ((d:ℝ) / 2) * Real.exp (α ^ 2 / 4) *
        ((4 * Real.pi * (4 * t)) ^ (-(d:ℝ) / 2) *
          Real.exp (-(‖x - z‖ ^ 2) / (4 * (4 * t)))) := by ring
