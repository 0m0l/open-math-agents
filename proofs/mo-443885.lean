import OMAStatements.S_mo_443885
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open OMA.S_mo_443885
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_443885.main := by
  constructor
  · intro α lam hα _ hlam
    rcases eq_or_lt_of_le hlam with hzero | hpos
    · subst lam
      simp [Real.zero_rpow hα.ne']
    · let g : ℝ → ℝ := fun t => t ^ (-α - 1) * (Real.exp (-t) - 1)
      have hscale : lam ^ (α + 1) * lam⁻¹ = lam ^ α := by
        rw [Real.rpow_add_one hpos.ne', mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
      calc
        (∫ t in Set.Ioi (0 : ℝ), t ^ (-α - 1) * (Real.exp (-t * lam) - 1)) =
            ∫ t in Set.Ioi (0 : ℝ), lam ^ (α + 1) * g (t * lam) := by
          refine setIntegral_congr_fun measurableSet_Ioi ?_
          intro t ht
          have ht' : 0 ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
          have hp : lam ^ (α + 1) * lam ^ (-α - 1) = 1 := by
            rw [← Real.rpow_add hpos]
            have he : α + 1 + (-α - 1) = 0 := by ring
            rw [he, Real.rpow_zero]
          simp only [g, Real.mul_rpow ht' hlam, neg_mul]
          calc
            t ^ (-α - 1) * (Real.exp (-(t * lam)) - 1) =
                (lam ^ (α + 1) * lam ^ (-α - 1)) *
                  (t ^ (-α - 1) * (Real.exp (-(t * lam)) - 1)) := by rw [hp, one_mul]
            _ = _ := by ring
        _ = lam ^ α * ∫ t in Set.Ioi (0 : ℝ), g t := by
          rw [integral_const_mul, integral_comp_mul_right_Ioi g 0 hpos]
          simp only [zero_mul, smul_eq_mul, ← mul_assoc, hscale]
  · intro Ω _ μ α s lam u hα _ hlam hf hg
    refine integral_mono hf hg ?_
    intro ω
    have hx : 0 < 1 + lam ω := by linarith [hlam ω]
    have hp : lam ω ^ α ≤ (1 + lam ω) ^ α :=
      Real.rpow_le_rpow (hlam ω) (by linarith) hα.le
    have hsq : (lam ω ^ α) ^ 2 ≤ ((1 + lam ω) ^ α) ^ 2 :=
      pow_le_pow_left₀ (Real.rpow_nonneg (hlam ω) _) hp 2
    calc
      (1 + lam ω) ^ (s - 2 * α) * (lam ω ^ α * u ω) ^ 2 =
          (1 + lam ω) ^ (s - 2 * α) * (lam ω ^ α) ^ 2 * u ω ^ 2 := by ring
      _ ≤ (1 + lam ω) ^ (s - 2 * α) * ((1 + lam ω) ^ α) ^ 2 * u ω ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hx.le _)) (sq_nonneg _)
      _ = (1 + lam ω) ^ s * u ω ^ 2 := by
        rw [pow_two, ← Real.rpow_add hx, ← Real.rpow_add hx]
        have he : s - 2 * α + (α + α) = s := by ring
        rw [he]
