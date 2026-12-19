import OMAReductions.R_Green32_green_32_R1
import Mathlib

open Filter in
theorem OMA.solution : OMA.R_Green32_green_32_R1.H1 := by
  intro h
  unfold Green32.HasLargeGapDilate
  filter_upwards [h, eventually_gt_atTop 10001] with p hp hp1 hprime
  have hpR : (10001 : ℝ) < p := by exact_mod_cast hp1
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.2 (by linarith)
  have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (by linarith)
  refine ⟨?_, ?_, fun A hA => ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]; linarith
  · nlinarith
  · rw [Real.nat_floor_real_sqrt_eq_nat_sqrt] at hA
    obtain ⟨c, hc⟩ := hp hprime A hA
    refine ⟨c, ?_⟩
    have e : 100 * (p : ℝ) / Real.sqrt p = Real.sqrt ((10000 * p : ℕ) : ℝ) := by
      push_cast
      rw [Real.sqrt_mul (by norm_num), show (10000 : ℝ) = 100 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      field_simp
      linarith
    rw [e, Real.nat_floor_real_sqrt_eq_nat_sqrt]
    exact hc
