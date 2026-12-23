import OMAReductions.R_Erdos1060_erdos_1060_parts_ii_R2
import Mathlib

open Filter Asymptotics Finset Real

open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_Erdos1060_erdos_1060_parts_ii_R2.H1 := by
  unfold OMA.R_Erdos1060_erdos_1060_parts_ii_R2.H1
  rintro ⟨C, K, hK⟩
  refine ⟨(C : ℝ), Asymptotics.IsBigO.of_bound ((K : ℝ) * 3 ^ C) ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlogn2 : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlogn0 : 0 ≤ Real.log n := by linarith
  have hL : ((Nat.log 2 n : ℕ) : ℝ) ≤ Real.log n / Real.log 2 := by
    have := Real.natLog_le_logb n 2
    rw [Real.logb] at this
    exact_mod_cast this
  have hL1 : ((Nat.log 2 n : ℕ) : ℝ) + 1 ≤ 3 * Real.log n := by
    have h1 : (1 : ℝ) ≤ Real.log n / Real.log 2 := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have h2 : Real.log n / Real.log 2 ≤ (3 / 2) * Real.log n := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  rw [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg hlogn0 _), Real.rpow_natCast]
  have hb : ((#{k ≤ n | k * σ 1 k = n} : ℕ) : ℝ) ≤ (K : ℝ) * (((Nat.log 2 n : ℕ) : ℝ) + 1) ^ C := by
    exact_mod_cast hK n
  have hL0 : (0 : ℝ) ≤ ((Nat.log 2 n : ℕ) : ℝ) + 1 := by positivity
  calc ((#{k ≤ n | k * σ 1 k = n} : ℕ) : ℝ) ≤ (K : ℝ) * (((Nat.log 2 n : ℕ) : ℝ) + 1) ^ C := hb
    _ ≤ (K : ℝ) * (3 * Real.log n) ^ C :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hL1 C) (Nat.cast_nonneg _)
    _ = (K : ℝ) * 3 ^ C * Real.log n ^ C := by rw [mul_pow]; ring
