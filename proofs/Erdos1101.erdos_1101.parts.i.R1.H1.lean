import OMAReductions.R_Erdos1101_erdos_1101_parts_i_R1
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos1101_erdos_1101_parts_i_R1.H1 := by
  rintro H ⟨u, hu, k, hk⟩
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.1 hk
  refine H u hu (k + 2) (by omega) ?_
  filter_upwards [hC, eventually_ge_atTop (⌈C⌉₊ + 1)] with n hn h1
  have h2 : (⌈C⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast h1
  have h3 := pow_nonneg (Nat.cast_nonneg (α := ℝ) n) k
  simp only [Real.norm_natCast, norm_pow] at hn
  have : C * n ^ k ≤ n ^ (k + 2) := by
    rw [pow_add]
    nlinarith [mul_nonneg h3 (by linarith [Nat.le_ceil C] : (0 : ℝ) ≤ n - C),
      mul_nonneg h3 (mul_nonneg (by positivity : (0 : ℝ) ≤ n) (by linarith : (0 : ℝ) ≤ n - 1))]
  exact_mod_cast hn.trans this
