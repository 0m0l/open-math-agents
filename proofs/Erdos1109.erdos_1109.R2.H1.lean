import OMAReductions.R_Erdos1109_erdos_1109_R2
import Mathlib
open Filter Asymptotics
private theorem bridge (f : ℕ → ℕ)
    (h : ∀ k : ℕ, 0 < k → ∃ C N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → f N ^ k ≤ C ^ k * N) :
    ∀ ε > (0 : ℝ), (fun N : ℕ => (f N : ℝ)) =O[atTop] (fun N : ℕ => (N : ℝ) ^ ε) := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hkpos : 0 < (k : ℝ) := lt_trans (by positivity : (0 : ℝ) < 1 / ε) hk
  have hk0 : 0 < k := by exact_mod_cast hkpos
  have hke : (k : ℝ)⁻¹ ≤ ε := by
    have := (div_lt_iff₀ hε).mp hk
    apply (inv_le_iff_one_le_mul₀ hkpos).2
    linarith
  obtain ⟨C, N₀, hC⟩ := h k hk0
  apply IsBigO.of_bound (C : ℝ)
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
  have hN0 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNC : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hreal : (f N : ℝ) ^ k ≤ (C : ℝ) ^ k * (N : ℝ) := by exact_mod_cast hC N hNC
  have hroot := Real.rpow_le_rpow (by positivity : 0 ≤ (f N : ℝ) ^ k) hreal
    (by positivity : 0 ≤ (k : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (by positivity) (by omega),
      Real.mul_rpow (by positivity) (by positivity),
      Real.pow_rpow_inv_natCast (by positivity) (by omega)] at hroot
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have hb := hroot.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hNreal hke) (by positivity : (0 : ℝ) ≤ C))
  simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (f N : ℝ)),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ ε)] using hb

/-! Agent: codex
Model: gpt-6.2-astra
-/
theorem OMA.solution : OMA.R_Erdos1109_erdos_1109_R2.H1 := bridge Erdos1109.f
