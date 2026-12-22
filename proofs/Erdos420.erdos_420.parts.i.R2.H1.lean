import OMAReductions.R_Erdos420_erdos_420_parts_i_R2
open Real

open Filter
open scoped ArithmeticFunction.sigma

namespace A7E420

lemma tau_fact_mono {a b : ℕ} (h : a ≤ b) : σ 0 a.factorial ≤ σ 0 b.factorial := by
  rw [ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply]
  exact Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.factorial_ne_zero b)
    (Nat.factorial_dvd_factorial h))

end A7E420

theorem OMA.solution : OMA.R_Erdos420_erdos_420_parts_i_R2.H1 := by
  rintro ⟨C₀, h⟩
  filter_upwards [eventually_ge_atTop (2 * (C₀ : ℝ))] with C hC
  rw [tendsto_atTop]
  intro b
  obtain ⟨N, hN⟩ := h ⌈b⌉₊
  filter_upwards [eventually_ge_atTop (max N 8)] with n hn
  have hn8 : 8 ≤ n := le_trans (le_max_right _ _) hn
  have hnr : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hl2 := log_two_gt_d9
  have hlog8 : 2 ≤ log n := by
    have : log 8 ≤ log n := log_le_log (by norm_num) hnr
    have h8 : log 8 = 3 * log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
    linarith
  set L : ℕ := Nat.log 2 n
  have hpow : ((2 : ℕ) ^ L : ℕ) ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpowr : (2 : ℝ) ^ L ≤ (n : ℝ) := by exact_mod_cast hpow
  have hlogL : (L : ℝ) * log 2 ≤ log n := by
    rw [← log_pow]
    exact log_le_log (by positivity) hpowr
  have hL2 : (L : ℝ) ≤ 2 * log n := by nlinarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have key : ((L ^ C₀ : ℕ) : ℝ) ≤ log n ^ C := by
    push_cast
    calc (L : ℝ) ^ C₀ ≤ (2 * log n) ^ C₀ := pow_le_pow_left₀ hL0 hL2 C₀
      _ ≤ (log n * log n) ^ C₀ := by
          apply pow_le_pow_left₀ (by positivity)
          nlinarith
      _ = log n ^ (((2 * C₀ : ℕ)) : ℝ) := by
          rw [rpow_natCast, ← pow_two, ← pow_mul]
      _ ≤ log n ^ C := by
          apply rpow_le_rpow_of_exponent_le (by linarith)
          push_cast; exact hC
  have key' : L ^ C₀ ≤ ⌊log n ^ C⌋₊ := Nat.le_floor key
  have hmono := A7E420.tau_fact_mono (show n + L ^ C₀ ≤ n + ⌊log n ^ C⌋₊ by omega)
  have hM := hN n (le_trans (le_max_left _ _) hn)
  have hpos : (0 : ℝ) < σ 0 n.factorial := by
    exact_mod_cast ArithmeticFunction.sigma_pos 0 _ (Nat.factorial_ne_zero n)
  show b ≤ (σ 0 (n + ⌊(fun m : ℕ ↦ log m ^ C) n⌋₊).factorial : ℝ) / (σ 0 n.factorial : ℝ)
  rw [le_div_iff₀ hpos]
  have hMr : ((⌈b⌉₊ : ℕ) : ℝ) * (σ 0 n.factorial : ℝ) ≤
      (σ 0 (n + ⌊log n ^ C⌋₊).factorial : ℝ) := by
    have := le_trans hM hmono
    exact_mod_cast this
  have hb : b ≤ ((⌈b⌉₊ : ℕ) : ℝ) := Nat.le_ceil b
  calc b * (σ 0 n.factorial : ℝ) ≤ ((⌈b⌉₊ : ℕ) : ℝ) * (σ 0 n.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right hb hpos.le
    _ ≤ _ := hMr
