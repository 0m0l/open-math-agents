import OMAStatements.S_mo_238320
open OMA.S_mo_238320 Real Complex

-- Counterexample f1 = indicator of 1: F f1 x = exp(2 pi i x), the q >= 1 terms of G vanish (sum of roots of unity), so G f1 (1/2) = -1 but G f1 0 = 1.
def f1 (n : ℕ) : ℂ := if n = 1 then 1 else 0

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_238320.main) := by
  intro h
  have hF (x : ℝ) : F f1 x = exp (2 * π * I * x) := by simp [F, f1]
  have hG (x : ℝ) : G f1 x = exp (2 * π * I * x) := by
    rw [G, tsum_eq_single 0]
    · simp [hF]
    intro q hq
    have k (a : ℕ) : F f1 (x + a / (q + 1 : ℕ)) = exp (2 * π * I * x) * exp (2 * π * I / (q + 1 : ℕ)) ^ a := by
      rw [hF, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; field_simp
    simp only [k, ← Finset.mul_sum, (isPrimitiveRoot_exp (q + 1) q.succ_ne_zero).geom_sum_eq_zero (by omega), mul_zero]
  have := h f1 ⟨rexp 1, 1, one_pos, fun n => by by_cases h : n = 1 <;> simp [f1, h, ← Real.exp_add]; positivity⟩ (1/2) 0
  rw [hG, hG] at this
  norm_num [Complex.ext_iff, exp_re, exp_im, mul_div_assoc'] at this
