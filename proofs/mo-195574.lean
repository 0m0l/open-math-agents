import OMAStatements.S_mo_195574
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_195574.main := by
  refine ⟨?_, ?_⟩
  · intro S _ h2 x y hx hy hxy
    have odd_num : ∀ z : ℚ, OMA.S_mo_195574.IsSUnit S z → Odd z.num ∧ Odd (z.den : ℤ) := by
      intro z hz
      constructor
      · rw [← Int.not_even_iff_odd]
        intro he
        apply h2
        apply hz.2 2 Nat.prime_two
        left
        have := Int.natAbs_dvd_natAbs.mpr (even_iff_two_dvd.mp he)
        simpa using this
      · rw [← Int.not_even_iff_odd]
        intro he
        apply h2
        apply hz.2 2 Nat.prime_two
        right
        exact_mod_cast (even_iff_two_dvd.mp he)
    have hxy2 : (x.num : ℚ) / x.den + (y.num : ℚ) / y.den = 1 := by
      rw [Rat.num_div_den, Rat.num_div_den]; exact hxy
    have hxd : (x.den : ℚ) ≠ 0 := by positivity
    have hyd : (y.den : ℚ) ≠ 0 := by positivity
    have key : (x.num * y.den + y.num * x.den : ℤ) = x.den * y.den := by
      have h3 : ((x.num * y.den + y.num * x.den : ℤ) : ℚ) = ((x.den * y.den : ℤ) : ℚ) := by
        push_cast
        field_simp at hxy2
        linarith
      exact_mod_cast h3
    obtain ⟨ha, hb⟩ := odd_num x hx
    obtain ⟨hc, hd⟩ := odd_num y hy
    have h1 : Even (x.num * y.den + y.num * x.den : ℤ) := (ha.mul hd).add_odd (hc.mul hb)
    rw [key] at h1
    exact (Int.not_even_iff_odd.mpr (hb.mul hd)) h1
  · intro s p hp3 hps
    have hlog : 1 ≤ Real.log p := by
      have he : Real.exp 1 ≤ p := by have := Real.exp_one_lt_d9; linarith
      have := Real.log_le_log (Real.exp_pos 1) he
      rwa [Real.log_exp] at this
    have hdiv : (p - 1) / Real.log p ≤ p - 1 := div_le_self (by linarith) hlog
    have h2s : (2:ℝ) ^ (s + 1) = 2 * 2 ^ s := by ring
    have hA : p - 2 + (p - 1) / Real.log p ≤ 4 * 2 ^ s := by linarith
    have h6 : (6:ℝ) ^ s = 2 ^ s * 3 ^ s := by rw [← mul_pow]; norm_num
    have hT : 0 < (3:ℝ) ^ s * 2 ^ (4 ^ s) := by positivity
    rw [h6, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hA hT.le]
