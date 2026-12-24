import OMAStatements.S_oeis_a337389

/-! Shorter proof of OEIS A337389 using `F k = (1 + C k * X * W ^ 2) * (1 + X) ^ 2`
and the factorial recurrence for `c(u,m) = [x^u] (1 + x)^(2u + 2m) (1 - x)^(-2m)`. -/

namespace OMA.S_oeis_a337389

open PowerSeries Finset

private noncomputable abbrev W : PowerSeries ℚ := (1 - X)⁻¹

private lemma hW : (1 - X) * W = 1 := PowerSeries.mul_inv_cancel _ (by simp)

private noncomputable def c (u m : ℕ) : ℚ :=
  coeff u ((1 + X) ^ (2 * (u + m)) * W ^ (2 * m))

private noncomputable def t (u m : ℕ) : ℚ :=
  ((2 * (u + m)).factorial * m.factorial : ℚ) /
    ((u + m).factorial * u.factorial * (2 * m).factorial)

private lemma c_eq_t : ∀ u m, c u m = t u m
  | 0, m => by
    have : ((2 * m).factorial : ℚ) ≠ 0 := by positivity
    simp [c, t, W]; field_simp
  | u + 1, 0 => by
    have h := Polynomial.coeff_one_add_X_pow ℚ (2 * (u + 1)) (u + 1)
    rw [← Polynomial.coeff_coe] at h
    simp only [c, t, add_zero, mul_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
    rw [show coeff (u + 1) ((1 + X : PowerSeries ℚ) ^ (2 * (u + 1))) = ((2 * (u + 1)).choose (u + 1) : ℚ) by simpa using h,
      Nat.cast_choose ℚ (by omega), show 2 * (u + 1) - (u + 1) = u + 1 by omega]
  | u + 1, m + 1 => by
    have hc : c (u + 1) (m + 1) = c (u + 1) m + 4 * c u (m + 1) := by
      unfold c
      have h1 : (1 + X : PowerSeries ℚ) ^ (2 * (u + 1 + (m + 1))) * W ^ (2 * (m + 1)) =
          (1 + X) ^ (2 * (u + 1 + m)) * W ^ (2 * m) +
          X * (C (4 : ℚ) * ((1 + X) ^ (2 * (u + (m + 1))) * W ^ (2 * (m + 1)))) := by
        have hW2 : W ^ (2 * m) = W ^ (2 * (m + 1)) * (1 - X) ^ 2 := by
          rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, mul_assoc, ← mul_pow, mul_comm W, hW, one_pow, mul_one]
        rw [show 2 * (u + 1 + (m + 1)) = 2 * (u + 1 + m) + 2 by omega,
          show 2 * (u + (m + 1)) = 2 * (u + 1 + m) by omega, hW2, pow_add, map_ofNat]
        ring
      rw [h1, map_add, coeff_succ_X_mul, coeff_C_mul]
    have ht : t (u + 1) (m + 1) = t (u + 1) m + 4 * t u (m + 1) := by
      unfold t
      rw [show 2 * (u + 1 + (m + 1)) = 2 * (u + m) + 4 by omega,
        show 2 * (u + 1 + m) = 2 * (u + m) + 2 by omega,
        show 2 * (u + (m + 1)) = 2 * (u + m) + 2 by omega,
        show u + 1 + (m + 1) = u + m + 2 by omega,
        show u + 1 + m = u + m + 1 by omega,
        show u + (m + 1) = u + m + 1 by omega,
        show 2 * (m + 1) = 2 * m + 2 by omega]
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have := Nat.factorial_ne_zero
      field_simp; ring
    rw [hc, ht, c_eq_t (u + 1) m, c_eq_t u (m + 1)]

private lemma sol : ∀ n k : ℕ, (T n k : ℚ) = coeff n (F k ^ n) := by
  intro n k
  have hF : F k = (1 + C (k : ℚ) * X * W ^ 2) * (1 + X) ^ 2 := by
    have hinv : ((1 - X : PowerSeries ℚ) ^ 2)⁻¹ = W ^ 2 := by simp [sq, W]
    have h2 : (1 - X : PowerSeries ℚ) ^ 2 * W ^ 2 = 1 := by rw [← mul_pow, hW, one_pow]
    unfold F; rw [hinv, map_sub, map_ofNat]
    linear_combination (1 + X) ^ 2 * h2
  rw [hF, mul_pow, add_pow, sum_mul, map_sum]
  unfold T; push_cast
  refine sum_congr rfl fun m hm => ?_
  rw [mem_range] at hm
  rw [one_pow, one_mul, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
    show C (k : ℚ) ^ (n - m) * X ^ (n - m) * W ^ (2 * (n - m)) * ↑(n.choose m) * (1 + X) ^ (2 * n) =
      C ((n.choose m : ℚ) * (k : ℚ) ^ (n - m)) * (X ^ (n - m) * ((1 + X) ^ (2 * (m + (n - m))) * W ^ (2 * (n - m)))) by
      rw [show m + (n - m) = n by omega, map_mul, map_pow, map_natCast C (n.choose m)]; ring,
    coeff_C_mul, coeff_X_pow_mul', if_pos (by omega), show n - (n - m) = m by omega]
  change _ = (n.choose m : ℚ) * (k : ℚ) ^ (n - m) * c m (n - m)
  rw [c_eq_t, t, show m + (n - m) = n by omega,
    Nat.cast_choose ℚ (show m ≤ n by omega),
    Nat.cast_choose ℚ (show m ≤ 2 * m by omega),
    Nat.cast_choose ℚ (show 2 * m ≤ 2 * n by omega),
    show 2 * m - m = m by omega,
    show 2 * n - 2 * m = 2 * (n - m) by omega]
  have := Nat.factorial_ne_zero
  field_simp
  try ring

end OMA.S_oeis_a337389

theorem OMA.solution : type_of% @OMA.S_oeis_a337389.main := OMA.S_oeis_a337389.sol
