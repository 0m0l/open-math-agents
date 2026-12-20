import OMAStatements.S_oeis_a167440

open OMA.S_oeis_a167440

open Polynomial in
theorem t5 (x : ℚ) : (Chebyshev.T ℚ 5).eval x = 16 * x ^ 5 - 20 * x ^ 3 + 5 * x := by
  have h2 := Chebyshev.T_add_two ℚ 0
  have h3 := Chebyshev.T_add_two ℚ 1
  have h4 := Chebyshev.T_add_two ℚ 2
  have h5 := Chebyshev.T_add_two ℚ 3
  norm_num at h2 h3 h4 h5
  rw [h5, h4, h3, h2]
  simp only [eval_sub, eval_mul, eval_ofNat, eval_X, eval_one]
  ring

theorem cl (k : ℕ) : a (k + 1) = 2 ^ (k + 1) * (5 - 5 * 4 ^ (k + 1) + 16 ^ (k + 1)) := by
  unfold a gegenbauerC
  rw [show k + 1 - 1 = k by omega]
  push_cast
  rw [t5]
  have e4 : (4 : ℚ) ^ k = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e16 : (16 : ℚ) ^ k = (2 ^ k) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [pow_succ (4 : ℚ), pow_succ (16 : ℚ), e4, e16]
  ring

theorem closed (n : ℕ) (hn : 1 ≤ n) : a n = 2 ^ n * (5 - 5 * 4 ^ n + 16 ^ n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact cl k

theorem rec (n : ℕ) (hn : 4 ≤ n) : a n = 42 * a (n - 1) - 336 * a (n - 2) + 512 * a (n - 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have e1 : k + 4 - 1 = k + 3 := by omega
  have e2 : k + 4 - 2 = k + 2 := by omega
  have e3 : k + 4 - 3 = k + 1 := by omega
  rw [e1, e2, e3, closed (k + 4) (by omega), closed (k + 3) (by omega),
    closed (k + 2) (by omega), closed (k + 1) (by omega)]
  ring

open PowerSeries

theorem keyD (g : ℕ → ℚ) (n : ℕ) :
    coeff n (mk g * ((2 * X - 1) * (8 * X - 1) * (32 * X - 1))) =
      512 * (if 3 ≤ n then g (n - 3) else 0) - 336 * (if 2 ≤ n then g (n - 2) else 0)
        + 42 * (if 1 ≤ n then g (n - 1) else 0) - g n := by
  have hD : ((2 * X - 1) * (8 * X - 1) * (32 * X - 1) : PowerSeries ℚ) =
      C 512 * X ^ 3 - C 336 * X ^ 2 + C 42 * X ^ 1 - 1 := by
    simp only [map_ofNat]; ring
  have hM : mk g * (C 512 * X ^ 3 - C 336 * X ^ 2 + C 42 * X ^ 1 - 1) =
      C 512 * (mk g * X ^ 3) - C 336 * (mk g * X ^ 2) + C 42 * (mk g * X ^ 1) - mk g := by
    ring
  rw [hD, hM]
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk]

theorem keyN (n : ℕ) :
    coeff n ((-2 * X * (256 * X ^ 2 + 320 * X + 1) : PowerSeries ℚ)) =
      -512 * (if n = 3 then 1 else 0) + -640 * (if n = 2 then 1 else 0)
        + -2 * (if n = 1 then 1 else 0) := by
  have hN : ((-2 * X * (256 * X ^ 2 + 320 * X + 1) : PowerSeries ℚ)) =
      C (-512) * X ^ 3 + C (-640) * X ^ 2 + C (-2) * X ^ 1 := by
    simp only [map_neg, map_ofNat]; ring
  rw [hN]
  simp only [map_add, coeff_C_mul, coeff_X_pow]

theorem gf : PowerSeries.mk (fun n => if n = 0 then 0 else a n) = G := by
  unfold G
  rw [PowerSeries.eq_mul_inv_iff_mul_eq]
  · ext n
    rw [keyD, keyN]
    have ha1 : a 1 = 2 := by rw [cl 0]; norm_num
    have ha2 : a 2 = 724 := by rw [cl 1]; norm_num
    have ha3 : a 3 = 30248 := by rw [cl 2]; norm_num
    obtain rfl | rfl | rfl | rfl | h4 : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n := by omega
    · norm_num
    · norm_num [ha1]
    · norm_num [ha1, ha2]
    · norm_num [ha1, ha2, ha3]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
      have e1 : k + 4 - 1 = k + 3 := by omega
      have e2 : k + 4 - 2 = k + 2 := by omega
      have e3 : k + 4 - 3 = k + 1 := by omega
      simp only [e1, e2, e3, if_pos (by omega : 1 ≤ k + 4), if_pos (by omega : 2 ≤ k + 4),
        if_pos (by omega : 3 ≤ k + 4), if_neg (by omega : ¬(k + 4 = 1)),
        if_neg (by omega : ¬(k + 4 = 2)), if_neg (by omega : ¬(k + 4 = 3)),
        if_neg (by omega : ¬(k + 1 = 0)), if_neg (by omega : ¬(k + 2 = 0)),
        if_neg (by omega : ¬(k + 3 = 0)), if_neg (by omega : ¬(k + 4 = 0))]
      have h := rec (k + 4) (by omega)
      rw [e1, e2, e3] at h
      rw [h]
      ring
  · simp

theorem OMA.solution : type_of% @OMA.S_oeis_a167440.main :=
  ⟨closed, rec, gf⟩
