import OMAStatements.S_oeis_a002190

-- Credit: ＠zanperko (Žan Perko), shorter proof

open OMA.S_oeis_a002190 PowerSeries Finset Nat

lemma E (a : ℕ) : (mk fun n => (-1) ^ n * ((a + n).choose a : ℚ)) * (1 + X) ^ (a + 1) = 1 := by
  simpa [rescale_mk] using congrArg (rescale (-1 : ℚ)) (mk_add_choose_mul_one_sub_pow_eq_one ℚ a)

lemma P (M k : ℕ) : coeff k ((1 + X : ℚ⟦X⟧) ^ M) = M.choose k := by
  induction M generalizing k with
  | zero => cases k <;> simp
  | succ M ih => cases k <;> simp [pow_succ, mul_add, ih, choose_succ_succ, add_comm]

lemma Q {x y u : ℚ⟦X⟧} {a M : ℕ} (hx : x * u ^ (a + 1) = 1) (hy : y * u ^ (a - M + 1) = 1)
    (h : M ≤ a) : x * u ^ M = y := by
  rw [show a + 1 = M + (a - M + 1) by omega, pow_add] at hx
  linear_combination y * hx - x * u ^ M * hy

lemma B (a M : ℕ) (h : M ≤ a) :
    ∑ k ∈ range (M + 1), (-1) ^ k * ((a + k).choose a : ℚ) * M.choose (M - k) =
      (-1) ^ M * a.choose M := by
  have := congrArg (coeff M) (Q (E a) (E (a - M)) h)
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_mk, P,
    Nat.sub_add_cancel h, choose_symm h] at this
  exact this

lemma G (r : ℕ) : ∑ n ∈ range (r + 1), coeff n gd * ((-1) ^ (r - n) / ((r - n)! : ℚ) ^ 2) =
    (-1) ^ r / (r ! * (r + 1)! : ℚ) := by
  have := congrArg (coeff r) (show gd * f = -fd by
    rw [gd, mul_assoc, invOfUnit_mul f 1 (by rw [← coeff_zero_eq_constantCoeff, f, coeff_mk]; norm_num),
      mul_one])
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, f, fd, coeff_mk,
    map_neg] at this
  rw [this, factorial_succ]
  push_cast
  field_simp <;> ring

lemma D (m : ℕ) : ∑ r ∈ range (m + 1), ((m + r)! / (m - r)! : ℚ) * ((-1) ^ r / (r ! * (r + 1)! : ℚ)) =
    if m = 0 then 1 else 0 := by
  have := congrArg (coeff m) (E m)
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_mk, P,
    coeff_one] at this
  rw [show (if m = 0 then 1 else 0 : ℚ) = 1 / (m + 1) * (if m = 0 then 1 else 0) by
    split_ifs <;> simp_all, ← this, mul_sum]
  refine sum_congr rfl fun r hr => ?_
  have := mem_range.1 hr
  rw [cast_choose ℚ (by omega : m ≤ m + r), cast_choose ℚ (by omega : m - r ≤ m + 1),
    show m + r - m = r by omega, show m + 1 - (m - r) = r + 1 by omega, factorial_succ m]
  push_cast
  field_simp <;> ring

lemma C (m n : ℕ) (h : n ≤ m) :
    ∑ r ∈ Ico n (m + 1), ((m + r)! / (m - r)! : ℚ) * ((-1) ^ (r - n) / ((r - n)! : ℚ) ^ 2) =
      (2 * n)! * ((2 * n + (m - n)).choose (m - n) : ℚ) ^ 2 * (-1) ^ (m - n) := by
  rw [sum_Ico_eq_sum_range, show 2 * n + (m - n) = m + n by omega,
    show m + 1 - n = m - n + 1 by omega,
    show ((2 * n)! * ((m + n).choose (m - n) : ℚ) ^ 2 * (-1) ^ (m - n)) =
      (m + n)! / (m - n)! * ((-1) ^ (m - n) * (m + n).choose (m - n)) by
      rw [cast_choose ℚ (by omega : m - n ≤ m + n), show m + n - (m - n) = 2 * n by omega]
      field_simp <;> ring,
    ← B (m + n) (m - n) (by omega), mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have := mem_range.1 hk
  rw [show m + (n + k) = m + n + k by omega, show m - (n + k) = m - n - k by omega,
    add_tsub_cancel_left, cast_choose ℚ (by omega : m + n ≤ m + n + k),
    cast_choose ℚ (by omega : m - n - k ≤ m - n), show m + n + k - (m + n) = k by omega,
    show m - n - (m - n - k) = k by omega]
  field_simp <;> ring

lemma K (n : ℕ) : a (n + 1) * catalan n = (2 * n)! * coeff n gd := by
  have h : (n + 1) * catalan n * n ! * n ! = (2 * n)! := by
    rw [succ_mul_catalan_eq_centralBinom, centralBinom_eq_two_mul_choose,
      ← choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n), show 2 * n - n = n by omega]
  rw [show a (n + 1) = ((n + 1)! : ℚ) ^ 2 * (coeff n gd / (n + 1)) by simp [a],
    ← (by exact_mod_cast h : ((n + 1) * catalan n * n ! * n ! : ℚ) = (2 * n)!), factorial_succ]
  push_cast
  field_simp <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a002190.main := by
  intro m
  calc _ = ∑ n ∈ range (m + 1), ∑ r ∈ Ico n (m + 1),
        coeff n gd * (((m + r)! / (m - r)! : ℚ) * ((-1) ^ (r - n) / ((r - n)! : ℚ) ^ 2)) :=
        sum_congr rfl fun n hn => by
          rw [K, ← mul_sum, C m n (by simp at hn; omega)]
          ring
    _ = ∑ r ∈ range (m + 1), ∑ n ∈ range (r + 1),
        coeff n gd * (((m + r)! / (m - r)! : ℚ) * ((-1) ^ (r - n) / ((r - n)! : ℚ) ^ 2)) :=
        sum_comm' fun n r => by simp only [mem_range, mem_Ico]; omega
    _ = _ := (sum_congr rfl fun r _ => by
          rw [← G, mul_sum]
          exact sum_congr rfl fun _ _ => by ring).trans (D m)
