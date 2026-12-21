import OMAStatements.S_oeis_a266667

open OMA.S_oeis_a266667 PowerSeries

def P (t : ℕ) (x : ℤ) : Bool := if t % 2 = 0 then (if x = 0 then true else false) else (if x = 0 then false else true)

theorem S (t : ℕ) : ∀ x, state 51 t x = P t x := by
  induction t with
  | zero => intro x; simp [state, P]
  | succ t ih => intro x; simp only [state, step, ih, P]; split_ifs <;> first | rfl | (exfalso; omega)

theorem V (n : ℕ) : (a n : ℚ) = ∑ i ∈ Finset.range (2 * n + 1), if P n ((n : ℤ) - i) then (10 : ℚ) ^ i else 0 := by
  simp only [a, rowDigits, S]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  cases P n ((n : ℤ) - i) <;> simp

theorem E (n : ℕ) (h : Even n) : (a n : ℚ) = 10 ^ n := by
  rw [V, Finset.sum_eq_single n]
  · simp [P, Nat.even_iff.1 h]
  · intro i _ hi
    simp [P, Nat.even_iff.1 h, sub_eq_zero, Ne.symm hi]
  · intro hn; simp at hn; omega

theorem O (n : ℕ) (h : Odd n) : (a n : ℚ) = (10 * 100 ^ n - 9 * 10 ^ n - 1) / 9 := by
  have hn : n % 2 = 1 := Nat.odd_iff.1 h
  rw [V]
  have e : ∀ i ∈ Finset.range (2 * n + 1),
      (if P n ((n : ℤ) - i) then (10 : ℚ) ^ i else 0) = 10 ^ i - if i = n then 10 ^ i else 0 := by
    intro i _
    by_cases hi : i = n
    · subst hi; simp [P, hn]
    · simp [P, hn, hi, sub_eq_zero, Ne.symm hi]
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (by simp; omega),
    geom_sum_eq (by norm_num), show (100 : ℚ) ^ n = 10 ^ (2 * n) by rw [pow_mul]; norm_num]
  ring

theorem F (n : ℕ) : (a n : ℚ) = (-1 + (-1) ^ n + 9 * (-5) ^ n * 2 ^ (1 + n) + 10 ^ (1 + 2 * n) - (-1) ^ n * 10 ^ (1 + 2 * n)) / 18 := by
  rw [show (9 : ℚ) * (-5) ^ n * 2 ^ (1 + n) = 18 * (-10) ^ n by
      rw [pow_add, show (-10 : ℚ) = -5 * 2 by norm_num, mul_pow]; ring,
    show (10 : ℚ) ^ (1 + 2 * n) = 10 * 100 ^ n by rw [pow_add, pow_mul]; norm_num]
  rcases Nat.even_or_odd n with h | h
  · rw [E n h]; simp only [h.neg_pow, one_pow]; ring
  · rw [O n h]; simp only [h.neg_pow, one_pow]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a266667.main := by
  refine ⟨F, ?_, O, E⟩
  rw [eq_mul_inv_iff_mul_eq (by simp), show (1 - X) * (1 + X) * (1 + 10 * X) * (1 - 100 * X) * (1 + 100 * X) = (1 + 10 * X ^ 1 - 10001 * X ^ 2 - 100010 * X ^ 3 + 10000 * X ^ 4 + 100000 * X ^ 5 : ℚ⟦X⟧) by ring]
  ext n
  simp only [mul_sub, mul_add, mul_one, ← map_ofNat (C (R := ℚ)), map_add, map_sub, coeff_C_mul,
    mul_left_comm _ (C _), coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_C, coeff_one, coeff_mk, A]
  rcases Nat.lt_or_ge n 5 with hn | hn
  · interval_cases n <;> norm_num [F]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    simp [F]
    ring
