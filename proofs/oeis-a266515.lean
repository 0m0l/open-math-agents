import OMAStatements.S_oeis_a266515

open OMA.S_oeis_a266515 PowerSeries

def P (t : ℕ) (x : ℤ) : Bool :=
  if t % 2 = 0 then (if x = 0 then true else false) else (if x = -1 then false else true)

theorem S (t : ℕ) : ∀ x, state 29 t x = P t x := by
  induction t with
  | zero => intro x; simp [state, P]
  | succ t ih =>
    intro x
    simp only [state, step, ih, P]
    split_ifs <;> first | rfl | (exfalso; omega)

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

theorem O (n : ℕ) (h : Odd n) : (a n : ℚ) = (10 * (100 ^ n - 9 * 10 ^ n) - 1) / 9 := by
  have hn : n % 2 = 1 := Nat.odd_iff.1 h
  have hn1 : 1 ≤ n := h.pos
  rw [V]
  have e : ∀ i ∈ Finset.range (2 * n + 1),
      (if P n ((n : ℤ) - i) then (10 : ℚ) ^ i else 0) = 10 ^ i - if i = n + 1 then 10 ^ i else 0 := by
    intro i _
    by_cases hi : i = n + 1
    · subst hi; simp [P, hn]
    · simp [P, hn, hi, show ¬ ((n : ℤ) - i = -1) by omega]
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (by simp; omega),
    geom_sum_eq (by norm_num), show (100 : ℚ) ^ n = 10 ^ (2 * n) by rw [pow_mul]; norm_num]
  ring

theorem F (n : ℕ) : (a n : ℚ) = (1 + (-1) ^ n) / 2 * 10 ^ n + (1 - (-1) ^ n) / 2 * ((10 * (100 ^ n - 9 * 10 ^ n) - 1) / 9) := by
  rcases Nat.even_or_odd n with h | h
  · rw [E n h, h.neg_one_pow]; ring
  · rw [O n h, h.neg_one_pow]; ring

theorem R (n : ℕ) (hn : 5 < n) : (a n : ℤ) = 10101 * a (n - 2) - 1010100 * a (n - 4) + 1000000 * a (n - 6) := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 6 := ⟨n - 6, by omega⟩
  have h : (a (p + 6) : ℚ) = 10101 * a (p + 4) - 1010100 * a (p + 2) + 1000000 * a p := by
    rw [F, F, F, F]; ring
  rw [show p + 6 - 2 = p + 4 by omega, show p + 6 - 4 = p + 2 by omega, show p + 6 - 6 = p by omega]
  exact_mod_cast h
theorem OMA.solution : type_of% @OMA.S_oeis_a266515.main := by
  refine ⟨R, ?_, O, E⟩
  rw [eq_mul_inv_iff_mul_eq (by simp), show (1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 - 100 * X) * (1 + 100 * X) = (1 - 10101 * X ^ 2 + 1010100 * X ^ 4 - 1000000 * X ^ 6 : ℚ⟦X⟧) by ring]
  ext n
  simp [mul_sub, mul_add, ← map_ofNat (C (R := ℚ)), coeff_C_mul, mul_left_comm _ (C _), coeff_mul_X_pow', coeff_X, coeff_C, A]
  rcases (show n < 6 ∨ 6 ≤ n by omega) with h | h
  · interval_cases n <;> norm_num [F]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    simp [F]
    ring
