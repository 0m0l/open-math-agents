import OMAStatements.S_oeis_a267041

namespace OMA.S_oeis_a267041

open PowerSeries

lemma bit_iff (l c r : Bool) : rule l c r = true ↔
    ¬(l = true ↔ r = true) ∨ ¬(l = true ∨ c = true ∨ r = true) := by
  cases l <;> cases c <;> cases r <;> decide

lemma state_iff (t : ℕ) : ∀ x : ℤ, state (t + 3) x = true ↔
    t % 2 = 0 ∧ (x < -1 ∨ 1 < x) ∨ t % 2 = 1 ∧ -2 ≤ x ∧ x ≤ 2 := by
  have r2 : ∀ x : ℤ, state 2 x = true ↔ x = -1 ∨ x = 1 := fun x => by
    simp only [state, bit_iff, decide_eq_true_eq]; omega
  induction t with
  | zero => intro x; show state 3 x = true ↔ _; rw [state, bit_iff, r2, r2, r2]; omega
  | succ t ih => intro x; rw [state, bit_iff]; simp only [ih]; omega

lemma far_eq (m : ℕ) (x : ℤ) (hx : x < -2 ∨ 2 < x) :
    state (m + 3) x = decide (m % 2 = 0) :=
  Bool.eq_iff_iff.2 (by rw [state_iff m, decide_eq_true_eq]; omega)

lemma a_step2 (m : ℕ) :
    a (m + 5) = 100 * a (m + 3) + (if m % 2 = 0 then 11 * 10 ^ (2 * m + 9) + 11 else 0) := by
  nth_rw 1 [a]
  rw [show 2 * (m + 5) + 1 = 2 * (m + 3) + 1 + 1 + 1 + 1 + 1 from rfl,
    Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ', Finset.sum_range_succ',
    far_eq (m + 2) _ (by omega), far_eq (m + 2) _ (by omega),
    far_eq (m + 2) _ (by omega), far_eq (m + 2) _ (by omega)]
  have hmid : (∑ k ∈ Finset.range (2 * (m + 3) + 1),
      if state (m + 5) ((k + 1 + 1 : ℕ) - (m + 5 : ℕ)) then 10 ^ (2 * (m + 5) - (k + 1 + 1)) else 0) =
      100 * a (m + 3) := by
    unfold a; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [show state (m + 5) ((k + 1 + 1 : ℕ) - (m + 5 : ℕ)) = state (m + 3) ((k : ℤ) - (m + 3 : ℕ)) from
      Bool.eq_iff_iff.2 (by rw [state_iff (m + 2), state_iff m]; omega),
      show 2 * (m + 5) - (k + 1 + 1) = 2 * (m + 3) - k + 2 by omega]
    split_ifs <;> ring
  rw [hmid, show (m + 2) % 2 = m % 2 by omega,
    show 2 * (m + 5) - (2 * (m + 3) + 1 + 1 + 1 + 1) = 0 by omega,
    show 2 * (m + 5) - (2 * (m + 3) + 1 + 1 + 1) = 1 by omega,
    show 2 * (m + 5) - 1 = 2 * m + 9 by omega,
    show 2 * (m + 5) - 0 = 2 * m + 10 by omega,
    show 10 ^ (2 * m + 10) = 10 * 10 ^ (2 * m + 9) by ring_nf]
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · simp [hm]; ring
  · simp [hm]

end OMA.S_oeis_a267041

open OMA.S_oeis_a267041 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267041.main := by
  have P : ∀ n, 8 < n → (a n : ℤ) = 10101 * a (n - 2) - 1010100 * a (n - 4) + 1000000 * a (n - 6) := fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    have s0 := a_step2 m; have s2 := a_step2 (m + 2); have s4 := a_step2 (m + 4)
    rw [show (m + 2) % 2 = m % 2 by omega, show m + 2 + 5 = m + 7 by ring, show m + 2 + 3 = m + 5 by ring] at s2
    rw [show (m + 4) % 2 = m % 2 by omega, show m + 4 + 5 = m + 9 by ring, show m + 4 + 3 = m + 7 by ring] at s4
    have p2 : 10 ^ (2 * (m + 2) + 9) = 10000 * 10 ^ (2 * m + 9) := by ring_nf
    have p4 : 10 ^ (2 * (m + 4) + 9) = 100000000 * 10 ^ (2 * m + 9) := by ring_nf
    rw [p2] at s2; rw [p4] at s4
    show (a (m + 9) : ℤ) = 10101 * a (m + 7) - 1010100 * a (m + 5) + 1000000 * a (m + 3)
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm] at s0 s2 s4 <;> omega
  refine ⟨P, ?_⟩
  have hr : ∀ m, (a (m + 9) : ℚ) = 10101 * a (m + 7) - 1010100 * a (m + 5) + 1000000 * a (m + 3) :=
    fun m => by
      have := P (m + 9) (by omega)
      simp only [Nat.reduceSubDiff] at this
      exact_mod_cast this
  have a0 : a 0 = 1 := by decide
  have a1 : a 1 = 101 := by decide
  have a2 : a 2 = 1010 := by decide
  have r3 : ∀ x, state 3 x = decide (x < -1 ∨ 1 < x) := fun x =>
    Bool.eq_iff_iff.2 (by rw [state_iff 0, decide_eq_true_eq]; omega)
  have r4 : ∀ x, state 4 x = decide (-2 ≤ x ∧ x ≤ 2) := fun x =>
    Bool.eq_iff_iff.2 (by rw [state_iff 1, decide_eq_true_eq]; omega)
  have a3 : a 3 = 1100011 := by simp [a, Finset.sum_range_succ, r3]
  have a4 : a 4 = 1111100 := by simp [a, Finset.sum_range_succ, r4]
  have a5 : a 5 = 11110001111 := by have h := a_step2 0; simp [a3] at h; exact h
  have a6 : a 6 = 111110000 := by have h := a_step2 1; simp [a4] at h; exact h
  have a7 : a 7 = 111111000111111 := by have h := a_step2 2; simp [a5] at h; exact h
  have a8 : a 8 = 11111000000 := by have h := a_step2 3; simp [a6] at h; exact h
  have e : ∀ (c : ℕ) [c.AtLeastTwo] k (p : ℚ⟦X⟧), coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * coeff k p :=
    fun c _ k p => by rw [← map_ofNat C, coeff_C_mul]
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  ext k
  rw [show ∀ g : ℚ⟦X⟧, g * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 - 100 * X) * (1 + 100 * X)) =
    g - 10101 * (g * X ^ 2) + 1010100 * (g * X ^ 4) - 1000000 * (g * X ^ 6) by intro; ring]
  rcases Nat.lt_or_ge k 9 with h | h
  · interval_cases k <;> simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, a0, a1, a2, a3, a4, a5, a6, a7, a8,
      -coeff_zero_eq_constantCoeff] <;> norm_num
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 9 := ⟨k - 9, by omega⟩
    simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, hr, -coeff_zero_eq_constantCoeff] <;> ring
