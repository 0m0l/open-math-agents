import OMAStatements.S_oeis_a277936

/-!
Robert Price introduced A277936, and Colin Barker conjectured the formulas.
Source: https://oeis.org/A277936
-/

namespace A277936Proof

open OMA.S_oeis_a277936 PowerSeries

private theorem state_one (p : ℤ × ℤ) : state 1 p = true := by
  obtain ⟨x, y⟩ := p
  by_cases h : (x, y) = ((0, 0) : ℤ × ℤ)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    decide
  by_cases h₁ : (x + 1, y) = ((0, 0) : ℤ × ℤ) <;>
    by_cases h₂ : (x - 1, y) = ((0, 0) : ℤ × ℤ) <;>
    by_cases h₃ : (x, y + 1) = ((0, 0) : ℤ × ℤ) <;>
    by_cases h₄ : (x, y - 1) = ((0, 0) : ℤ × ℤ) <;>
    simp [state, nbrs, h, h₁, h₂, h₃, h₄, rule] <;>
    simp_all only [Prod.mk.injEq] <;> first | decide | omega

private theorem constant_step {n : ℕ} {b : Bool} (h : ∀ p, state n p = b)
    (p : ℤ × ℤ) : state (n + 1) p = !b := by
  rw [state]
  simp only [nbrs, List.countP_cons, List.countP_nil, h]
  cases b <;> decide

private theorem two_phases (k : ℕ) :
    (∀ p, state (2 * k + 1) p = true) ∧ (∀ p, state (2 * k + 2) p = false) := by
  induction k with
  | zero => exact ⟨state_one, constant_step state_one⟩
  | succ k ih =>
      have h : ∀ p, state (2 * (k + 1) + 1) p = true := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega]
        exact constant_step ih.2
      exact ⟨h, constant_step h⟩

private theorem even_value (n : ℕ) (hn : 0 < n) (he : Even n) : (a n : ℚ) = 0 := by
  obtain ⟨k, hk⟩ := he
  have h : ∀ p, state n p = false := by
    rw [show n = 2 * (k - 1) + 2 by omega]
    exact (two_phases (k - 1)).2
  simp [a, h]

private theorem odd_value (n : ℕ) (ho : Odd n) :
    (a n : ℚ) = 2 ^ (n + 1) - 1 := by
  obtain ⟨k, hk⟩ := ho
  have h : ∀ p, state n p = true := by
    rw [hk]
    exact (two_phases k).1
  unfold a
  simp only [h, if_true, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
  have hr : (∑ k ∈ Finset.range (n + 1), (2 : ℚ) ^ (n - k)) =
      ∑ k ∈ Finset.range (n + 1), (2 : ℚ) ^ k := by
    simpa only [Nat.add_sub_cancel] using
      Finset.sum_range_reflect (fun k => (2 : ℚ) ^ k) (n + 1)
  rw [hr]
  have hs := geom_sum_mul (2 : ℚ) (n + 1)
  norm_num at hs
  exact hs

private theorem recurrence_rat (n : ℕ) (hn : 4 < n) :
    (a n : ℚ) = 5 * a (n - 2) - 4 * a (n - 4) := by
  rcases Nat.even_or_odd n with he | ho
  · have h₂ : Even (n - 2) := by
      obtain ⟨k, hk⟩ := he
      exact ⟨k - 1, by omega⟩
    have h₄ : Even (n - 4) := by
      obtain ⟨k, hk⟩ := he
      exact ⟨k - 2, by omega⟩
    rw [even_value _ (by omega) he, even_value _ (by omega) h₂, even_value _ (by omega) h₄]
    norm_num
  · have h₂ : Odd (n - 2) := by
      obtain ⟨k, hk⟩ := ho
      exact ⟨k - 1, by omega⟩
    have h₄ : Odd (n - 4) := by
      obtain ⟨k, hk⟩ := ho
      exact ⟨k - 2, by omega⟩
    rw [odd_value _ ho, odd_value _ h₂, odd_value _ h₄]
    rw [show n + 1 = (n - 4 + 1) + 4 by omega,
      show n - 2 + 1 = (n - 4 + 1) + 2 by omega, pow_add, pow_add]
    ring

private theorem signed_value (n : ℕ) (hn : 0 < n) :
    (a n : ℚ) = -1 / 2 - (-2) ^ n + (-1) ^ n / 2 + 2 ^ n := by
  rw [show (-2 : ℚ) = (-1) * 2 by norm_num, mul_pow]
  rcases Nat.even_or_odd n with he | ho
  · rw [even_value n hn he, he.neg_one_pow]
    ring
  · rw [odd_value n ho, ho.neg_one_pow, pow_succ (2 : ℚ) n]
    ring

end A277936Proof

open OMA.S_oeis_a277936 A277936Proof PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a277936.main := by
  refine ⟨?_, fun n hn => by exact_mod_cast recurrence_rat n hn, signed_value⟩
  rw [eq_mul_inv_iff_mul_eq (by simp), show ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) : ℚ⟦X⟧) = 1 - 5 * X ^ 2 + 4 * X ^ 4 by ring]
  ext n
  simp only [mul_sub, mul_add, mul_one, ← map_ofNat (C (R := ℚ)), map_add, map_sub, coeff_C_mul,
    mul_left_comm _ (C _), coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_C, coeff_one, A, coeff_mk]
  rcases Nat.lt_or_ge n 5 with hn | hn
  · have a₀ : a 0 = 1 := by decide
    have a₁ : a 1 = 3 := by decide
    have a₂ := even_value 2 (by decide) (by decide)
    have a₃ := odd_value 3 (by decide)
    have a₄ := even_value 4 (by decide) (by decide)
    interval_cases n <;> norm_num [a₀, a₁, a₂, a₃, a₄]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have h := recurrence_rat (m + 5) (by omega)
    simp (disch := omega) only [Nat.reduceSubDiff, if_pos, if_neg] at h ⊢
    linear_combination h
