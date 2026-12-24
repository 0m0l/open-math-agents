import OMAStatements.S_oeis_a285648

/-! Colin Barker's conjectures for OEIS A285648 (Rule 73, do, base 10). From stage 4 on the whole plane is
uniform: all cells OFF at even stages and all ON at odd stages. The stage-by-stage lemmas s0..s4 and the
induction `sk` are adapted from the merged proofs/oeis-a285649.lean (same rule; its `state` has the
neighbours in another order). -/

open OMA.S_oeis_a285648

namespace P285648

abbrev N0 (x y : ℤ) : Prop := x = 0 ∧ y = 0

abbrev N1 (x y : ℤ) : Prop :=
  (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = -1)

abbrev N3 (x y : ℤ) : Prop :=
  (x = 0 ∧ y = 0) ∨ (x = 2 ∧ y = 0) ∨ (x = -2 ∧ y = 0) ∨ (x = 0 ∧ y = 2) ∨ (x = 0 ∧ y = -2) ∨
  (x = 1 ∧ y = 1) ∨ (x = 1 ∧ y = -1) ∨ (x = -1 ∧ y = 1) ∨ (x = -1 ∧ y = -1)

theorem step (t : ℕ) (x y : ℤ) : cell 73 (t + 1) x y = Nat.testBit 73
    ((cell 73 t x y).toNat + 2 * ((cell 73 t (x + 1) y).toNat + (cell 73 t (x - 1) y).toNat +
      (cell 73 t x (y + 1)).toNat + (cell 73 t x (y - 1)).toNat)) := rfl

theorem s0 (x y : ℤ) : cell 73 0 x y = if N0 x y then true else false := by
  show decide (x = 0 ∧ y = 0) = _
  split_ifs with h <;> simp [h]

theorem s1 (x y : ℤ) : cell 73 1 x y = if N1 x y then false else true := by
  rw [step, s0, s0, s0, s0, s0]
  simp only [N0, N1]
  by_cases hf : x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y
  · simp (disch := omega) only [if_neg]; decide
  · obtain ⟨h1, h2, h3, h4⟩ : -3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3 := by omega
    interval_cases x <;> interval_cases y <;> decide

theorem s2 (x y : ℤ) : cell 73 2 x y = if N1 x y then true else false := by
  rw [step, s1, s1, s1, s1, s1]
  simp only [N1]
  by_cases hf : x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y
  · simp (disch := omega) only [if_neg]; decide
  · obtain ⟨h1, h2, h3, h4⟩ : -3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3 := by omega
    interval_cases x <;> interval_cases y <;> decide

theorem s3 (x y : ℤ) : cell 73 3 x y = if N3 x y then false else true := by
  rw [step, s2, s2, s2, s2, s2]
  simp only [N1, N3]
  by_cases hf : x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y
  · simp (disch := omega) only [if_neg]; decide
  · obtain ⟨h1, h2, h3, h4⟩ : -3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3 := by omega
    interval_cases x <;> interval_cases y <;> decide

theorem s4 (x y : ℤ) : cell 73 4 x y = false := by
  rw [step, s3, s3, s3, s3, s3]
  simp only [N3]
  by_cases hf : x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y
  · simp (disch := omega) only [if_neg]; decide
  · obtain ⟨h1, h2, h3, h4⟩ : -3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3 := by omega
    interval_cases x <;> interval_cases y <;> decide

theorem st (n : ℕ) (hn : 4 ≤ n) (x y : ℤ) : cell 73 n x y = decide (n % 2 = 1) := by
  induction n, hn using Nat.le_induction generalizing x y with
  | base => rw [s4]; rfl
  | succ n hn ih =>
    rw [step]
    simp only [ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [show (n + 1) % 2 = 1 by omega, h]; decide
    · rw [show (n + 1) % 2 = 0 by omega, h]; decide

theorem geo10 (n : ℕ) : 9 * ∑ i ∈ Finset.range (n + 1), (10 : ℤ) ^ (n - i) = 10 ^ (n + 1) - 1 := by
  have h := Finset.sum_range_reflect (fun i => (10 : ℤ) ^ i) (n + 1)
  simp only [Nat.add_sub_cancel] at h
  rw [h]
  have := geom_sum_mul (10 : ℤ) (n + 1)
  linarith

theorem ha (n : ℕ) (hn : 4 ≤ n) : 9 * a n = if n % 2 = 0 then 0 else 10 ^ (n + 1) - 1 := by
  unfold a
  simp only [st n hn]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · simp [h]
  · simpa [h] using geo10 n

theorem even_q (n : ℕ) (h3 : 3 < n) (he : Even n) : (a n : ℚ) = 0 := by
  have h := ha n (by omega)
  simp [Nat.even_iff.mp he] at h
  exact_mod_cast h

theorem odd_q (n : ℕ) (h3 : 3 < n) (ho : Odd n) : (a n : ℚ) = (10 ^ (n + 1) - 1) / 9 := by
  have h := ha n (by omega)
  rw [if_neg (by have := Nat.odd_iff.mp ho; omega)] at h
  have hq : (9 * a n : ℚ) = 10 ^ (n + 1) - 1 := by exact_mod_cast h
  linarith

theorem recurrence (n : ℕ) (hn : 7 < n) : (a n : ℚ) = 101 * a (n - 2) - 100 * a (n - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  simp only [Nat.reduceSubDiff]
  rcases Nat.even_or_odd m with hm | hm
  · rw [even_q _ (by omega) (by simpa [parity_simps] using hm), even_q (m + 6) (by omega) (by simpa [parity_simps] using hm),
      even_q (m + 4) (by omega) (by simpa [parity_simps] using hm)]
    norm_num
  · rw [odd_q _ (by omega) (by simpa [parity_simps] using hm), odd_q (m + 6) (by omega) (by simpa [parity_simps] using hm),
      odd_q (m + 4) (by omega) (by simpa [parity_simps] using hm)]
    ring

open PowerSeries

private lemma v0 : (a 0 : ℚ) = 1 := by exact_mod_cast (show a 0 = 1 by decide)
private lemma v1 : (a 1 : ℚ) = 1 := by exact_mod_cast (show a 1 = 1 by decide)
private lemma v2 : (a 2 : ℚ) = 100 := by exact_mod_cast (show a 2 = 100 by decide)
private lemma v3 : (a 3 : ℚ) = 11 := by exact_mod_cast (show a 3 = 11 by decide)
private lemma v4 : (a 4 : ℚ) = 0 := by exact_mod_cast (show a 4 = 0 by have h := ha 4 (by norm_num); norm_num at h; omega)
private lemma v5 : (a 5 : ℚ) = 111111 := by exact_mod_cast (show a 5 = 111111 by have h := ha 5 (by norm_num); norm_num at h; omega)
private lemma v6 : (a 6 : ℚ) = 0 := by exact_mod_cast (show a 6 = 0 by have h := ha 6 (by norm_num); norm_num at h; omega)
private lemma v7 : (a 7 : ℚ) = 11111111 := by exact_mod_cast (show a 7 = 11111111 by have h := ha 7 (by norm_num); norm_num at h; omega)

private lemma recD (m : ℕ) : (1 : ℚ) * (a (m + 8) : ℚ) + (-101 : ℚ) * (a (m + 6) : ℚ) + (100 : ℚ) * (a (m + 4) : ℚ) = 0 := by
  have h := recurrence (m + 8) (by omega)
  rw [show m + 8 - 2 = m + 6 by omega, show m + 8 - 4 = m + 4 by omega] at h
  linarith

set_option maxHeartbeats 0 in
private lemma generating_function : PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) : PowerSeries ℚ) = 1 + X - X ^ 2 - 90 * X ^ 3 - 10000 * X ^ 4 + 110100 * X ^ 5 + 10000 * X ^ 6 - 110000 * X ^ 7 := by
  have el : ∀ S : PowerSeries ℚ, S * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) : PowerSeries ℚ) = PowerSeries.C (1 : ℚ) * (S * X ^ 0) + PowerSeries.C (-101 : ℚ) * (S * X ^ 2) + PowerSeries.C (100 : ℚ) * (S * X ^ 4) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (1 + X - X ^ 2 - 90 * X ^ 3 - 10000 * X ^ 4 + 110100 * X ^ 5 + 10000 * X ^ 6 - 110000 * X ^ 7 : PowerSeries ℚ) = (X ^ 0 : PowerSeries ℚ) * PowerSeries.C (1 : ℚ) + (X ^ 1 : PowerSeries ℚ) * PowerSeries.C (1 : ℚ) + (X ^ 2 : PowerSeries ℚ) * PowerSeries.C (-1 : ℚ) + (X ^ 3 : PowerSeries ℚ) * PowerSeries.C (-90 : ℚ) + (X ^ 4 : PowerSeries ℚ) * PowerSeries.C (-10000 : ℚ) + (X ^ 5 : PowerSeries ℚ) * PowerSeries.C (110100 : ℚ) + (X ^ 6 : PowerSeries ℚ) * PowerSeries.C (10000 : ℚ) + (X ^ 7 : PowerSeries ℚ) * PowerSeries.C (-110000 : ℚ) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er]
  ext n
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 8 with h | h
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6, v7]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have hr := recD m
    simp
    linarith

end P285648

theorem OMA.solution : type_of% @OMA.S_oeis_a285648.main :=
  ⟨P285648.generating_function, P285648.even_q, P285648.odd_q, P285648.recurrence⟩
