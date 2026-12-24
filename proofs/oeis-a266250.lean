import OMAStatements.S_oeis_a266250

/-! Rule 9 from a single ON cell: after a short transient (steps 0–4 computed explicitly), even
steps have exactly the four ON cells t-4, t-3, t-2, t, and odd steps have every cell of -t..t ON
except t-6, t-4, t-3, t-2, t-1, t. Summing the row counts gives the closed form, from which the
recurrence and the generating function follow coefficientwise.
Credit: @justusklocke-cloud and @clementtrecourt (merged proofs; same argument). -/

namespace A266250Aux

open OMA.S_oeis_a266250

lemma rule_iff (l c r : Bool) : ruleOut 9 l c r = true ↔
    ((¬ l = true ∧ ¬ c = true ∧ ¬ r = true) ∨ (¬ l = true ∧ c = true ∧ r = true)) := by
  cases l <;> cases c <;> cases r <;> decide

lemma s0 (i : ℤ) : cell 9 0 i = true ↔ i = 0 := by
  simp [cell]

lemma s1 (i : ℤ) : cell 9 1 i = true ↔ ¬(i = -1 ∨ i = 0 ∨ i = 1) := by
  rw [cell, rule_iff]
  simp only [s0]
  omega

lemma s2 (i : ℤ) : cell 9 2 i = true ↔ i = 0 ∨ i = 2 := by
  rw [cell, rule_iff]
  simp only [s1]
  omega

lemma s3 (i : ℤ) : cell 9 3 i = true ↔ ¬(i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) := by
  rw [cell, rule_iff]
  simp only [s2]
  omega

lemma s4 (i : ℤ) : cell 9 4 i = true ↔ i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4 := by
  rw [cell, rule_iff]
  simp only [s3]
  omega

lemma state (t : ℕ) (ht : 4 ≤ t) : ∀ i : ℤ, cell 9 t i = true ↔
    ((t % 2 = 0 ∧ (i = (t : ℤ) - 4 ∨ i = (t : ℤ) - 3 ∨ i = (t : ℤ) - 2 ∨ i = t)) ∨
     (t % 2 = 1 ∧ ¬(i = (t : ℤ) - 6 ∨ i = (t : ℤ) - 4 ∨ i = (t : ℤ) - 3 ∨ i = (t : ℤ) - 2 ∨
        i = (t : ℤ) - 1 ∨ i = t))) := by
  induction t, ht using Nat.le_induction with
  | base => intro i; rw [s4]; omega
  | succ t ht ih => intro i; rw [cell, rule_iff]; simp only [ih]; push_cast; omega

lemma on_big (t : ℕ) (ht : 4 ≤ t) :
    (onCount 9 t : ℚ) = (2 * t - 1) / 2 + (-1) ^ t * (9 - 2 * t) / 2 := by
  have h := state t ht
  unfold onCount
  push_cast
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' t
  · rw [Finset.sum_congr rfl fun (j : ℕ) _ => show (if cell 9 t (j - t) then 1 else 0 : ℚ) =
      (if j = 2 * t - 4 then 1 else 0) + (if j = 2 * t - 3 then 1 else 0) +
      (if j = 2 * t - 2 then 1 else 0) + (if j = 2 * t then 1 else 0) by
        simp only [h]; split_ifs <;> norm_num <;> omega]
    simp (disch := omega) [Finset.sum_add_distrib, hk, pow_mul]
    ring
  · rw [Finset.sum_congr rfl fun (j : ℕ) _ => show (if cell 9 t (j - t) then 1 else 0 : ℚ) =
      1 - (if j = 2 * t - 6 then 1 else 0) - (if j = 2 * t - 4 then 1 else 0) -
      (if j = 2 * t - 3 then 1 else 0) - (if j = 2 * t - 2 then 1 else 0) -
      (if j = 2 * t - 1 then 1 else 0) - (if j = 2 * t then 1 else 0) by
        simp only [h]; split_ifs <;> norm_num <;> omega]
    simp (disch := omega) [Finset.sum_sub_distrib, hk, pow_succ, pow_mul]
    ring

lemma a_cl (n : ℕ) (hn : 3 ≤ n) :
    (a n : ℚ) = ((n : ℚ) ^ 2 - (-1 : ℚ) ^ n * ((n : ℚ) - 4) + 2) / 2 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [show a 3 = 5 by decide]
  | succ n hn ih =>
    rw [a, Finset.sum_range_succ, Int.cast_add, ← a, ih, Int.cast_natCast, on_big _ (by omega)]
    push_cast
    ring

end A266250Aux

open OMA.S_oeis_a266250 A266250Aux PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a266250.main := by
  refine ⟨a_cl, fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp (disch := omega) only [a_cl, Nat.reduceSubDiff]
    push_cast
    ring
  · rw [show ((1 - X) ^ 3 * (1 + X) ^ 2 : ℚ⟦X⟧) = 1 - X ^ 1 - X ^ 2 - X ^ 2 + X ^ 3 + X ^ 3 + X ^ 4 - X ^ 5 by ring,
      show (1 + 2 * X ^ 3 + X ^ 4 + X ^ 5 - 2 * X ^ 6 + X ^ 7 : ℚ⟦X⟧) = 1 + X ^ 3 + X ^ 3 + X ^ 4 + X ^ 5 - X ^ 6 - X ^ 6 + X ^ 7 by ring]
    ext n
    simp only [mul_sub, mul_add, mul_one, map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_one, coeff_X_pow]
    rcases lt_or_ge n 8 with h | h
    · have : a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 3 := by decide
      interval_cases n <;> simp (disch := omega) [a_cl, this] <;> norm_num
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      simp (disch := omega) [a_cl, Nat.reduceSubDiff]
      ring
