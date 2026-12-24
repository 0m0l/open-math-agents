import OMAStatements.S_oeis_a267351

open OMA.S_oeis_a267351 PowerSeries Finset

lemma S t i : state t i = ((t % 2 = 0 ↔ i = 0) ∨ 0 < t ∧ (i = 1 ∨ i = -1) : Bool) := by
  induction t generalizing i <;> grind [state, show ∀ l c r, eca 123 l c r = (!c || l != r) by decide]

lemma K m : (a (m + 1) : ℤ) = if m % 2 = 1 then 7 * 2 ^ m else 2 ^ (2 * m + 3) - 2 ^ (m + 1) - 1 := by
  rw [a, ← sum_filter]
  push_cast
  split_ifs
  · rw [show (range _).filter _ = {m, m + 1, m + 2} by grind [S]]
    simp [show 2 * (m + 1) = m + (m + 2) by ring, Nat.add_sub_add_left]
    ring
  · rw [show (range _).filter _ = (range (2 * (m + 1) + 1)).erase (m + 1) by grind [S],
      sum_erase_eq_sub (by simp), sum_flip (2 ^ ·)]
    grind [geom_sum_mul (2 : ℤ) (2 * (m + 1) + 1)]

theorem OMA.solution : type_of% @OMA.S_oeis_a267351.main := by
  refine ⟨fun | k + 7, _ => by grind [K], ?_⟩
  set F := mk fun n => (a n : ℤ)
  linear_combination (by
    ext (_|_|_|_|_|_|_|_) <;> simp [-nsmul_eq_mul, coeff_mul_X_pow', F, coeff_X_pow, coeff_X, K, show a 0 = 1 from rfl] <;> grind :
     F - 21 • (F * X ^ 2) + 84 • (F * X ^ 4) - 64 • (F * X ^ 6) =
      1 + 5 • X - 7 • X ^ 2 + 14 • X ^ 3 - 154 • X ^ 4 - 64 • X ^ 5 + 160 • X ^ 6)
