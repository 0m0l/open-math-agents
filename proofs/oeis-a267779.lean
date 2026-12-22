import OMAStatements.S_oeis_a267779

open OMA.S_oeis_a267779 PowerSeries Finset

lemma S t i : state t i = (if t = 0 then i = 0 else i ≠ t - 1 ∧ (t % 2 = 0 → i ≠ t - 2) : Bool) := by
  induction t generalizing i <;> grind [state, show ∀ l c r, eca 211 l c r = if l then c || !r else !c by decide]

lemma K m : 9 * (a (m + 1) : ℤ) = 1000 * 100 ^ m - if m % 2 = 1 then 991 else 91 := by
  rw [a, ← sum_filter, show (range _).filter _ = range (2 * (m + 1) + 1) \ {2 * m + 1, 2 * m + (m + 1) % 2} by grind [S]]
  push_cast
  rw [sum_sdiff_eq_sub (by grind), sum_flip (10 ^ ·)]
  grind [geom_sum_mul (10 : ℤ) (2 * m + 3), pow_mul (10 : ℤ) 2 m, sum_pair, pair_eq_singleton]

theorem OMA.solution : type_of% @OMA.S_oeis_a267779.main := by
  refine ⟨fun | k + 4, _ => by grind [K], ?_⟩
  set F := mk fun n => (a n : ℤ)
  linear_combination (by
    ext (_|_|_|_|_) <;> simp [-nsmul_eq_mul, coeff_mul_X_pow', F, coeff_X_pow, coeff_X] <;> grind [K, show a 0 = 1 from rfl] :
     F - 100 • (F * X) - F * X ^ 2 + 100 • (F * X ^ 3) = 1 + X + 900 • X ^ 2 + 11000 • X ^ 3)
