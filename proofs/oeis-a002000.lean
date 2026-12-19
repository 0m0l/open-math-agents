import OMAStatements.S_oeis_a002000

open OMA.S_oeis_a002000

/-- Write the shifted term as a multiple of the required power of three. -/
private theorem shift (n : ℕ) : (3 : ℤ) ^ (2 * n + 2) ∣ a n + 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    -- The recurrence gives a (n + 1) + 2 = (a n + 2) * (a n - 1)^2.
    use k * (3 ^ (2 * n) * 3 * k - 1) ^ 2
    simp only [Nat.mul_succ, pow_add] at hk ⊢
    rw [a, show a n = _ - 2 from eq_sub_of_add_eq hk]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a002000.main := by
  intro n r hr
  apply Int.modEq_iff_dvd.mpr
  have factor (j : ℕ) (hj : n + r ≤ 2 * j) : (3 : ℤ) ^ (n + r + 2) ∣ a j + 2 :=
    (pow_dvd_pow 3 (by omega)).trans (shift j)
  simpa using dvd_sub (factor n (by omega)) (factor (n + 1) (by omega))
