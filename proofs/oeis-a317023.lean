import OMAStatements.S_oeis_a317023


open Finset Nat OMA.S_oeis_a317023
theorem OMA.solution : type_of% @OMA.S_oeis_a317023.main := by
  have h (m : ℕ) : target (m + 1) = ∑ p ∈ antidiagonal m, (-1 : ℤ) ^ p.1 * (p.1.choose p.2) := by

    induction m using twoStepInduction with
    | zero => simp [target]
    | one => simp [target, antidiagonal_succ]
    | more n h1 h2 =>
      rw [target, h1, h2, antidiagonal_succ_succ', antidiagonal_succ']
      simp [choose_succ_succ, sum_add_distrib, pow_succ, mul_add]
      ring
  rintro (_ | n)
  · simp [entry, target]
  · rw [h, sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [entry, mul_sub, sum_sub_distrib]
    rw [Int.alternating_sum_range_choose_of_ne n.succ_ne_zero, sum_range_succ']
    simp [pow_succ]
