import OMAStatements.S_mo_120636

open Polynomial Finset
open scoped BigOperators Polynomial

noncomputable def P (n : ℕ) (f : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ range (n + 1), C (f j) * bernsteinPolynomial ℝ n j

theorem OMA.solution : type_of% @OMA.S_mo_120636.main := by
  refine ⟨fun f n p => ?_, fun x => max 1 (x + 1), 1,
    fun x => zero_lt_one.trans_le (le_max_left _ _),
    (convexOn_const 1 convex_univ).sup ((convexOn_id convex_univ).add_const 1),
    fun p _ => by norm_num [sum_range_succ, bernsteinPolynomial]; ring⟩
  have hd : (P n f).derivative = (n : ℝ[X]) * P (n - 1) (fun j => f (j + 1) - f j) := by
    cases n with
    | zero => simp [P, bernsteinPolynomial]
    | succ n =>
      let B := bernsteinPolynomial ℝ n
      -- The final weight vanishes, so splitting at either end gives the same sum.
      have sh : (∑ j ∈ range (n + 1), C (f (j + 1)) * B (j + 1)) + C (f 0) * B 0 =
          ∑ j ∈ range (n + 1), C (f j) * B j := by
        rw [← sum_range_succ' (fun j => C (f j) * B j) (n + 1),
          sum_range_succ (fun j => C (f j) * B j) (n + 1),
          show B (n + 1) = 0 from bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_succ_self n), mul_zero, add_zero]
      unfold P
      rw [derivative_sum, sum_range_succ' fun j => derivative (C (f j) * bernsteinPolynomial ℝ (n + 1) j)]
      simp only [derivative_C_mul, bernsteinPolynomial.derivative_succ,
        bernsteinPolynomial.derivative_zero, Nat.succ_sub_one, map_sub, sub_mul,
        mul_left_comm (C _) ((n + 1 : ℕ) : ℝ[X]), mul_sub, sum_sub_distrib, ← mul_sum]
      rw [← sh]
      ring
  have h := (P n f).hasDerivAt p
  rw [hd] at h
  simpa only [P, eval_mul, eval_natCast, eval_C, eval_finsetSum] using h
