import OMAStatements.S_mo_132869
import Mathlib

/-!
Divergence: sqrt(1 + π²n²) ≤ 4(n+1), so 1/(n+1) ≤ 4 times the term; summability of the
terms would make the harmonic series summable.
Convergence: (n+1)² ≤ 2(1 + π²n²), so the term is at most 2/(n+1)², a shifted p-series.
-/

theorem OMA.solution : type_of% @OMA.S_mo_132869.main := by
  have hp4 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hp1 : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  constructor
  · intro hs
    have h2 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹) := by
      refine (hs.mul_left 4).of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      have hpos : 0 < Real.sqrt (1 + (Real.pi * (n : ℝ)) ^ 2) := by positivity
      have hsq : Real.sqrt (1 + (Real.pi * (n : ℝ)) ^ 2) ≤ 4 * ((n : ℝ) + 1) := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right hp4 (sq_nonneg (n : ℝ)), (n.cast_nonneg : (0:ℝ) ≤ n)]
      rw [Nat.cast_add, Nat.cast_one, inv_eq_one_div, mul_one_div,
        div_le_div_iff₀ (by positivity) hpos]
      linarith
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1 h2)
  · have h3 : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ)) ^ 2) :=
      (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num))
    refine (h3.mul_left 2).of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    rw [Nat.cast_add, Nat.cast_one, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hp1 (sq_nonneg (n : ℝ)), sq_nonneg ((n : ℝ) - 1)]
