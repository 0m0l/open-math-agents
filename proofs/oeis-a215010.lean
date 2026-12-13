import OMAStatements.S_oeis_a215010
import Mathlib

/-!
Disproof: a convex equiangular 12-gon whose side lengths are 1, 2, ..., 12.

Counterclockwise, the sides are (1, 2, 11, 12, 3, 4, 7, 8, 5, 6, 9, 10), that is `t = d = 1` and
`m = (0, 1, 10, 11, 2, 3, 6, 7, 4, 5, 8, 9)`. With `ζ = exp(2πi/12)` the closing condition is
`∑ s_k ζ^k = 0`, and indeed `∑ s_k x^k = c(x) (1 + x^6) + e(x) (1 + x^4 + x^8)` with
`c = 1 + 2x + 5x^2 + 6x^3 + 3x^4 + 4x^5` and `e = 6x^2 + 6x^3`, while `ζ^6 = -1` and
`1 + ζ^4 + ζ^8 = 0` since `ζ^6` and `ζ^4` are primitive 2nd and 3rd roots of unity.
-/

open OMA.S_oeis_a215010 Complex

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a215010.main) := by
  intro h
  have hp := isPrimitiveRoot_exp 12 (by norm_num)
  have h6 := (hp.pow_of_dvd (by norm_num) (by norm_num : 6 ∣ 12)).eq_neg_one_of_two_right
  have h3 := (hp.pow_of_dvd (by norm_num) (by norm_num : 4 ∣ 12)).geom_sum_eq_zero (by norm_num)
  have e (k : ℕ) : exp (2 * Real.pi * I * k / (12 : ℕ)) = exp (2 * Real.pi * I / (12 : ℕ)) ^ k := by
    rw [← exp_nat_mul]; ring_nf
  have := h 12 (fun k => ![0, 1, 10, 11, 2, 3, 6, 7, 4, 5, 8, 9] k + 1) (by norm_num) (by decide) ?_
    ⟨1, 1, one_pos, one_pos, .ofBijective ![0, 1, 10, 11, 2, 3, 6, 7, 4, 5, 8, 9] (by decide), by decide⟩
  · norm_num at this
  simp only [ClosesEquiangular, e, Fin.sum_univ_succ]
  simp [Finset.sum_range_succ] at h3 h6 ⊢
  generalize exp _ = ζ at *
  linear_combination (1 + 2 * ζ + 5 * ζ ^ 2 + 6 * ζ ^ 3 + 3 * ζ ^ 4 + 4 * ζ ^ 5) * h6 + (6 * ζ ^ 2 + 6 * ζ ^ 3) * h3
