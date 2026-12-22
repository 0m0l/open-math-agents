import OMAStatements.S_oeis_a177165
import Mathlib

/-!
Shortened from the merged proof (same route). `l`: the list `aList n` is `[a 0, ..., a n]`. So the
generating function F satisfies F = 1 + X (F^2 - 1/(1 - X)) + 8 X, i.e. (1 - X) F (1 - X F) = 1 + 6 X - 8 X^2.
Differentiating and cancelling S = 1 - 2 X F gives a first order linear equation for F with polynomial
coefficients; the recurrence is its coefficient of X^n.
-/

open PowerSeries OMA.S_oeis_a177165

theorem l : ∀ n, aList n = (List.range (n + 1)).map a
  | 0 | 1 => rfl
  | n + 2 => by simp [@List.range_succ (n + 2), a, aList, l (n + 1)]

theorem OMA.solution : type_of% @OMA.S_oeis_a177165.main := by
  intro n h
  have : mk a = 1 + X * (mk a * mk a - mk 1) + X + X + X + X + X + X + X + X := by
    ext (_ | _ | n) <;> simp [coeff_X] <;> try rfl
    rw [a, aList, l, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp
    congr!
    grind
  have := mk_one_mul_one_sub_eq_one ℤ
  have d := congrArg (d⁄dX ℤ) (by grind : mk a * (1 - X) * (1 - X * mk a) = 1 + (X + X) * (1 + 1 + 1 - (X + X) - (X + X)))
  simp at d
  have := congr(coeff n $(mul_left_cancel₀ (by apply_fun constantCoeff; simp) (by grind :
    (1 - 2 * X * mk a) * ((1 - X) * (1 - X * (5 - X * (32 * X - 24))) * (X * d⁄dX ℤ (mk a))
      + (1 - X * (4 - X * (5 - 4 * X))) * mk a) = _ * (1 + X * (12 - X * (30 - 16 * X))))))
  obtain _ | _ | _ | _ | _ | n := n <;>
    simp [← map_ofNat C, coeff_derivative, coeff_X, sub_mul, mul_assoc, -eq_intCast] at this ⊢ <;>
    grind
