import OMAStatements.S_oeis_a176750
import Mathlib

open PowerSeries OMA.S_oeis_a176750

theorem l : ∀ n, aList n = (List.range (n + 1)).map a
  | 0 | 1 => rfl
  | n + 2 => by simp [@List.range_succ (n + 2), a, aList, l (n + 1)]

theorem OMA.solution : type_of% @OMA.S_oeis_a176750.main := by
  intro n h
  have : mk a = 1 + X * (mk a * mk a - mk 1) + X + X + X + X := by
    ext (_ | _ | n) <;> simp [coeff_X] <;> try rfl
    rw [a, aList, l, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp
    congr!
    grind
  have := mk_one_mul_one_sub_eq_one ℤ
  have d := congrArg (d⁄dX ℤ) (by grind : mk a * (1 - X) * (1 - X * mk a) = 1 + X + X - (X + X) ^ 2)
  simp at d
  have := congr(coeff n $(mul_left_cancel₀ (by apply_fun constantCoeff; simp) (by grind :
    (1 - 2 * X * mk a) * ((1 - X) * (1 - X * (5 - X * (16 * X - 8))) * (X * d⁄dX ℤ (mk a))
      + (1 - X * (4 - X * (5 - 4 * X))) * mk a) = _ * (1 + X * (4 - X * (14 - 8 * X))))))
  obtain _ | _ | _ | _ | _ | n := n <;>
    simp [← map_ofNat C, coeff_derivative, coeff_X, sub_mul, mul_assoc, -eq_intCast] at this ⊢ <;>
    grind
