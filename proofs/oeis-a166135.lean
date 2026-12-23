import OMAStatements.S_oeis_a166135
import Mathlib

open OMA.S_oeis_a166135
open PowerSeries

namespace P166135

theorem nC (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : PowerSeries ℚ) = C (OfNat.ofNat n : ℚ) :=
  (map_ofNat C n).symm

theorem cXd (F : PowerSeries ℚ) (k : ℕ) : coeff k (X * d⁄dX ℚ F) = coeff k F * k := by
  rcases k with _ | k
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

set_option maxHeartbeats 4000000 in
theorem ode (G U T : PowerSeries ℚ) (hG : G * 2 = U - 1) (hU : X * U ^ 2 = 2 - 2 * T - 3 * X) (hT : T ^ 2 = 1 - 4 * X) (hT0 : constantCoeff T = 1) (hU0 : constantCoeff U = 1) :
    (-12 * X ^ 2 - 12 * X) * (G) + (-108 * X ^ 3 - 54 * X ^ 2 - 19 * X + 2) * (X * d⁄dX ℚ G) + (-216 * X ^ 3 - 78 * X ^ 2 + 17 * X + 4) * (X * d⁄dX ℚ (X * d⁄dX ℚ G)) = 6 * X ^ 2 + 6 * X := by
  have hG1 := congrArg (d⁄dX ℚ) hG
  have hG2 := congrArg (d⁄dX ℚ) hG1
  have hU1 := congrArg (d⁄dX ℚ) hU
  have hU2 := congrArg (d⁄dX ℚ) hU1
  have hT1 := congrArg (d⁄dX ℚ) hT
  have hT2 := congrArg (d⁄dX ℚ) hT1
  simp only [nC, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, derivative_C, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, map_add, map_sub, Derivation.map_one_eq_zero, mul_one, mul_zero, add_zero, sub_zero, zero_add, map_zero] at hG1 hG2 hU1 hU2 hT1 hT2
  simp only [map_ofNat] at hG1 hG2 hU1 hU2 hT1 hT2
  push_cast at hG1 hG2 hU1 hU2 hT1 hT2
  have key : (X ^ 0 * (2)) ^ 3 * (X ^ 1 * (2 * U)) ^ 3 * (X ^ 0 * (2 * T)) ^ 3 * (X ^ 1 * (1)) ^ 2 * (X ^ 0 * (1)) ^ 4 * (-216 * X ^ 5 * (d⁄dX ℚ (d⁄dX ℚ G)) - 324 * X ^ 4 * (d⁄dX ℚ G) - 78 * X ^ 4 * (d⁄dX ℚ (d⁄dX ℚ G)) - 132 * X ^ 3 * (d⁄dX ℚ G) + 17 * X ^ 3 * (d⁄dX ℚ (d⁄dX ℚ G)) - 12 * X ^ 2 * G - 2 * X ^ 2 * (d⁄dX ℚ G) + 4 * X ^ 2 * (d⁄dX ℚ (d⁄dX ℚ G)) - 6 * X ^ 2 - 12 * X * G + 6 * X * (d⁄dX ℚ G) - 6 * X) = 0 := by
    linear_combination (165888 * X ^ 8 - 82944 * X ^ 7 * T ^ 2 + 165888 * X ^ 7 * T - 9216 * X ^ 7 - 55296 * X ^ 6 * T ^ 2 + 101376 * X ^ 6 * T - 55296 * X ^ 6 - 4608 * X ^ 5 * T ^ 3 + 12288 * X ^ 5 * T - 8192 * X ^ 5 + 1792 * X ^ 4 * T ^ 3 - 2048 * X ^ 4 * T ^ 2) * hT + (-221184 * X ^ 8 + 41472 * X ^ 7 * T ^ 3 - 55296 * X ^ 7 * T ^ 2 - 79872 * X ^ 7 - 1152 * X ^ 6 * U ^ 2 * T ^ 3 + 24192 * X ^ 6 * T ^ 3 - 27648 * X ^ 6 * T ^ 2 + 17408 * X ^ 6 + 448 * X ^ 5 * U ^ 2 * T ^ 3 + 2304 * X ^ 5 * T ^ 4 + 3648 * X ^ 5 * T ^ 3 - 9728 * X ^ 5 * T ^ 2 + 4096 * X ^ 5 - 896 * X ^ 4 * T ^ 4 + 128 * X ^ 4 * T ^ 3 + 1024 * X ^ 4 * T ^ 2) * hU + (-3072 * X ^ 7 * U ^ 3 * T ^ 3 - 3072 * X ^ 6 * U ^ 3 * T ^ 3) * hG + (-27648 * X ^ 9 * U ^ 2 * T * (d⁄dX ℚ T) + 55296 * X ^ 9 * U ^ 2 + 13824 * X ^ 8 * U ^ 2 * T ^ 2 - 9984 * X ^ 8 * U ^ 2 * T * (d⁄dX ℚ T) + 19968 * X ^ 8 * U ^ 2 + 27648 * X ^ 8 * T ^ 2 * (d⁄dX ℚ T) + 82944 * X ^ 8 * T ^ 2 - 55296 * X ^ 8 * T + 6912 * X ^ 7 * U ^ 2 * T ^ 2 + 2176 * X ^ 7 * U ^ 2 * T * (d⁄dX ℚ T) - 4352 * X ^ 7 * U ^ 2 + 9984 * X ^ 7 * T ^ 2 * (d⁄dX ℚ T) + 29952 * X ^ 7 * T ^ 2 - 19968 * X ^ 7 * T + 2432 * X ^ 6 * U ^ 2 * T ^ 2 + 512 * X ^ 6 * U ^ 2 * T * (d⁄dX ℚ T) - 1024 * X ^ 6 * U ^ 2 - 2176 * X ^ 6 * T ^ 2 * (d⁄dX ℚ T) - 6528 * X ^ 6 * T ^ 2 + 4352 * X ^ 6 * T - 256 * X ^ 5 * U ^ 2 * T ^ 2 - 512 * X ^ 5 * T ^ 2 * (d⁄dX ℚ T) - 1536 * X ^ 5 * T ^ 2 + 1024 * X ^ 5 * T) * hT1 + (27648 * X ^ 9 * U ^ 2 * T ^ 2 + 9984 * X ^ 8 * U ^ 2 * T ^ 2 - 2176 * X ^ 7 * U ^ 2 * T ^ 2 - 512 * X ^ 6 * U ^ 2 * T ^ 2) * hT2 + (27648 * X ^ 9 * U * (d⁄dX ℚ U) * T ^ 3 + 9984 * X ^ 8 * U * (d⁄dX ℚ U) * T ^ 3 - 27648 * X ^ 8 * T ^ 3 * (d⁄dX ℚ T) - 41472 * X ^ 8 * T ^ 3 - 1920 * X ^ 7 * U ^ 2 * T ^ 3 - 2176 * X ^ 7 * U * (d⁄dX ℚ U) * T ^ 3 - 9984 * X ^ 7 * T ^ 3 * (d⁄dX ℚ T) - 14976 * X ^ 7 * T ^ 3 - 3520 * X ^ 6 * U ^ 2 * T ^ 3 - 512 * X ^ 6 * U * (d⁄dX ℚ U) * T ^ 3 + 2176 * X ^ 6 * T ^ 3 * (d⁄dX ℚ T) + 3264 * X ^ 6 * T ^ 3 + 512 * X ^ 5 * T ^ 3 * (d⁄dX ℚ T) + 768 * X ^ 5 * T ^ 3) * hU1 + (-27648 * X ^ 9 * U ^ 2 * T ^ 3 - 9984 * X ^ 8 * U ^ 2 * T ^ 3 + 2176 * X ^ 7 * U ^ 2 * T ^ 3 + 512 * X ^ 6 * U ^ 2 * T ^ 3) * hU2 + (-82944 * X ^ 9 * U ^ 3 * T ^ 3 - 33792 * X ^ 8 * U ^ 3 * T ^ 3 - 512 * X ^ 7 * U ^ 3 * T ^ 3 + 1536 * X ^ 6 * U ^ 3 * T ^ 3) * hG1 + (-55296 * X ^ 10 * U ^ 3 * T ^ 3 - 19968 * X ^ 9 * U ^ 3 * T ^ 3 + 4352 * X ^ 8 * U ^ 3 * T ^ 3 + 1024 * X ^ 7 * U ^ 3 * T ^ 3) * hG2
  have hE := (mul_eq_zero.mp key).resolve_left (by simp [X_ne_zero, nC]; constructor <;> rintro rfl <;> simp at *)
  simp only [Derivation.leibniz, derivative_X, smul_eq_mul, map_ofNat]
  linear_combination hE

end P166135

theorem OMA.solution : type_of% @OMA.S_oeis_a166135.main := by
  intro T U G hT hT0 hU hU0 hG hG0 n hn
  rw [coeff_zero_eq_constantCoeff_apply] at hT0 hU0
  have e := congrArg (coeff n) (P166135.ode G U T hG hU hT hT0 hU0)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  simp only [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
    show k + 3 - 3 = k by omega]
  simp only [P166135.nC, sub_mul, add_mul, neg_mul, pow_succ, pow_zero, one_mul, mul_assoc, map_add,
    map_sub, map_neg, coeff_C_mul, P166135.cXd, coeff_succ_X_mul, coeff_derivative, coeff_X] at e
  simp at e
  push_cast at e ⊢
  linear_combination e
