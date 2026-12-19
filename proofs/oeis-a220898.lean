import OMAStatements.S_oeis_a220898
import Mathlib

open PowerSeries

theorem cXd (F : ℚ⟦X⟧) (k : ℕ) : coeff k (X * d⁄dX ℚ F) = coeff k F * k := by
  rcases k with _ | k
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a220898.main := by
  intro T G hT hG _ n hn
  have h1 := congrArg (d⁄dX ℚ) hT
  simp at h1
  have e : T^2*(3-2*T)*d⁄dX ℚ T = (T^3-T+1)^2 := by linear_combination (T^3-T+1)*h1 + (1-3*T^2)*d⁄dX ℚ T*hT
  have hA : T^2 * d⁄dX ℚ G = (T^3-T+1)^2 := by
    rw [hG, ← map_ofNat C 3]; simp; simp only [map_ofNat]; linear_combination e
  have h2 := congrArg (d⁄dX ℚ) hA
  simp at h2
  have hB : T^5*(3-2*T)*d⁄dX ℚ (d⁄dX ℚ G) = 2*(T^3-T+1)^3*(2*T^3-1) := by
    linear_combination T^3*(3-2*T)*h2 - 2*(T^2*d⁄dX ℚ G - (T^3-T+1)*T*(3*T^2-1))*e - 2*(T^3-T+1)^2*hA
  have k : ∀ Y W, Y = T-1 → W = T^3-T+1 → T^5*(3-2*T)*W*((2*W-4*Y)*(T*(3-T)) - 4*Y - 4*W) + T^3*(3-2*T)*(-46*Y^4 - 82*Y^3*W - 26*Y^2*W^2 + 10*Y*W^3) + 2*(2*T^3-1)*(-23*Y^5 - 42*Y^4*W - 15*Y^3*W^2 + 4*Y^2*W^3) = 0 := by
    rintro _ _ rfl rfl; ring
  have hX : X*(T^3-T+1) = T-1 := by linear_combination -hT
  have hT0 : constantCoeff T = 1 := by simpa using congrArg constantCoeff hT
  have hU : T^5*(3-2*T)*(T^3-T+1)^2 ≠ 0 := fun h => absurd (congrArg constantCoeff h) (by norm_num [hT0, map_ofNat])
  have o : (-4 * X + 2) * G + (-23 * X ^ 3 - 40 * X ^ 2 - 11 * X + 6) * (X * d⁄dX ℚ G) + (-23 * X ^ 3 - 42 * X ^ 2 - 15 * X + 4) * (X * d⁄dX ℚ (X * d⁄dX ℚ G)) = 4 * X + 4 := by
    simp
    refine mul_left_cancel₀ hU ?_
    linear_combination k _ _ hX rfl + T^5*(3-2*T)*(T^3-T+1)^2*(-4*X+2)*hG + (-46*X^3-82*X^2-26*X+10)*X*(T^3-T+1)^2*T^3*(3-2*T)*hA + (-23*X^3-42*X^2-15*X+4)*X^2*(T^3-T+1)^2*hB
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e := congrArg (coeff (k+3)) o
  simp only [← map_ofNat C, sub_mul, add_mul, neg_mul, pow_succ, pow_zero, one_mul, mul_assoc, map_add, map_sub, map_neg, coeff_C_mul, ↓cXd, coeff_succ_X_mul] at e
  simp [coeff_X] at e ⊢
  linear_combination e
