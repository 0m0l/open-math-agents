import OMAStatements.S_oeis_a239201
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a239201.main := by
  intro S G hS _ hG n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : -4*X^2*(1-X)^3*(1-5*X)*G = -2*X^3*(1-X)^2*(1-5*X) - 6*X^3*(1-X)^2*S := by
    linear_combination
      (-(1-X)^2*(1-5*X) - (1-X)*(1-3*X)*S)*hG
      + (1-X)*(1-3*X)*(X+(1-X)*(1-3*X)*G)*hS
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at h1 h2
  have h : d⁄dX ℚ G * (-X + 7*X^2 - 11*X^3 + 5*X^4) + G * (1 - 4*X + 3*X^2) = X^2 := by
    apply mul_left_cancel₀ (a := (-48*(1-X)^4*(1-5*X))*X^4)
      (mul_ne_zero (fun h => by
        simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (pow_ne_zero _ X_ne_zero))
    linear_combination
      (-12*X^3*(1-X)^3*(1-5*X))*h2
      - (-12*X^2*(1-X)^2*(3-5*X)*(1-6*X))*hD
      + 36*X^6*(1-X)^4*(S*h1 - 2*d⁄dX ℚ S*hS)
  have h := congrArg (coeff (m+3)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
