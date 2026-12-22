import OMAStatements.S_oeis_a174783
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a174783.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : -4*(1-X^2)^2*(1-4*X^2)*G = 2*(1-X^2)*(1-4*X^2) - 2*(1-X^2)*(1+2*X)*S := by
    linear_combination (-2*(1-X^2)*S)*h2 + 2*(1-X^2)*(1+2*(1-X^2)*G)*h1
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (1 - 5*X^2 + 4*X^4) + G * (-2 - 2*X + 2*X^2 + 8*X^3) = 1 :=
    mul_left_cancel₀ (a := 16*(1+2*X)*(1-X^2)^2*(1-4*X^2))
      (fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (by
      linear_combination
        (-4*(1+2*X)*(1-X^2)*(1-4*X^2))*e2
        - (-8+24*X+88*X^2-48*X^3-128*X^4)*hD
        + 4*(1+2*X)^2*(1-X^2)^2*(S*e1-2*d⁄dX ℚ S*h1))
  have h : d⁄dX ℚ G * (X - 5*X^3 + 4*X^5) + G * (-2*X - 2*X^2 + 2*X^3 + 8*X^4) = X :=
    by linear_combination X*h
  have h := congrArg (coeff (m+4)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
