import OMAStatements.S_oeis_a242781
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a242781.main := by
  intro S G hS _ hG n hn
  set K := G * (12*X + 4*X^3) + 2 + 2*X^2 with hk
  have hK : S * K = 2 - 4*X - 2*X^2 := by
    linear_combination (1 + 3*X - (1-X)*S)*hG + (1-X)*((1+3*X)*G + 1)*hS
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hK
  simp [← map_ofNat (C : ℚ →+* _)] at h1 h2
  simp only [map_ofNat] at h1 h2
  have h : d⁄dX ℚ K * (1-4*X) * (4-8*X-4*X^2) = K * X * (8+24*X) := by
    linear_combination (2-8*X)*(K*h2 - d⁄dX ℚ K*hK) + 4*K*hK - K^2*(S*h1 - 2*d⁄dX ℚ S*hS)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := congrArg (coeff (m+5)) h
  simp [hk, pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_derivative, -Derivation.leibniz, ← map_ofNat (C : ℚ →+* _)] at h ⊢
  linarith
