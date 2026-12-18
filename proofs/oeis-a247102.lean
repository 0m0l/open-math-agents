import OMAStatements.S_oeis_a247102
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a247102.main := by
  intro S G hS _ hG n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at h1 h2
  let H : ℚ⟦X⟧ := (4*X^2 + 4*X)*G + 4*X + 2
  let K := (8*X + 4)*G + (4*X^2 + 4*X)*d⁄dX ℚ G + 4
  have h : d⁄dX ℚ G * (X - 2*X^2 - 24*X^3 - 30*X^4 - 9*X^5) + G * (1 - 7*X - 27*X^2 - 45*X^3 - 18*X^4) = 2 + 6*X + 15*X^2 + 9*X^3 := by
    refine mul_left_cancel₀ (fun e : (16 : ℚ⟦X⟧) = 0 => ?_) ?_
    · simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff e
    · linear_combination (norm := (dsimp [H, K]; ring)) (6*X + 2)*(2*S*h2 - H*h1 - 2*K*hS) + 12*(H*hS - S*hG)
  have h := congrArg (coeff (m+4)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
