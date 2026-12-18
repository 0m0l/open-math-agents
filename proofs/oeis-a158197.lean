import OMAStatements.S_oeis_a158197
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a158197.main := by
  intro S c G h1 _ h2 h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (-1024*X^7 + 6400*X^8)*G = -128*X^6 + 512*X^7 + (128*X^6 - 1280*X^7)*S := by
    linear_combination 16 * X ^ 5 * ((-32 * X ^ 2 + 80 * X ^ 3 - 32 * X ^ 2 * S) * h3 + (2 - 5 * X + (4 * X - 10 * X ^ 2) * c + (8 * X ^ 2 - 20 * X ^ 3) * c ^ 2 + (16 * X ^ 3 - 40 * X ^ 4) * c ^ 3 + (-32 * X + 80 * X ^ 2) * G + (-64 * X ^ 2 + 160 * X ^ 3) * G * c + (-4 + 15 * X ^ 1) * S + (-4 * X + 20 * X ^ 2) * S * c + 20 * X ^ 3 * S * c ^ 2 + 16 * X ^ 3 * S * c ^ 3 - 80 * X ^ 2 * S * G - 64 * X ^ 2 * S * G * c - 15 * X * S ^ 2 + (-4 * X - 10 * X ^ 2) * S ^ 2 * c - 8 * X ^ 2 * S ^ 2 * c ^ 2 + 32 * X * S ^ 2 * G + (4 + 5 * X ^ 1) * S ^ 3 + 4 * X * S ^ 3 * c - 2 * S ^ 4) * h2 + (-2 - 11 * X + 20 * X ^ 2 + (32 * X + 80 * X ^ 2) * G + (6 + 12 * X ^ 1) * S - 32 * X * S * G + (-6 - 5 * X ^ 1) * S ^ 2 + 2 * S ^ 3) * h1)
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (-4*X + 81*X^2 - 510*X^3 + 1000*X^4) + G * (-4 + 58*X - 320*X^2 + 500*X^3) = -4 + 26*X - 40*X^2 :=
    mul_left_cancel₀ (show (X^12*(65536) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)) (by linear_combination (256*X^6 - 3584*X^7 + 10240*X^8)*e2 - (1536*X^5 - 24576*X^6 + 76800*X^7)*hD + (16384*X^12 - 327680*X^13 + 1638400*X^14)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have h := congrArg (coeff (m+3)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
