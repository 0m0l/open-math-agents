import OMAStatements.S_oeis_a025577
import Mathlib

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a025577.main := by
  intro T G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have d : ∀ (k : ℕ) [k.AtLeastTwo], d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := fun k _ => by
    rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]; exact Derivation.map_natCast _ k
  have t1 := congrArg (d⁄dX ℚ) h2
  have t2 := congrArg (d⁄dX ℚ) h1
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at t1 t2
  have e1 : (2 - 4 * X - 6 * X ^ 2) * d⁄dX ℚ T = 4 * T := by
    linear_combination (1 - 3 * X) * T * t2 + (3 * T + (-2 + 6 * X) * d⁄dX ℚ T) * h1
  have key : 4 * G - 2 * d⁄dX ℚ (X * G) - 6 * (X * G) + 6 * (X * d⁄dX ℚ (X * G)) - 12 * (X * (X * G)) + 2 * (X * (X * d⁄dX ℚ (X * G))) + 6 * (X * (X * (X * G))) - 6 * (X * (X * (X * d⁄dX ℚ (X * G)))) = 0 := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, map_add]
    linear_combination (-2 * X + 4 * X ^ 2 + 6 * X ^ 3) * t1 - X ^ 2 * e1 + (2 - 6 * X ^ 2) * h2
  have := congrArg (coeff (m + 3)) key
  simp [← map_ofNat (C (R := ℚ)), coeff_derivative, coeff_X, -Derivation.leibniz] at this
  push_cast at this ⊢
  linear_combination (1 / 2 : ℚ) * this
