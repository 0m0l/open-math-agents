import OMAStatements.S_oeis_a158495
import Mathlib

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a158495.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have d : ∀ (k : ℕ) [k.AtLeastTwo], d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := fun k _ => by
    rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]; exact Derivation.map_natCast _ k
  have t1 := congrArg (d⁄dX ℚ) h2
  have t2 := congrArg (d⁄dX ℚ) h1
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at t1 t2
  have e1 : (2 - 8 * X) * d⁄dX ℚ S = -4 * S := by
    linear_combination S * t2 - 2 * d⁄dX ℚ S * h1
  have key : -4 * G + 4 * d⁄dX ℚ (X * G) + 24 * (X * G) - 24 * (X * d⁄dX ℚ (X * G)) - 16 * (X * (X * G)) + 32 * (X * (X * d⁄dX ℚ (X * G))) = -4 * X + 16 * X ^ 2 := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, map_add]
    linear_combination (2 * X - 8 * X ^ 2) * t1 + X * e1 + 4 * X * h2
  have := congrArg (coeff (m + 3)) key
  simp [← map_ofNat (C (R := ℚ)), coeff_derivative, coeff_X, -Derivation.leibniz] at this
  push_cast at this ⊢
  linear_combination (1 / 4 : ℚ) * this
