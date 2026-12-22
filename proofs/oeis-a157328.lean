import OMAStatements.S_oeis_a157328
import Mathlib

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a157328.main := by
  intro S c G h1 _ h2 h3 n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have d : ∀ (k : ℕ) [k.AtLeastTwo], d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := fun k _ => by
    rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]; exact Derivation.map_natCast _ k
  have e1 : (8 + 16 * X) * G = 12 - 4 * S := by
    linear_combination (12 - 4 * S) * h3 + (3 * G - S * G) * h2 + G * h1
  have t1 := congrArg (d⁄dX ℚ) e1
  have t2 := congrArg (d⁄dX ℚ) h1
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at t1 t2
  have e2 : (2 - 32 * X) * d⁄dX ℚ S = -16 * S := by
    linear_combination S * t2 - 2 * d⁄dX ℚ S * h1
  have key : -8 * G + 8 * d⁄dX ℚ (X * G) + 192 * (X * G) - 112 * (X * d⁄dX ℚ (X * G)) + 128 * (X * (X * G)) - 256 * (X * (X * d⁄dX ℚ (X * G))) = 96 * X := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, map_add]
    linear_combination (X - 16 * X ^ 2) * t1 - 2 * X * e2 + 8 * X * e1
  have := congrArg (coeff (m + 2)) key
  simp [← map_ofNat (C (R := ℚ)), coeff_derivative, coeff_X, -Derivation.leibniz] at this
  push_cast at this ⊢
  linear_combination (1 / 8 : ℚ) * this
