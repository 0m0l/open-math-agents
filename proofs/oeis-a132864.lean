import OMAStatements.S_oeis_a132864
import Mathlib

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a132864.main := by
  intro S c G h1 _ h2 h3 n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have d : ∀ (k : ℕ) [k.AtLeastTwo], d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := fun k _ => by
    rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]; exact Derivation.map_natCast _ k
  have e1 : (5 + 80 * X) * G = 15 - 10 * S := by
    linear_combination (15 - 10 * S) * h3 + (6 * G - 4 * S * G) * h2 + 4 * G * h1
  have t1 := congrArg (d⁄dX ℚ) e1
  have t2 := congrArg (d⁄dX ℚ) h1
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at t1 t2
  have e2 : (2 - 40 * X) * d⁄dX ℚ S = -20 * S := by
    linear_combination S * t2 - 2 * d⁄dX ℚ S * h1
  have key : -5 * G + 5 * d⁄dX ℚ (X * G) + 150 * (X * G) - 20 * (X * d⁄dX ℚ (X * G)) + 800 * (X * (X * G)) - 1600 * (X * (X * d⁄dX ℚ (X * G))) = 150 * X := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, map_add]
    linear_combination (X - 20 * X ^ 2) * t1 - 5 * X * e2 + 10 * X * e1
  have := congrArg (coeff (m + 2)) key
  simp [← map_ofNat (C (R := ℚ)), coeff_derivative, coeff_X, -Derivation.leibniz] at this
  push_cast at this ⊢
  linear_combination (1 / 5 : ℚ) * this
