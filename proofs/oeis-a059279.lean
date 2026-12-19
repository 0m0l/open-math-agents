import OMAStatements.S_oeis_a059279
import Mathlib

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a059279.main := by
  intro T G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have d : ∀ (k : ℕ) [k.AtLeastTwo], d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := fun k _ => by
    rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]; exact Derivation.map_natCast _ k
  have t1 := congrArg (d⁄dX ℚ) h2
  have t2 := congrArg (d⁄dX ℚ) h1
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at t1 t2
  have e1 : (2 - 16 * X + 32 * X ^ 2 - 16 * X ^ 3) * d⁄dX ℚ T = (-4 + 8 * X - 8 * X ^ 2) * T := by
    linear_combination (1 - 2 * X) * T * t2 + (2 * T + (-2 + 4 * X) * d⁄dX ℚ T) * h1
  have key : 4 * d⁄dX ℚ (X * G) + 8 * (X * G) - 32 * (X * d⁄dX ℚ (X * G)) - 16 * (X * (X * G)) + 64 * (X * (X * d⁄dX ℚ (X * G))) + 16 * (X * (X * (X * G))) - 32 * (X * (X * (X * d⁄dX ℚ (X * G)))) = 4 - 8 * X + 8 * X ^ 2 := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, map_add]
    linear_combination (2 - 16 * X + 32 * X ^ 2 - 16 * X ^ 3) * t1 - e1 + (4 - 8 * X + 8 * X ^ 2) * h2
  have := congrArg (coeff (m + 3)) key
  simp [← map_ofNat (C (R := ℚ)), coeff_derivative, coeff_X, -Derivation.leibniz] at this
  push_cast at this ⊢
  linear_combination (1 / 4 : ℚ) * this
