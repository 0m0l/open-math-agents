import OMAStatements.S_oeis_a026743
import Mathlib

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a026743.main := by
  intro R G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  have d : ∀ (k : ℕ) [k.AtLeastTwo], d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := fun k _ => by
    rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]; exact Derivation.map_natCast _ k
  have t1 := congrArg (d⁄dX ℚ) h2
  have t2 := congrArg (d⁄dX ℚ) h1
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at t1 t2
  have e1 : (2 - 8 * X ^ 2) * d⁄dX ℚ R = 4 * R := by
    linear_combination (1 - 2 * X) * R * t2 + (2 * R + (-2 + 4 * X) * d⁄dX ℚ R) * h1
  have key : -4 * G + 4 * d⁄dX ℚ (X * G) - 8 * (X * G) + 36 * (X * (X * G)) - 44 * (X * (X * d⁄dX ℚ (X * G))) + 56 * (X * (X * (X * G))) - 140 * (X * (X * (X * (X * G)))) + 156 * (X * (X * (X * (X * d⁄dX ℚ (X * G))))) - 88 * (X * (X * (X * (X * (X * G))))) + 252 * (X * (X * (X * (X * (X * (X * G)))))) - 164 * (X * (X * (X * (X * (X * (X * d⁄dX ℚ (X * G))))))) - 24 * (X * (X * (X * (X * (X * (X * (X * G))))))) - 48 * (X * (X * (X * (X * (X * (X * (X * (X * G)))))))) - 48 * (X * (X * (X * (X * (X * (X * (X * (X * d⁄dX ℚ (X * G))))))))) = 8 * X ^ 2 + 16 * X ^ 3 - 48 * X ^ 4 - 96 * X ^ 5 + 24 * X ^ 6 + 48 * X ^ 7 := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, map_add]
    linear_combination (2 * X - 14 * X ^ 3 + 24 * X ^ 5) * t1 + (X - 6 * X ^ 3 + 9 * X ^ 5) * e1 + (-4 * X + 12 * X ^ 2 + 12 * X ^ 3 - 48 * X ^ 4) * h2
  have := congrArg (coeff (m + 8)) key
  simp [← map_ofNat (C (R := ℚ)), coeff_derivative, coeff_X, -Derivation.leibniz] at this
  push_cast at this ⊢
  linear_combination (1 / 4 : ℚ) * this
