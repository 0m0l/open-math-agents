import OMAStatements.S_oeis_a006343
import Mathlib

theorem cancel_oeis_a006343 {R : Type} [CommRing R] (U I a b : R) (hI : U * I = 1) (h : U * a = U * b) : a = b := by
  linear_combination I * h - (a - b) * hI

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a006343.main := by
  intro G h1 _ _ n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have d : ∀ (k : ℕ) [k.AtLeastTwo], d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := fun k _ => by
    rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]; exact Derivation.map_natCast _ k
  have t1 := congrArg (d⁄dX ℚ) h1
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at t1
  have e1 : (X ^ 2 - 6 * X ^ 3 + 7 * X ^ 4 + 6 * X ^ 5 - 31 * X ^ 6) * d⁄dX ℚ G = -X + 7 * X ^ 2 - 3 * X ^ 3 + (X - 7 * X ^ 2 + 4 * X ^ 3 - 7 * X ^ 4 + 31 * X ^ 5) * G + (4 * X ^ 4 - 20 * X ^ 5) * G ^ 2 := by
    linear_combination (-2 + 5 * X - 4 * X ^ 2 - 12 * X ^ 3 + 13 * X ^ 4 - 4 * X ^ 5 + (2 - 6 * X + 6 * X ^ 2 + 12 * X ^ 3 - 21 * X ^ 4 + 7 * X ^ 5 + 9 * X ^ 6) * G + (2 * X ^ 3 - 4 * X ^ 4 + 2 * X ^ 5 + 12 * X ^ 6 - 6 * X ^ 7) * G ^ 2) * t1 + (X - 7 * X ^ 2 + 3 * X ^ 3 + (2 - 4 * X - 4 * X ^ 2 + 21 * X ^ 3 - 9 * X ^ 4 - 27 * X ^ 5) * G + (-4 + 12 * X - 12 * X ^ 2 - 26 * X ^ 3 + 45 * X ^ 4 - 15 * X ^ 5 - 27 * X ^ 6) * d⁄dX ℚ G + (-6 * X ^ 3 + 12 * X ^ 4 - 6 * X ^ 5 - 36 * X ^ 6 + 18 * X ^ 7) * G * d⁄dX ℚ G + (-6 * X ^ 2 + 12 * X ^ 3 - 6 * X ^ 4 - 36 * X ^ 5 + 18 * X ^ 6) * G ^ 2) * h1
  have t2 := congrArg (d⁄dX ℚ) e1
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at t2
  have key : 4 * (X * G) - X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)) - 45 * (X * (X * G)) - 2 * (X * (X * d⁄dX ℚ (X * G))) + 11 * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))) + 132 * (X * (X * (X * G))) + 8 * (X * (X * (X * d⁄dX ℚ (X * G)))) - 37 * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))))) - 56 * (X * (X * (X * (X * G)))) - 9 * (X * (X * (X * (X * d⁄dX ℚ (X * G))))) + 29 * (X * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))))) + 77 * (X * (X * (X * (X * (X * d⁄dX ℚ (X * G)))))) + 61 * (X * (X * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))))))) - 155 * (X * (X * (X * (X * (X * (X * d⁄dX ℚ (X * G))))))) - 155 * (X * (X * (X * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))))))) = 3 * X - 36 * X ^ 2 + 98 * X ^ 3 := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, map_add]
    exact cancel_oeis_a006343 (-1 + 6 * X - 7 * X ^ 2 - 6 * X ^ 3 + 31 * X ^ 4) _ _ _ (PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat (C (R := ℚ))] <;> norm_num))
      (by linear_combination (X - 11 * X ^ 2 + 37 * X ^ 3 - 29 * X ^ 4 - 61 * X ^ 5 + 155 * X ^ 6) * t2 + (2 - 15 * X + 24 * X ^ 2 + 5 * X ^ 3 + 142 * X ^ 4 - 465 * X ^ 5 + (8 * X ^ 3 - 80 * X ^ 4 + 200 * X ^ 5) * G) * e1 + (32 * X ^ 4 - 480 * X ^ 5 + 2400 * X ^ 6 - 4000 * X ^ 7) * h1)
  have := congrArg (coeff (m + 6)) key
  simp [← map_ofNat (C (R := ℚ)), coeff_derivative, coeff_X, -Derivation.leibniz] at this
  push_cast at this ⊢
  linear_combination this
