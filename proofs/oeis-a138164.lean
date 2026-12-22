import OMAStatements.S_oeis_a138164
import Mathlib

theorem cancel_oeis_a138164 {R : Type} [CommRing R] (U I a b : R) (hI : U * I = 1) (h : U * a = U * b) : a = b := by
  linear_combination I * h - (a - b) * hI

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a138164.main := by
  intro T G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  have d : ∀ (k : ℕ) [k.AtLeastTwo], d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := fun k _ => by
    rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]; exact Derivation.map_natCast _ k
  have e1 : (1 - 3 * X + X ^ 2) * G = 1 - X + (-1 + X) * T - T ^ 2 := by
    linear_combination (1 - X + (-1 + X) * T - T ^ 2) * h2 + ((2 - X) * G + T * G) * h1
  have t1 := congrArg (d⁄dX ℚ) e1
  have t2 := congrArg (d⁄dX ℚ) h1
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at t1 t2
  have e2 : (4 - 27 * X ^ 2) * d⁄dX ℚ T = 4 - 9 * X * T - 6 * T ^ 2 := by
    linear_combination (4 - 9 * X * T - 6 * T ^ 2) * t2 + (27 * X * d⁄dX ℚ T + 18 * T * d⁄dX ℚ T) * h1
  have e3 : (4 - 24 * X + 17 * X ^ 2 + 138 * X ^ 3 - 293 * X ^ 4 + 162 * X ^ 5 - 27 * X ^ 6) * d⁄dX ℚ G = 4 - 4 * X - 30 * X ^ 2 + 46 * X ^ 3 - 27 * X ^ 4 + (-4 + 5 * X + 18 * X ^ 2 - 18 * X ^ 3 + 18 * X ^ 4) * T + (-6 + 2 * X + 51 * X ^ 2 - 42 * X ^ 3) * T ^ 2 := by
    linear_combination (4 - 12 * X - 23 * X ^ 2 + 81 * X ^ 3 - 27 * X ^ 4) * t1 + (-1 + 4 * X - 4 * X ^ 2 + X ^ 3 + (-2 + 6 * X - 2 * X ^ 2) * T) * e2 + (12 - 8 * X - 81 * X ^ 2 + 54 * X ^ 3) * e1 + (-12 + 36 * X - 12 * X ^ 2) * h1
  have t3 := congrArg (d⁄dX ℚ) e3
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at t3
  have key : -16 * G + 24 * d⁄dX ℚ (X * G) - 8 * d⁄dX ℚ (X * d⁄dX ℚ (X * G)) - 36 * (X * G) + 24 * (X * d⁄dX ℚ (X * G)) + 12 * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))) + 456 * (X * (X * G)) - 668 * (X * (X * d⁄dX ℚ (X * G))) + 178 * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))) - 132 * (X * (X * (X * G))) + 621 * (X * (X * (X * d⁄dX ℚ (X * G)))) - 381 * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))))) - 1884 * (X * (X * (X * (X * G)))) + 2847 * (X * (X * (X * (X * d⁄dX ℚ (X * G))))) - 741 * (X * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))))) + 1476 * (X * (X * (X * (X * (X * G))))) - 3807 * (X * (X * (X * (X * (X * d⁄dX ℚ (X * G)))))) + 2025 * (X * (X * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))))))) + 72 * (X * (X * (X * (X * (X * (X * G)))))) - 648 * (X * (X * (X * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))))))) = -6 * X ^ 2 + 36 * X ^ 3 + 60 * X ^ 4 - 72 * X ^ 5 := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, map_add]
    exact cancel_oeis_a138164 (-4 + 12 * X + 23 * X ^ 2 - 81 * X ^ 3 + 27 * X ^ 4) _ _ _ (PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat (C (R := ℚ))] <;> norm_num))
      (by linear_combination (8 * X ^ 2 + 12 * X ^ 3 - 150 * X ^ 4 - 81 * X ^ 5 + 648 * X ^ 6) * t3 + (-12 * X ^ 2 + 246 * X ^ 3 + 162 * X ^ 4 - 1944 * X ^ 5) * e3 + (-8 * X ^ 2 - 2 * X ^ 3 + 147 * X ^ 4 - 102 * X ^ 5 - 450 * X ^ 6 + 486 * X ^ 7 - 432 * X ^ 8 + (-24 * X ^ 2 - 28 * X ^ 3 + 504 * X ^ 4 + 42 * X ^ 5 - 2700 * X ^ 6 + 2016 * X ^ 7) * T) * e2 + (136 * X ^ 2 - 432 * X ^ 3 - 1806 * X ^ 4 + 4140 * X ^ 5 + 8298 * X ^ 6 - 8262 * X ^ 7 - 15552 * X ^ 8) * e1 + (-144 * X ^ 2 - 168 * X ^ 3 + 3024 * X ^ 4 + 252 * X ^ 5 - 16200 * X ^ 6 + 12096 * X ^ 7) * h1)
  have := congrArg (coeff (m + 6)) key
  simp [← map_ofNat (C (R := ℚ)), coeff_derivative, coeff_X, -Derivation.leibniz] at this
  push_cast at this ⊢
  linear_combination this
