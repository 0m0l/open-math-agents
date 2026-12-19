import OMAStatements.S_oeis_a097189
import Mathlib

theorem cancel_oeis_a097189 {R : Type} [CommRing R] (U I a b : R) (hI : U * I = 1) (h : U * a = U * b) : a = b := by
  linear_combination I * h - (a - b) * hI

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a097189.main := by
  intro T G h1 _ h2 _ n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have d : ∀ (k : ℕ) [k.AtLeastTwo], d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := fun k _ => by
    rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]; exact Derivation.map_natCast _ k
  have e1 : (9 - 90 * X + 81 * X ^ 2) * G = 3 - 27 * X + 12 * T - 6 * T ^ 2 := by
    linear_combination (1 - 9 * X + 4 * T - 2 * T ^ 2) * h2 + (-8 * G + 4 * T * G) * h1
  have t1 := congrArg (d⁄dX ℚ) e1
  have t2 := congrArg (d⁄dX ℚ) h1
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at t1 t2
  have e2 : (3 - 27 * X) * d⁄dX ℚ T = -9 * T := by
    linear_combination T * t2 - 3 * d⁄dX ℚ T * h1
  have e3 : (9 - 180 * X + 1062 * X ^ 2 - 1620 * X ^ 3 + 729 * X ^ 4) * d⁄dX ℚ G = 3 - 54 * X + 243 * X ^ 2 + (84 - 180 * X) * T + (-24 + 72 * X) * T ^ 2 := by
    linear_combination (1 - 10 * X + 9 * X ^ 2) * t1 + (4 - 4 * X + (-4 + 4 * X) * T) * e2 + (10 - 18 * X) * e1
  have t3 := congrArg (d⁄dX ℚ) e3
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at t3
  have key : 18 * G - 27 * d⁄dX ℚ (X * G) + 9 * d⁄dX ℚ (X * d⁄dX ℚ (X * G)) - 162 * (X * G) + 333 * (X * d⁄dX ℚ (X * G)) - 171 * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))) + 162 * (X * (X * G)) - 729 * (X * (X * d⁄dX ℚ (X * G))) + 891 * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))) - 162 * (X * (X * (X * G))) - 729 * (X * (X * (X * d⁄dX ℚ (X * G)))) - 729 * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))))) = 54 * X ^ 2 := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, map_add]
    exact cancel_oeis_a097189 (1 - 10 * X + 9 * X ^ 2) _ _ _ (PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat (C (R := ℚ))] <;> norm_num))
      (by linear_combination (X ^ 2 - 9 * X ^ 3) * t3 + (28 * X ^ 2 - 60 * X ^ 3 + (-16 * X ^ 2 + 48 * X ^ 3) * T) * e2 + (36 * X ^ 2 - 180 * X ^ 3) * e1)
  have := congrArg (coeff (m + 3)) key
  simp [← map_ofNat (C (R := ℚ)), coeff_derivative, coeff_X, -Derivation.leibniz] at this
  push_cast at this ⊢
  linear_combination (1 / 9 : ℚ) * this
