import OMAStatements.S_oeis_a032123
import Mathlib

theorem cancel_oeis_a032123 {R : Type} [CommRing R] (U I a b : R) (hI : U * I = 1) (h : U * a = U * b) : a = b := by
  linear_combination I * h - (a - b) * hI

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a032123.main := by
  intro T W G h1 _ h2 _ h3 _ n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have d : ∀ (k : ℕ) [k.AtLeastTwo], d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := fun k _ => by
    rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]; exact Derivation.map_natCast _ k
  have e1 : (2 - 8 * X - 8 * X ^ 2 + 32 * X ^ 3) * G = (1 - 4 * X ^ 2) * T + (1 - 4 * X) * W := by
    linear_combination T * W * h3 + (T - 2 * T ^ 2 * G) * h2 + (W + (-2 + 8 * X ^ 2) * G) * h1
  have t1 := congrArg (d⁄dX ℚ) e1
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at t1
  have e2 : -1 + 4 * X ^ 2 + W ^ 2 = 0 := by
    linear_combination h2
  have t2 := congrArg (d⁄dX ℚ) e2
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at t2
  have e3 : (2 - 8 * X ^ 2) * d⁄dX ℚ W = -8 * X * W := by
    linear_combination W * t2 - 2 * d⁄dX ℚ W * h2
  have t3 := congrArg (d⁄dX ℚ) h1
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at t3
  have e4 : (2 - 8 * X) * d⁄dX ℚ T = -4 * T := by
    linear_combination T * t3 - 2 * d⁄dX ℚ T * h1
  have e5 : (4 - 32 * X + 32 * X ^ 2 + 256 * X ^ 3 - 448 * X ^ 4 - 512 * X ^ 5 + 1024 * X ^ 6) * d⁄dX ℚ G = (4 - 32 * X ^ 2 + 64 * X ^ 4) * T + (8 * X - 64 * X ^ 2 + 128 * X ^ 3) * W := by
    linear_combination (2 - 8 * X - 8 * X ^ 2 + 32 * X ^ 3) * t1 + (1 - 8 * X + 16 * X ^ 2) * e3 + (1 - 8 * X ^ 2 + 16 * X ^ 4) * e4 + (8 + 16 * X - 96 * X ^ 2) * e1
  have t4 := congrArg (d⁄dX ℚ) e5
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at t4
  have key : 8 * G - 12 * d⁄dX ℚ (X * G) + 4 * d⁄dX ℚ (X * d⁄dX ℚ (X * G)) - 32 * (X * G) + 56 * (X * d⁄dX ℚ (X * G)) - 24 * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))) + 112 * (X * (X * G)) - 160 * (X * (X * d⁄dX ℚ (X * G))) + 32 * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))) - 160 * (X * (X * (X * G))) + 288 * (X * (X * (X * d⁄dX ℚ (X * G)))) + 32 * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))))) + 64 * (X * (X * (X * (X * d⁄dX ℚ (X * G))))) - 192 * (X * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))))) - 128 * (X * (X * (X * (X * (X * d⁄dX ℚ (X * G)))))) + 256 * (X * (X * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))))))) = 0 := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, map_add]
    exact cancel_oeis_a032123 (1 - 8 * X + 8 * X ^ 2 + 64 * X ^ 3 - 112 * X ^ 4 - 128 * X ^ 5 + 256 * X ^ 6) _ _ _ (PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat (C (R := ℚ))] <;> norm_num))
      (by linear_combination (X ^ 2 - 6 * X ^ 3 + 8 * X ^ 4 + 8 * X ^ 5 - 48 * X ^ 6 + 64 * X ^ 7) * t4 + (4 * X ^ 2 - 16 * X ^ 3 + 128 * X ^ 5 - 224 * X ^ 6) * e5 + (4 * X ^ 3 - 56 * X ^ 4 + 304 * X ^ 5 - 832 * X ^ 6 + 1280 * X ^ 7 - 1024 * X ^ 8) * e3 + (2 * X ^ 2 - 4 * X ^ 3 - 16 * X ^ 4 + 48 * X ^ 5 - 192 * X ^ 7 + 256 * X ^ 8 + 256 * X ^ 9 - 512 * X ^ 10) * e4 + (-8 * X ^ 2 + 112 * X ^ 3 - 352 * X ^ 4 - 128 * X ^ 5 + 1280 * X ^ 6 - 1280 * X ^ 7 + 1024 * X ^ 8) * e1)
  have := congrArg (coeff (m + 5)) key
  simp [← map_ofNat (C (R := ℚ)), coeff_derivative, coeff_X, -Derivation.leibniz] at this
  push_cast at this ⊢
  linear_combination (1 / 4 : ℚ) * this
