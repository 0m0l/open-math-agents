import OMAStatements.S_oeis_a025757
import Mathlib

theorem cancel_oeis_a025757 {R : Type} [CommRing R] (U I a b : R) (hI : U * I = 1) (h : U * a = U * b) : a = b := by
  linear_combination I * h - (a - b) * hI

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a025757.main := by
  intro T G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have d : ∀ (k : ℕ) [k.AtLeastTwo], d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := fun k _ => by
    rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]; exact Derivation.map_natCast _ k
  have e1 : (80 + 16 * X) * G = 108 - 36 * T + 12 * T ^ 2 - 4 * T ^ 3 := by
    linear_combination (27 - 9 * T + 3 * T ^ 2 - T ^ 3) * h2 + G * h1
  have t1 := congrArg (d⁄dX ℚ) e1
  have t2 := congrArg (d⁄dX ℚ) h1
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at t1 t2
  have e2 : (4 - 64 * X) * d⁄dX ℚ T = -16 * T := by
    linear_combination T * t2 - 4 * d⁄dX ℚ T * h1
  have e3 : (400 - 6240 * X - 2544 * X ^ 2 - 256 * X ^ 3) * d⁄dX ℚ G = -108 + 1728 * X + (756 - 432 * X) * T + (-492 + 96 * X) * T ^ 2 + (244 - 16 * X) * T ^ 3 := by
    linear_combination (5 - 79 * X - 16 * X ^ 2) * t1 + (-45 - 9 * X + (30 + 6 * X) * T - (15 + 3 * X) * T ^ 2) * e2 + (-1 + 16 * X) * e1
  have t3 := congrArg (d⁄dX ℚ) e3
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at t3
  have e4 : (2000 - 62800 * X + 473840 * X ^ 2 + 299536 * X ^ 3 + 60928 * X ^ 4 + 4096 * X ^ 5) * d⁄dX ℚ (d⁄dX ℚ G) = 216 - 6912 * X + 55296 * X ^ 2 + (41688 + 42336 * X - 12096 * X ^ 2) * T + (-18216 - 23616 * X + 2304 * X ^ 2) * T ^ 2 + (4312 + 9760 * X - 320 * X ^ 2) * T ^ 3 := by
    linear_combination (5 - 79 * X - 16 * X ^ 2) * t3 + (78 + 48 * X) * e3 + (945 - 351 * X - 108 * X ^ 2 + (-1230 - 6 * X + 48 * X ^ 2) * T + (915 + 123 * X - 12 * X ^ 2) * T ^ 2) * e2
  have t4 := congrArg (d⁄dX ℚ) e4
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at t4
  have key : -480 * G + 880 * d⁄dX ℚ (X * G) - 480 * d⁄dX ℚ (X * d⁄dX ℚ (X * G)) + 80 * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))) + 19200 * (X * G) - 36448 * (X * d⁄dX ℚ (X * G)) + 21072 * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))) - 3824 * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))) - 249600 * (X * (X * G)) + 494208 * (X * (X * d⁄dX ℚ (X * G))) - 305280 * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))) + 60672 * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))))) + 1075200 * (X * (X * (X * G))) - 2178304 * (X * (X * (X * d⁄dX ℚ (X * G)))) + 1449984 * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))))) - 315392 * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))))) + 6144 * (X * (X * (X * (X * G)))) - 45056 * (X * (X * (X * (X * d⁄dX ℚ (X * G))))) + 98304 * (X * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))))) - 65536 * (X * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))))))) = 41472 * X ^ 3 := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, map_add]
    exact cancel_oeis_a025757 (25 + 10 * X + X ^ 2) _ _ _ (PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat (C (R := ℚ))] <;> norm_num))
      (by linear_combination (X ^ 3 - 16 * X ^ 4) * t4 + 8 * X ^ 3 * e4 + (192 * X ^ 3 + 816 * X ^ 4) * e3 + (10422 * X ^ 3 + 10584 * X ^ 4 - 3024 * X ^ 5 + (-9108 * X ^ 3 - 11808 * X ^ 4 + 1152 * X ^ 5) * T + (3234 * X ^ 3 + 7320 * X ^ 4 - 240 * X ^ 5) * T ^ 2) * e2 + (9840 * X ^ 3 + 48 * X ^ 4 - 384 * X ^ 5) * e1)
  have := congrArg (coeff (m + 4)) key
  simp [← map_ofNat (C (R := ℚ)), coeff_derivative, coeff_X, -Derivation.leibniz] at this
  push_cast at this ⊢
  linear_combination (1 / 16 : ℚ) * this
