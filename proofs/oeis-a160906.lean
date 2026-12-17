import OMAStatements.S_oeis_a160906
import Mathlib

theorem cancel_oeis_a160906 {R : Type} [CommRing R] (U I a b : R) (hI : U * I = 1) (h : U * a = U * b) : a = b := by
  linear_combination I * h - (a - b) * hI

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a160906.main := by
  intro T G h1 h2 _ n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have d : ∀ (k : ℕ) [k.AtLeastTwo], d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := fun k _ => by
    rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]; exact Derivation.map_natCast _ k
  have e1 : (4 - 59 * X + 216 * X ^ 2) * G = 4 - 42 * X + 5 * X * T + (-2 * X + 36 * X ^ 2) * T ^ 2 := by
    linear_combination (4 - 39 * X + 36 * X ^ 2 + (-4 * X + 42 * X ^ 2) * T + (-4 * X + 37 * X ^ 2) * T ^ 2) * h2 + (4 - 42 * X + (4 - 37 * X) * T + (20 - 175 * X) * G + (-8 + 74 * X) * T * G) * h1
  have t1 := congrArg (d⁄dX ℚ) e1
  have t2 := congrArg (d⁄dX ℚ) h1
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at t1 t2
  have e2 : (4 * X - 27 * X ^ 2) * d⁄dX ℚ T = 2 + (-2 + 9 * X) * T - 3 * X * T ^ 2 := by
    linear_combination (4 * X - 9 * X ^ 2 * T - 6 * X ^ 2 * T ^ 2) * t2 + (2 + 9 * X * T + 27 * X ^ 2 * d⁄dX ℚ T + 18 * X ^ 2 * T * d⁄dX ℚ T + 6 * X * T ^ 2) * h1
  have e3 : (16 - 472 * X + 5209 * X ^ 2 - 25488 * X ^ 3 + 46656 * X ^ 4) * d⁄dX ℚ G = 66 - 1496 * X + 7344 * X ^ 2 + (14 + 21 * X - 864 * X ^ 2) * T + (29 * X + 516 * X ^ 2 - 5184 * X ^ 3) * T ^ 2 := by
    linear_combination (4 - 59 * X + 216 * X ^ 2) * t1 + (5 - 40 * X + (-4 + 104 * X - 576 * X ^ 2) * T) * e2 + (59 - 432 * X) * e1 + (-12 + 312 * X - 1728 * X ^ 2) * h1
  have t3 := congrArg (d⁄dX ℚ) e3
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at t3
  have e4 : (64 * X - 2832 * X ^ 2 + 52140 * X ^ 3 - 511235 * X ^ 4 + 2815560 * X ^ 5 - 8258112 * X ^ 6 + 10077696 * X ^ 7) * d⁄dX ℚ (d⁄dX ℚ G) = 28 + 1796 * X - 86896 * X ^ 2 + 927360 * X ^ 3 - 2923776 * X ^ 4 + (-28 + 1986 * X - 17092 * X ^ 2 - 18096 * X ^ 3 + 352512 * X ^ 4) * T + (-42 * X + 5498 * X ^ 2 - 35544 * X ^ 3 - 271296 * X ^ 4 + 1866240 * X ^ 5) * T ^ 2 := by
    linear_combination (4 * X - 59 * X ^ 2 + 216 * X ^ 3) * t3 + (118 * X - 864 * X ^ 2) * e3 + (14 - 91 * X - 1032 * X ^ 2 + 6912 * X ^ 3 + (58 * X + 568 * X ^ 2 - 18624 * X ^ 3 + 82944 * X ^ 4) * T) * e2 + (174 * X + 1704 * X ^ 2 - 55872 * X ^ 3 + 248832 * X ^ 4) * h1
  have t4 := congrArg (d⁄dX ℚ) e4
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at t4
  have key : -54 * G + 120 * d⁄dX ℚ (X * G) - 86 * d⁄dX ℚ (X * d⁄dX ℚ (X * G)) + 20 * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))) - 24 * (X * G) - 130 * (X * d⁄dX ℚ (X * G)) + 451 * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))) - 295 * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))) - 144 * (X * (X * G)) - 120 * (X * (X * d⁄dX ℚ (X * G))) + 1296 * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))) + 1080 * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))))) = 12 * X := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, map_add]
    exact cancel_oeis_a160906 (-64 + 2320 * X - 33580 * X ^ 2 + 242595 * X ^ 3 - 874800 * X ^ 4 + 1259712 * X ^ 5) _ _ _ (PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat (C (R := ℚ))] <;> norm_num))
      (by linear_combination (-20 * X ^ 2 + 135 * X ^ 3) * t4 + (-14 * X + 27 * X ^ 2) * e4 + (-8 * X + 3422 * X ^ 2 - 68046 * X ^ 3 + 305856 * X ^ 4) * e3 + (140 * X - 9930 * X ^ 2 + 85460 * X ^ 3 + 90480 * X ^ 4 - 1762560 * X ^ 5 + (420 * X ^ 2 - 54980 * X ^ 3 + 355440 * X ^ 4 + 2712960 * X ^ 5 - 18662400 * X ^ 6) * T) * e2 + (-32 * X - 33104 * X ^ 2 + 721614 * X ^ 3 - 5177520 * X ^ 4 + 12317184 * X ^ 5) * e1 + (1260 * X ^ 2 - 164940 * X ^ 3 + 1066320 * X ^ 4 + 8138880 * X ^ 5 - 55987200 * X ^ 6) * h1)
  have := congrArg (coeff (m + 2)) key
  simp [← map_ofNat (C (R := ℚ)), coeff_derivative, coeff_X, -Derivation.leibniz] at this
  push_cast at this ⊢
  linear_combination this
