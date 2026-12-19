import OMAStatements.S_oeis_a130655
import Mathlib

theorem cancel_oeis_a130655 {R : Type} [CommRing R] (U I a b : R) (hI : U * I = 1) (h : U * a = U * b) : a = b := by
  linear_combination I * h - (a - b) * hI

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a130655.main := by
  intro T U V G h1 _ h2 h3 _ h4 _ n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have d : ∀ (k : ℕ) [k.AtLeastTwo], d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := fun k _ => by
    rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]; exact Derivation.map_natCast _ k
  have e1 : 8 * X ^ 2 * G = 2 - 8 * X + (2 - 4 * X) * T + (-2 + 4 * X) * V - 2 * T * V := by
    linear_combination (2 - 4 * X + 2 * T) * h4 + (-2 + 4 * X - 2 * T + (-1 + 2 * X) * G - 2 * X * T * G + (-2 * X + 4 * X ^ 2) * U * G - 2 * X * T * U * G + T ^ 2 * G) * h2 + (2 + (1 + 2 * X) * G - T * G) * h1
  have t1 := congrArg (d⁄dX ℚ) e1
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at t1
  have e2 : V ^ 2 = -1 + 2 * T := by
    linear_combination h3 - 2 * h2
  have e3 : 1 - 2 * T + V ^ 2 = 0 := by
    linear_combination e2
  have t2 := congrArg (d⁄dX ℚ) e3
  have t3 := congrArg (d⁄dX ℚ) h1
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at t2 t3
  have e4 : (2 - 8 * X) * d⁄dX ℚ T = -4 * T := by
    linear_combination T * t3 - 2 * d⁄dX ℚ T * h1
  have e5 : (6 - 56 * X + 128 * X ^ 2) * d⁄dX ℚ V = (-8 + 32 * X) * V - 4 * T * V := by
    linear_combination ((1 - 4 * X) * V + (2 - 8 * X) * T * V) * t2 + (V + 2 * T * V) * e4 + ((-2 + 8 * X) * d⁄dX ℚ V + (-4 + 16 * X) * T * d⁄dX ℚ V) * e2 + (-8 * V + (-8 + 32 * X) * d⁄dX ℚ V) * h1
  have e6 : (24 * X ^ 3 - 224 * X ^ 4 + 512 * X ^ 5) * d⁄dX ℚ G = -12 + 136 * X - 480 * X ^ 2 + 512 * X ^ 3 + (-12 + 112 * X - 280 * X ^ 2 + 128 * X ^ 3) * T + (12 - 112 * X + 304 * X ^ 2 - 192 * X ^ 3) * V + (12 - 88 * X + 152 * X ^ 2) * T * V := by
    linear_combination (3 * X - 28 * X ^ 2 + 64 * X ^ 3) * t1 + (-X + 2 * X ^ 2 - X * T) * e5 + (3 * X - 22 * X ^ 2 + 32 * X ^ 3 + (-3 * X + 16 * X ^ 2) * V) * e4 + (-6 + 56 * X - 128 * X ^ 2) * e1 + 4 * X * V * h1
  have t4 := congrArg (d⁄dX ℚ) e6
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at t4
  have e7 : (72 * X ^ 4 - 1344 * X ^ 5 + 9344 * X ^ 6 - 28672 * X ^ 7 + 32768 * X ^ 8) * d⁄dX ℚ (d⁄dX ℚ G) = 108 - 2160 * X + 16704 * X ^ 2 - 61696 * X ^ 3 + 106496 * X ^ 4 - 65536 * X ^ 5 + (108 - 1944 * X + 13032 * X ^ 2 - 39088 * X ^ 3 + 47616 * X ^ 4 - 12288 * X ^ 5) * T + (-108 + 1944 * X - 13248 * X ^ 2 + 41680 * X ^ 3 - 56896 * X ^ 4 + 21504 * X ^ 5) * V + (-108 + 1728 * X - 10008 * X ^ 2 + 24688 * X ^ 3 - 21504 * X ^ 4) * T * V := by
    linear_combination (3 * X - 28 * X ^ 2 + 64 * X ^ 3) * t4 + (-9 + 112 * X - 320 * X ^ 2) * e6 + (6 * X - 56 * X ^ 2 + 152 * X ^ 3 - 96 * X ^ 4 + (6 * X - 44 * X ^ 2 + 76 * X ^ 3) * T) * e5 + (-18 * X + 264 * X ^ 2 - 1316 * X ^ 3 + 2432 * X ^ 4 - 1024 * X ^ 5 + (18 * X - 228 * X ^ 2 + 932 * X ^ 3 - 1216 * X ^ 4) * V) * e4 + (-24 * X + 176 * X ^ 2 - 304 * X ^ 3) * V * h1
  have t5 := congrArg (d⁄dX ℚ) e7
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at t5
  have key : 72 * (X * (X * G)) - 24 * (X * (X * d⁄dX ℚ (X * G))) - 72 * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))) + 24 * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))))) - 480 * (X * (X * (X * G))) + 224 * (X * (X * (X * d⁄dX ℚ (X * G)))) + 672 * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))))) - 320 * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))))) + 768 * (X * (X * (X * (X * G)))) - 512 * (X * (X * (X * (X * d⁄dX ℚ (X * G))))) - 1792 * (X * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))))) + 1408 * (X * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))))))) - 64 * (X * (X * (X * (X * (X * G))))) + 128 * (X * (X * (X * (X * (X * d⁄dX ℚ (X * G)))))) + 1024 * (X * (X * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))))))) - 2048 * (X * (X * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))))))) = -48 * X ^ 3 + 64 * X ^ 4 := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, map_add]
    exact cancel_oeis_a130655 (-9 + 132 * X - 640 * X ^ 2 + 1024 * X ^ 3) _ _ _ (PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat (C (R := ℚ))] <;> norm_num))
      (by linear_combination (-3 * X + 28 * X ^ 2 - 64 * X ^ 3) * t5 + (3 - 48 * X + 160 * X ^ 2) * e7 + (27 - 144 * X - 1488 * X ^ 2 + 12112 * X ^ 3 - 22272 * X ^ 4) * e6 + (54 * X - 972 * X ^ 2 + 6624 * X ^ 3 - 20840 * X ^ 4 + 28448 * X ^ 5 - 10752 * X ^ 6 + (54 * X - 864 * X ^ 2 + 5004 * X ^ 3 - 12344 * X ^ 4 + 10752 * X ^ 5) * T) * e5 + (-162 * X + 3780 * X ^ 2 - 35100 * X ^ 3 + 162888 * X ^ 4 - 384128 * X ^ 5 + 399360 * X ^ 6 - 98304 * X ^ 7 + (162 * X - 3456 * X ^ 2 + 28836 * X ^ 3 - 117096 * X ^ 4 + 229760 * X ^ 5 - 172032 * X ^ 6) * V) * e4 + (-108 * X + 1728 * X ^ 2 - 8712 * X ^ 3 + 6688 * X ^ 4 + 60416 * X ^ 5 - 122880 * X ^ 6) * e1 + (-216 * X + 3456 * X ^ 2 - 20016 * X ^ 3 + 49376 * X ^ 4 - 43008 * X ^ 5) * V * h1)
  have := congrArg (coeff (m + 5)) key
  simp [← map_ofNat (C (R := ℚ)), coeff_derivative, coeff_X, -Derivation.leibniz] at this
  push_cast at this ⊢
  linear_combination (1 / 8 : ℚ) * this
