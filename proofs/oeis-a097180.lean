import OMAStatements.S_oeis_a097180
import Mathlib

/-! With `θ f = (1 - 8X) f'`, `T ^ 4 = 1 - 8X` gives `θ T = -2T`, so `θ (T ^ j) = -2j T ^ j`.
Clearing `T ^ 3 (1 + T)` turns the equation for `G` into `4 (1 - 8X) X G = T - T² + T³ - T⁴`,
and `(θ - 2)(θ - 4)(θ - 6) (X G) = 12` follows; its coefficients are the recurrence. -/

open PowerSeries

namespace OMA.A097180

theorem dnum (n : ℕ) [n.AtLeastTwo] : (d⁄dX ℚ) (OfNat.ofNat n : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

theorem step {A B : ℚ⟦X⟧} (c : ℚ⟦X⟧) (h : 4 * (1 - 8 * X) * A = B) :
    4 * (1 - 8 * X) * ((1 - 8 * X) * (d⁄dX ℚ) A - c * A) = (1 - 8 * X) * (d⁄dX ℚ) B + (8 - c) * B := by
  have h' := congrArg (d⁄dX ℚ) h
  simp only [Derivation.leibniz, map_sub, derivative_X, smul_eq_mul, dnum 4, dnum 8,
    Derivation.map_one_eq_zero] at h'
  linear_combination (1 - 8 * X) * h' + (8 - c) * h

theorem cθ (f : ℚ⟦X⟧) (m : ℕ) :
    coeff m ((1 - 8 * X) * (d⁄dX ℚ) f) = (m + 1) * coeff (m + 1) f - 8 * m * coeff m f := by
  rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_derivative,
    show (8 : ℚ⟦X⟧) = C 8 from (map_ofNat C 8).symm, coeff_C_mul]
  rcases m with _ | m
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem cnum (c : ℕ) [c.AtLeastTwo] (f : ℚ⟦X⟧) (m : ℕ) :
    coeff m ((OfNat.ofNat c : ℚ⟦X⟧) * f) = (OfNat.ofNat c : ℚ) * coeff m f := by
  rw [show (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c : ℚ) from (map_ofNat C c).symm, coeff_C_mul]

theorem ne0 {f : ℚ⟦X⟧} (h : coeff 0 f ≠ 0) : f ≠ 0 := fun e => h (by rw [e, map_zero])

end OMA.A097180

open OMA.A097180 in
theorem OMA.solution : type_of% @OMA.S_oeis_a097180.main := by
  intro T G hT h0 hG _ n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hd := congrArg (d⁄dX ℚ) hT
  simp only [Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dnum 8] at hd
  have hc0 : constantCoeff T = 1 := by rwa [← coeff_zero_eq_constantCoeff_apply]
  have hθ : (1 - 8 * X) * (d⁄dX ℚ) T = -2 * T := by
    have h4 : (4 : ℚ⟦X⟧) * ((1 - 8 * X) * (d⁄dX ℚ) T + 2 * T) = 0 := by
      linear_combination (-(4 * (d⁄dX ℚ) T)) * hT + T * hd
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 h4).resolve_left
      (ne0 (by rw [show (4 : ℚ⟦X⟧) = C 4 from (map_ofNat C 4).symm, coeff_zero_C]; norm_num)))
      |>.trans (by ring)
  have hkey : 4 * (1 - 8 * X) * (X * G) = T - T ^ 2 + T ^ 3 - T ^ 4 := by
    apply mul_right_cancel₀ (b := T ^ 3 * (1 + T)) (ne0 (by
      rw [coeff_zero_eq_constantCoeff_apply]; simp [hc0]))
    linear_combination (4 * (1 - 8 * X) * X) * hG +
      (4 * (1 - 8 * X) * X * G - (1 - T ^ 4 - (1 - 8 * X))) * hT
  have e1 : 4 * (1 - 8 * X) * ((1 - 8 * X) * (d⁄dX ℚ) (X * G) - 6 * (X * G)) =
      2 * T ^ 2 - 4 * T ^ 3 + 6 * T ^ 4 := by
    rw [step 6 hkey]
    simp only [map_sub, map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    push_cast
    linear_combination (1 - 2 * T + 3 * T ^ 2 - 4 * T ^ 3) * hθ
  set P1 := (1 - 8 * X) * (d⁄dX ℚ) (X * G) - 6 * (X * G) with hP1
  have e2 : 4 * (1 - 8 * X) * ((1 - 8 * X) * (d⁄dX ℚ) P1 - 4 * P1) = 8 * T ^ 3 - 24 * T ^ 4 := by
    rw [step 4 e1]
    simp only [map_sub, map_add, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
      nsmul_eq_mul, dnum 2, dnum 4, dnum 6]
    push_cast
    linear_combination (4 * T - 12 * T ^ 2 + 24 * T ^ 3) * hθ
  set P2 := (1 - 8 * X) * (d⁄dX ℚ) P1 - 4 * P1 with hP2
  have e3 : 4 * (1 - 8 * X) * ((1 - 8 * X) * (d⁄dX ℚ) P2 - 2 * P2) = 48 * T ^ 4 := by
    rw [step 2 e2]
    simp only [map_sub, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
      nsmul_eq_mul, dnum 8, dnum 24]
    push_cast
    linear_combination (24 * T ^ 2 - 96 * T ^ 3) * hθ
  have hP : 4 * ((1 - 8 * X) * (d⁄dX ℚ) P2 - 2 * P2) = 48 := by
    apply mul_left_cancel₀ (ne0 (f := 1 - 8 * X) (by simp))
    linear_combination e3 + 48 * hT
  have hc := congrArg (coeff (k + 1)) hP
  have c48 : coeff (k + 1) (48 : ℚ⟦X⟧) = 0 := by
    rw [show (48 : ℚ⟦X⟧) = C 48 from (map_ofNat C 48).symm, coeff_C]; simp
  have q2 (m : ℕ) : coeff m P2 = (m + 1) * coeff (m + 1) P1 - 8 * m * coeff m P1 - 4 * coeff m P1 := by
    rw [hP2, map_sub, cθ, cnum 4]
  have q1 (m : ℕ) : coeff m P1 =
      (m + 1) * coeff (m + 1) (X * G) - 8 * m * coeff m (X * G) - 6 * coeff m (X * G) := by
    rw [hP1, map_sub, cθ, cnum 6]
  simp only [c48, map_sub, cnum 2, cnum 4, cθ, q2, q1, coeff_succ_X_mul] at hc
  simp only [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
    show k + 3 - 3 = k by omega]
  push_cast at hc ⊢
  linear_combination (1 / 4 : ℚ) * hc
