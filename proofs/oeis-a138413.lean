import OMAStatements.S_oeis_a138413

open OMA.S_oeis_a138413
open PowerSeries

namespace P138413

theorem nC (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : PowerSeries ℚ) = C (OfNat.ofNat n : ℚ) :=
  (map_ofNat C n).symm

theorem cXd (F : PowerSeries ℚ) (k : ℕ) : coeff k (X * d⁄dX ℚ F) = coeff k F * k := by
  rcases k with _ | k
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

namespace Fq

theorem ode (F S : PowerSeries ℚ) (hF : F * (3 - S) = 1 - S)
    (hS : S ^ 2 = 1 - 4 * X) (_hS0 : constantCoeff S = 1) :
    (5 * X) * F + (2 * X ^ 2 - 12 * X + 4) * (X * d⁄dX ℚ F) +
      (4 * X ^ 2 + 7 * X - 2) * (X * d⁄dX ℚ (X * d⁄dX ℚ F)) = 2 * X := by
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hn2 : (2 : ℚ⟦X⟧) ≠ 0 := fun h => by
    simpa only [nC, constantCoeff_C, map_zero, OfNat.ofNat_ne_zero] using congrArg constantCoeff h
  have h : (4 + 2 * X) * F = 1 + 2 * X - S :=
    mul_left_cancel₀ hn2 (by linear_combination (3 + S) * hF + (F - 1) * hS)
  have eS := congrArg (d⁄dX ℚ) hS
  have eF := congrArg (d⁄dX ℚ) h
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at eS eF
  have hDS : (1 - 4 * X) * d⁄dX ℚ S = -2 * S :=
    mul_left_cancel₀ hn2 (by linear_combination S * eS - 2 * d⁄dX ℚ S * hS)
  have first : (2 - 7 * X - 4 * X ^ 2) * d⁄dX ℚ F + (5 - 2 * X) * F = 2 - 2 * X :=
    mul_left_cancel₀ hn2 (by linear_combination (1 - 4 * X) * eF + 2 * h - hDS)
  have e := congrArg (d⁄dX ℚ) first
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e
  simp [Derivation.leibniz]
  linear_combination X * first - X ^ 2 * e

end Fq

theorem recF (S F : PowerSeries ℚ) (hF : F * (3 - S) = 1 - S) (hS : S ^ 2 = 1 - 4 * X) (hS0 : constantCoeff S = 1) :
    ∀ n : ℕ, 2 ≤ n → (4 * (n : ℚ) - 2 * (n : ℚ) ^ 2) * coeff n F + (24 - 26 * (n : ℚ) + 7 * (n : ℚ) ^ 2) * coeff (n - 1) F + (12 - 14 * (n : ℚ) + 4 * (n : ℚ) ^ 2) * coeff (n - 2) F = 0 := by
  intro n hn
  have e := congrArg (coeff n) (Fq.ode F S hF hS hS0)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simp only [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
  simp only [nC, sub_mul, add_mul, pow_succ, pow_zero, one_mul, mul_assoc, map_add,
    map_sub, coeff_C_mul, cXd, coeff_succ_X_mul, coeff_derivative, coeff_X] at e
  simp at e
  push_cast at e ⊢
  linear_combination e

end P138413

theorem OMA.solution : type_of% @OMA.S_oeis_a138413.main := by
  intro S F hS hS0 hF n hn
  rw [coeff_zero_eq_constantCoeff_apply] at hS0
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  simp only [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
    show 2 * (k + 3) = 2 * k + 6 by ring, show 2 * (k + 2) = 2 * k + 4 by ring,
    show 2 * (k + 1) = 2 * k + 2 by ring]
  have h0 := P138413.recF S F hF hS hS0 (2 * k + 6) (by omega)
  simp only [show 2 * k + 6 - 1 = 2 * k + 5 by omega, show 2 * k + 6 - 2 = 2 * k + 4 by omega] at h0
  have h1 := P138413.recF S F hF hS hS0 (2 * k + 5) (by omega)
  simp only [show 2 * k + 5 - 1 = 2 * k + 4 by omega, show 2 * k + 5 - 2 = 2 * k + 3 by omega] at h1
  have h2 := P138413.recF S F hF hS hS0 (2 * k + 4) (by omega)
  simp only [show 2 * k + 4 - 1 = 2 * k + 3 by omega, show 2 * k + 4 - 2 = 2 * k + 2 by omega] at h2
  push_cast at h0 h1 h2 ⊢
  have key : (-12 + 26 * ((k : ℚ) + 3) - 18 * ((k : ℚ) + 3) ^ 2 + 4 * ((k : ℚ) + 3) ^ 3) * (4 * ((k : ℚ) + 3) * (2 * ((k : ℚ) + 3) - 1) * (7 * ((k : ℚ) + 3) - 13) * coeff (2 * k + 6) F +
        (-910 * ((k : ℚ) + 3) ^ 3 + 3489 * ((k : ℚ) + 3) ^ 2 - 4277 * ((k : ℚ) + 3) + 1680) * coeff (2 * k + 4) F +
        2 * (4 * ((k : ℚ) + 3) - 7) * (7 * ((k : ℚ) + 3) - 6) * (4 * ((k : ℚ) + 3) - 5) * coeff (2 * k + 2) F) = 0 := by
    linear_combination (-78 + 289 * ((k : ℚ) + 3) - 341 * ((k : ℚ) + 3) ^ 2 + 164 * ((k : ℚ) + 3) ^ 3 - 28 * ((k : ℚ) + 3) ^ 4) * h0 + (-312 + 1000 * ((k : ℚ) + 3) - 1150 * ((k : ℚ) + 3) ^ 2 + 560 * ((k : ℚ) + 3) ^ 3 - 98 * ((k : ℚ) + 3) ^ 4) * h1 + (90 - 327 * ((k : ℚ) + 3) + 439 * ((k : ℚ) + 3) ^ 2 - 258 * ((k : ℚ) + 3) ^ 3 + 56 * ((k : ℚ) + 3) ^ 4) * h2
  have hc : (-12 + 26 * ((k : ℚ) + 3) - 18 * ((k : ℚ) + 3) ^ 2 + 4 * ((k : ℚ) + 3) ^ 3) ≠ 0 := by
    have : (-12 + 26 * ((k : ℚ) + 3) - 18 * ((k : ℚ) + 3) ^ 2 + 4 * ((k : ℚ) + 3) ^ 3) = 2 * ((k : ℚ) + 2) * ((k : ℚ) + 1) * (2 * (k : ℚ) + 3) := by ring
    rw [this]; positivity
  have := (mul_eq_zero.mp key).resolve_left hc
  linear_combination this
