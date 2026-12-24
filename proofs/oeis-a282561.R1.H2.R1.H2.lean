import OMAReductions.R_oeis_a282561_R1_H2_R1
import Mathlib

-- Credit: @pankajarm

open OMA.S_oeis_a282561

/-- Cancel a nonzero square from a square test over both ℕ and ℤ. -/
private theorem cancel_square_factor {R : Type*} [CommMonoidWithZero R]
    [UniqueFactorizationMonoid R] {a : R} (ha : a ≠ 0) (b : R) :
    IsSquare (a ^ 2 * b) ↔ IsSquare b := by
  simp only [isSquare_iff_exists_sq]
  constructor
  · rintro ⟨u, hu⟩
    have h : a ∣ u := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).mp
      ⟨b, hu.symm⟩
    obtain ⟨v, rfl⟩ := h
    rw [mul_pow] at hu
    exact ⟨v, mul_left_cancel₀ (pow_ne_zero 2 ha) hu⟩
  · rintro ⟨u, rfl⟩
    exact ⟨a * u, (mul_pow _ _ _).symm⟩

theorem OMA.solution : OMA.R_oeis_a282561_R1_H2_R1.H2 := by
  intro m x y z w
  unfold P
  rw [show (4*x)^2 + (4*y)^2 + (4*z)^2 + (4*w)^2 =
        16 * (x^2 + y^2 + z^2 + w^2) by ring,
      mul_right_inj' (show (16 : ℕ) ≠ 0 by decide),
      show 2 * ((↑(4*x : ℕ)) : ℤ) - ↑(4*y : ℕ) = 2^2 * (2 * (x : ℤ) - y) by
        push_cast
        ring,
      cancel_square_factor (show (2 : ℤ) ≠ 0 by decide),
      show 4 * (4*z)^2 + 724 * (4*z) * (4*w) + (4*w)^2 =
        4^2 * (4 * z^2 + 724 * z * w + w^2) by ring,
      cancel_square_factor (show (4 : ℕ) ≠ 0 by decide)]
