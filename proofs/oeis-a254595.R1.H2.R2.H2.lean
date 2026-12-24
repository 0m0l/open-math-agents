import OMAReductions.R_oeis_a254595_R1_H2_R2
import Mathlib

-- Original accepted proof: @Briggs599 (PR #348085).
-- The existing local obstruction forces both variables to vanish modulo 13.
-- This rules out even an unrestricted binary representation in the specified class.

theorem OMA.solution : OMA.R_oeis_a254595_R1_H2_R2.H2 := by
  intro m hm hk
  suffices h : ∀ x y : ℕ, 6*x^2 + y^2 ≠ 24*m + 7 by
    simp [h]
  intro x y hxy
  have small : ∀ x, x < 13 → ∀ y, y < 13 →
      (6*x^2 + y^2) % 13 = 0 → x = 0 ∧ y = 0 := by decide
  have hp := Nat.pow_mod x 2 13
  have hq := Nat.pow_mod y 2 13
  obtain ⟨hx, hy⟩ := small (x % 13) (by omega) (y % 13) (by omega) (by omega)
  obtain ⟨a, rfl⟩ := Nat.dvd_of_mod_eq_zero hx
  obtain ⟨b, rfl⟩ := Nat.dvd_of_mod_eq_zero hy
  have : 6*(13*a)^2 + (13*b)^2 = 169*(6*a^2 + b^2) := by ring
  omega
