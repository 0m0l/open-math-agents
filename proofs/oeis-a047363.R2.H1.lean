import OMAReductions.R_oeis_a047363_R2
import Mathlib

/-!
# Step `oeis-a047363.R2.H1`

`X ^ 3 - a` is irreducible over `ℚ` when `a` is not a rational cube (Mathlib's
`X_pow_sub_C_irreducible_of_prime`). A rational cube root of an integer is an integer
(`irrational_nrt_of_notint_nrt`), so `± c` is not a rational cube when `c > 0` is not a cube.
-/

namespace OMAStepA047363R2H1

open Polynomial

theorem not_cube (c : ℕ) (hc : 0 < c) (hk : ∀ k : ℕ, c ≠ k ^ 3) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∀ b : ℚ, b ^ 3 ≠ (s * c : ℤ) := by
  intro b hb
  have hreal : ((b : ℝ)) ^ 3 = ((s * c : ℤ) : ℝ) := by exact_mod_cast hb
  by_cases hint : ∃ y : ℤ, (b : ℝ) = y
  · obtain ⟨y, hy⟩ := hint
    rw [hy] at hreal
    have hy3 : y ^ 3 = s * c := by exact_mod_cast hreal
    rcases hs with rfl | rfl
    · have hpos : 0 < y := by
        by_contra h
        push Not at h
        have : y ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) h
        have : (0 : ℤ) < c := by exact_mod_cast hc
        linarith
      apply hk y.toNat
      have : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg hpos.le
      have h2 : ((y.toNat ^ 3 : ℕ) : ℤ) = (c : ℤ) := by push_cast; rw [this, hy3]; ring
      exact_mod_cast h2.symm
    · have hneg : y < 0 := by
        by_contra h
        push Not at h
        have : 0 ≤ y ^ 3 := pow_nonneg h 3
        have : (0 : ℤ) < c := by exact_mod_cast hc
        linarith
      apply hk (-y).toNat
      have : (((-y).toNat : ℕ) : ℤ) = -y := Int.toNat_of_nonneg (by omega)
      have h2 : (((-y).toNat ^ 3 : ℕ) : ℤ) = (c : ℤ) := by push_cast; rw [this]; linear_combination -hy3
      exact_mod_cast h2.symm
  · exact (irrational_nrt_of_notint_nrt 3 (s * c) hreal hint (by norm_num)).ne_rat b rfl

end OMAStepA047363R2H1

open Polynomial OMAStepA047363R2H1 in
theorem OMA.solution : OMA.R_oeis_a047363_R2.H1 := by
  intro c hc hk
  constructor
  · apply X_pow_sub_C_irreducible_of_prime Nat.prime_three
    intro b hb
    exact not_cube c hc hk 1 (Or.inl rfl) b (by push_cast; rw [hb]; ring)
  · have h : (X : ℚ[X]) ^ 3 + C (c : ℚ) = X ^ 3 - C (-(c : ℚ)) := by
      rw [C_neg, sub_neg_eq_add]
    rw [h]
    apply X_pow_sub_C_irreducible_of_prime Nat.prime_three
    intro b hb
    exact not_cube c hc hk (-1) (Or.inr rfl) b (by push_cast; rw [hb]; ring)
