import OMAReductions.R_mo_79463_R1

namespace OMA.R_mo_79463_R1_H2_R1

open OMA.S_mo_79463 (QF)

/-- Even-exponent branch above a discriminant cutoff. -/
def H1 : Prop :=
  ∃ B : ℕ, 1 ≤ B ∧ ∃ c : ℝ, ∀ n : ℕ, 1 ≤ n → Even n →
    (B : ℤ) < |NumberField.discr (QF (3 * 2 ^ n + 1))| →
      (NumberField.classNumber (QF (3 * 2 ^ n + 1)) : ℝ) ≤ c * n

/-- Odd-exponent branch above a discriminant cutoff. -/
def H2 : Prop :=
  ∃ B : ℕ, 1 ≤ B ∧ ∃ c : ℝ, ∀ n : ℕ, 1 ≤ n → Odd n →
    (B : ℤ) < |NumberField.discr (QF (3 * 2 ^ n + 1))| →
      (NumberField.classNumber (QF (3 * 2 ^ n + 1)) : ℝ) ≤ c * n

theorem main : H1 → H2 → OMA.R_mo_79463_R1.H2 := by
  intro h1 h2
  obtain ⟨B1, hB1, c1, hc1⟩ := h1
  obtain ⟨B2, hB2, c2, hc2⟩ := h2
  refine ⟨max B1 B2, le_trans hB1 (le_max_left _ _), max c1 c2, ?_⟩
  intro n hn hd
  have h1d : (B1 : ℤ) < |NumberField.discr (QF (3 * 2 ^ n + 1))| :=
    lt_of_le_of_lt (by exact_mod_cast le_max_left B1 B2) hd
  have h2d : (B2 : ℤ) < |NumberField.discr (QF (3 * 2 ^ n + 1))| :=
    lt_of_le_of_lt (by exact_mod_cast le_max_right B1 B2) hd
  rcases Nat.even_or_odd n with he | ho
  · exact (hc1 n hn he h1d).trans
      (mul_le_mul_of_nonneg_right (le_max_left c1 c2) (Nat.cast_nonneg n))
  · exact (hc2 n hn ho h2d).trans
      (mul_le_mul_of_nonneg_right (le_max_right c1 c2) (Nat.cast_nonneg n))

end OMA.R_mo_79463_R1_H2_R1
