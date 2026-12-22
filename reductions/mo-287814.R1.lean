import OMAStatements.S_mo_287814

-- Reduction mo-287814.R1 of Can Davenport's estimate be extended to cubic polynomials with non-zero discriminant?
-- Credit: @EN1AK
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_287814_R1

open OMA.S_mo_287814
open Classical

/-- Davenport's bound for cubics without a rational root.  For a cubic with
nonzero leading coefficient this is precisely the irreducible case. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
    ∑ v ∈ (cubics H).filter (fun v => ¬ ∃ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) ∧
      v.1 * p ^ 3 + v.2.1 * p ^ 2 * q + v.2.2.1 * p * q ^ 2 +
        v.2.2.2 * q ^ 3 = 0),
      (|(disc v.1 v.2.1 v.2.2.1 v.2.2.2 : ℤ)| : ℝ) ^ (-(1 : ℝ) / 2) <
        c * (H : ℝ) ^ 2

/-- The complementary estimate for cubics having a rational root. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
    ∑ v ∈ (cubics H).filter (fun v => ∃ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) ∧
      v.1 * p ^ 3 + v.2.1 * p ^ 2 * q + v.2.2.1 * p * q ^ 2 +
        v.2.2.2 * q ^ 3 = 0),
      (|(disc v.1 v.2.1 v.2.2.1 v.2.2.2 : ℤ)| : ℝ) ^ (-(1 : ℝ) / 2) <
        c * (H : ℝ) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_mo_287814.main := by
  intro h1 h2
  obtain ⟨c1, hc1, N1, h1⟩ := h1
  obtain ⟨c2, hc2, N2, h2⟩ := h2
  refine ⟨c1 + c2, by positivity, max N1 N2, fun H hH => ?_⟩
  have a1 := h1 H (le_trans (le_max_left _ _) hH)
  have a2 := h2 H (le_trans (le_max_right _ _) hH)
  have hsplit := Finset.sum_filter_add_sum_filter_not (cubics H)
    (fun v => ∃ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) ∧
      v.1 * p ^ 3 + v.2.1 * p ^ 2 * q + v.2.2.1 * p * q ^ 2 +
        v.2.2.2 * q ^ 3 = 0)
    (fun v => (|(disc v.1 v.2.1 v.2.2.1 v.2.2.2 : ℤ)| : ℝ) ^ (-(1 : ℝ) / 2))
  unfold davSum
  rw [← hsplit]
  linarith

end OMA.R_mo_287814_R1
