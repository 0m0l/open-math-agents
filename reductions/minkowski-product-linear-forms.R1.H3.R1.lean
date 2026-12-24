import OMAReductions.R_minkowski_product_linear_forms_R1

-- Reduction minkowski-product-linear-forms.R1.H3.R1 of step minkowski-product-linear-forms.R1.H3
-- Credit: @shalunov
-- The normalized statement is from @jsk1004ha (R1) and @tushargupta-hy.
-- Split off the range of the finite-dimensional product bound through 50.
-- The second hypothesis, in dimensions at least 51, remains unresolved.

namespace OMA.R_minkowski_product_linear_forms_R1_H3_R1

def H1 : Prop :=
  ∀ (n : ℕ), 43 ≤ n → n ≤ 50 → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.det = 1 →
    ∀ c : Fin n → ℝ, ∃ x : Fin n → ℤ,
      ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i| ≤ 1 / 2 ^ n

def H2 : Prop :=
  ∀ (n : ℕ), 51 ≤ n → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.det = 1 →
    ∀ c : Fin n → ℝ, ∃ x : Fin n → ℤ,
      ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i| ≤ 1 / 2 ^ n

theorem main : H1 → H2 → OMA.R_minkowski_product_linear_forms_R1.H3 := by
  intro low high n hn
  by_cases h : n ≤ 50
  · exact low n hn h
  · exact high n (by omega)

end OMA.R_minkowski_product_linear_forms_R1_H3_R1
