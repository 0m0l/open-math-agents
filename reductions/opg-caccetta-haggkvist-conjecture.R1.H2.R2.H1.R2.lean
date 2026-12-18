import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2

-- Reduction opg-caccetta-haggkvist-conjecture.R1.H2.R2.H1.R2 of step opg-caccetta-haggkvist-conjecture.R1.H2.R2.H1
-- Credit: @EN1AK

namespace OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R2

open scoped Matrix

/-- A weighted form of the triangle conclusion.  Positive equilibrating vectors
replace the stronger entrywise inverse-nonnegativity assumption. -/
def H1 : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (M : Matrix I I ℝ)
    (x y : I → ℝ),
    (∀ i, M i i = 0) → (∀ i j, i ≠ j → M i j = -1 ∨ M i j = 2) →
    (∀ i j, 0 < M i j → M j i ≤ 0) →
    (∀ i, 0 < x i) → (∀ i, 0 < y i) →
    M *ᵥ x = (fun _ => 1) → M.transpose *ᵥ y = (fun _ => 1) →
    ∃ a b c, 0 < M a b ∧ 0 < M b c ∧ 0 < M c a

/-- Every inverse-nonnegative invertible matrix has strictly positive right
and left vectors whose images are the all-one vector. -/
def H2 : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (M : Matrix I I ℝ),
    IsUnit M → (∀ i j, 0 ≤ M⁻¹ i j) →
    ∃ x y : I → ℝ, (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
      M *ᵥ x = (fun _ => 1) ∧ M.transpose *ᵥ y = (fun _ => 1)

theorem main : H1 → H2 → OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2.H1 := by
  intro h1 h2 I _ _ _ M hdiag hoff hori hunit hnonneg
  obtain ⟨x, y, hx, hy, hxM, hyM⟩ := h2 I M hunit hnonneg
  exact h1 I M x y hdiag hoff hori hx hy hxM hyM

end OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R2
