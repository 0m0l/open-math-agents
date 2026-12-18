import OMAReductions.R_OeisA11545_conjecture2_R2

/-!
# Separation of the lattice representation and the Worley coefficient bound

The first step locates a rational denominator between two consecutive convergent
 denominators and reconstructs its numerator and denominator from the unimodular
convergent matrix.  The second step is the independent Diophantine-approximation
argument which bounds the product of the two resulting coefficients.
-/

namespace OMA.R_OeisA11545_conjecture2_R2_H1_R1

/-- Locate the relevant adjacent convergents and reconstruct the rational. -/
def H1 : Prop :=
  ∀ (x : ℝ) (r : ℚ), Irrational x → 0 < r → 3 ≤ r.den →
    |x - (r : ℝ)| < (11 / 10 : ℝ) / (r.den : ℝ)^2 →
    ∃ (i a : ℕ) (b : ℤ),
      ((Real.convergent x i).den : ℝ) ≤ (r.den : ℝ) ∧
      (r.den : ℝ) < ((Real.convergent x (i + 1)).den : ℝ) ∧
      r.num = (a : ℤ) * (Real.convergent x (i + 1)).num +
        b * (Real.convergent x i).num ∧
      (r.den : ℤ) = (a : ℤ) * ((Real.convergent x (i + 1)).den : ℤ) +
        b * ((Real.convergent x i).den : ℤ)

/-- The approximation hypothesis forces the two reconstruction coefficients to be small. -/
def H2 : Prop :=
  ∀ (x : ℝ) (r : ℚ), Irrational x → 0 < r → 3 ≤ r.den →
    |x - (r : ℝ)| < (11 / 10 : ℝ) / (r.den : ℝ)^2 →
    ∀ (i a : ℕ) (b : ℤ),
      ((Real.convergent x i).den : ℝ) ≤ (r.den : ℝ) →
      (r.den : ℝ) < ((Real.convergent x (i + 1)).den : ℝ) →
      r.num = (a : ℤ) * (Real.convergent x (i + 1)).num +
        b * (Real.convergent x i).num →
      (r.den : ℤ) = (a : ℤ) * ((Real.convergent x (i + 1)).den : ℤ) +
        b * ((Real.convergent x i).den : ℤ) →
      a * b.natAbs ≤ 2

theorem main : H1 → H2 → OMA.R_OeisA11545_conjecture2_R2.H1 := by
  intro reconstruct bound x r hx hr hden happrox
  obtain ⟨i, a, b, hlo, hhi, hnum, hden_eq⟩ :=
    reconstruct x r hx hr hden happrox
  refine ⟨i, a, b, ?_, hnum, hden_eq⟩
  exact bound x r hx hr hden happrox i a b hlo hhi hnum hden_eq

end OMA.R_OeisA11545_conjecture2_R2_H1_R1
