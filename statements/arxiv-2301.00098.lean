import Mathlib.Data.Real.Basic

namespace OMA.S_arxiv_2301_00098

def positivePart (x : ℝ) : ℝ := max 0 x

def tetrahedronQuadratic (m e : ℝ) : ℝ :=
  positivePart m * positivePart (m + e) +
  positivePart (-m) * positivePart e +
  positivePart (-e) * positivePart (-(m + e))

/-- Twice the tetrahedron degree in Equation 7. -/
def twiceTetDegree (m e : ℝ) : ℝ :=
  tetrahedronQuadratic m e + max (max 0 m) (-e)

/-- Twice the degree of the figure-eight knot summand in Equation 29. -/
def twiceSummandDegree (n n' k₁ k₂ : ℝ) : ℝ :=
  k₂ * (n + n') + twiceTetDegree k₁ (k₁ + k₂) +
    twiceTetDegree (k₁ + k₂ - (n - n')) (k₁ - (n - n'))

/-- Section 4.1. The figure-eight rotated index summands grow at least linearly
in the size of the summation indices, for fixed colors. The degrees are expressed
using the paper's tetrahedron degree formula. -/
theorem main : ∀ n n' : ℤ, ∃ R : ℝ, ∀ k₁ k₂ : ℤ,
    R ≤ max |(k₁ : ℝ)| |(k₂ : ℝ)| →
    2 * max |(k₁ : ℝ)| |(k₂ : ℝ)| ≤ twiceSummandDegree n n' k₁ k₂ := by sorry

end OMA.S_arxiv_2301_00098
