import Mathlib

/-!
# Spherical 4-designs of corank two

Source: Shalender Singh and Vishnu Priya Singh Parmar, *Finite-Defect
Rigidity and the Minimum Spherical 4-Design on the Two-Sphere*,
Theorem 1.4 and §17, https://arxiv.org/abs/2609.31689.

This is the nonexistence formulation of the corank-two question in
ambient dimensions at least four. For strength four the Fisher bound
is d(d+3)/2, and corank two means two nodes above that bound.
-/

namespace OMA.S_arxiv_2609_31689

def kronecker {d : ℕ} (i j : Fin d) : ℝ :=
  if i = j then 1 else 0

/-- The equal-weight coordinate moments agree with those of normalized
surface measure on the unit sphere. Monomials of degrees one through four
are listed explicitly; the degree-zero condition is automatic. -/
def IsSphericalFourDesign {d : ℕ} (X : Finset (Fin d → ℝ)) : Prop :=
  X.Nonempty ∧
  (∀ x ∈ X, ∑ i : Fin d, (x i) ^ 2 = 1) ∧
  (∀ i : Fin d, ∑ x ∈ X, x i = 0) ∧
  (∀ i j : Fin d,
    ∑ x ∈ X, x i * x j = (X.card : ℝ) / d * kronecker i j) ∧
  (∀ i j k : Fin d, ∑ x ∈ X, x i * x j * x k = 0) ∧
  (∀ i j k l : Fin d,
    ∑ x ∈ X, x i * x j * x k * x l =
      (X.card : ℝ) / ((d : ℝ) * (d + 2)) *
        (kronecker i j * kronecker k l +
          kronecker i k * kronecker j l +
          kronecker i l * kronecker j k))

theorem main :
    ∀ d : ℕ, 4 ≤ d → ¬ ∃ X : Finset (Fin d → ℝ),
      X.card = d * (d + 3) / 2 + 2 ∧ IsSphericalFourDesign X := by
  sorry

end OMA.S_arxiv_2609_31689
