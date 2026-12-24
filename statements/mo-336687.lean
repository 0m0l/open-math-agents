import Mathlib

/-!
Source: https://mathoverflow.net/questions/336687
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the classical projective duality that the Radon transform sheafifies,
in the exactly computable case of a smooth quadric; no derived categories. For
an invertible symmetric matrix A over a field, the tangent hyperplane to the
quadric x.Ax = 0 at x has coordinates A x. We prove that the set of tangent
hyperplanes is exactly the quadric of the inverse matrix (the discriminant
hypersurface of hyperplane sections), with unique tangency point, and that
taking the dual twice returns the original quadric.
-/

namespace OMA.S_mo_336687

open Matrix

theorem main :
  ∀ (K : Type) [Field K] (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
    A.IsSymm → IsUnit A.det →
    (∀ ξ : Fin n → K,
      (∃ x : Fin n → K, x ⬝ᵥ (A *ᵥ x) = 0 ∧ ξ = A *ᵥ x) ↔ ξ ⬝ᵥ (A⁻¹ *ᵥ ξ) = 0) ∧
    (∀ x y : Fin n → K, A *ᵥ x = A *ᵥ y → x = y) ∧
    (∀ x : Fin n → K,
      (∃ ξ : Fin n → K, ξ ⬝ᵥ (A⁻¹ *ᵥ ξ) = 0 ∧ x = A⁻¹ *ᵥ ξ) ↔ x ⬝ᵥ (A *ᵥ x) = 0) := by
  sorry

end OMA.S_mo_336687
