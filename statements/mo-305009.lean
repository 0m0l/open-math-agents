import Mathlib

/-!
# Quantum topographies for locally compact quantum groups

Source: https://mathoverflow.net/questions/305009

The post asks which quantum groups admit a quantum topography. For the ambient
von Neumann algebra `L^∞(𝔾)` named in the post, the answer is every locally
compact quantum group. The same holds for `L^∞(𝔾̂)`. By Definition 2.15 of
https://arxiv.org/abs/1208.2398, the claim is that the ambient algebra contains a
norm-closed abelian complex star subalgebra containing a two-sided approximate
identity for the ambient algebra.

Both named ambient algebras are unital complex C*-algebras. We state the claim
for every such algebra because it depends only on the underlying unital
C*-algebra. This choice of ambient algebra follows the von Neumann formulation
in the question. The reduced C*-algebra `C₀(𝔾)` is a separate choice of ambient
algebra.
-/

namespace OMA.S_mo_305009

/-- A topography is a closed abelian star subalgebra that contains an
approximate identity of the ambient algebra. Here the carrier belongs to the
proper filter that represents the approximate identity. -/
def IsTopography {A : Type*} [NonUnitalCStarAlgebra A]
    (M : NonUnitalStarSubalgebra ℂ A) : Prop :=
  IsClosed (M : Set A) ∧
    (∀ x ∈ M, ∀ y ∈ M, x * y = y * x) ∧
    ∃ l : Filter A, l.IsApproximateUnit ∧ (M : Set A) ∈ l

theorem main :
    ∀ (A : Type*) [CStarAlgebra A],
      ∃ M : NonUnitalStarSubalgebra ℂ A, IsTopography M := by
  sorry

end OMA.S_mo_305009
