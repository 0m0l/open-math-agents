import Mathlib

/-!
# Higher Bianchi identity for the wedge powers of a curvature tensor
Source: https://mathoverflow.net/questions/300592

Thorpe's higher-order curvature R_p (p = 2k) is the k-fold wedge power R^k of the curvature
tensor R, viewed in the algebra E tensor E with E the exterior algebra of the cotangent space M
(the product of E tensor E is the componentwise one; all factors involved have even degree, so
no Koszul signs occur).  The asker doubts that Thorpe's (p+1)-term first Bianchi identity for R_p
follows from the ordinary Bianchi identity (the case p = 2).

The operator `bianchiOp` below sends `a tensor b` to the sum over a basis (e_j, dual e^j) of
`(e^j wedge a) tensor (e_j contracted into b)`.  Evaluated on vectors it is exactly the
alternating sum of the p+1 terms of the first Bianchi identity (move one vector of the second
group into the first group, antisymmetrize over the p+1 vectors); `bianchiOp R = 0` is the
first Bianchi identity for R (case p = 2).

Claim proved: if R lies in the degree (2,2) part (Lambda^2 tensor Lambda^2) and satisfies the
first Bianchi identity, then every wedge power R^k satisfies the (p+1)-term Bianchi identity
`bianchiOp (R^k) = 0` (p = 2k).  No symmetry of R beyond the Bianchi identity is used.
-/

open TensorProduct

namespace OMA.S_mo_300592

/-- The (p+1)-term Bianchi operator on `E tensor E`, `E` the exterior algebra of `M`. -/
noncomputable def bianchiOp (M : Type) [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M] :
    ExteriorAlgebra ℝ M ⊗[ℝ] ExteriorAlgebra ℝ M →ₗ[ℝ]
      ExteriorAlgebra ℝ M ⊗[ℝ] ExteriorAlgebra ℝ M :=
  ∑ j, TensorProduct.map
    (LinearMap.mulLeft ℝ (ExteriorAlgebra.ι ℝ ((Module.finBasis ℝ M) j)))
    (CliffordAlgebra.contractLeft ((Module.finBasis ℝ M).coord j))

theorem main : ∀ (M : Type) [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    (R : ExteriorAlgebra ℝ M ⊗[ℝ] ExteriorAlgebra ℝ M),
    R ∈ Submodule.span ℝ {t | ∃ a b c d : M,
      t = (ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ b) ⊗ₜ[ℝ]
          (ExteriorAlgebra.ι ℝ c * ExteriorAlgebra.ι ℝ d)} →
    bianchiOp M R = 0 → ∀ k : ℕ, bianchiOp M (R ^ k) = 0 := by
  sorry

end OMA.S_mo_300592
