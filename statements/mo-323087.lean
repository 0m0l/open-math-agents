import Mathlib

/-! # Regular functions vs holomorphic functions
Source: https://mathoverflow.net/questions/323087
The coordinate-ring formulation for reduced affine complex varieties.
-/
namespace OMA.S_mo_323087
open MvPolynomial
/-- A regular function on a reduced affine complex variety is determined by its
values at complex points. Consequently its holomorphic analytification, and
also any preceding map in that factorization, are injective. -/
theorem main :
    ∀ (σ : Type) [Fintype σ] (I : Ideal (MvPolynomial σ ℂ)),
      I.IsRadical → ∀ p : MvPolynomial σ ℂ,
        (∀ x ∈ MvPolynomial.zeroLocus ℂ I, MvPolynomial.aeval x p = 0) → p ∈ I := by
  sorry
end OMA.S_mo_323087
