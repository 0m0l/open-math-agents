import Mathlib

/-! # What conditions make this embedding become algebraically closed?
https://mathoverflow.net/questions/298771

A sufficient condition involving K and the chosen embedding: each finite
set of elements of F is contained in a conjugate of K under a field
automorphism of K*. We only need the univariate root-reflection consequence
of elementarity of K in K* (a polynomial having a root is existential).
-/
namespace OMA.S_mo_298771

theorem main : ∀ (K F E : Type*) [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E],
    (∀ p : Polynomial K, (∃ x : E, p.eval₂ (algebraMap K E) x = 0) →
      ∃ y : K, p.eval y = 0) →
    (∀ s : Finset F, ∃ σ : E ≃+* E,
      (∀ a ∈ s, ∃ b : K, σ (algebraMap K E b) = algebraMap F E a) ∧
      (∀ b : K, ∃ a : F, σ (algebraMap K E b) = algebraMap F E a)) →
    ∀ x : E, IsAlgebraic F x → ∃ a : F, algebraMap F E a = x := by sorry

end OMA.S_mo_298771
