import Mathlib

/-!
# Liouville's theorem

The question asks for a geometric reason for the rigidity of complex geometry, citing Cauchy's
theorem, Liouville's theorem and Hadamard factorization as 'basic' consequences of complex
differentiability. Formalized here: Liouville's theorem: a bounded entire function `ℂ → ℂ` is
constant.

Source: https://mathoverflow.net/questions/284126
-/

namespace OMA.S_mo_284126

theorem main : ∀ f : ℂ → ℂ, Differentiable ℂ f → Bornology.IsBounded (Set.range f) → ∀ z w : ℂ, f z = f w := by
  sorry

end OMA.S_mo_284126
