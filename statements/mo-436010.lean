import Mathlib

/-!
# A complete metrizable vector space of countable dimension is finite-dimensional

Source: https://mathoverflow.net/questions/436010 ("Fréchet and DF spaces"), comment on the
question: "The DF space φ of finitely-supported ℝ-valued sequences has countably-infinite Hamel
dimension, but the Hamel dimension of an infinite-dimensional Fréchet space E is uncountable (if
dim(E) were countable we could express E as the countable union of finite-dimensional subspaces,
which are closed sets with empty interior, contradicting the Baire category theorem). So φ is not
linearly isomorphic to any Fréchet space, even discontinuously."

Stated here for real topological vector spaces whose topology comes from a complete metric
(`MetricSpace E`, `CompleteSpace E`, with continuous addition and scalar multiplication); every
Fréchet space is of this kind (it has a compatible complete metric):
1. if E is spanned by a sequence b : ℕ → E (countable Hamel dimension), then E is
   finite-dimensional;
2. hence there is no linear isomorphism (not necessarily continuous) from φ = `ℕ →₀ ℝ` onto
   such a space.

Credit: @yhay81

Not stated: the DF property of φ, the other comments (Fréchet ∩ DF = Banach, separable Fréchet
and DF spaces with equal algebraic dimension), and the question itself.
-/

namespace OMA.S_mo_436010

theorem main :
    (∀ (E : Type) [MetricSpace E] [CompleteSpace E] [AddCommGroup E] [Module ℝ E]
        [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (b : ℕ → E),
        Submodule.span ℝ (Set.range b) = ⊤ → FiniteDimensional ℝ E) ∧
    (∀ (E : Type) [MetricSpace E] [CompleteSpace E] [AddCommGroup E] [Module ℝ E]
        [IsTopologicalAddGroup E] [ContinuousSMul ℝ E],
        IsEmpty ((ℕ →₀ ℝ) ≃ₗ[ℝ] E)) := by
  sorry

end OMA.S_mo_436010
