import Mathlib

/-!
# Second order differential operator with a Lipschitz coefficient
Source: https://mathoverflow.net/questions/421018

We use the operator-theoretic hypotheses given in the question, abstracting
from the particular coefficient: specialize `E` to L²(ℝ), `H1` and `H2` to
the Sobolev domains, `A2` to the surjective divergence-form operator plus
identity, and `A` to its self-adjoint square root.  `B` records the fact that
on the domain of the square, the first application of `A` takes values in
`H1`, and applying `A` again gives `A2`.
-/

namespace OMA.S_mo_421018

theorem main :
    ∀ (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
      (H1 H2 : Submodule 𝕜 E) (h21 : H2 ≤ H1)
      (A : H1 →ₗ[𝕜] E) (B : H2 →ₗ[𝕜] H1) (A2 : H2 →ₗ[𝕜] E),
      (∀ u : H2, (B u : E) = A ⟨u, h21 u.property⟩) →
      (∀ u : H2, A2 u = A (B u)) →
      (∀ x y : H1, inner 𝕜 (A x) (y : E) = inner 𝕜 (x : E) (A y)) →
      Function.Surjective A2 →
      ∀ v : E, (∃ vstar : E, ∀ u : H2,
        inner 𝕜 v (A2 u) = inner 𝕜 vstar (A ⟨u, h21 u.property⟩)) →
        v ∈ H1 := by
  sorry

end OMA.S_mo_421018
