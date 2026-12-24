import Mathlib

/-!
# The rank recurrence for the cone differential

Hao Zhuang, *Instanton construction of the mapping cone Thom-Smale
complex*, equation (6.2) in the proof of Corollary 1.11.
https://arxiv.org/abs/2603.08404

At degree k the underlying space has dimension μₖ + μₖ₋ₗ₊₁ by (6.1).
The outgoing rank is this dimension minus the dimension of cohomology
and the incoming rank. The two successive differentials encode the
local cochain data, and cohomology is the actual kernel quotient.
-/

namespace OMA.S_arxiv_2603_08404

theorem main : ∀ {E F G : Type}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
    (f : E →ₗ[ℝ] F) (g : F →ₗ[ℝ] G) (k ℓ : ℤ) (μ : ℤ → ℕ),
    g.comp f = 0 → Module.finrank ℝ F = μ k + μ (k - ℓ + 1) →
    let boundaries := f.range.comap g.ker.subtype
    (Module.finrank ℝ g.range : ℤ) =
      (μ k : ℤ) + μ (k - ℓ + 1) -
        Module.finrank ℝ (g.ker ⧸ boundaries) - Module.finrank ℝ f.range := by
  sorry

end OMA.S_arxiv_2603_08404
