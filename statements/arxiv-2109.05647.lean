import Mathlib

/-!
# Uniform convergence of the cylindrical kernel to its constant limit

Hardy Chan and Azahara DelaTorre, *From fractional Lane–Emden–Serrin equation —
existence, multiplicity and local behaviors via classical ODE — to fractional
Yamabe metrics with singularity of maximal dimension*, Lemma 5.6.
https://arxiv.org/abs/2109.05647

The kernel of equation (5.6) differs from its constant limit by at most
a constant times t to the power −M once the second cylinder time is at least
t + M log t. The bound is uniform in both unit directions and in M ≥ 1.
-/

namespace OMA.S_arxiv_2109_05647

noncomputable def rieszConstant (N : ℕ) (s : ℝ) : ℝ :=
  Real.Gamma ((N - 2 * s) / 2) / ((2 : ℝ) ^ (2 * s) * Real.pi ^ ((N : ℝ) / 2) * Real.Gamma s)

noncomputable def kernel (N : ℕ) (s d a : ℝ) : ℝ :=
  rieszConstant N s / (1 + Real.exp (2 * d) - 2 * Real.exp d * a) ^ (((N : ℝ) - 2 * s) / 2)

theorem main : ∀ (N : ℕ) (s : ℝ), 2 ≤ N → 0 < s → s < 1 →
    ∃ C : ℝ, 0 < C ∧
      ∀ (M t t' : ℝ), 1 ≤ M → 8 ≤ t → t + M * Real.log t ≤ t' →
        ∀ ω ω' : EuclideanSpace ℝ (Fin N), ‖ω‖ = 1 → ‖ω'‖ = 1 →
          |kernel N s (t - t') (inner ℝ ω ω') - rieszConstant N s| ≤ C * t ^ (-M) := by
  sorry

end OMA.S_arxiv_2109_05647
