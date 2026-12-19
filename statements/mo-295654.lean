import Mathlib

/-!
# The uniqueness of fundamental solution on $\mathbb R^n$?

Source: https://mathoverflow.net/questions/295654 (Totoro, 20 March 2018)
Credit: @sobrien032

Can we conclude that $p_t(x,y)=\frac{1}{(4\pi t)^{n/2}}\exp\{{-\frac{|x-y|^2}{4t}\}}$?

`main` states the affirmative answer. Nate Eldredge's comment identifies this as a
consequence of Widder's representation theorem for nonnegative heat solutions.

We take `n` to be a positive integer and use Mathlib's Euclidean norm and Lebesgue volume
on `EuclideanSpace ℝ (Fin n)`. For each fixed `y`, the positive-time slice
`(t,x) ↦ p t x y` is a classical `C^{1,2}` solution. This means continuity in `(t,x)`,
continuous first and second spatial derivatives, and a continuous time derivative.
The time derivative is specified by `HasDerivAt` with the spatial Laplacian as its value.
The continuity of that value follows from the joint continuity of the second spatial
derivative. Only positive times are used, and the assumptions concern each pole separately.

The initial trace is convergence to the Dirac mass from positive times, tested against
continuous compactly supported real functions. This is equivalent to distributional
convergence against smooth compactly supported tests for nonnegative densities.
Pointwise nonnegativity and Lebesgue integrability of each positive-time slice give the
finite integral in (iii). The exponent `n / 2` is real. All mathematical content of the
question is included.
-/

namespace OMA.S_mo_295654

open Filter MeasureTheory Set
open scoped Topology Laplacian

/-- Classical solvability of the heat equation on positive times, for a fixed pole. -/
structure IsClassicalHeatSolution {n : ℕ} (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  continuous : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ u p.1 p.2)
    (Ioi 0 ×ˢ univ)
  space : ∀ t > 0, ContDiff ℝ 2 (u t)
  continuous_spaceDeriv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
    fderiv ℝ (u p.1) p.2) (Ioi 0 ×ˢ univ)
  continuous_spaceDeriv₂ : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
    fderiv ℝ (fderiv ℝ (u p.1)) p.2) (Ioi 0 ×ˢ univ)
  heat : ∀ t > 0, ∀ x, HasDerivAt (u · x) ((Δ (u t)) x) t

/-- The nonnegative fundamental solution with finite spatial mass is the Gaussian kernel. -/
theorem main : ∀ n : ℕ, 0 < n →
    ∀ p : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ,
    (∀ y, IsClassicalHeatSolution (fun t x ↦ p t x y)) →
    (∀ y (φ : EuclideanSpace ℝ (Fin n) → ℝ), Continuous φ → HasCompactSupport φ →
      Tendsto (fun t : ℝ ↦ ∫ x, p t x y * φ x) (𝓝[>] 0) (𝓝 (φ y))) →
    (∀ y (t : ℝ), 0 < t → Integrable (fun x ↦ p t x y) volume) →
    (∀ y (t : ℝ), 0 < t → ∀ x, 0 ≤ p t x y) →
    ∀ t : ℝ, 0 < t → ∀ x y,
      p t x y = (1 / (4 * Real.pi * t) ^ ((n : ℝ) / 2)) *
        Real.exp (-‖x - y‖ ^ 2 / (4 * t)) := by
  sorry

end OMA.S_mo_295654
