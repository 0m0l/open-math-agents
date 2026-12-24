import Mathlib

/-!
# The Legendre transform along the derivative of a convex function of subquadratic growth

Source: https://arxiv.org/abs/2101.08249, Lemma 26 (Joe Neeman, Charles Radin and Lorenzo Sadun,
"Moderate deviations in cycle count")

Let f : ℝ → ℝ be convex and differentiable with f(x) / x² → 0 as x → +∞. Then the Legendre
transform f* of f satisfies f*(f'(x)) / x² → 0 as x → +∞.

Modelling notes. As in Definition 8 of the paper, the Legendre transform of f : ℝ → ℝ is the
function f* : ℝ → ℝ ∪ {+∞} given by f*(y) = sup over real x of (x y - f(x)); here it takes values
in the extended reals `EReal`, so that no junk value is used when the supremum is infinite. The
quotient in the conclusion is the quotient of extended reals by the real number x², and the limit is
taken in the extended reals. Only this auxiliary lemma of the paper is formalized, not its main
theorems on moderate deviations.
-/

namespace OMA.S_arxiv_2101_08249

open Filter Topology

/-- The Legendre transform of `f : ℝ → ℝ`, with values in the extended reals:
`f*(y) = sup_z (z * y - f z)`. -/
noncomputable def legendre (f : ℝ → ℝ) (y : ℝ) : EReal :=
  ⨆ z : ℝ, ((z * y - f z : ℝ) : EReal)

theorem main : ∀ f : ℝ → ℝ, ConvexOn ℝ Set.univ f → Differentiable ℝ f →
    Tendsto (fun x : ℝ => f x / x ^ 2) atTop (𝓝 0) →
    Tendsto (fun x : ℝ => legendre f (deriv f x) / ((x ^ 2 : ℝ) : EReal)) atTop (𝓝 0) := by
  sorry

end OMA.S_arxiv_2101_08249
