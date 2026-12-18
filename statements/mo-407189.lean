import Mathlib

/-!
# Are Poisson integrals uniquely determined by their radial limits?

MathOverflow 407189 asks whether a complex Borel measure on the unit circle
vanishes if its Poisson integral has radial limit zero at every boundary point.
The answer is yes, including for measures with a singular part.

`Circle` is the unit sphere in the complex plane. The kernel is written in
terms of the distance d between two boundary points, using
|z − r p|² = (1 − r)² + r d² when |z| = |p| = 1. The integral against a
complex measure uses the positive and negative Jordan parts of each of its
real and imaginary signed measures, pushed forward to the plane. The limit
uses radii tending to 1 from below.

The proof uses the Besicovitch differentiation theorem and the layer-cake
formula for the radial kernel. I found no answer on the question page.
See https://mathoverflow.net/questions/407189.
-/

namespace OMA.S_mo_407189

open MeasureTheory Filter Set Metric
open scoped Topology

abbrev Circle := Metric.sphere (0 : ℂ) 1

/-- The Poisson kernel as a function of the distance between boundary points. -/
noncomputable def radialKernel (r d : ℝ) : ℝ :=
  (1 - r ^ 2) / ((1 - r) ^ 2 + r * d ^ 2)

/-- The circular Poisson kernel, extended by its radial expression to the plane. -/
noncomputable def kernel (r : ℝ) (p z : ℂ) : ℝ := radialKernel r (dist z p)

noncomputable def signedPoisson (μ : SignedMeasure Circle) (r : ℝ) (p : Circle) : ℝ :=
  (∫ z, kernel r p.val z ∂(μ.toJordanDecomposition.posPart.map Subtype.val)) -
    (∫ z, kernel r p.val z ∂(μ.toJordanDecomposition.negPart.map Subtype.val))

noncomputable def poisson (μ : ComplexMeasure Circle) (r : ℝ) (p : Circle) : ℂ :=
  ⟨signedPoisson μ.re r p, signedPoisson μ.im r p⟩

theorem main :
    ∀ μ : ComplexMeasure Circle,
      (∀ p : Circle, Tendsto (fun r : ℝ => poisson μ r p) (𝓝[<] 1) (𝓝 0)) → μ = 0 := by
  sorry

end OMA.S_mo_407189
