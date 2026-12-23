import Mathlib

/-!
# Units of the ring of functions regular away from a point on a compact Riemann surface
Source: https://mathoverflow.net/questions/266673
The asker takes a smooth complex projective curve `X` and a point `p`, lets `A_X = H^0(X - p, O_X)`
(functions holomorphic on `X - p` that are algebraic, i.e. meromorphic at `p`) and asks whether the
only units of `A_X` are the nonvanishing constants.
By GAGA a smooth projective curve is the same as a compact connected Riemann surface. We model `X`
as a compact connected complex one-dimensional manifold (in the sense of Mathlib), with the chart at
`p` given by `extChartAt`. A unit of `A_X` is a pair `f, g` of such functions with `f * g = 1` on
`X - p`. The claim: `f` is constant on `X - p`. (This holds for every genus, in particular for
genus at least 2.)
-/

namespace OMA.S_mo_266673

open scoped Manifold ContDiff

theorem main : ∀ {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] (p : X) (f g : X → ℂ),
    (∀ x, x ≠ p → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) →
    (∀ x, x ≠ p → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g x) →
    MeromorphicAt (f ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) →
    MeromorphicAt (g ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) →
    (∀ x, x ≠ p → f x * g x = 1) →
    ∃ c : ℂ, ∀ x, x ≠ p → f x = c := by
  sorry

end OMA.S_mo_266673
