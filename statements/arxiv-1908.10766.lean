import Mathlib

/-!
# The radial map r ↦ √(r² - ε) preserves area outside the ball of radius √ε

Source: https://arxiv.org/abs/1908.10766 (Jack Hirsch, Kevin Li, Jackson Petty, Christopher Xue,
The Optimal Double Bubble for Density r^p, Lemma 6.3)

> Consider an open set U in the plane with area density 1 such that U is outside some ball
> B(0, √ε). Let φ_ε(r) := √(r² - ε). The polar map Φ_ε : (r, θ) ↦ (φ_ε(r), θ) preserves the
> area of U.

What is stated: exactly the lemma, for every ε > 0: if U is an open subset of the Euclidean
plane disjoint from the open ball of radius √ε centred at the origin, then the image of U under
Φ_ε has the same Lebesgue measure (area) as U.

Conventions: the plane with area density 1 is `EuclideanSpace ℝ (Fin 2)` with its Lebesgue
measure `MeasureTheory.volume`. "U is outside the ball B(0, √ε)" is
`Disjoint U (Metric.ball 0 (Real.sqrt ε))`. The polar map is written in Cartesian form:
`Φ ε x = (√(‖x‖² - ε) / ‖x‖) • x` sends the point with polar coordinates (r, θ), r = ‖x‖, to
the point on the same ray from the origin at distance √(r² - ε), i.e. to the point with polar
coordinates (φ_ε(r), θ). (At points with ‖x‖² < ε, where Lean's `Real.sqrt` returns 0, the
formula has no meaning in the paper, but such points never lie in U.) "Preserves the area of U"
is `volume (Φ ε '' U) = volume U`.
-/

namespace OMA.S_arxiv_1908_10766

/-- The polar map (r, θ) ↦ (√(r² - ε), θ) of the paper, in Cartesian form. -/
noncomputable def Φ (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (Real.sqrt (‖x‖ ^ 2 - ε) / ‖x‖) • x

theorem main : ∀ (ε : ℝ) (U : Set (EuclideanSpace ℝ (Fin 2))), 0 < ε → IsOpen U →
    Disjoint U (Metric.ball 0 (Real.sqrt ε)) →
      MeasureTheory.volume (Φ ε '' U) = MeasureTheory.volume U := by
  sorry

end OMA.S_arxiv_1908_10766
