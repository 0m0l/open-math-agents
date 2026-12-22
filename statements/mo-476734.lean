import Mathlib

namespace OMA.S_mo_476734

open Filter MeasureTheory
open scoped BigOperators ENNReal

abbrev Space := EuclideanSpace ℝ (Fin 3)

abbrev FaceSpace := EuclideanSpace ℝ (Fin 2)

noncomputable def cubeCenter : Space :=
  WithLp.toLp 2 (fun _ => 1 / 2)

def pore (r : ℝ) : Set Space :=
  {x | ∀ i, 0 < x i ∧ x i < 1} \ Metric.closedBall cubeCenter r

noncomputable def poreVolume (r : ℝ) : Measure Space :=
  volume.restrict (pore r)

def faceEmbedding (i : Fin 3) (a : ℝ) (y : FaceSpace) : Space :=
  WithLp.toLp 2 (i.insertNth (α := fun _ => ℝ) a (fun j => y j))

noncomputable def faceArea (i : Fin 3) (a : ℝ) : Measure Space :=
  Measure.map (faceEmbedding i a) (volume.restrict {y | ∀ j, 0 ≤ y j ∧ y j ≤ 1})

noncomputable def poreBoundaryArea (r : ℝ) : Measure Space :=
  (∑ i : Fin 3, (faceArea i 0 + faceArea i 1)) +
    ENNReal.ofReal (r ^ 2) •
      Measure.map (fun x : Metric.sphere (0 : Space) 1 => cubeCenter + r • (x : Space))
        (volume : Measure Space).toSphere

/-- A representative of an H¹ function together with its weak gradient and boundary trace.
The three representatives are the respective L² limits of continuously differentiable
ambient functions, their gradients, and their boundary restrictions. -/
structure PoreSobolev (r : ℝ) where
  value : Space → ℝ
  weakGradient : Space → Space
  trace : Space → ℝ
  value_memLp : MemLp value 2 (poreVolume r)
  gradient_memLp : MemLp weakGradient 2 (poreVolume r)
  trace_memLp : MemLp trace 2 (poreBoundaryArea r)
  approximation :
    ∃ f : ℕ → Space → ℝ,
      (∀ k, ContDiff ℝ 1 (f k)) ∧
      Tendsto (fun k => eLpNorm (f k - value) 2 (poreVolume r)) atTop (nhds 0) ∧
      Tendsto (fun k => eLpNorm (gradient (f k) - weakGradient) 2 (poreVolume r))
        atTop (nhds 0) ∧
      Tendsto (fun k => eLpNorm (f k - trace) 2 (poreBoundaryArea r)) atTop (nhds 0)

/--
https://mathoverflow.net/questions/476734, asked by Arghya kundu.

The sharp trace estimate displayed first in the question holds on the pore left by removing a
spherical solid from a three-dimensional unit cube. For each such pore a positive constant A
works for every H¹ function, with q = 4 and the displayed coefficient S = 1 / sqrt π from
σ₃ = 4π, the area of the Euclidean unit sphere.

The second question describes a three-dimensional unit cube and a spherical solid in its
middle. We use the Euclidean metric, coordinates in [0,1]³, and the midpoint as the center.
The solid is a closed ball of positive radius. The sentence saying the solid does not touch
the cube boundary gives r < 1/2. The pore is represented by its open interior for volume
integration. The displayed induced boundary volume means area on all six faces and on the
inner sphere, scaled by r² from unit sphere area. Edges and vertices have surface area zero.

The displayed quantifier over H¹ uses the L² approximation description of Sobolev functions
and their traces on this Lipschitz domain. Functions, weak gradients, and traces are represented
on ambient space and identified by the relevant measures. Extended nonnegative integrals
express the same estimate and force finiteness of the fourth-power integral.

Numerical controls on the centered pore with r = 1/4 and A = 1 used the C¹ functions
uₜ(x) = ∏ᵢ max(1 - xᵢ/t, 0)². The boundary fourth-power integral is 3t²/81,
the gradient energy is 4t/25, and the boundary square integral is 3t²/25.
At t = 1/8 the two sides are approximately 0.0240563 and 0.0131588, respectively.
At t = 1/16 they are approximately 0.0120281 and 0.00611065. The first two terms
scale linearly in t and the boundary correction is quadratic, so a sufficiently small
corner support tests any fixed A.

Not stated here: the request for an explicit form of A gives no candidate formula.
Applicability of the relaxed S + ε estimate is a separate inequality.
-/
theorem main :
    ∀ r : ℝ, 0 < r → r < 1 / 2 →
      ∃ A : ℝ, 0 < A ∧ ∀ u : PoreSobolev r,
        (∫⁻ x, ENNReal.ofReal (|u.trace x| ^ 4) ∂poreBoundaryArea r) ^ (1 / 2 : ℝ)
          ≤ ENNReal.ofReal (1 / Real.sqrt Real.pi) *
              (∫⁻ x, ENNReal.ofReal (‖u.weakGradient x‖ ^ 2) ∂poreVolume r) +
            ENNReal.ofReal A *
              (∫⁻ x, ENNReal.ofReal ((u.trace x) ^ 2) ∂poreBoundaryArea r) := by
  sorry

end OMA.S_mo_476734
