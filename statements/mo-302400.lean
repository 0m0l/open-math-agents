import Mathlib

/-!
# Local existence of non-trivial solutions to first-order linear elliptic system of PDE

Source: https://mathoverflow.net/questions/302400
Credit: @bufoproover

In orthogonal surface coordinates `(u, v)`, write the first fundamental form as
`E du² + G dv²`. Let `E` and `G` be strictly positive real-valued `C¹` functions
on an open coordinate domain `Ω`, and let `a` be any point of `Ω`. The question
is whether the system for a complex integrating factor `p + i q` of
`√E du + i √G dv` has a local real-valued `C¹` solution pair `p, q`:
* `∂v(p √E) = -∂u(q √G)`,
* `∂v(q √E) = ∂u(p √G)`.

Both equations must hold at every point of an open Euclidean ball of positive
radius centered at `a` and contained in `Ω`. The pair must not be `(0, 0)` at
`a`; no boundary data are prescribed. Coordinates `u` and `v` have indices `0`
and `1`, respectively, and the partial derivatives are Fréchet derivatives
applied to the corresponding coordinate vectors. Functions are represented by
total maps, with no conditions imposed outside their respective domains.
-/

namespace OMA.S_mo_302400

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem main :
    ∀ (Ω : Set Plane) (a : Plane) (E G : Plane → ℝ),
      IsOpen Ω → a ∈ Ω →
      ContDiffOn ℝ 1 E Ω → ContDiffOn ℝ 1 G Ω →
      (∀ z ∈ Ω, 0 < E z ∧ 0 < G z) →
      ∃ (r : ℝ) (p q : Plane → ℝ),
        0 < r ∧ Metric.ball a r ⊆ Ω ∧
        ContDiffOn ℝ 1 p (Metric.ball a r) ∧
        ContDiffOn ℝ 1 q (Metric.ball a r) ∧
        (p a ≠ 0 ∨ q a ≠ 0) ∧
        ∀ z ∈ Metric.ball a r,
          let eu : Plane := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
          let ev : Plane := WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)
          fderiv ℝ (fun w => p w * Real.sqrt (E w)) z ev =
            -(fderiv ℝ (fun w => q w * Real.sqrt (G w)) z eu) ∧
          fderiv ℝ (fun w => q w * Real.sqrt (E w)) z ev =
            fderiv ℝ (fun w => p w * Real.sqrt (G w)) z eu := by
  sorry

end OMA.S_mo_302400
