import Mathlib

/-!
# Local minimum from directional derivatives in the space of convex bodies

Source: https://mathoverflow.net/questions/86653 (Yoav Kallus, 25 January 2012).

For a three-dimensional convex body `K ⊂ ℝ³`, let `V(K)` be its Lebesgue volume,
`h_K(u) = sup_{x ∈ K} ⟪x, u⟫` its support function, and for a Borel probability measure `μ` on
`S² ⊂ ℝ³` with center of mass `∫_{S²} u dμ(u) = 0`, define

  `f₁(K) = V(K)^(1/3)`,
  `f_ϑ(K) = ∫_{S²} h_K(ϑ(u)) dμ(u)` for `ϑ ∈ SO(3)`,
  `f₂(K) = inf_{ϑ ∈ SO(3)} f_ϑ(K)`,
  `f(K) = f₁(K) / f₂(K)`.

Assuming that the projection of `μ` onto the space of degree-`n` spherical harmonics on `S²` is
nonzero for every `n ≥ 2` (equivalently, for each `n ≥ 2` there is a homogeneous harmonic
polynomial `p` of degree `n` in three variables with `∫_{S²} p(u) dμ(u) ≠ 0`), Kallus shows that
along every Minkowski segment `K_α = (1 - α) B + α K` (for `K` not homothetic to the unit ball
`B`), `α ↦ f(K_α)` has positive right derivative at `α = 0`, and asks whether `B` must therefore
be a local minimum of `f` in the Hausdorff metric on three-dimensional convex bodies.

`theorem main` states the affirmative answer: for every such probability measure `μ`, there exists
`ε > 0` such that `f(B) ≤ f(K)` for every three-dimensional convex body `K` within Hausdorff
distance `< ε` of `B`.
-/

namespace OMA.S_mo_86653

open MeasureTheory WithLp
open scoped RealInnerProductSpace

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere `S² ⊂ ℝ³`. -/
abbrev S2 : Type := Metric.sphere (0 : E3) 1

/-- The closed unit ball `B ⊂ ℝ³`. -/
def unitBall : Set E3 := Metric.closedBall (0 : E3) 1

/-- A three-dimensional convex body is a compact convex subset of `ℝ³` with nonempty interior. -/
def IsConvexBody (K : Set E3) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

/-- The support function `h_K(u) = sup_{x ∈ K} ⟪x, u⟫` of a subset `K ⊆ ℝ³`. -/
noncomputable def supportFun (K : Set E3) (u : E3) : ℝ :=
  sSup ((fun x : E3 => ⟪x, u⟫) '' K)

/-- Action of a rotation `ϑ ∈ SO(3)` on a vector `u ∈ ℝ³`. -/
def rotVec (ϑ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u : E3) : E3 :=
  toLp 2 (ϑ.1.mulVec (ofLp u))

/-- The cube-root volume functional `f₁(K) = V(K)^(1/3)`. -/
noncomputable def f1 (K : Set E3) : ℝ :=
  (volume K).toReal ^ ((1 : ℝ) / 3)

/-- The rotated linear functional `f_ϑ(K) = ∫_{S²} h_K(ϑ(u)) dμ(u)`. -/
noncomputable def fTheta (μ : Measure S2) (ϑ : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (K : Set E3) : ℝ :=
  ∫ u : S2, supportFun K (rotVec ϑ u.1) ∂μ

/-- The generalized width `f₂(K) = inf_{ϑ ∈ SO(3)} f_ϑ(K)`. -/
noncomputable def f2 (μ : Measure S2) (K : Set E3) : ℝ :=
  ⨅ ϑ : Matrix.specialOrthogonalGroup (Fin 3) ℝ, fTheta μ ϑ K

/-- The homothety-invariant ratio `f(K) = f₁(K) / f₂(K)`. -/
noncomputable def objective (μ : Measure S2) (K : Set E3) : ℝ :=
  f1 K / f2 μ K

/-- A homogeneous harmonic polynomial of degree `n` in three variables. -/
def IsHarmonicHomogeneousPoly (n : ℕ) (p : MvPolynomial (Fin 3) ℝ) : Prop :=
  p.IsHomogeneous n ∧ ∑ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i p) = 0

theorem main :
    ∀ (μ : Measure S2),
      IsProbabilityMeasure μ →
      (∫ u : S2, (u : E3) ∂μ) = 0 →
      (∀ n : ℕ, 2 ≤ n →
        ∃ p : MvPolynomial (Fin 3) ℝ,
          IsHarmonicHomogeneousPoly n p ∧
          (∫ u : S2, MvPolynomial.eval (ofLp (u : E3)) p ∂μ) ≠ 0) →
      ∃ ε : ℝ, 0 < ε ∧
        ∀ K : Set E3, IsConvexBody K →
          Metric.hausdorffDist K unitBall < ε →
          objective μ unitBall ≤ objective μ K := by
  sorry

end OMA.S_mo_86653
