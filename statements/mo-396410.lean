import Mathlib

/-!
# Optimal lower bound on the volume of balls under a Sobolev inequality

Source: https://mathoverflow.net/questions/396410 (Juon Li, 2021-06-29; CC BY-SA).
Credit: @Toolbloxindex

The question assumes that a complete non-compact Riemannian manifold of dimension at
least three satisfies the stated Sobolev inequality for every smooth compactly supported
real function with the optimal Euclidean constant in that dimension. It asks “Is it true that
$$
 \mathrm {Vol} (B(x,r) ) \, \geq \, \mathrm{V}(r)
$$
where $B(x,r)$, $x \in M$, is a ball of radius $r >0$ in $M$ and
$\mathrm{V}(r)$ is the volume of a ball of radius $r$ in $\mathbb{R}^n$?”

Conventions: The dimension is a natural number and the radius, functions, exponents and
Sobolev constant are real. The manifold is smooth, second countable and without boundary,
modeled on `EuclideanSpace ℝ (Fin n)`. Mathlib's `IsRiemannianManifold` ties the extended
metric to the smooth Riemannian metric on the tangent bundle. The extended metric allows
infinite distance between components and supplies completeness and the open balls.
The Borel volume measure has density given in each chart by the square root of the
determinant of the metric matrix in the coordinate basis. The squared gradient norm is
the squared dual norm of the manifold differential. The integrals are real Bochner
integrals and real powers use `Real.rpow`. The Euclidean benchmark is the volume of the
open ball centered at zero for Mathlib's Euclidean Lebesgue measure. The optimal
constant is the least real constant satisfying the Euclidean inequality.

Not stated here: nothing.
-/

namespace OMA.S_mo_396410

open MeasureTheory
open scoped Manifold ContDiff

section Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]

/-- The Borel volume measure of a smooth Riemannian metric, specified in each chart
by its density with respect to Euclidean Lebesgue measure. -/
def HasRiemannianVolume [MeasurableSpace M]
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (EuclideanSpace ℝ (Fin n)) (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) : M → Type))
    (dv : Measure M) : Prop :=
  ∀ x : M,
    let E := EuclideanSpace ℝ (Fin n)
    let e := chartAt E x
    Measure.map e (dv.restrict e.source) =
      ((volume : Measure E).restrict e.target).withDensity (fun y =>
        let coordinateVector (i : Fin n) :=
          mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (e.symm : E → M) e.target y
            (EuclideanSpace.single i 1)
        let metricMatrix : Matrix (Fin n) (Fin n) ℝ :=
          fun i j => g.inner (e.symm y) (coordinateVector i) (coordinateVector j)
        ENNReal.ofReal (Real.sqrt metricMatrix.det))

/-- The squared norm of the Riemannian gradient, given by the supremum of the
squared differential over the closed unit ball in the tangent space. -/
noncomputable def gradientNormSquared
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (EuclideanSpace ℝ (Fin n)) (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) : M → Type))
    (f : M → ℝ) (x : M) : ℝ :=
  sSup {a : ℝ | ∃ v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x,
    g.inner x v v ≤ 1 ∧
      a = (show ℝ from mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) f x v) ^ 2}

end Riemannian

/-- The Sobolev inequality at dimension `n` with constant `C`, for the given
test functions, volume measure and squared gradient norm. -/
def SobolevInequality {X : Type*} [MeasurableSpace X] (n : ℕ) (C : ℝ)
    (dv : Measure X) (test : (X → ℝ) → Prop) (gradientSquared : (X → ℝ) → X → ℝ) : Prop :=
  ∀ f : X → ℝ,
    (test f →
      Real.rpow (∫ x, Real.rpow |f x| (2 * (n : ℝ) / ((n : ℝ) - 2)) ∂dv)
        (((n : ℝ) - 2) / (n : ℝ)) ≤ C * ∫ x, gradientSquared f x ∂dv)

/-- The same Sobolev inequality on Euclidean space with its standard Lebesgue
measure and test functions that are smooth and compactly supported. -/
def EuclideanSobolevInequality (n : ℕ) (C : ℝ) : Prop :=
  SobolevInequality n C (volume : Measure (EuclideanSpace ℝ (Fin n)))
    (fun f => ContDiff ℝ ∞ f ∧ HasCompactSupport f)
    (fun f x => ‖fderiv ℝ f x‖ ^ 2)

theorem main :
    ∀ n : ℕ, (3 ≤ n →
      let E := EuclideanSpace ℝ (Fin n)
      let I := 𝓘(ℝ, E)
      ∀ (M : Type*) [EMetricSpace M] [SecondCountableTopology M] [ChartedSpace E M]
        [IsManifold I ∞ M] [CompleteSpace M] [NoncompactSpace M]
        [MeasurableSpace M] [BorelSpace M]
        (g : Bundle.ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type)),
        letI : Bundle.RiemannianBundle (TangentSpace I : M → Type) := ⟨g.toRiemannianMetric⟩
        (IsRiemannianManifold I M →
          ∀ dv : Measure M, (HasRiemannianVolume g dv →
            ∀ C : ℝ, (0 < C →
              IsLeast {c : ℝ | EuclideanSobolevInequality n c} C →
              SobolevInequality n C dv
                (fun f => ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ HasCompactSupport f)
                (gradientNormSquared g) →
              ∀ (x : M) (r : ℝ), (0 < r →
                volume (Metric.ball (0 : E) r) ≤ dv (Metric.eball x (ENNReal.ofReal r))))))) := by
  sorry

end OMA.S_mo_396410
