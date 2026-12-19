import Mathlib

/-!
# $L^2$-estimate for an elliptic equation

Source: https://mathoverflow.net/questions/244123
Credit: @bufoproover

Let $(M,g)$ be a compact smooth Riemannian manifold of dimension $n\ge 3$,
and set $N=2n/(n-2)$. The manifold is taken to be Hausdorff, second
countable, and without boundary; connectedness is not assumed. Fix smooth
real functions $R$ and $\tau$ on $M$, with $\tau>0$ pointwise and $R$ either
nonnegative everywhere or nonpositive everywhere. Fix $\epsilon>0$.

For each smooth real function $A$ with $\|A\|_{L^2}\ge\epsilon$, consider
positive $C^2$ functions $\phi$ satisfying, pointwise,
$$-\Delta_g\phi+R\phi+\tau^2\phi^{N-1}=A^2/\phi^{N+1}.$$
The powers of $\phi$ are real powers, and $\Delta_g$ has the
$\operatorname{div}_g\operatorname{grad}_g$ sign convention. The $L^2$ norms
use the Riemannian volume of $g$: in a chart with metric matrix $G$, the
density relative to Lebesgue measure is $\sqrt{\det G}$. The local formulas
use the standard coordinate basis indexed by `Fin n`, from zero to $n-1$.

Is there a finite constant, depending only on $(M,g)$, $R$, $\tau$, and
$\epsilon$, that bounds $\|A/\phi^N\|_{L^2}$ for every such $A$ and every
such solution $\phi$?
-/

namespace OMA.S_mo_244123

open MeasureTheory
open scoped Manifold ContDiff BigOperators Matrix

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

noncomputable def metricMatrix (p : M) (y : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  let c := chartAt (EuclideanSpace ℝ (Fin n)) p
  let F : EuclideanSpace ℝ (Fin n) → M := fun z => c.symm z
  let dF := mfderiv (𝓡 n) (𝓡 n) F y
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  Matrix.of fun i j => g.inner (F y) (dF (b i)) (dF (b j))

noncomputable def metricDensity (p : M) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (metricMatrix g p y).det

def IsRiemannianVolume [MeasurableSpace M] (μ : Measure M) : Prop :=
  ∀ p : M,
    let c := chartAt (EuclideanSpace ℝ (Fin n)) p
    Measure.map (fun x : M => c x) (μ.restrict c.source) =
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict c.target).withDensity
        (fun y => ENNReal.ofReal (metricDensity g p y))

noncomputable def laplaceBeltrami (f : M → ℝ) (p : M) : ℝ :=
  let c := chartAt (EuclideanSpace ℝ (Fin n)) p
  let y := c p
  let u : EuclideanSpace ℝ (Fin n) → ℝ := fun z => f (c.symm z)
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let G := metricMatrix g p
  let ρ := metricDensity g p
  (∑ i : Fin n, fderiv ℝ
    (fun z => ρ z * (∑ j : Fin n, ((G z)⁻¹) i j * fderiv ℝ u z (b j)))
    y (b i)) / ρ y

theorem main :
    ∀ [T2Space M] [SecondCountableTopology M] [CompactSpace M]
      [MeasurableSpace M] [BorelSpace M],
      3 ≤ n →
      ∀ μ : Measure M, IsRiemannianVolume g μ →
      ∀ R τ : M → ℝ,
        ContMDiff (𝓡 n) (𝓘(ℝ, ℝ)) ∞ R →
        ContMDiff (𝓡 n) (𝓘(ℝ, ℝ)) ∞ τ →
        (∀ x, 0 < τ x) →
        ((∀ x, 0 ≤ R x) ∨ (∀ x, R x ≤ 0)) →
        ∀ ε : ℝ, 0 < ε →
          let N : ℝ := 2 * (n : ℝ) / ((n : ℝ) - 2)
          ∃ C : ℝ, 0 ≤ C ∧
            ∀ A : M → ℝ,
              ContMDiff (𝓡 n) (𝓘(ℝ, ℝ)) ∞ A →
              ENNReal.ofReal ε ≤ eLpNorm A 2 μ →
              ∀ φ : M → ℝ,
                ContMDiff (𝓡 n) (𝓘(ℝ, ℝ)) 2 φ →
                (∀ x, 0 < φ x) →
                (∀ x, -laplaceBeltrami g φ x + R x * φ x +
                  (τ x) ^ 2 * Real.rpow (φ x) (N - 1) =
                  (A x) ^ 2 / Real.rpow (φ x) (N + 1)) →
                eLpNorm (fun x => A x / Real.rpow (φ x) N) 2 μ ≤ ENNReal.ofReal C := by
  sorry

end OMA.S_mo_244123
