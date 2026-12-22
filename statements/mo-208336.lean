import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# The mixed Hessian and the Morse index

Source: https://mathoverflow.net/questions/208336

Scope: the explicitly posed second question. At a critical point, using the two metrics to raise
and lower an index recovers the Hessian and its negative subspaces. A smooth plane example with two
constant metrics shows that taking the negative directions of the mixed quadratic form can return
a wrong index even at a strict Morse minimum.
-/

open Bundle
open scoped Manifold

noncomputable section

namespace OMA.S_mo_208336

universe u v w

section Manifold

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

def IsMetricGradient
    (g' : RiemannianMetric (fun q : M ↦ TangentSpace I q))
    (f : M → ℝ) (X : (q : M) → TangentSpace I q) : Prop :=
  ∀ q (y : TangentSpace I q), g'.inner q (X q) y = mvfderiv I f q y

/-- Metric compatibility for an explicit metric, without changing the fiber instances. -/
def PreservesMetric (g' : RiemannianMetric (fun q : M ↦ TangentSpace I q))
    (c' : CovariantDerivative I E (fun q : M ↦ TangentSpace I q)) : Prop :=
  ∀ (p : M) (X Y : (q : M) → TangentSpace I q) (z : TangentSpace I p),
    MDiffAt (T% X) p → MDiffAt (T% Y) p →
    mvfderiv I (fun q ↦ g'.inner q (X q) (Y q)) p z =
      g'.inner p (c' X p z) (Y p) + g'.inner p (X p) (c' Y p z)

def mixedForm (g : RiemannianMetric (fun q : M ↦ TangentSpace I q))
    (c : CovariantDerivative I E (fun q : M ↦ TangentSpace I q))
    (X : (q : M) → TangentSpace I q) (p : M) (y z : TangentSpace I p) : ℝ :=
  g.inner p (c X p z) y

def secondVariation (f : M → ℝ) (p : M)
    (Y : (q : M) → TangentSpace I q) (z : TangentSpace I p) : ℝ :=
  mvfderiv I (fun q ↦ mvfderiv I f q (Y q)) p z

def hessian (f : M → ℝ) (p : M) (y z : TangentSpace I p) : ℝ :=
  secondVariation f p (FiberBundle.extend E y) z

def negativeDimensions {V : Type*} [AddCommGroup V] [Module ℝ V]
    (q : V → V → ℝ) : Set ℕ :=
  {n | ∃ W : Submodule ℝ V, Module.finrank ℝ W = n ∧
    ∀ v ∈ W, v ≠ 0 → q v v < 0}

end Manifold

def IndexRecovery : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    (g g' : RiemannianMetric (fun q : M ↦ TangentSpace I q))
    (c c' : CovariantDerivative I E (fun q : M ↦ TangentSpace I q)),
    PreservesMetric g' c' →
    ∀ (f : M → ℝ) (X : (q : M) → TangentSpace I q), IsMetricGradient g' f X →
    ∀ (p : M), mvfderiv I f p = 0 → MDiffAt (T% X) p →
    ∃! L : TangentSpace I p →L[ℝ] TangentSpace I p,
      (∀ y z, g.inner p (L z) y = mixedForm g c X p y z) ∧
      (∀ (Y : (q : M) → TangentSpace I q) (z : TangentSpace I p), MDiffAt (T% Y) p →
        g'.inner p (L z) (Y p) = secondVariation f p Y z) ∧
      (fun y z ↦ g'.inner p (L z) y) = hessian (I := I) f p ∧
      negativeDimensions (fun y z ↦ g'.inner p (L z) y) =
        negativeDimensions (hessian (I := I) f p)

abbrev Plane := ℝ × ℝ
abbrev Model := 𝓘(ℝ, Plane)
abbrev Fiber (x : Plane) := TangentSpace Model x

def Counterexample : Prop :=
  ∃ (g g' : ContMDiffRiemannianMetric Model 1 Plane Fiber)
    (c : CovariantDerivative Model Plane Fiber) (f : Plane → ℝ) (X : (p : Plane) → Fiber p)
    (p : Plane) (y : Fiber p),
    ContDiff ℝ 2 f ∧ c.torsion = 0 ∧
    PreservesMetric g.toRiemannianMetric c ∧ PreservesMetric g'.toRiemannianMetric c ∧
    IsMetricGradient g'.toRiemannianMetric f X ∧ mvfderiv Model f p = 0 ∧
    (∀ q : Plane, q ≠ p → f p < f q) ∧
    (∀ q : Plane, mvfderiv Model f q = 0 → q = p) ∧
    (∀ v : Fiber p, v ≠ 0 → 0 < hessian (I := Model) f p v v) ∧
    mixedForm g.toRiemannianMetric c X p y y < 0

theorem main : IndexRecovery.{u, v, w} ∧ Counterexample := by
  sorry

end OMA.S_mo_208336
