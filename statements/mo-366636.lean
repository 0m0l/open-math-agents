import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# Complete Kähler extensions of a metric on the complex plane of dimension two

Source: https://mathoverflow.net/questions/366636/completion-compactification-of-a-k%C3%A4hler-metric-on-mathbb-c2
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

The two-form associated to a Hermitian metric with potential Φ is
(i/2) ∂∂̄Φ. The real metric is therefore the real part of the mixed
complex Hessian on one vector and the conjugate of another. A complete
extension contains the given complex manifold as a dense open subset.
-/

namespace OMA.S_mo_366636

open Bundle Manifold
open scoped BigOperators ContDiff Manifold

universe u

noncomputable section

abbrev Coordinates := EuclideanSpace ℂ (Fin 2)
abbrev realModel := modelWithCornersSelf ℝ Coordinates
abbrev complexModel := modelWithCornersSelf ℂ Coordinates

def holomorphicDerivative (i : Fin 2) (f : Coordinates → ℂ) (z : Coordinates) : ℂ :=
  let D := fderiv ℝ f z
  (D (EuclideanSpace.single i 1) - Complex.I * D (EuclideanSpace.single i Complex.I)) / 2

def antiholomorphicDerivative (i : Fin 2) (f : Coordinates → ℂ) (z : Coordinates) : ℂ :=
  let D := fderiv ℝ f z
  (D (EuclideanSpace.single i 1) + Complex.I * D (EuclideanSpace.single i Complex.I)) / 2

def potential (μ : ℝ) (x : Coordinates) : ℝ :=
  Real.log (Real.rpow (1 + ‖x 0‖ ^ 2) μ + ‖x 1‖ ^ 2)

def potentialMetric (μ : ℝ) (x a b : Coordinates) : ℝ :=
  (∑ i : Fin 2, ∑ j : Fin 2,
    holomorphicDerivative i (antiholomorphicDerivative j (fun z => (potential μ z : ℂ))) x *
      a i * star (b j)).re

section

variable {M : Type u} [TopologicalSpace M] [T3Space M]
  [ChartedSpace Coordinates M] [IsManifold realModel ∞ M]

abbrev SmoothMetric :=
  ContMDiffRiemannianMetric realModel ∞ Coordinates (TangentSpace realModel (M := M))

def IsComplete (g : SmoothMetric (M := M)) : Prop :=
  letI : RiemannianBundle (TangentSpace realModel (M := M)) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Coordinates (TangentSpace realModel (M := M)) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric realModel M
  CompleteSpace M

def metricInChart (g : SmoothMetric (M := M)) (p : M) (z a b : Coordinates) : ℝ :=
  let inv := (chartAt Coordinates p).symm
  let D := mfderiv realModel realModel inv z
  g.inner (inv z) (D a) (D b)

def kahlerForm (g : SmoothMetric (M := M)) (p : M) (z a b : Coordinates) : ℝ :=
  metricInChart g p z (Complex.I • a) b

def IsKahler (g : SmoothMetric (M := M)) : Prop :=
  ∀ (p : M) (z : Coordinates), z ∈ (chartAt Coordinates p).target → ∀ a b c : Coordinates,
    metricInChart g p z (Complex.I • a) (Complex.I • b) = metricInChart g p z a b ∧
    fderiv ℝ (fun t => kahlerForm g p t b c) z a +
      fderiv ℝ (fun t => kahlerForm g p t c a) z b +
      fderiv ℝ (fun t => kahlerForm g p t a b) z c = 0

end

def AdmitsCompleteExtension (μ : ℝ) : Prop :=
  ∃ (M : Type u) (_ : TopologicalSpace M) (_ : T3Space M) (_ : SecondCountableTopology M)
    (_ : ChartedSpace Coordinates M) (_ : IsManifold realModel ∞ M)
    (_ : IsManifold complexModel ω M)
    (g : SmoothMetric (M := M)) (e : Coordinates → M),
    IsKahler g ∧ IsComplete g ∧
    IsSmoothEmbedding complexModel complexModel ω e ∧
    IsOpen (Set.range e) ∧ DenseRange e ∧
    ∀ z a b : Coordinates, let D := mfderiv realModel realModel e z
      g.inner (e z) (D a) (D b) = potentialMetric μ z a b

theorem main : ∀ μ : ℝ, 0 < μ → (AdmitsCompleteExtension.{u} μ ↔ μ = 1) := by
  sorry

end

end OMA.S_mo_366636
