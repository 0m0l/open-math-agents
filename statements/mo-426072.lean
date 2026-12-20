import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Short-time isometric embeddability of normalized Ricci flow on a two-sphere

Source: https://mathoverflow.net/questions/426072/metric-under-ricci-flow-on-a-2-sphere-can-be-realized-by-embedding
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

The standard smooth two-sphere parametrizes the initial embedded sphere.
The flow is area preserving. Its average Gaussian curvature is
`4 * π / A₀` by Gauss–Bonnet, where `A₀` is the area induced by the initial
embedding. Thus the equation in any chart is
`∂ₜ g = 2 * (4 * π / A₀ - K_g) * g` (Chow, The Ricci flow on the
2-sphere, Journal of Differential Geometry 33).
The initial embedding is arbitrary, which includes the convex case.
The output family is smooth jointly in time and position, including at
time zero, and each slice embeds the corresponding metric into Euclidean
three-space.
-/

namespace OMA.S_mo_426072

open Bundle Manifold MeasureTheory Set
open scoped BigOperators ContDiff Manifold

noncomputable section

abbrev Coordinates := EuclideanSpace ℝ (Fin 2)
abbrev Ambient := EuclideanSpace ℝ (Fin 3)
abbrev Sphere := Metric.sphere (0 : Ambient) 1

local instance : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp [Ambient]⟩

abbrev SmoothMetric :=
  ContMDiffRiemannianMetric (𝓡 2) ∞ Coordinates (fun x : Sphere => TangentSpace (𝓡 2) x)

abbrev Coefficients := Coordinates → Matrix (Fin 2) (Fin 2) ℝ

def chartMetric (g : SmoothMetric) (p : Sphere) : Coefficients :=
  fun z =>
    let inv := (chartAt Coordinates p).symm
    let D := mfderiv (𝓡 2) (𝓡 2) inv z
    fun i j => g.inner (inv z) (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1))

def coordinateDerivative (i : Fin 2) (f : Coordinates → ℝ) (z : Coordinates) : ℝ :=
  fderiv ℝ f z (EuclideanSpace.single i 1)

def christoffel (G : Coefficients) (z : Coordinates) (a i j : Fin 2) : ℝ :=
  (1 / 2 : ℝ) * ∑ b, ((G z)⁻¹) a b *
    (coordinateDerivative i (fun y => G y j b) z +
      coordinateDerivative j (fun y => G y i b) z -
      coordinateDerivative b (fun y => G y i j) z)

/-- Component `a` of `R(∂ᵢ, ∂ⱼ) ∂ₖ`. -/
def curvature (G : Coefficients) (z : Coordinates) (a i j k : Fin 2) : ℝ :=
  coordinateDerivative i (fun y => christoffel G y a j k) z -
    coordinateDerivative j (fun y => christoffel G y a i k) z +
    ∑ b, (christoffel G z a i b * christoffel G z b j k -
      christoffel G z a j b * christoffel G z b i k)

def gaussianCurvature (G : Coefficients) (z : Coordinates) : ℝ :=
  (∑ a, G z a 0 * curvature G z a 0 1 1) / (G z).det

def IsIsometricEmbedding (g : SmoothMetric) (e : Sphere → Ambient) : Prop :=
  IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e ∧
    ∀ (p : Sphere) (v w : TangentSpace (𝓡 2) p),
      let D := mfderiv (𝓡 2) (𝓡 3) e p
      g.inner p v w = @inner ℝ Ambient inferInstance (D v) (D w)

def surfaceArea (e : Sphere → Ambient) : ℝ :=
  (Measure.euclideanHausdorffMeasure 2 (range e)).toReal

def IsNormalizedRicciFlow (T A₀ : ℝ) (g : ℝ → SmoothMetric) : Prop :=
  (∀ (p : Sphere) (i j : Fin 2),
    ContDiffOn ℝ ∞ (fun tz : ℝ × Coordinates => chartMetric (g tz.1) p tz.2 i j)
      (Ico 0 T ×ˢ (chartAt Coordinates p).target)) ∧
  ∀ (t : ℝ), t ∈ Ioo 0 T →
    ∀ (p : Sphere) (z : Coordinates), z ∈ (chartAt Coordinates p).target →
      ∀ i j : Fin 2,
        deriv (fun s => chartMetric (g s) p z i j) t =
          2 * (4 * Real.pi / A₀ - gaussianCurvature (chartMetric (g t) p) z) *
            chartMetric (g t) p z i j

theorem main :
    ∀ (T : ℝ), 0 < T → ∀ (e : Sphere → Ambient) (g : ℝ → SmoothMetric),
      IsIsometricEmbedding (g 0) e → IsNormalizedRicciFlow T (surfaceArea e) g →
      ∃ (ε : ℝ) (φ : ℝ × Sphere → Ambient), 0 < ε ∧ ε ≤ T ∧
        ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 3) ∞ φ (Ico 0 ε ×ˢ univ) ∧
        ∀ t ∈ Ico (0 : ℝ) ε, IsIsometricEmbedding (g t) (fun x => φ (t, x)) := by
  sorry

end

end OMA.S_mo_426072
