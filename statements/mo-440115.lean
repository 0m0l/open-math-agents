import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Conformal normalization of the mean curvatures of small geodesic spheres

Source: https://mathoverflow.net/questions/440115/conformal-changes-of-metric-and-normal-coordinates
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

Distance is the length distance of the conformally rescaled metric.
On small punctured distance balls about an interior point, the distance
is smooth with unit gradient and its Laplacian is the trace of the
outward mean curvature of a level set.
-/

namespace OMA.S_mo_440115

open Bundle Manifold
open scoped BigOperators ContDiff ENNReal Manifold

universe u

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

section

variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

abbrev SmoothMetric :=
  ContMDiffRiemannianMetric (𝓡∂ n) ∞ (E n) (TangentSpace (𝓡∂ n) (M := M))

def radialDistance (g : SmoothMetric (n := n) (M := M)) (p x : M) : ℝ≥0∞ :=
  letI : RiemannianBundle (TangentSpace (𝓡∂ n) (M := M)) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (E n) (TangentSpace (𝓡∂ n) (M := M)) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  riemannianEDist (𝓡∂ n) p x

def chartCoefficients (g : SmoothMetric (n := n) (M := M)) (x : M) :
    E n → Matrix (Fin n) (Fin n) ℝ :=
  fun z i j =>
    let c := extChartAt (𝓡∂ n) x
    let D := mfderivWithin (𝓡 n) (𝓡∂ n) c.symm (Set.range (𝓡∂ n)) z
    g.inner (c.symm z) (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1))

def coordDeriv (i : Fin n) (f : E n → ℝ) (z : E n) : ℝ :=
  fderivWithin ℝ f (Set.range (𝓡∂ n)) z (EuclideanSpace.single i 1)

def normSqGradient (g : SmoothMetric (n := n) (M := M)) (f : M → ℝ) (x : M) : ℝ :=
  let c := extChartAt (𝓡∂ n) x
  let z := c x
  let G := chartCoefficients g x
  let df := fun i => coordDeriv i (fun y => f (c.symm y)) z
  ∑ i : Fin n, ∑ j : Fin n, ((G z)⁻¹) i j * df i * df j

def laplacian (g : SmoothMetric (n := n) (M := M)) (f : M → ℝ) (x : M) : ℝ :=
  let c := extChartAt (𝓡∂ n) x
  let z := c x
  let G := chartCoefficients g x
  let volumeDensity := fun y => Real.sqrt (G y).det
  (∑ i : Fin n, coordDeriv i (fun y =>
    volumeDensity y * ∑ j : Fin n, ((G y)⁻¹) i j *
      coordDeriv j (fun w => f (c.symm w)) y) z) / volumeDensity z

end

theorem main :
    ∀ (n : ℕ) [NeZero n], 2 ≤ n →
    ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
      (g : SmoothMetric (n := n) (M := M)) (p : M),
      p ∈ (𝓡∂ n).interior M →
      ∃ (c : M → ℝ) (g' : SmoothMetric (n := n) (M := M)) (δ : ℝ),
        0 < δ ∧ ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ c ∧ (∀ x, 0 < c x) ∧
        (∀ x : M, ∀ a b : TangentSpace (𝓡∂ n) x, g'.inner x a b = c x * g.inner x a b) ∧
        ∀ x : M, 0 < radialDistance g' p x → radialDistance g' p x < ENNReal.ofReal δ →
          let r := fun y => (radialDistance g' p y).toReal
          x ∈ (𝓡∂ n).interior M ∧ ContMDiffAt (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ r x ∧
          normSqGradient g' r x = 1 ∧ laplacian g' r x = ((n : ℝ) - 1) / r x := by
  sorry

end

end OMA.S_mo_440115
