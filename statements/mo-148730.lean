import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Sectional curvature of compact negative self-dual Einstein four-manifolds

Source: https://mathoverflow.net/questions/148730/compact-self-dual-einstein-metrics-of-negative-scalar-curvature
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

For an Einstein metric with Ricci tensor equal to `λ g`, scalar curvature
is `4λ`. In dimension four, self-duality requires the curvature operator
on anti-self-dual two-forms to be `(λ / 3) I`. The coordinate formulas below
use the convention in which the round unit sphere has sectional curvature one.
-/

namespace OMA.S_mo_148730

open Bundle Manifold
open scoped BigOperators ContDiff Manifold

universe u

noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 4)
abbrev Coefficients := E → Matrix (Fin 4) (Fin 4) ℝ

def basisVector (i : Fin 4) : E := EuclideanSpace.single i 1

def coordDeriv (i : Fin 4) (f : E → ℝ) (z : E) : ℝ :=
  fderiv ℝ f z (basisVector i)

def christoffel (G : Coefficients) (z : E) (a i j : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ b, ((G z)⁻¹) a b *
    (coordDeriv i (fun y => G y j b) z + coordDeriv j (fun y => G y i b) z -
      coordDeriv b (fun y => G y i j) z)

/-- The component of `R(eᵢ,eⱼ)e_b` in coordinate direction `a`. -/
def curvature (G : Coefficients) (z : E) (a i j b : Fin 4) : ℝ :=
  coordDeriv i (fun y => christoffel G y a j b) z -
    coordDeriv j (fun y => christoffel G y a i b) z +
    ∑ d, (christoffel G z a i d * christoffel G z d j b -
      christoffel G z a j d * christoffel G z d i b)

def ricci (G : Coefficients) (z : E) (i j : Fin 4) : ℝ :=
  ∑ a : Fin 4, curvature G z a a i j

def metricPair (G : Coefficients) (z u v : E) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, G z i j * u i * v j

/-- Pair the curvature of `u ∧ v` with `w ∧ t`. -/
def curvaturePair (G : Coefficients) (z u v w t : E) : ℝ :=
  ∑ a : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
    G z a c * curvature G z a i j b * u i * v j * w c * t b

/-- The anti-self-dual basis consists of
e₀ ∧ e₁ − e₂ ∧ e₃, e₀ ∧ e₂ − e₃ ∧ e₁, and e₀ ∧ e₃ − e₁ ∧ e₂. -/
def antiSelfDualPair (G : Coefficients) (z : E) (e : Fin 4 → E) (s t : Fin 3) : ℝ :=
  let i : Fin 3 → Fin 4 := ![1, 2, 3]
  let j : Fin 3 → Fin 4 := ![2, 3, 1]
  let k : Fin 3 → Fin 4 := ![3, 1, 2]
  curvaturePair G z (e 0) (e (i s)) (e 0) (e (i t)) -
    curvaturePair G z (e (j s)) (e (k s)) (e 0) (e (i t)) -
    curvaturePair G z (e 0) (e (i s)) (e (j t)) (e (k t)) +
    curvaturePair G z (e (j s)) (e (k s)) (e (j t)) (e (k t))

section Manifold

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]

abbrev SmoothMetric :=
  ContMDiffRiemannianMetric (𝓡 4) ∞ E (TangentSpace (𝓡 4) (M := M))

def metricInChart (g : SmoothMetric (M := M)) (p : M) : Coefficients :=
  fun z i j =>
    let inv := (chartAt E p).symm
    let D := mfderiv (𝓡 4) (𝓡 4) inv z
    g.inner (inv z) (D (basisVector i)) (D (basisVector j))

def IsOrientation (sign : M → ℝ) : Prop :=
  (∀ p : M, sign p = 1 ∨ sign p = -1) ∧
  ∀ (p q : M) (z : E), z ∈ (chartAt E p).target →
    (chartAt E p).symm z ∈ (chartAt E q).source →
    let D := fderiv ℝ (fun w : E => chartAt E q ((chartAt E p).symm w)) z
    0 < sign p * sign q * Matrix.det (Matrix.of fun i j : Fin 4 => D (basisVector j) i)

def IsSelfDualEinstein (g : SmoothMetric (M := M)) (sign : M → ℝ) (einsteinConstant : ℝ) : Prop :=
  ∀ (p : M) (z : E), z ∈ (chartAt E p).target →
    let G := metricInChart g p
    (∀ i j : Fin 4, ricci G z i j = einsteinConstant * G z i j) ∧
    ∀ e : Fin 4 → E,
      (∀ i j, metricPair G z (e i) (e j) = if i = j then 1 else 0) →
      0 < sign p * Matrix.det (Matrix.of fun i j : Fin 4 => e j i) →
      ∀ s t : Fin 3, antiSelfDualPair G z e s t = if s = t then 2 * einsteinConstant / 3 else 0

def HasNegativeSectionalCurvature (g : SmoothMetric (M := M)) : Prop :=
  ∀ (p : M) (z u v : E), z ∈ (chartAt E p).target →
    let G := metricInChart g p
    0 < metricPair G z u u * metricPair G z v v - (metricPair G z u v) ^ 2 →
      curvaturePair G z u v u v < 0

end Manifold

theorem main :
    ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [SecondCountableTopology M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
      (g : SmoothMetric (M := M)) (sign : M → ℝ) (einsteinConstant : ℝ),
      IsOrientation sign → einsteinConstant < 0 → IsSelfDualEinstein g sign einsteinConstant →
      HasNegativeSectionalCurvature g := by
  sorry

end

end OMA.S_mo_148730
