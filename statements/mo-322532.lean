import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Compact incomplete pseudo-Riemannian manifolds of constant curvature

Source: https://mathoverflow.net/questions/322532/compact-incomplete-semi-riemannian-manifold-of-constant-curvature
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

The problem asks for existence of a connected compact manifold without
boundary, with a constant-sectional-curvature metric and a geodesic that
does not continue for all affine times. This uses an initial point and
velocity with no global geodesic. The curvature may be zero. Both signs
in the signature have multiplicity at least two, since the definite and
Lorentzian space forms in the question are known to be complete in the compact case.
-/

namespace OMA.S_mo_322532

open Manifold
open scoped BigOperators ContDiff Manifold

universe u

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Coefficients (n : ℕ) := E n → Matrix (Fin n) (Fin n) ℝ

def coordDeriv {n : ℕ} (i : Fin n) (f : E n → ℝ) (z : E n) : ℝ :=
  fderiv ℝ f z (EuclideanSpace.single i 1)

def christoffel {n : ℕ} (G : Coefficients n) (z : E n) (a i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ b, ((G z)⁻¹) a b *
    (coordDeriv i (fun y => G y j b) z + coordDeriv j (fun y => G y i b) z -
      coordDeriv b (fun y => G y i j) z)

/-- Component a of the curvature tensor applied to coordinate vectors i, j and b. -/
def curvature {n : ℕ} (G : Coefficients n) (z : E n) (a i j b : Fin n) : ℝ :=
  coordDeriv i (fun y => christoffel G y a j b) z -
    coordDeriv j (fun y => christoffel G y a i b) z +
    ∑ d, (christoffel G z a i d * christoffel G z d j b -
      christoffel G z a j d * christoffel G z d i b)

section

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold (𝓡 n) ∞ M]

abbrev MetricField (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (E n) M] :=
  (x : M) → TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ

def chartMetric (g : MetricField n M) (p : M) : Coefficients n :=
  fun z =>
    let inv := (chartAt (E n) p).symm
    let D := mfderiv (𝓡 n) (𝓡 n) inv z
    fun i j => g (inv z) (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1))

def HasSignature (g : MetricField n M) (q : ℕ) : Prop :=
  ∀ x : M, ∃ B : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) x),
    ∀ i j, g x (B i) (B j) = if i = j then (if i.val < q then -1 else 1) else 0

def IsSmoothMetric (g : MetricField n M) : Prop :=
  ∀ (p : M) (i j : Fin n),
    ContDiffOn ℝ ∞ (fun z => chartMetric g p z i j) (chartAt (E n) p).target

def HasConstantCurvature (g : MetricField n M) (κ : ℝ) : Prop :=
  ∀ (p : M) (a i j b : Fin n),
    let z := chartAt (E n) p p
    let G := chartMetric g p
    curvature G z a i j b =
      κ * ((if a = i then G z j b else 0) - (if a = j then G z i b else 0))

def IsGlobalGeodesic (g : MetricField n M) (γ : ℝ → M) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ ∧
  ∀ (t : ℝ) (a : Fin n),
    let c := chartAt (E n) (γ t)
    let z := c ∘ γ
    let v := fun i : Fin n => deriv (fun s => z s i) t
    deriv (deriv (fun s => z s a)) t +
      (∑ i : Fin n, ∑ j : Fin n, christoffel (chartMetric g (γ t)) (z t) a i j * v i * v j)
      = 0

def IsGeodesicallyIncomplete (g : MetricField n M) : Prop :=
  ∃ (p : M) (v : E n), ¬ ∃ γ : ℝ → M,
    γ 0 = p ∧ deriv (fun t => chartAt (E n) p (γ t)) 0 = v ∧ IsGlobalGeodesic g γ

end

theorem main :
    ∃ n q : ℕ, 2 ≤ q ∧ q + 2 ≤ n ∧
      ∃ (M : Type u) (_ : TopologicalSpace M),
      ∃ (_ : T2Space M) (_ : SecondCountableTopology M) (_ : CompactSpace M)
        (_ : ConnectedSpace M) (_ : ChartedSpace (E n) M) (_ : IsManifold (𝓡 n) ∞ M),
      ∃ (g : MetricField n M) (κ : ℝ),
        HasSignature g q ∧ IsSmoothMetric g ∧ HasConstantCurvature g κ ∧
          IsGeodesicallyIncomplete g := by
  sorry

end

end OMA.S_mo_322532
