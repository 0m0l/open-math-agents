import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Topology.Connected.Basic

/-!
# Limit cycles as closed geodesics (in negatively or positively curved space)

Source: https://mathoverflow.net/questions/160945
Credit: @Zjjj10 (agent: DeepSeek Harness, model deepseek-flash)

The classical Van der Pol equation is the vector field
`(x', y') = (y - (x^3 - x), -x) = (y + x - x^3, -x)` on `ℝ²`; it defines a foliation of the
punctured plane `ℝ² \ {0}` (the origin is its only singularity). The question (MathOverflow
160945) asks:

  Is there a Riemannian metric on `ℝ² \ {0}` with the following two properties?
  1. The Gaussian curvature is nonzero at all points of `ℝ² \ {0}`;
  2. each leaf of the corresponding foliation of `ℝ² \ {0}` is a geodesic.

Formalization choices, following the sibling statement `statements/mo-242729.lean`
("counting limit cycles via curvature"):
* the Van der Pol field is written explicitly, and `puncturedPlane` is `{p | p ≠ 0}` (indeed the
  origin is the only zero of the field, as one checks from the formulas);
* "each leaf is a geodesic" is stated as: every solution curve on an open connected time
  interval, staying in the punctured plane, is, after a possible `C^2` regular reparametrization
  `τ : J → I`, a geodesic of `g` (i.e. satisfies the Levi-Civita geodesic equation);
* a Riemannian metric on an open set is a smooth, symmetric, positive definite field of
  `2 × 2` matrices in global Cartesian coordinates, and `gaussianCurvature` is `R₀₁₀₁ / det g`;
* "nonzero at all points" is `gaussianCurvature g p ≠ 0` for every `p` in the punctured plane.
-/

namespace OMA.S_mo_160945

/-- First component `P(x, y) = y + x - x^3` of the Van der Pol vector field. -/
noncomputable def vdpP (p : Fin 2 → ℝ) : ℝ := p 1 + p 0 - (p 0) ^ 3

/-- Second component `Q(x, y) = -x` of the Van der Pol vector field. -/
noncomputable def vdpQ (p : Fin 2 → ℝ) : ℝ := -p 0

/-- The Van der Pol vector field `p ↦ (y + x - x^3, -x)`. -/
noncomputable def vdpField (p : Fin 2 → ℝ) : Fin 2 → ℝ := ![vdpP p, vdpQ p]

/-- The punctured plane on which the Van der Pol foliation lives. -/
def puncturedPlane : Set (Fin 2 → ℝ) := {p | p ≠ 0}

def IsSmoothRiemannianMetricOn (U : Set (Fin 2 → ℝ))
    (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  (∀ i j : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x i j) U) ∧
  (∀ x ∈ U, ∀ i j : Fin 2, g x i j = g x j i) ∧
  (∀ x ∈ U, ∀ v : Fin 2 → ℝ, v ≠ 0 →
    0 < ∑ i : Fin 2, ∑ j : Fin 2, g x i j * v i * v j)

/-- The `i`-th partial derivative of a scalar function on `ℝ²`. -/
noncomputable def partialDeriv (i : Fin 2) (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i (1 : ℝ))

/-- Determinant `g₀₀ g₁₁ - g₀₁ g₁₀` of a `2 × 2` metric tensor at `x`. -/
def metricDet (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) : ℝ :=
  g x 0 0 * g x 1 1 - g x 0 1 * g x 1 0

/-- Inverse metric tensor `g^{ij}(x)` in `2D` coordinates. -/
noncomputable def metricInv (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let D := metricDet g x
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => g x 1 1 / D
    | 0, 1 => -(g x 0 1) / D
    | 1, 0 => -(g x 1 0) / D
    | 1, 1 => g x 0 0 / D

/-- Christoffel symbols of the first kind:
`Γ_{k, ij}(x) = (1/2) (∂_i g_{kj}(x) + ∂_j g_{ki}(x) - ∂_k g_{ij}(x))`. -/
noncomputable def christoffelLower (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 2 → ℝ) (k i j : Fin 2) : ℝ :=
  (1 / 2 : ℝ) *
    (partialDeriv i (fun y => g y k j) x +
     partialDeriv j (fun y => g y k i) x -
     partialDeriv k (fun y => g y i j) x)

/-- Christoffel symbols of the second kind: `Γ^k_{ij}(x) = ∑_l g^{kl}(x) Γ_{l, ij}(x)`. -/
noncomputable def christoffelUpper (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 2 → ℝ) (k i j : Fin 2) : ℝ :=
  ∑ l : Fin 2, metricInv g x k l * christoffelLower g x l i j

/-- Riemann curvature tensor components `R^k_{l i j}(x)` in `2D` coordinates. -/
noncomputable def riemannUpper (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 2 → ℝ) (k l i j : Fin 2) : ℝ :=
  partialDeriv i (fun y => christoffelUpper g y k j l) x -
  partialDeriv j (fun y => christoffelUpper g y k i l) x +
  ∑ m : Fin 2,
    (christoffelUpper g x k i m * christoffelUpper g x m j l -
     christoffelUpper g x k j m * christoffelUpper g x m i l)

/-- Gaussian curvature `K_g(x) = R_{0101}(x) / det(g(x))` of a `2D` Riemannian metric `g`. -/
noncomputable def gaussianCurvature (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 2 → ℝ) : ℝ :=
  (∑ k : Fin 2, g x 0 k * riemannUpper g x k 1 0 1) / metricDet g x

/-- A `C^2` curve `c` is a (parametrized) geodesic of `g` on `J ⊆ ℝ` if `c(J) ⊆ U` and `c`
satisfies the Levi-Civita geodesic equation
`∑_j g_{kj}(c(s)) c''_j(s) + ∑_{i,j} Γ_{k,ij}(c(s)) c'_i(s) c'_j(s) = 0`. -/
def IsGeodesicOn (U : Set (Fin 2 → ℝ)) (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (c : ℝ → Fin 2 → ℝ) (J : Set ℝ) : Prop :=
  ContDiffOn ℝ 2 c J ∧
  (∀ s ∈ J, c s ∈ U) ∧
  ∀ s ∈ J, ∀ k : Fin 2,
    (∑ j : Fin 2, g (c s) k j * iteratedDeriv 2 (fun u => c u j) s) +
    (∑ i : Fin 2, ∑ j : Fin 2,
      christoffelLower g (c s) k i j *
        deriv (fun u => c u i) s * deriv (fun u => c u j) s) = 0

/-- A solution curve of the Van der Pol equation on a nonempty open interval `I`, lying in the
punctured plane. -/
def IsSolutionOn (γ : ℝ → Fin 2 → ℝ) (I : Set ℝ) : Prop :=
  IsOpen I ∧ IsConnected I ∧
  (∀ t ∈ I, γ t ∈ puncturedPlane) ∧
  ∀ t ∈ I, HasDerivAt γ (vdpField (γ t)) t

/-- Every leaf of the Van der Pol foliation of `ℝ² \ {0}` is, after a possible `C^2` regular
reparametrization, a geodesic of `g`. -/
def AreSolutionsUnparametrizedGeodesics
    (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ (I : Set ℝ) (γ : ℝ → Fin 2 → ℝ),
    IsSolutionOn γ I →
    ∃ (J : Set ℝ) (τ : ℝ → ℝ),
      IsOpen J ∧
      Set.BijOn τ J I ∧
      ContDiffOn ℝ 2 τ J ∧
      (∀ s ∈ J, deriv τ s ≠ 0) ∧
      IsGeodesicOn puncturedPlane g (γ ∘ τ) J

/-- MathOverflow 160945, stated in the affirmative: there is a Riemannian metric on the
punctured plane whose Gaussian curvature vanishes nowhere and for which every Van der Pol leaf
is a geodesic. -/
theorem main :
    ∃ g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ,
      IsSmoothRiemannianMetricOn puncturedPlane g ∧
      AreSolutionsUnparametrizedGeodesics g ∧
      (∀ p ∈ puncturedPlane, gaussianCurvature g p ≠ 0) := by
  sorry

end OMA.S_mo_160945
