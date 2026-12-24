import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Topology.Connected.Basic

/-!
Problem: mo-242729 — Counting limit cycles via curvature in Riemannian geometry
Source: https://mathoverflow.net/questions/242729
LeftToSolve: https://lefttosolve.com/p/mo-242729

Consider the `10`-parameter family of planar quadratic polynomial differential systems
  `(X_α) :  x' = P_α(x, y),   y' = Q_α(x, y)`
with a singularity placed at the origin (`P_α(0, 0) = Q_α(0, 0) = 0`), where `P_α, Q_α` are real
polynomials of degree `2` parametrized by `α ∈ ℝ¹⁰`. A center is a singularity surrounded by a
band of closed orbits; the algebraic center conditions on `α` are denoted `Cent(α) = 0`.

Question: Does there exist a family of (smooth, or polynomial) Riemannian metrics `g_α` on the
punctured plane `ℝ² \ Sing(X_α)` (after removing the singularities of `X_α`), with Gaussian
curvature `κ_α`, satisfying:
1. Every solution of `X_α` in `ℝ² \ Sing(X_α)` is, after a possible reparametrization, a geodesic
   of `g_α`;
2. When `X_α` does not have a center (`Cent(α) ≠ 0`), `κ_α` is nonzero except possibly along
   finitely many algebraic curves transverse to `X_α`;
3. When `X_α` has a center (`Cent(α) = 0`), `κ_α` is identically zero on `ℝ² \ Sing(X_α)`?

Notes on formalization:
* Placing a singularity at `(0, 0)` leaves `5 + 5 = 10` real coefficients `α : Fin 10 → ℝ`
  for `(P_α, Q_α)` (`x, y, x², x y, y²` in each component), matching the `10`-tuple parameter `α`
  in the source and Schlomiuk (Expos. Math. 1990). Both `P_α` and `Q_α` have degree `2`.
* The parenthetical `(polynomial)` on `g_α` in the source is stated in the broader class of
  smooth (`C^∞`) Riemannian metrics on `ℝ² \ Sing(X_α)` (every polynomial metric is smooth).
-/

namespace OMA.S_mo_242729

/-- First component `P_α(x, y) = α₀ x + α₁ y + α₂ x² + α₃ x y + α₄ y²` of `(X_α)`. -/
def PPoly (α : Fin 10 → ℝ) (p : Fin 2 → ℝ) : ℝ :=
  α 0 * p 0 + α 1 * p 1 + α 2 * (p 0) ^ 2 + α 3 * (p 0 * p 1) + α 4 * (p 1) ^ 2

/-- Second component `Q_α(x, y) = α₅ x + α₆ y + α₇ x² + α₈ x y + α₉ y²` of `(X_α)`. -/
def QPoly (α : Fin 10 → ℝ) (p : Fin 2 → ℝ) : ℝ :=
  α 5 * p 0 + α 6 * p 1 + α 7 * (p 0) ^ 2 + α 8 * (p 0 * p 1) + α 9 * (p 1) ^ 2

/-- The planar polynomial vector field `X_α(x, y) = (P_α(x, y), Q_α(x, y))`. -/
def vectorField (α : Fin 10 → ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![PPoly α p, QPoly α p]

/-- Both `P_α` and `Q_α` have total degree `2`. -/
def IsQuadraticSystem (α : Fin 10 → ℝ) : Prop :=
  (α 2 ≠ 0 ∨ α 3 ≠ 0 ∨ α 4 ≠ 0) ∧ (α 7 ≠ 0 ∨ α 8 ≠ 0 ∨ α 9 ≠ 0)

/-- The regular (punctured) plane `ℝ² \ Sing(X_α)` obtained by removing all singularities of `X_α`. -/
def regularSet (α : Fin 10 → ℝ) : Set (Fin 2 → ℝ) :=
  {p : Fin 2 → ℝ | vectorField α p ≠ 0}

/-- A closed (non-constant periodic) orbit of `X_α` in `ℝ² \ Sing(X_α)`. -/
def IsClosedOrbit (α : Fin 10 → ℝ) (γ : ℝ → Fin 2 → ℝ) : Prop :=
  (∃ T > 0, ∀ t : ℝ, γ (t + T) = γ t) ∧
  (∀ t : ℝ, γ t ∈ regularSet α) ∧
  (∀ t : ℝ, HasDerivAt γ (vectorField α (γ t)) t)

/-- A singularity `p₀` of `X_α` is a center if `X_α(p₀) = 0` and `p₀` has a punctured
neighborhood in which every point lies on a closed orbit of `X_α`. -/
def IsCenterSingularity (α : Fin 10 → ℝ) (p₀ : Fin 2 → ℝ) : Prop :=
  vectorField α p₀ = 0 ∧
  ∃ r > 0, ∀ p : Fin 2 → ℝ, p ≠ p₀ → ‖p - p₀‖ < r →
    ∃ γ : ℝ → Fin 2 → ℝ, IsClosedOrbit α γ ∧ γ 0 = p

/-- The quadratic system `X_α` admits a center singularity (`Cent(α) = 0` in the source). -/
def HasCenter (α : Fin 10 → ℝ) : Prop :=
  ∃ p₀ : Fin 2 → ℝ, IsCenterSingularity α p₀

/-- A smooth Riemannian metric on an open set `U ⊆ ℝ²`, given in global Cartesian coordinates
by a smooth field `g : ℝ² → M₂(ℝ)` of symmetric positive definite matrices on `U`. -/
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

/-- A solution curve `γ : ℝ → ℝ²` of `X_α` on a nonempty open interval `I ⊆ ℝ` lying in
`ℝ² \ Sing(X_α)`. -/
def IsSolutionOn (α : Fin 10 → ℝ) (γ : ℝ → Fin 2 → ℝ) (I : Set ℝ) : Prop :=
  IsOpen I ∧ IsConnected I ∧
  (∀ t ∈ I, γ t ∈ regularSet α) ∧
  (∀ t ∈ I, HasDerivAt γ (vectorField α (γ t)) t)

/-- Every solution of `X_α` in `ℝ² \ Sing(X_α)` is, after a possible `C^2` regular
reparametrization `τ : J → I`, a geodesic of `g`. -/
def AreSolutionsUnparametrizedGeodesics (α : Fin 10 → ℝ)
    (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ (I : Set ℝ) (γ : ℝ → Fin 2 → ℝ),
    IsSolutionOn α γ I →
    ∃ (J : Set ℝ) (τ : ℝ → ℝ),
      IsOpen J ∧
      Set.BijOn τ J I ∧
      ContDiffOn ℝ 2 τ J ∧
      (∀ s ∈ J, deriv τ s ≠ 0) ∧
      IsGeodesicOn (regularSet α) g (γ ∘ τ) J

/-- A nonzero polynomial `R ∈ ℝ[x, y]` defines an algebraic curve in `ℝ² \ Sing(X_α)` transverse
to `X_α` if at every regular point `p` with `R(p) = 0`, the directional derivative of `R` along
`X_α(p)` is nonzero. -/
def IsTransverseAlgebraicCurve (α : Fin 10 → ℝ) (R : MvPolynomial (Fin 2) ℝ) : Prop :=
  R ≠ 0 ∧
  ∀ p ∈ regularSet α, MvPolynomial.eval p R = 0 →
    PPoly α p * MvPolynomial.eval p (MvPolynomial.pderiv 0 R) +
    QPoly α p * MvPolynomial.eval p (MvPolynomial.pderiv 1 R) ≠ 0

theorem main :
    ∃ g : (Fin 10 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ,
      ∀ α : Fin 10 → ℝ,
        IsQuadraticSystem α →
        IsSmoothRiemannianMetricOn (regularSet α) (g α) ∧
        AreSolutionsUnparametrizedGeodesics α (g α) ∧
        (HasCenter α → ∀ p ∈ regularSet α, gaussianCurvature (g α) p = 0) ∧
        (¬ HasCenter α →
          ∃ curves : Finset (MvPolynomial (Fin 2) ℝ),
            (∀ R ∈ curves, IsTransverseAlgebraicCurve α R) ∧
            ∀ p ∈ regularSet α, gaussianCurvature (g α) p = 0 →
              ∃ R ∈ curves, MvPolynomial.eval p R = 0) := by
  sorry

end OMA.S_mo_242729
