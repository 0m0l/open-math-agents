import Mathlib

/-!
# Intrinsic vs Extrinsic geometry of convex surfaces

Source: https://mathoverflow.net/questions/283568/intrinsic-vs-extrinsic-geometry-of-convex-surfaces
Credit: @chenyangsu, @alecdibble

Mohammad Ghomi asks whether the extrinsic geometric features of a smooth closed convex surface
in `ℝ³` (such as mean curvature, principal curvatures, principal directions, and umbilic points)
can be characterized and approximated purely intrinsically from the induced Riemannian metric `g`,
and in particular whether one can intrinsically locate or approximate the umbilic locus.

Following the Gauss-Codazzi uniqueness and regularized spectral approximation scheme:
1. Intrinsic characterization (Question 1): For any smooth closed convex surface realized as a
   smooth isometric embedding `F : (S², g) → ℝ³` onto the boundary of a compact convex body
   `K ⊂ ℝ³` with nonempty interior (Gaussian curvature `K_g ≥ 0` may vanish), its extrinsic shape
   operator `B` (differential of the outward unit normal `N`, so `dN = dF ∘ B`) is the unique `C²`
   `g`-self-adjoint positive-semidefinite `(1,1)`-tensor field on `S²` satisfying the intrinsic
   Gauss equation `det B = K_g` and Codazzi equation `(∇_X B) Y = (∇_Y B) X`. This characterizes
   mean curvature `tr(B)/2`, principal curvatures, principal directions off umbilics, and the
   umbilic locus `{p : ∃ c, B p = c • id}` purely in terms of `g`.
2. Existence of umbilics and intrinsic approximation (Question 2 and Addendum): The umbilic locus
   is nonempty. Moreover, on the finite-dimensional spaces of restrictions to `TS²` of symmetric
   `3 × 3` matrices of polynomials of degree at most `n`, minimizing the purely intrinsic
   `H⁴(g₀)`-regularized `L²(g)` Gauss-Codazzi-positivity residual yields approximants `B_n`
   converging uniformly to `B`. The induced approximate umbilic defect
   `f_n(p) = ‖B_n(p) - (tr B_n(p) / 2) id‖_g` converges uniformly to the true umbilic defect `f`,
   approximate minimizers of `f_n` approach the umbilic locus, and sublevel sets `{f_n ≤ ε}`
   eventually bracket the umbilic locus between `U` and `{f ≤ 2ε}`.
-/

namespace OMA.S_mo_283568

open Bundle MeasureTheory
open scoped Bundle ContDiff Manifold

/-- Standard two-dimensional Euclidean model space for the sphere `S²`. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Ambient three-dimensional Euclidean space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The standard unit 2-sphere `S² ⊂ ℝ³`, endowed with Mathlib's analytic manifold structure. -/
abbrev S2 := Metric.sphere (0 : E3) 1

/-- Standard coordinate basis vector `e_i` of `ℝ²`. -/
noncomputable def basisVec2 (i : Fin 2) : E2 :=
  EuclideanSpace.single i (1 : ℝ)

/-- Standard coordinate basis vector `e_i` of `ℝ³`. -/
noncomputable def basisVec3 (i : Fin 3) : E3 :=
  EuclideanSpace.single i (1 : ℝ)

/-- Coordinate directional derivative `∂_i φ (y)` in `ℝ²`. -/
noncomputable def partialDeriv2 (φ : E2 → ℝ) (i : Fin 2) (y : E2) : ℝ :=
  fderiv ℝ φ y (basisVec2 i)

/-- Coordinate directional derivative `∂_i ψ (y)` in `ℝ³`. -/
noncomputable def partialDeriv3 (ψ : E3 → ℝ) (i : Fin 3) (y : E3) : ℝ :=
  fderiv ℝ ψ y (basisVec3 i)

/-- Zero-homogeneous radial extension of a function on `S²` to `ℝ³ \ {0}` (and `0` at `0`). -/
noncomputable def radialExtend (φ : S2 → ℝ) (y : E3) : ℝ :=
  if hy : y = 0 then 0
  else φ ⟨‖y‖⁻¹ • y, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)⟩

/-- Round Laplace-Beltrami operator `Δ_{S²} φ` via the ambient Laplacian of the zero-homogeneous
radial extension restricted to `S²`. -/
noncomputable def sphereLaplacian (φ : S2 → ℝ) (x : S2) : ℝ :=
  ∑ i : Fin 3, partialDeriv3 (partialDeriv3 (radialExtend φ) i) i (x : E3)

/-- Squared `H⁴(g₀)` Sobolev norm of a scalar function on the round unit sphere `S²`,
equivalent to `‖(1 - Δ_{S²})² φ‖_{L²(S²)}²`. -/
noncomputable def sphereH4NormSq (φ : S2 → ℝ) : ℝ :=
  ∫ x : S2,
    ((φ x) ^ 2 + (sphereLaplacian φ x) ^ 2 + (sphereLaplacian (sphereLaplacian φ) x) ^ 2)
    ∂((volume : Measure E3).toSphere)

/-- Predicate for a symmetric `3 × 3` matrix of real polynomials in 3 variables of total degree
at most `n`. -/
def IsPolySym3 (n : ℕ) (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)) : Prop :=
  A.IsSymm ∧ ∀ i j : Fin 3, (A i j).totalDegree ≤ n

/-- Evaluation of a polynomial `3 × 3` matrix at a point of `S²`. -/
noncomputable def evalPolyMat
    (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)) (x : S2) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => MvPolynomial.eval (fun k => (x : E3) k) (A i j)

/-- Orthogonal projection matrix `I - x xᵀ` from `ℝ³` onto `T_x S² = (ℝ ∙ x)ᗮ`. -/
noncomputable def tangProj (x : S2) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (if i = j then (1 : ℝ) else 0) - (x : E3) i * (x : E3) j

/-- Canonical ambient matrix representation of the restriction of `A` to `TS²`, extended by zero
in the radial direction. -/
noncomputable def tangAmbientMatrix
    (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)) (x : S2) : Matrix (Fin 3) (Fin 3) ℝ :=
  tangProj x * evalPolyMat A x * tangProj x

/-- Squared `H⁴(g₀)` Sobolev norm of the tangential symmetric `(0,2)`-tensor represented by `A`. -/
noncomputable def tensorH4NormSq
    (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)) : ℝ :=
  ∑ r : Fin 3, ∑ s : Fin 3, sphereH4NormSq (fun x => tangAmbientMatrix A x r s)

/-- Continuous linear map on `ℝ³` given by the evaluated polynomial matrix `A(x)`. -/
noncomputable def evalPolyCLM
    (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)) (x : S2) : E3 →L[ℝ] E3 :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    evalPolyMat A x i j • (EuclideanSpace.proj j).smulRight (basisVec3 i)

/-- Matrix of the standard round metric `g₀` on `S²` in the chart `extChartAt` around `p`. -/
noncomputable def roundMetricInChart (p : S2) (y : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  let e := extChartAt (𝓡 2) p
  let d := fderiv ℝ ((Subtype.val : S2 → E3) ∘ e.symm) y
  Matrix.of fun i j => inner ℝ (d (basisVec2 i)) (d (basisVec2 j))

section IntrinsicGeometry

variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]

/-- Components `g_{ij}(y)` of the Riemannian metric `g` on `S²` in the chart around `p`. -/
noncomputable def metricInChart (p : S2) (y : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  let e := extChartAt (𝓡 2) p
  let d := mfderiv (𝓡 2) (𝓡 2) e.symm y
  Matrix.of fun i j => inner ℝ (d (basisVec2 i)) (d (basisVec2 j))

/-- Inverse metric matrix `g^{ij}(y)` in the chart around `p`. -/
noncomputable def invMetricInChart (p : S2) (y : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  (metricInChart p y)⁻¹

/-- Levi-Civita Christoffel symbols `Γ^k_{ij}(y)` of `g` in the chart around `p`. -/
noncomputable def christoffelInChart (p : S2) (k i j : Fin 2) (y : E2) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin 2, invMetricInChart p y k l *
    (partialDeriv2 (fun z => metricInChart p z j l) i y +
     partialDeriv2 (fun z => metricInChart p z i l) j y -
     partialDeriv2 (fun z => metricInChart p z i j) l y)

/-- Ricci curvature components `Ric_{jk}(y)` of `g` in the chart around `p`
(positive on round spheres: `Ric = K_g · g` in dimension 2). -/
noncomputable def ricciInChart (p : S2) (j k : Fin 2) (y : E2) : ℝ :=
  ∑ i : Fin 2,
    (partialDeriv2 (christoffelInChart p i j k) i y -
     partialDeriv2 (christoffelInChart p i i k) j y +
     ∑ m : Fin 2,
       (christoffelInChart p i i m y * christoffelInChart p m j k y -
        christoffelInChart p i j m y * christoffelInChart p m i k y))

/-- Intrinsic Gaussian curvature `K_g(p) = (1 / 2) ∑_{j,k} g^{jk} Ric_{jk}` of `(S², g)` at `p`. -/
noncomputable def gaussCurvature (p : S2) : ℝ :=
  let y := extChartAt (𝓡 2) p p
  (1 / 2 : ℝ) * ∑ j : Fin 2, ∑ k : Fin 2, invMetricInChart p y j k * ricciInChart p j k y

/-- Area density `dA_g / dσ_{g₀}` of `(S², g)` relative to the round unit sphere measure. -/
noncomputable def areaDensity (p : S2) : ℝ :=
  let y := extChartAt (𝓡 2) p p
  Real.sqrt ((metricInChart p y).det / (roundMetricInChart p y).det)

/-- Matrix representation `B^k_j(y)` of an endomorphism field `B` of `TS²` in the chart
around `p`. -/
noncomputable def endomInChart
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (p : S2) (y : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  let e := extChartAt (𝓡 2) p
  let q := e.symm y
  let dInv := mfderiv (𝓡 2) (𝓡 2) e.symm y
  let dFwd := mfderiv (𝓡 2) (𝓡 2) e q
  Matrix.of fun k j =>
    let v : E2 := dFwd (B q (dInv (basisVec2 j)))
    v k

/-- Covariant derivative components `(∇_i B)^k_j(y)` of an endomorphism field `B` in the chart
around `p`. -/
noncomputable def covDerivEndomInChart
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (p : S2) (k i j : Fin 2) (y : E2) : ℝ :=
  partialDeriv2 (fun z => endomInChart B p z k j) i y +
    ∑ l : Fin 2, christoffelInChart p k i l y * endomInChart B p y l j -
    ∑ l : Fin 2, christoffelInChart p l i j y * endomInChart B p y k l

/-- Codazzi defect components `(∇_i B)^k_j(y) - (∇_j B)^k_i(y)` in the chart around `p`. -/
noncomputable def codazziInChart
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (p : S2) (k i j : Fin 2) (y : E2) : ℝ :=
  covDerivEndomInChart B p k i j y - covDerivEndomInChart B p k j i y

/-- Squared Riemannian norm of the Codazzi tensor `(X, Y) ↦ (∇_X B) Y - (∇_Y B) X` at `p`. -/
noncomputable def codazziNormSq
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) (p : S2) : ℝ :=
  let y := extChartAt (𝓡 2) p p
  let g := metricInChart p y
  let gInv := invMetricInChart p y
  ∑ a : Fin 2, ∑ b : Fin 2, ∑ i : Fin 2, ∑ i' : Fin 2, ∑ j : Fin 2, ∑ j' : Fin 2,
    g a b * gInv i i' * gInv j j' *
      codazziInChart B p a i j y * codazziInChart B p b i' j' y

/-- Squared Frobenius norm of the negative part of a `g`-self-adjoint `(1,1)`-tensor `B` at `p`. -/
noncomputable def negPartNormSq
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) (p : S2) : ℝ :=
  let M := endomInChart B p (extChartAt (𝓡 2) p p)
  let tr := M.trace
  let disc := tr ^ 2 - 4 * M.det
  let lam1 := (tr - Real.sqrt disc) / 2
  let lam2 := (tr + Real.sqrt disc) / 2
  (max (-lam1) 0) ^ 2 + (max (-lam2) 0) ^ 2

/-- Umbilic defect `‖B_p - (tr(B_p) / 2) id‖_g = √((tr(B_p)² - 4 det(B_p)) / 2)` for a
`g`-self-adjoint `(1,1)`-tensor `B` at `p`. -/
noncomputable def umbilicDefect
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) (p : S2) : ℝ :=
  let M := endomInChart B p (extChartAt (𝓡 2) p p)
  Real.sqrt ((M.trace ^ 2 - 4 * M.det) / 2)

/-- The umbilic locus of `B`: points where `B` acts as a scalar multiple of the identity. -/
def umbilicSet
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) : Set S2 :=
  {p : S2 | ∃ c : ℝ, B p = c • ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) p)}

/-- `C²` regularity of an endomorphism field `B` of `TS²`. -/
def IsC2Endom
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) : Prop :=
  ∀ (p : S2) (k j : Fin 2),
    ContDiffOn ℝ 2 (fun y => endomInChart B p y k j) (extChartAt (𝓡 2) p).target

/-- `g`-self-adjointness of an endomorphism field `B` of `TS²`. -/
def IsSelfAdjointEndom
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) : Prop :=
  ∀ (p : S2) (u v : TangentSpace (𝓡 2) p), inner ℝ (B p u) v = inner ℝ u (B p v)

/-- Positive semidefiniteness of an endomorphism field `B` of `TS²`. -/
def IsPosSemidefEndom
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) : Prop :=
  ∀ (p : S2) (v : TangentSpace (𝓡 2) p), 0 ≤ inner ℝ (B p v) v

/-- Purely intrinsic Gauss-Codazzi characterization of the shape operator: a `C²`,
`g`-self-adjoint, positive-semidefinite `(1,1)`-tensor field on `(S², g)` satisfying
`det B = K_g` and `(∇_X B) Y = (∇_Y B) X`. -/
def IsIntrinsicShapeOperator
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) : Prop :=
  IsC2Endom B ∧
  IsSelfAdjointEndom B ∧
  IsPosSemidefEndom B ∧
  (∀ p : S2, (endomInChart B p (extChartAt (𝓡 2) p p)).det = gaussCurvature p) ∧
  (∀ (p : S2) (k i j : Fin 2), codazziInChart B p k i j (extChartAt (𝓡 2) p p) = 0)

/-- The `g`-self-adjoint `(1,1)`-tensor field `B_h = g⁻¹ h` associated to a polynomial symmetric
`3 × 3` matrix `A` restricted to `TS²`, defined via `g(B_h u, v) = ⟨A(p) dι(u), dι(v)⟩`. -/
noncomputable def polyShapeOp
    (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)) (p : S2) :
    TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p :=
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 2) p) :=
    inferInstanceAs (FiniteDimensional ℝ E2)
  letI : CompleteSpace (TangentSpace (𝓡 2) p) :=
    FiniteDimensional.complete ℝ (TangentSpace (𝓡 2) p)
  let dι : TangentSpace (𝓡 2) p →L[ℝ] E3 :=
    mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) p
  dι.adjoint.comp ((evalPolyCLM A p).comp dι)

/-- Purely intrinsic `L²(g)` Gauss-Codazzi-positivity residual functional `R(h)` on polynomial
symmetric tensor candidates `A`. -/
noncomputable def residualObj
    (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)) : ℝ :=
  let B := polyShapeOp A
  ∫ p : S2,
    (((endomInChart B p (extChartAt (𝓡 2) p p)).det - gaussCurvature p) ^ 2 +
      codazziNormSq B p +
      negPartNormSq B p) * areaDensity p
    ∂((volume : Measure E3).toSphere)

/-- Regularized finite-dimensional objective `R(h) + (n + 1)⁻¹ ‖h‖_{H⁴(g₀)}²`. -/
noncomputable def regularizedObj
    (n : ℕ) (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)) : ℝ :=
  residualObj A + ((n + 1 : ℝ)⁻¹) * tensorH4NormSq A

/-- Global infimum of the regularized objective over polynomial degree `≤ n`. -/
noncomputable def regularizedInf (n : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ),
    IsPolySym3 n A ∧ r = regularizedObj n A}

/-- `A` is a `(n + 1)⁻¹`-approximate global minimizer of the degree-`n` regularized problem. -/
def IsApproxMinimizer
    (n : ℕ) (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)) : Prop :=
  IsPolySym3 n A ∧ regularizedObj n A ≤ regularizedInf n + (n + 1 : ℝ)⁻¹

/-- `F : (S², g) → ℝ³` is a smooth isometric embedding onto the boundary `∂K` of a compact convex
body `K ⊂ ℝ³` with nonempty interior. -/
def IsSmoothConvexEmbedding (K : Set E3) (F : S2 → E3) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
  ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ F ∧
  Function.Injective F ∧
  Set.range F = frontier K ∧
  ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
    inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v

/-- `N : S² → ℝ³` is the smooth outward unit normal field of the convex boundary `F : S² → ∂K`. -/
def IsOutwardUnitNormal (K : Set E3) (F N : S2 → E3) : Prop :=
  ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ N ∧
  ∀ p : S2, ‖N p‖ = 1 ∧
    (∀ v : TangentSpace (𝓡 2) p, inner ℝ (N p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0) ∧
    (∀ x ∈ K, inner ℝ (x - F p) (N p) ≤ 0)

/-- `B` is the extrinsic shape operator of the convex boundary embedding `F : S² → ∂K`, satisfying
`dN_p(v) = dF_p(B_p v)` for the outward unit normal `N`. -/
def IsExtrinsicShapeOperator (K : Set E3) (F : S2 → E3)
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) : Prop :=
  ∃ N : S2 → E3, IsOutwardUnitNormal K F N ∧
    ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F p (B p v)

end IntrinsicGeometry

/-- For every smooth closed convex surface `(S², g) ↪ ℝ³` bounding a compact convex body `K`
with nonempty interior:
1. Its extrinsic shape operator `B` is the unique `C²`, `g`-self-adjoint, positive-semidefinite
   `(1,1)`-tensor field on `(S², g)` satisfying the intrinsic Gauss and Codazzi equations.
2. Its umbilic locus is nonempty, and for the purely intrinsic finite-dimensional `H⁴(g₀)`-regularized
   Gauss-Codazzi-positivity problems, approximate global minimizers exist at every degree `n` and
   every sequence of `(n + 1)⁻¹`-approximate minimizers yields approximants `B_n` converging
   uniformly to `B`, whose umbilic defects `f_n` converge uniformly to the true umbilic defect `f`,
   with approximate minimizers of `f_n` approaching the umbilic locus and sublevel sets `{f_n ≤ ε}`
   eventually bracketing the umbilic locus between `U` and `{f ≤ 2ε}`. -/
theorem main :
    ∀ [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
      [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
      (K : Set E3) (F : S2 → E3),
      IsSmoothConvexEmbedding K F →
      ∃ B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p,
        IsExtrinsicShapeOperator K F B ∧
        IsIntrinsicShapeOperator B ∧
        (∀ B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p,
          IsIntrinsicShapeOperator B' → B' = B) ∧
        (umbilicSet B).Nonempty ∧
        (∀ n : ℕ, ∃ A₀ : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ),
          IsApproxMinimizer n A₀) ∧
        (∀ A : ℕ → Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ),
          (∀ n : ℕ, IsApproxMinimizer n (A n)) →
          (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : S2,
            ‖polyShapeOp (A n) p - B p‖ < ε) ∧
          (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : S2,
            |umbilicDefect (polyShapeOp (A n)) p - umbilicDefect B p| < ε) ∧
          (∀ x : ℕ → S2,
            (∀ n : ℕ, umbilicDefect (polyShapeOp (A n)) (x n) ≤
              sInf (Set.range (umbilicDefect (polyShapeOp (A n)))) + (n + 1 : ℝ)⁻¹) →
            Filter.Tendsto (fun n => Metric.infDist (x n) (umbilicSet B))
              Filter.atTop (nhds 0)) ∧
          (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
            umbilicSet B ⊆ {p : S2 | umbilicDefect (polyShapeOp (A n)) p ≤ ε} ∧
            {p : S2 | umbilicDefect (polyShapeOp (A n)) p ≤ ε} ⊆
              {p : S2 | umbilicDefect B p ≤ 2 * ε})) := by
  sorry

end OMA.S_mo_283568
