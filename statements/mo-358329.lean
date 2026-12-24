import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
# The Hopf conjecture for products and a modified Euler characteristic criterion

Source: https://mathoverflow.net/questions/358329

L. F. Cavenaghi proposes the following modification of the Hopf conjecture for product manifolds:
if `(M, g)` and `(N, h)` are closed smooth Riemannian manifolds with positive sectional curvature,
then the product manifold `M × N` admits a smooth Riemannian metric with positive sectional
curvature if and only if its Euler characteristic satisfies `χ(M × N) > 0`.

Conventions:
* A closed smooth manifold of dimension `n` is a compact, connected, Hausdorff smooth (`C^∞`)
  manifold without boundary modeled on `EuclideanSpace ℝ (Fin n)` via `𝓡 n`, with `2 ≤ n` so that
  tangent `2`-planes and sectional curvature are non-vacuously defined.
* A smooth Riemannian metric `g` assigns to each point `x` a symmetric positive-definite
  `ℝ`-bilinear inner product on `TangentSpace I x` varying smoothly on pairs of smooth vector
  fields. Its Levi-Civita connection `∇` is the torsion-free, metric-compatible affine connection,
  the Riemann curvature tensor is `R(U, V)W = ∇_U ∇_V W - ∇_V ∇_U W - ∇_{[U, V]} W`, and the
  sectional curvature on linearly independent `U x, V x` is
  `g(R(U, V)V, U) / (g(U, U)g(V, V) - g(U, V)^2)`.
* The Euler characteristic `χ` of a closed smooth `d`-manifold is the alternating sum
  `∑_{k = 0}^d (-1)^k b_k` of its de Rham Betti numbers (agreeing with the topological Euler
  characteristic by de Rham's theorem), where exterior differentiation of smooth differential
  `k`-forms is given by Cartan's invariant formula.
-/

namespace OMA.S_mo_358329

open scoped Bundle ContDiff Manifold

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth (`C^∞`) section of the tangent bundle of `M`. -/
def IsSmoothVectorField (V : ∀ x : M, TangentSpace I x) : Prop :=
  ContMDiff I I.tangent ∞ (fun x : M => (⟨x, V x⟩ : TangentBundle I M))

/-- Directional derivative of a scalar function `f : M → ℝ` along a vector field `V`. -/
noncomputable def dirDeriv (V : ∀ x : M, TangentSpace I x) (f : M → ℝ) (x : M) : ℝ :=
  mfderiv I 𝓘(ℝ, ℝ) f x (V x)

variable (M) in
/-- A smooth (`C^∞`) Riemannian metric on `M`. -/
structure SmoothRiemannianMetric where
  inner : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ
  symm : ∀ (x : M) (u v : TangentSpace I x), inner x u v = inner x v u
  pos : ∀ (x : M) (u : TangentSpace I x), u ≠ 0 → 0 < inner x u u
  smooth : ∀ V W : ∀ x : M, TangentSpace I x,
    IsSmoothVectorField I V → IsSmoothVectorField I W →
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M => inner x (V x) (W x))

/-- The Levi-Civita connection axioms (smooth, `C^∞`-linear in the first slot, `ℝ`-linear and
satisfying the Leibniz rule in the second slot, torsion-free, and metric-compatible). -/
def IsLeviCivitaConnection (g : SmoothRiemannianMetric I M)
    (nabla : (∀ x : M, TangentSpace I x) → (∀ x : M, TangentSpace I x) →
      (∀ x : M, TangentSpace I x)) : Prop :=
  (∀ V W, IsSmoothVectorField I V → IsSmoothVectorField I W →
    IsSmoothVectorField I (nabla V W)) ∧
  (∀ V₁ V₂ W, IsSmoothVectorField I V₁ → IsSmoothVectorField I V₂ → IsSmoothVectorField I W →
    ∀ x, nabla (V₁ + V₂) W x = nabla V₁ W x + nabla V₂ W x) ∧
  (∀ (f : M → ℝ) V W, ContMDiff I 𝓘(ℝ, ℝ) ∞ f →
    IsSmoothVectorField I V → IsSmoothVectorField I W →
    ∀ x, nabla (fun p => f p • V p) W x = f x • nabla V W x) ∧
  (∀ V W₁ W₂, IsSmoothVectorField I V → IsSmoothVectorField I W₁ → IsSmoothVectorField I W₂ →
    ∀ x, nabla V (W₁ + W₂) x = nabla V W₁ x + nabla V W₂ x) ∧
  (∀ V (f : M → ℝ) W, IsSmoothVectorField I V → ContMDiff I 𝓘(ℝ, ℝ) ∞ f →
    IsSmoothVectorField I W →
    ∀ x, nabla V (fun p => f p • W p) x = dirDeriv I V f x • W x + f x • nabla V W x) ∧
  (∀ V W, IsSmoothVectorField I V → IsSmoothVectorField I W →
    ∀ x, nabla V W x - nabla W V x = VectorField.mlieBracket I V W x) ∧
  (∀ U V W, IsSmoothVectorField I U → IsSmoothVectorField I V → IsSmoothVectorField I W →
    ∀ x, dirDeriv I U (fun p => g.inner p (V p) (W p)) x =
      g.inner x (nabla U V x) (W x) + g.inner x (V x) (nabla U W x))

/-- The Riemann curvature tensor `R(U, V)W = ∇_U ∇_V W - ∇_V ∇_U W - ∇_{[U, V]} W`. -/
noncomputable def riemannCurvature
    (nabla : (∀ x : M, TangentSpace I x) → (∀ x : M, TangentSpace I x) →
      (∀ x : M, TangentSpace I x))
    (U V W : ∀ x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  nabla U (nabla V W) x - nabla V (nabla U W) x - nabla (VectorField.mlieBracket I U V) W x

/-- A smooth Riemannian metric `g` on `M` has (everywhere strictly) positive sectional curvature. -/
def HasPosSectionalCurvature (g : SmoothRiemannianMetric I M) : Prop :=
  ∃ nabla : (∀ x : M, TangentSpace I x) → (∀ x : M, TangentSpace I x) →
      (∀ x : M, TangentSpace I x),
    IsLeviCivitaConnection I g nabla ∧
    ∀ (x : M) (U V : ∀ y : M, TangentSpace I y),
      IsSmoothVectorField I U → IsSmoothVectorField I V →
      LinearIndependent ℝ ![U x, V x] →
      0 < g.inner x (riemannCurvature I nabla U V V x) (U x) /
        (g.inner x (U x) (U x) * g.inner x (V x) (V x) - g.inner x (U x) (V x) ^ 2)

/-- Smoothness of a differential `k`-form `α` on `M`. -/
def IsSmoothForm {k : ℕ} (α : ∀ x : M, TangentSpace I x [⋀^Fin k]→ₗ[ℝ] ℝ) : Prop :=
  ∀ V : Fin k → (∀ x : M, TangentSpace I x),
    (∀ i, IsSmoothVectorField I (V i)) →
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M => α x (fun i => V i x))

/-- Cartan's invariant formula asserting that `β` is the exterior derivative of a `k`-form `α`. -/
def IsExteriorDeriv : ∀ {k : ℕ},
    (∀ x : M, TangentSpace I x [⋀^Fin k]→ₗ[ℝ] ℝ) →
    (∀ x : M, TangentSpace I x [⋀^Fin (k + 1)]→ₗ[ℝ] ℝ) → Prop
  | 0, α, β =>
    ∀ (V : Fin 1 → (∀ x : M, TangentSpace I x)),
      (∀ i, IsSmoothVectorField I (V i)) →
      ∀ x : M, β x (fun i => V i x) = dirDeriv I (V 0) (fun p => α p Fin.elim0) x
  | m + 1, α, β =>
    ∀ (V : Fin (m + 2) → (∀ x : M, TangentSpace I x)),
      (∀ i, IsSmoothVectorField I (V i)) →
      ∀ x : M,
        β x (fun i => V i x) =
          (∑ i : Fin (m + 2), (-1 : ℝ) ^ (i : ℕ) *
            dirDeriv I (V i) (fun p => α p (fun j => V (i.succAbove j) p)) x) +
          (∑ p ∈ Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1 ≤ p.2),
            (-1 : ℝ) ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) *
              α x (Fin.cons (VectorField.mlieBracket I (V p.1.castSucc) (V p.2.succ) x)
                (fun r => V (p.1.castSucc.succAbove (p.2.succAbove r)) x)))

/-- A `k`-form `α` is closed if its exterior derivative vanishes. -/
def IsClosedForm {k : ℕ} (α : ∀ x : M, TangentSpace I x [⋀^Fin k]→ₗ[ℝ] ℝ) : Prop :=
  IsExteriorDeriv I α 0

/-- A `k`-form `α` is exact if it is `0` (for `k = 0`) or the exterior derivative of a smooth
`(k - 1)`-form (for `k ≥ 1`). -/
def IsExactForm : ∀ {k : ℕ}, (∀ x : M, TangentSpace I x [⋀^Fin k]→ₗ[ℝ] ℝ) → Prop
  | 0, α => α = 0
  | m + 1, α =>
    ∃ η : ∀ x : M, TangentSpace I x [⋀^Fin m]→ₗ[ℝ] ℝ,
      IsSmoothForm I η ∧ IsExteriorDeriv I η α

variable (M) in
/-- The `k`-th de Rham Betti number `dim_ℝ H^k_dR(M)` of a closed smooth manifold `M`. -/
noncomputable def deRhamBetti (k : ℕ) : ℕ :=
  sInf {r : ℕ | ∃ B : Fin r → (∀ x : M, TangentSpace I x [⋀^Fin k]→ₗ[ℝ] ℝ),
    (∀ i, IsSmoothForm I (B i) ∧ IsClosedForm I (B i)) ∧
    (∀ c : Fin r → ℝ, IsExactForm I (∑ i, c i • B i) → c = 0) ∧
    (∀ α : ∀ x : M, TangentSpace I x [⋀^Fin k]→ₗ[ℝ] ℝ,
      IsSmoothForm I α → IsClosedForm I α →
      ∃ c : Fin r → ℝ, IsExactForm I (α - ∑ i, c i • B i))}

variable (M) in
/-- The Euler characteristic `χ(M) = ∑_{k = 0}^d (-1)^k b_k(M)` of a closed smooth `d`-manifold. -/
noncomputable def eulerChar (d : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (d + 1), (-1 : ℤ) ^ k * (deRhamBetti I M k : ℤ)

end Geometry

/-- Cavenaghi's modified product Hopf conjecture (MO 358329): for all closed smooth Riemannian
manifolds `(M, g)` and `(N, h)` with positive sectional curvature, `M × N` admits a smooth
Riemannian metric with positive sectional curvature if and only if `χ(M × N) > 0`. -/
theorem main :
    ∀ (m n : ℕ), 2 ≤ m → 2 ≤ n →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
      (g : SmoothRiemannianMetric (𝓡 m) M),
    ∀ (N : Type) [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
      (h : SmoothRiemannianMetric (𝓡 n) N),
      HasPosSectionalCurvature (𝓡 m) g →
      HasPosSectionalCurvature (𝓡 n) h →
      ((∃ G : SmoothRiemannianMetric ((𝓡 m).prod (𝓡 n)) (M × N),
          HasPosSectionalCurvature ((𝓡 m).prod (𝓡 n)) G) ↔
        0 < eulerChar ((𝓡 m).prod (𝓡 n)) (M × N) (m + n)) := by
  sorry

end OMA.S_mo_358329
