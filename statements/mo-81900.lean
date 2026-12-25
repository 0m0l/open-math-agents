import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open Bundle
open scoped Manifold ContDiff Bundle

/-!
# MathOverflow 81900: Killing spinors and symmetric tensor fields

Reference: https://mathoverflow.net/questions/81900

Let `(M, g)` be a Riemannian spin manifold of dimension `n` admitting a Killing spinor `sigma`,
and let `h : TM -> TM` be a smooth symmetric, trace-free, and divergence-free `(1, 1)`-tensor
field. Can the expression
  `sum_{i = 1}^n ((nabla_{e_i} h)(Y)) . (nabla_{e_i} sigma)`
vanish for every `Y` without `nabla h` being identically zero?
-/

namespace OMA.S_mo_81900

/-- A vector field on an `n`-dimensional manifold `M`. -/
def VectorField (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] : Type _ :=
  (x : M) → TangentSpace (𝓡 n) x

/-- Smoothness of a vector field on `M`. -/
def IsSmoothVectorField (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (V : VectorField n M) : Prop :=
  ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (T% V)

/-- Smoothness of a vector field on a subset `s` of `M`. -/
def IsSmoothVectorFieldOn (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (s : Set M) (V : VectorField n M) : Prop :=
  ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞ (T% V) s

/-- A fiberwise continuous bilinear `(0, 2)`-tensor field on `M`. -/
def TensorField02 (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] : Type _ :=
  (x : M) → TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ

/-- A smooth Riemannian metric on `M`: smooth, symmetric, and positive-definite. -/
def IsRiemannianMetric (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : TensorField02 n M) : Prop :=
  (∀ U V : VectorField n M,
    IsSmoothVectorField n M U → IsSmoothVectorField n M V →
      ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (fun x => g x (U x) (V x))) ∧
  (∀ (x : M) (u v : TangentSpace (𝓡 n) x), g x u v = g x v u) ∧
  (∀ (x : M) (u : TangentSpace (𝓡 n) x), u ≠ 0 → 0 < g x u u)

/-- Directional derivative of a real-valued function along a tangent vector. -/
noncomputable def dirDeriv (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (f : M → ℝ) (x : M) (v : TangentSpace (𝓡 n) x) : ℝ :=
  mfderiv (𝓡 n) 𝓘(ℝ) f x v

/-- Directional derivative of a complex-valued function along a tangent vector. -/
noncomputable def dirDerivC (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (f : M → ℂ) (x : M) (v : TangentSpace (𝓡 n) x) : ℂ :=
  mfderiv (𝓡 n) 𝓘(ℝ, ℂ) f x v

/-- Lie bracket `W = [U, V]` of vector fields characterized by its action on smooth functions. -/
def IsLieBracket (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (U V W : VectorField n M) : Prop :=
  IsSmoothVectorField n M W ∧
  ∀ f : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f → ∀ x : M,
    dirDeriv n M f x (W x) =
      dirDeriv n M (fun y => dirDeriv n M f y (V y)) x (U x) -
      dirDeriv n M (fun y => dirDeriv n M f y (U y)) x (V x)

/-- An affine connection operator on vector fields of `M`. -/
def AffineConnection (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] : Type _ :=
  VectorField n M → VectorField n M → VectorField n M

/-- The Levi-Civita connection of `(M, g)`: smooth, local on open sets, `C^infty(M)`-linear in
the first slot, satisfying the Leibniz rule in the second slot, metric-compatible, and
torsion-free. -/
def IsLeviCivitaConnection (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : TensorField02 n M) (nabla : AffineConnection n M) : Prop :=
  (∀ X Y : VectorField n M,
    IsSmoothVectorField n M X → IsSmoothVectorField n M Y →
      IsSmoothVectorField n M (nabla X Y)) ∧
  (∀ s : Set M, IsOpen s → ∀ X Y : VectorField n M,
    IsSmoothVectorFieldOn n M s X → IsSmoothVectorFieldOn n M s Y →
      IsSmoothVectorFieldOn n M s (nabla X Y)) ∧
  (∀ s : Set M, IsOpen s → ∀ X₁ X₂ Y₁ Y₂ : VectorField n M,
    (∀ y ∈ s, X₁ y = X₂ y) → (∀ y ∈ s, Y₁ y = Y₂ y) →
      ∀ x ∈ s, nabla X₁ Y₁ x = nabla X₂ Y₂ x) ∧
  (∀ X₁ X₂ Y : VectorField n M,
    IsSmoothVectorField n M X₁ → IsSmoothVectorField n M X₂ → IsSmoothVectorField n M Y →
      ∀ x : M, nabla (fun y => X₁ y + X₂ y) Y x = nabla X₁ Y x + nabla X₂ Y x) ∧
  (∀ (f : M → ℝ) (X Y : VectorField n M),
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f → IsSmoothVectorField n M X → IsSmoothVectorField n M Y →
      ∀ x : M, nabla (fun y => f y • X y) Y x = f x • nabla X Y x) ∧
  (∀ X Y₁ Y₂ : VectorField n M,
    IsSmoothVectorField n M X → IsSmoothVectorField n M Y₁ → IsSmoothVectorField n M Y₂ →
      ∀ x : M, nabla X (fun y => Y₁ y + Y₂ y) x = nabla X Y₁ x + nabla X Y₂ x) ∧
  (∀ (f : M → ℝ) (X Y : VectorField n M),
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f → IsSmoothVectorField n M X → IsSmoothVectorField n M Y →
      ∀ x : M, nabla X (fun y => f y • Y y) x =
        dirDeriv n M f x (X x) • Y x + f x • nabla X Y x) ∧
  (∀ X Y Z : VectorField n M,
    IsSmoothVectorField n M X → IsSmoothVectorField n M Y → IsSmoothVectorField n M Z →
      ∀ x : M, dirDeriv n M (fun y => g y (Y y) (Z y)) x (X x) =
        g x (nabla X Y x) (Z x) + g x (Y x) (nabla X Z x)) ∧
  (∀ X Y : VectorField n M,
    IsSmoothVectorField n M X → IsSmoothVectorField n M Y →
      IsLieBracket n M X Y (fun x => nabla X Y x - nabla Y X x))

/-- An orthonormal frame `(e_1, ..., e_n)` of `T_x M` with respect to `g`. -/
def IsOrthonormalFrameAt (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (g : TensorField02 n M) (x : M) (e : Fin n → TangentSpace (𝓡 n) x) : Prop :=
  ∀ i j : Fin n, g x (e i) (e j) = if i = j then 1 else 0

/-- Complex fiber dimension `2^{floor(n / 2)}` of the complex spinor bundle in dimension `n`. -/
def spinorRank (n : ℕ) : ℕ := 2 ^ (n / 2)

/-- A standard skew-Hermitian complex Clifford representation of `R^n` on `C^{2^{floor(n / 2)}}`,
satisfying `gamma_i gamma_j + gamma_j gamma_i = -2 delta_{ij} I` and `gamma_i^* = -gamma_i`. -/
def IsStandardCliffordRep (n : ℕ)
    (gamma : Fin n → Matrix (Fin (spinorRank n)) (Fin (spinorRank n)) ℂ) : Prop :=
  (∀ i j : Fin n,
    gamma i * gamma j + gamma j * gamma i =
      if i = j then -((2 : ℂ) • (1 : Matrix (Fin (spinorRank n)) (Fin (spinorRank n)) ℂ))
      else 0) ∧
  (∀ i : Fin n, Matrix.conjTranspose (gamma i) = -gamma i)

/-- Matrix of Clifford multiplication by a vector `v : R^n` in the model spinor space. -/
def cliffVec (n : ℕ)
    (gamma : Fin n → Matrix (Fin (spinorRank n)) (Fin (spinorRank n)) ℂ)
    (v : Fin n → ℝ) : Matrix (Fin (spinorRank n)) (Fin (spinorRank n)) ℂ :=
  ∑ i : Fin n, (v i : ℂ) • gamma i

/-- Membership of `(U, A)` in the double cover `Spin(n) -> SO(n)` in the spinor representation:
`U` is the product of an even number of unit vectors in `R^n`, `A in SO(n)`, and conjugation by
`U` induces the rotation `A` on the Clifford generators. -/
def IsSpinCoverElement (n : ℕ)
    (gamma : Fin n → Matrix (Fin (spinorRank n)) (Fin (spinorRank n)) ℂ)
    (U : Matrix (Fin (spinorRank n)) (Fin (spinorRank n)) ℂ)
    (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∃ vs : List (Fin n → ℝ),
    Even vs.length ∧
    (∀ v ∈ vs, ∑ i : Fin n, v i ^ 2 = 1) ∧
    U = (vs.map (cliffVec n gamma)).prod) ∧
  Matrix.transpose A * A = 1 ∧
  Matrix.det A = 1 ∧
  ∀ j : Fin n,
    U * gamma j * Matrix.conjTranspose U = ∑ i : Fin n, (A i j : ℂ) • gamma i

/-- A smooth Riemannian spin structure on `(M, g, nabla)` with associated complex spinor bundle
`Spinor`, Hermitian fiber metric `sInner`, Clifford multiplication `cliff`, and canonical spin
connection `spinNabla` lifted from the Levi-Civita connection `nabla`. -/
structure RiemannianSpinStructure (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : TensorField02 n M) (nabla : AffineConnection n M)
    (Spinor : M → Type) [∀ x, AddCommGroup (Spinor x)] [∀ x, Module ℂ (Spinor x)] where
  iota : Type
  U : iota → Set M
  isOpen_U : ∀ a : iota, IsOpen (U a)
  cover_U : ∀ x : M, ∃ a : iota, x ∈ U a
  gamma : Fin n → Matrix (Fin (spinorRank n)) (Fin (spinorRank n)) ℂ
  isClifford : IsStandardCliffordRep n gamma
  frame : iota → Fin n → VectorField n M
  frame_smooth : ∀ (a : iota) (i : Fin n), IsSmoothVectorFieldOn n M (U a) (frame a i)
  frame_orthonormal : ∀ a : iota, ∀ x ∈ U a,
    IsOrthonormalFrameAt n M g x (fun i => frame a i x)
  transSO : iota → iota → M → Matrix (Fin n) (Fin n) ℝ
  transSpin : iota → iota → M → Matrix (Fin (spinorRank n)) (Fin (spinorRank n)) ℂ
  transSO_smooth : ∀ (a b : iota) (i j : Fin n),
    ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (fun x => transSO a b x i j) (U a ∩ U b)
  transSpin_smooth : ∀ (a b : iota) (p q : Fin (spinorRank n)),
    ContMDiffOn (𝓡 n) 𝓘(ℝ, ℂ) ∞ (fun x => transSpin a b x p q) (U a ∩ U b)
  frame_trans : ∀ a b : iota, ∀ x ∈ U a ∩ U b, ∀ j : Fin n,
    frame b j x = ∑ i : Fin n, transSO a b x i j • frame a i x
  spin_cover : ∀ a b : iota, ∀ x ∈ U a ∩ U b,
    IsSpinCoverElement n gamma (transSpin a b x) (transSO a b x)
  cocycle_refl : ∀ a : iota, ∀ x ∈ U a, transSpin a a x = 1
  cocycle_trans : ∀ a b d : iota, ∀ x ∈ U a ∩ U b ∩ U d,
    transSpin a d x = transSpin a b x * transSpin b d x
  sframe : iota → (x : M) → Fin (spinorRank n) → Spinor x
  scoord : iota → (x : M) → Spinor x →ₗ[ℂ] (Fin (spinorRank n) → ℂ)
  scoord_sframe : ∀ a : iota, ∀ x ∈ U a, ∀ p q : Fin (spinorRank n),
    scoord a x (sframe a x q) p = if p = q then 1 else 0
  sframe_scoord : ∀ a : iota, ∀ x ∈ U a, ∀ psi : Spinor x,
    (∑ p : Fin (spinorRank n), scoord a x psi p • sframe a x p) = psi
  sframe_trans : ∀ a b : iota, ∀ x ∈ U a ∩ U b, ∀ q : Fin (spinorRank n),
    sframe b x q = ∑ p : Fin (spinorRank n), transSpin a b x p q • sframe a x p
  sInner : (x : M) → Spinor x → Spinor x → ℂ
  sInner_local : ∀ a : iota, ∀ x ∈ U a, ∀ psi phi : Spinor x,
    sInner x psi phi =
      ∑ p : Fin (spinorRank n), starRingEnd ℂ (scoord a x psi p) * scoord a x phi p
  cliff : (x : M) → TangentSpace (𝓡 n) x →ₗ[ℝ] (Spinor x →ₗ[ℂ] Spinor x)
  cliff_frame : ∀ a : iota, ∀ x ∈ U a, ∀ (i : Fin n) (q : Fin (spinorRank n)),
    cliff x (frame a i x) (sframe a x q) =
      ∑ p : Fin (spinorRank n), gamma i p q • sframe a x p
  spinNabla : VectorField n M → ((x : M) → Spinor x) → (x : M) → Spinor x
  spinNabla_local : ∀ (a : iota) (X : VectorField n M) (psi : (x : M) → Spinor x),
    IsSmoothVectorField n M X →
    (∀ (b : iota) (p : Fin (spinorRank n)),
      ContMDiffOn (𝓡 n) 𝓘(ℝ, ℂ) ∞ (fun y => scoord b y (psi y) p) (U b)) →
    ∀ x ∈ U a,
      spinNabla X psi x =
        (∑ p : Fin (spinorRank n),
          dirDerivC n M (fun y => scoord a y (psi y) p) x (X x) • sframe a x p) +
        ((1 / 4 : ℂ)) • ∑ i : Fin n, ∑ j : Fin n,
          (g x (nabla X (frame a i) x) (frame a j x) : ℂ) •
            cliff x (frame a i x) (cliff x (frame a j x) (psi x))

/-- Smoothness of a section `psi` of the complex spinor bundle `Spinor`. -/
def IsSmoothSpinor (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {g : TensorField02 n M} {nabla : AffineConnection n M}
    {Spinor : M → Type} [∀ x, AddCommGroup (Spinor x)] [∀ x, Module ℂ (Spinor x)]
    (S : RiemannianSpinStructure n M g nabla Spinor)
    (psi : (x : M) → Spinor x) : Prop :=
  ∀ (a : S.iota) (p : Fin (spinorRank n)),
    ContMDiffOn (𝓡 n) 𝓘(ℝ, ℂ) ∞ (fun x => S.scoord a x (psi x) p) (S.U a)

/-- A (nontrivial) Killing spinor `sigma` on `(M, g)` with nonzero Killing constant `c in C`:
`sigma` is smooth, not identically zero, and `nabla_X sigma = c (X . sigma)` for every smooth
vector field `X`. -/
def IsKillingSpinor (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {g : TensorField02 n M} {nabla : AffineConnection n M}
    {Spinor : M → Type} [∀ x, AddCommGroup (Spinor x)] [∀ x, Module ℂ (Spinor x)]
    (S : RiemannianSpinStructure n M g nabla Spinor)
    (sigma : (x : M) → Spinor x) (c : ℂ) : Prop :=
  IsSmoothSpinor n M S sigma ∧
  (∃ x : M, sigma x ≠ 0) ∧
  c ≠ 0 ∧
  ∀ X : VectorField n M, IsSmoothVectorField n M X →
    ∀ x : M, S.spinNabla X sigma x = c • S.cliff x (X x) (sigma x)

/-- A `(1, 1)`-tensor field `h : TM -> TM` on `M`. -/
def EndField (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] : Type _ :=
  (x : M) → TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x

/-- Smoothness of a `(1, 1)`-tensor field `h : TM -> TM`. -/
def IsSmoothEndField (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (h : EndField n M) : Prop :=
  ∀ V : VectorField n M, IsSmoothVectorField n M V →
    IsSmoothVectorField n M (fun x => h x (V x))

/-- Symmetry of `h : TM -> TM` with respect to `g`: `g(h(u), v) = g(u, h(v))`. -/
def IsSymmetricEnd (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (g : TensorField02 n M) (h : EndField n M) : Prop :=
  ∀ (x : M) (u v : TangentSpace (𝓡 n) x), g x (h x u) v = g x u (h x v)

/-- Trace-freeness of `h : TM -> TM`: `tr(h) = sum_{i = 1}^n g(h(e_i), e_i) = 0`. -/
def IsTraceFreeEnd (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (g : TensorField02 n M) (h : EndField n M) : Prop :=
  ∀ (x : M) (e : Fin n → TangentSpace (𝓡 n) x),
    IsOrthonormalFrameAt n M g x e →
      ∑ i : Fin n, g x (h x (e i)) (e i) = 0

/-- Covariant derivative `((nabla_X h)(Y))(x) = (nabla_X (h(Y)))(x) - h_x((nabla_X Y)(x))`. -/
noncomputable def covDerivEnd (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (nabla : AffineConnection n M) (h : EndField n M)
    (X Y : VectorField n M) : VectorField n M :=
  fun x => nabla X (fun y => h y (Y y)) x - h x (nabla X Y x)

/-- Divergence-freeness of `h : TM -> TM`: `sum_{i = 1}^n (nabla_{e_i} h)(e_i) = 0` at every
point `x` and for every smooth frame orthonormal at `x`. -/
def IsDivergenceFreeEnd (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : TensorField02 n M) (nabla : AffineConnection n M) (h : EndField n M) : Prop :=
  ∀ (x : M) (E : Fin n → VectorField n M),
    (∀ i : Fin n, IsSmoothVectorField n M (E i)) →
    IsOrthonormalFrameAt n M g x (fun i => E i x) →
      ∑ i : Fin n, covDerivEnd n M nabla h (E i) (E i) x = 0

/-- Parallelism of `h : TM -> TM`, i.e., `nabla h = 0` identically. -/
def IsParallelEnd (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (nabla : AffineConnection n M) (h : EndField n M) : Prop :=
  ∀ X Y : VectorField n M,
    IsSmoothVectorField n M X → IsSmoothVectorField n M Y →
      ∀ x : M, covDerivEnd n M nabla h X Y x = 0

/-- Vanishing of `sum_{i = 1}^n ((nabla_{e_i} h)(Y)) . (nabla_{e_i} sigma)` at every point `x`,
for every smooth vector field `Y`, and for every smooth frame `(E_1, ..., E_n)` orthonormal
at `x`. -/
def HasZeroSpinorContraction (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : TensorField02 n M) (nabla : AffineConnection n M)
    {Spinor : M → Type} [∀ x, AddCommGroup (Spinor x)] [∀ x, Module ℂ (Spinor x)]
    (S : RiemannianSpinStructure n M g nabla Spinor)
    (sigma : (x : M) → Spinor x) (h : EndField n M) : Prop :=
  ∀ (x : M) (E : Fin n → VectorField n M) (Y : VectorField n M),
    (∀ i : Fin n, IsSmoothVectorField n M (E i)) →
    IsSmoothVectorField n M Y →
    IsOrthonormalFrameAt n M g x (fun i => E i x) →
      ∑ i : Fin n,
        S.cliff x (covDerivEnd n M nabla h (E i) Y x) (S.spinNabla (E i) sigma x) = 0

/-- Does there exist a positive-dimensional smooth connected Riemannian spin manifold `(M, g)`
admitting a Killing spinor `sigma` (with nonzero Killing constant `c`) and a smooth symmetric,
trace-free, divergence-free `(1, 1)`-tensor field `h : TM -> TM` such that
`sum_{i = 1}^n ((nabla_{e_i} h)(Y)) . (nabla_{e_i} sigma) = 0` for every `Y`, while
`nabla h` is not identically zero? -/
theorem main :
    ∃ (n : ℕ) (_ : 1 ≤ n)
      (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : SecondCountableTopology M) (_ : ConnectedSpace M) (_ : Nonempty M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M) (_ : IsManifold (𝓡 n) ∞ M)
      (g : TensorField02 n M) (nabla : AffineConnection n M)
      (_ : IsRiemannianMetric n M g) (_ : IsLeviCivitaConnection n M g nabla)
      (Spinor : M → Type) (_ : ∀ x, AddCommGroup (Spinor x))
      (_ : ∀ x, Module ℂ (Spinor x))
      (S : RiemannianSpinStructure n M g nabla Spinor)
      (sigma : (x : M) → Spinor x) (c : ℂ) (_ : IsKillingSpinor n M S sigma c)
      (h : EndField n M),
      IsSmoothEndField n M h ∧
      IsSymmetricEnd n M g h ∧
      IsTraceFreeEnd n M g h ∧
      IsDivergenceFreeEnd n M g nabla h ∧
      HasZeroSpinorContraction n M g nabla S sigma h ∧
      ¬ IsParallelEnd n M nabla h := by
  sorry

end OMA.S_mo_81900
