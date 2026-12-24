import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Topology.Covering.Basic

open scoped Manifold ContDiff

namespace OMA.S_mo_461285

/-- The standard `n`-dimensional Euclidean model space `R^n`. -/
abbrev ModelSpace (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- A smooth Riemannian metric on a manifold modeled on `R^n`: a smoothly varying, symmetric,
positive-definite real bilinear form on each tangent space. -/
structure RiemannianMetric (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (ModelSpace n) M] where
  /-- The inner product on each tangent space `T_x M`. -/
  inner : ∀ x : M, TangentSpace (𝓡 n) x →ₗ[ℝ] TangentSpace (𝓡 n) x →ₗ[ℝ] ℝ
  /-- Symmetry of the inner product on each tangent space. -/
  symm : ∀ (x : M) (u v : TangentSpace (𝓡 n) x), inner x u v = inner x v u
  /-- Positive-definiteness of the inner product on each tangent space. -/
  pos : ∀ (x : M) (v : TangentSpace (𝓡 n) x), v ≠ 0 → 0 < inner x v v
  /-- Smoothness of the metric components in every chart of the atlas. -/
  smooth :
    ∀ e ∈ atlas (ModelSpace n) M, ∀ u v : ModelSpace n,
      ContDiffOn ℝ ∞
        (fun y =>
          inner (e.symm y) (mfderiv (𝓡 n) (𝓡 n) e.symm y u) (mfderiv (𝓡 n) (𝓡 n) e.symm y v))
        e.target

/-- A smooth diffeomorphism `f : M₁ → M₂` is a Riemannian isometry if its differential preserves
the Riemannian metric on every tangent space. -/
def IsRiemannianIsometry {n : ℕ} {M₁ : Type*} [TopologicalSpace M₁]
    [ChartedSpace (ModelSpace n) M₁] {M₂ : Type*} [TopologicalSpace M₂]
    [ChartedSpace (ModelSpace n) M₂] (g₁ : RiemannianMetric n M₁)
    (g₂ : RiemannianMetric n M₂) (f : M₁ ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M₂) : Prop :=
  ∀ (x : M₁) (u v : TangentSpace (𝓡 n) x),
    g₂.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x u) (mfderiv (𝓡 n) (𝓡 n) f x v) = g₁.inner x u v

/-- A smooth diffeomorphism `f : M → M` is conformal if it preserves the Riemannian metric up to
a positive scalar factor at every point (equivalently, preserves the induced conformal
structure). -/
def IsConformalDiffeomorph {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ModelSpace n) M] (g : RiemannianMetric n M)
    (f : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M) : Prop :=
  ∃ c : M → ℝ, (∀ x : M, 0 < c x) ∧
    ∀ (x : M) (u v : TangentSpace (𝓡 n) x),
      g.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x u) (mfderiv (𝓡 n) (𝓡 n) f x v) =
        c x * g.inner x u v

/-- The isometry group `Iso(M)` of a Riemannian manifold `(M, g)` inside its group of smooth
self-diffeomorphisms. -/
def isometryGroup {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (ModelSpace n) M]
    (g : RiemannianMetric n M) : Set (M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M) :=
  {f | IsRiemannianIsometry g g f}

/-- The conformal group `Conf(M)` of a Riemannian manifold `(M, g)` inside its group of smooth
self-diffeomorphisms. -/
def conformalGroup {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (ModelSpace n) M]
    (g : RiemannianMetric n M) : Set (M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M) :=
  {f | IsConformalDiffeomorph g f}

/-- A Riemannian manifold `(M, g)` is homogeneous if `Iso(M)` acts transitively on `M`. -/
def IsHomogeneousRiemannian {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ModelSpace n) M] (g : RiemannianMetric n M) : Prop :=
  ∀ x y : M, ∃ f ∈ isometryGroup g, f x = y

/-- A map `p : Mtilde → M` is a universal Riemannian covering of `(M, g)` if `Mtilde` is connected
and simply connected and `p` is a smooth covering map that is a local Riemannian isometry. -/
def IsUniversalRiemannianCover {n : ℕ} {Mtilde : Type*} [TopologicalSpace Mtilde]
    [ChartedSpace (ModelSpace n) Mtilde] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ModelSpace n) M] (gtilde : RiemannianMetric n Mtilde)
    (g : RiemannianMetric n M) (p : Mtilde → M) : Prop :=
  ConnectedSpace Mtilde ∧ SimplyConnectedSpace Mtilde ∧ IsCoveringMap p ∧
    ContMDiff (𝓡 n) (𝓡 n) ∞ p ∧
    ∀ (x : Mtilde) (u v : TangentSpace (𝓡 n) x),
      g.inner (p x) (mfderiv (𝓡 n) (𝓡 n) p x u) (mfderiv (𝓡 n) (𝓡 n) p x v) =
        gtilde.inner x u v

/-- `(M, g)` is isometric to flat Euclidean space `E^n`. -/
def IsIsometricToEuclidean {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ModelSpace n) M] (g : RiemannianMetric n M) : Prop :=
  ∃ f : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ ModelSpace n,
    ∀ (x : M) (u v : TangentSpace (𝓡 n) x),
      @inner ℝ (ModelSpace n) _ (mfderiv (𝓡 n) (𝓡 n) f x u) (mfderiv (𝓡 n) (𝓡 n) f x v) =
        g.inner x u v

/-- `(M, g)` is isometric to a round `n`-sphere `S^n` of some positive radius `r > 0` with the
induced Euclidean metric from `R^(n + 1)`. -/
def IsIsometricToRoundSphere {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ModelSpace n) M] (g : RiemannianMetric n M) : Prop :=
  ∃ r : ℝ, 0 < r ∧
    ∃ φ : M → ModelSpace (n + 1),
      Function.Injective φ ∧
      Set.range φ = Metric.sphere (0 : ModelSpace (n + 1)) r ∧
      ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ φ ∧
      ∀ (x : M) (u v : TangentSpace (𝓡 n) x),
        @inner ℝ (ModelSpace (n + 1)) _
          (mfderiv (𝓡 n) (𝓡 (n + 1)) φ x u)
          (mfderiv (𝓡 n) (𝓡 (n + 1)) φ x v) = g.inner x u v

/-- Every connected locally homogeneous Riemannian manifold (one whose universal Riemannian cover
`Mtilde` admits a transitive action of `Iso(Mtilde)`) whose universal cover is isometric neither
to flat Euclidean space `E^n` nor to a round sphere `S^n` has `Conf(M) = Iso(M)`. -/
theorem main :
    ∀ (n : ℕ)
      (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ConnectedSpace M] [ChartedSpace (ModelSpace n) M] [IsManifold (𝓡 n) ∞ M]
      (g : RiemannianMetric n M)
      (Mtilde : Type) [TopologicalSpace Mtilde] [T2Space Mtilde]
      [SecondCountableTopology Mtilde] [ChartedSpace (ModelSpace n) Mtilde]
      [IsManifold (𝓡 n) ∞ Mtilde]
      (gtilde : RiemannianMetric n Mtilde) (p : Mtilde → M),
      IsUniversalRiemannianCover gtilde g p →
      IsHomogeneousRiemannian gtilde →
      ¬ IsIsometricToEuclidean gtilde →
      ¬ IsIsometricToRoundSphere gtilde →
      conformalGroup g = isometryGroup g := by
  sorry

end OMA.S_mo_461285
