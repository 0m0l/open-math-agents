import Mathlib

/-!
# Sectional and holomorphic sectional curvature determine algebraic curvature tensors

Source: https://mathoverflow.net/questions/288257 (question body, paragraphs 2 and 3)

The question recalls two classical uniqueness facts:
1. On a Riemannian manifold, the sectional curvature completely determines the
   Riemann curvature tensor.
2. On a Kähler manifold, the holomorphic sectional curvature completely determines
   the Chern curvature tensor, and hence the Riemann curvature tensor.

We formalize both statements pointwise in the algebraic curvature tensor model on an
arbitrary real inner product space `V` (with no finite-dimensionality assumption):
- An algebraic curvature tensor `R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ` satisfies
  skew-symmetry in `(1,2)` and `(3,4)`, pair symmetry, and the first Bianchi identity.
  With `secCurv R x y = R x y y x / (‖x‖^2 * ‖y‖^2 - ⟪x, y⟫_ℝ^2)`, two algebraic
  curvature tensors with equal sectional curvature on all linearly independent pairs
  are equal.
- Given an orthogonal complex structure `J : V →ₗ[ℝ] V` (`J² = -id`,
  `⟪J x, J y⟫_ℝ = ⟪x, y⟫_ℝ`), a Kähler algebraic curvature tensor additionally satisfies
  `R (J x) (J y) z w = R x y z w`. Its complexified Chern curvature tensor is
  `chernCurv J R u v z w = (1/4) * (R u v z w - R u (J v) z (J w) + i * (R u (J v) z w + R u v z (J w)))`
  (satisfying `chernCurv J R u u u u = (1/4) * R u (J u) (J u) u`), and its holomorphic
  sectional curvature is `holSecCurv J R x = R x (J x) (J x) x / ‖x‖^4`.
  Two Kähler algebraic curvature tensors with equal holomorphic sectional curvature on
  all nonzero vectors have equal Riemann tensors and equal Chern curvature tensors
  (and the Chern curvature tensor is `ℂ`-linear in `u, z` and `ℂ`-antilinear in `v, w`
  under `J`, with Kähler symmetry `Θ u v z w = Θ z v u w`).

Not stated: the differential-geometric equivalence that the Chern and Levi-Civita
connections coincide iff `ω` is Kähler, nor the sign-comparison questions asked in the
thread (positive/negative HSC vs HBC, Hirzebruch manifolds, tube domains, KE metrics).

Credit: @yhay81
-/

namespace OMA.S_mo_288257

open scoped InnerProductSpace

/-- Algebraic curvature tensor on a real vector space `V`. -/
def IsAlgCurvatureTensor {V : Type*} [AddCommGroup V] [Module ℝ V]
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop :=
  (∀ x y z w, R x y z w = -R y x z w) ∧
  (∀ x y z w, R x y z w = -R x y w z) ∧
  (∀ x y z w, R x y z w = R z w x y) ∧
  (∀ x y z w, R x y z w + R y z x w + R z x y w = 0)

/-- Orthogonal complex structure on a real inner product space `V`. -/
def IsOrthComplexStruct {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (J : V →ₗ[ℝ] V) : Prop :=
  (∀ x, J (J x) = -x) ∧
  (∀ x y, ⟪J x, J y⟫_ℝ = ⟪x, y⟫_ℝ)

/-- Kähler algebraic curvature tensor: algebraic curvature tensor invariant under `J`. -/
def IsKahlerCurvatureTensor {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (J : V →ₗ[ℝ] V) (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop :=
  IsAlgCurvatureTensor R ∧ ∀ x y z w, R (J x) (J y) z w = R x y z w

/-- Sectional curvature `R(x, y, y, x) / (‖x‖² ‖y‖² - ⟪x, y⟫²)`. -/
noncomputable def secCurv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x y : V) : ℝ :=
  R x y y x / (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2)

/-- Holomorphic sectional curvature `R(x, Jx, Jx, x) / ‖x‖⁴`. -/
noncomputable def holSecCurv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (J : V →ₗ[ℝ] V) (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x : V) : ℝ :=
  R x (J x) (J x) x / ‖x‖ ^ 4

/-- Complexified Chern curvature tensor `R(Z, W̄, X, Ȳ)` for `Z = (u - iJu)/2`, etc. -/
noncomputable def chernCurv {V : Type*} [AddCommGroup V] [Module ℝ V]
    (J : V →ₗ[ℝ] V) (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (u v z w : V) : ℂ :=
  ⟨(R u v z w - R u (J v) z (J w)) / 4,
   (R u (J v) z w + R u v z (J w)) / 4⟩

theorem main :
    (∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      (R₁ R₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ),
      IsAlgCurvatureTensor R₁ → IsAlgCurvatureTensor R₂ →
      (∀ x y : V, ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2 ≠ 0 → secCurv R₁ x y = secCurv R₂ x y) →
      R₁ = R₂) ∧
    (∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      (J : V →ₗ[ℝ] V) (R₁ R₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ),
      IsOrthComplexStruct J →
      IsKahlerCurvatureTensor J R₁ → IsKahlerCurvatureTensor J R₂ →
      (∀ x : V, x ≠ 0 → holSecCurv J R₁ x = holSecCurv J R₂ x) →
      R₁ = R₂ ∧
      (∀ u v z w, chernCurv J R₁ u v z w = chernCurv J R₂ u v z w) ∧
      (∀ u v z w,
        chernCurv J R₁ (J u) v z w = Complex.I * chernCurv J R₁ u v z w ∧
        chernCurv J R₁ u (J v) z w = -Complex.I * chernCurv J R₁ u v z w ∧
        chernCurv J R₁ u v (J z) w = Complex.I * chernCurv J R₁ u v z w ∧
        chernCurv J R₁ u v z (J w) = -Complex.I * chernCurv J R₁ u v z w ∧
        chernCurv J R₁ u v z w = chernCurv J R₁ z v u w ∧
        chernCurv J R₁ u u u u = ⟨R₁ u (J u) (J u) u / 4, 0⟩)) := by
  sorry

end OMA.S_mo_288257
