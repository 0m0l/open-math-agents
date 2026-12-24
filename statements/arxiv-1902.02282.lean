import Mathlib

/-!
# Distributional Lie bracket, Jacobi identity, and symmetries of the Riemann curvature tensor

Source: https://arxiv.org/abs/1902.02282
Nicola Gigli, "Riemann curvature tensor on RCD spaces", Section 3 (Lemma `eq:divle`,
Proposition "Jacobi identity", Definition of distributional curvature tensor, and
Proposition "Symmetries of the curvature", eqs. `eq:r1`, `eq:r2`, `eq:r3`, and `eq:zw`).

Conventions and honest notes:
- We formalize the algebraic calculus on an abstract `TestCalculus` structure `(F, V)`
  modeling `(Test(X), TestV(X))`: `F` is a commutative `ℝ`-algebra with linear integral
  `int : F →ₗ[ℝ] ℝ`; `V` is an `F`-module (with compatible `ℝ`-module structure) spanned
  over `F` by `Set.range grad`; `ip : V →ₗ[F] V →ₗ[F] F` is a symmetric `F`-bilinear inner
  product; `grad : F →ₗ[ℝ] V` satisfies the Leibniz rule; `div : V →ₗ[ℝ] F` satisfies
  integration by parts and the divergence Leibniz rule; and `cov : V →ₗ[ℝ] V →ₗ[ℝ] V` is a
  metric-compatible covariant derivative with symmetric Hessian (hence torsion-free with
  `bracket X Y := cov X Y - cov Y X`).
- The distributional covariant derivative `bnabla_ext X dX Y W` and distributional Lie
  bracket `distrlie_ext X dX Y W` are defined directly from eq. `eq:defbnabla`.
- In `eq:divle`, `div_br h X Y := div (div (h • Y) • X - div (h • X) • Y)` represents
  `div (h • [X, Y])` via its weak characterization
  `int (f * div_br h X Y) = - int (h * act (bracket X Y) f)`.
- The main theorem establishes:
  1. Consistency of `bnabla` with `cov` (eq. `eq:conscov`).
  2. Weak divergence formula for `h • [X, Y]` (eq. `eq:divle`).
  3. The formula `eq:lief` for the distributional Lie bracket on `g • grad f`.
  4. The distributional Jacobi identity.
  5. All curvature symmetries: skew-symmetry in `(X, Y)` (eq. `eq:r1` first part),
     skew-symmetry in `(Z, W)` (eq. `eq:zw`), pair symmetry (eq. `eq:r1` second part),
     the first Bianchi identity (eq. `eq:r2`), and `F`-multilinearity in all four
     slots (eq. `eq:r3`).
- What is NOT stated: existence of test functions/vectors on an actual `RCD(K, ∞)` space
  or the analytical `L²`/`L^∞` integrability bounds and density arguments.

Credit: @yhay81
-/

namespace OMA.S_arxiv_1902_02282

/-- Algebraic abstraction of Gigli's test-function / test-vector-field calculus on an
`RCD(K, ∞)` space. -/
structure TestCalculus where
  F : Type
  V : Type
  [commRingF : CommRing F]
  [algebraRF : Algebra ℝ F]
  [addCommGroupV : AddCommGroup V]
  [moduleRV : Module ℝ V]
  [moduleFV : Module F V]
  [scalarTower : IsScalarTower ℝ F V]
  int : F →ₗ[ℝ] ℝ
  ip : V →ₗ[F] V →ₗ[F] F
  ip_symm : ∀ X Y : V, ip X Y = ip Y X
  grad : F →ₗ[ℝ] V
  grad_mul : ∀ f g : F, grad (f * g) = f • grad g + g • grad f
  span_grad : ∀ W : V, W ∈ Submodule.span F (Set.range grad)
  div : V →ₗ[ℝ] F
  ibp : ∀ (f : F) (X : V), int (f * div X) = - int (ip X (grad f))
  div_smul : ∀ (f : F) (X : V), div (f • X) = f * div X + ip X (grad f)
  cov : V →ₗ[ℝ] V →ₗ[ℝ] V
  cov_smul_left : ∀ (f : F) (X Y : V), cov (f • X) Y = f • cov X Y
  cov_smul_right : ∀ (f : F) (X Y : V), cov X (f • Y) = ip X (grad f) • Y + f • cov X Y
  metric_compat : ∀ X Y Z : V, ip X (grad (ip Y Z)) = ip (cov X Y) Z + ip Y (cov X Z)
  hess_symm : ∀ (f : F) (X Y : V), ip (cov X (grad f)) Y = ip (cov Y (grad f)) X

instance (C : TestCalculus) : CommRing C.F := C.commRingF
instance (C : TestCalculus) : Algebra ℝ C.F := C.algebraRF
instance (C : TestCalculus) : AddCommGroup C.V := C.addCommGroupV
instance (C : TestCalculus) : Module ℝ C.V := C.moduleRV
instance (C : TestCalculus) : Module C.F C.V := C.moduleFV
instance (C : TestCalculus) : IsScalarTower ℝ C.F C.V := C.scalarTower

namespace TestCalculus

variable (C : TestCalculus)

/-- Directional derivative `X(f) = ⟨X, ∇f⟩`. -/
def act (X : C.V) (f : C.F) : C.F :=
  C.ip X (C.grad f)

/-- Lie bracket `[X, Y] = ∇_X Y - ∇_Y X`. -/
def bracket (X Y : C.V) : C.V :=
  C.cov X Y - C.cov Y X

/-- The candidate expression `div(div(hY) X - div(hX) Y)` for `div(h[X, Y])`. -/
def divBr (h : C.F) (X Y : C.V) : C.F :=
  C.div (C.div (h • Y) • X - C.div (h • X) • Y)

/-- Distributional covariant derivative `∇_X Y (W)` given `dX = div(X)`. -/
def bnablaExt (X : C.V) (dX : C.F) (Y W : C.V) : ℝ :=
  C.int (- C.ip (C.cov X W) Y - C.ip Y W * dX)

/-- Distributional covariant derivative for `X, Y ∈ TestV`. -/
def bnabla (X Y W : C.V) : ℝ :=
  C.bnablaExt X (C.div X) Y W

/-- Distributional Lie bracket `[X, Y](W)` given `dX = div(X)`. -/
def distrlieExt (X : C.V) (dX : C.F) (Y W : C.V) : ℝ :=
  C.bnablaExt X dX Y W - C.bnabla Y X W

/-- Distributional curvature tensor `R(X, Y)Z(W)`. -/
def R_up (X Y Z W : C.V) : ℝ :=
  C.bnabla X (C.cov Y Z) W - C.bnabla Y (C.cov X Z) W -
    C.bnablaExt (C.bracket X Y) (C.divBr 1 X Y) Z W

/-- Distributional Riemann curvature tensor `R(X, Y, Z, W)(f) = R(X, Y)Z(f W)`. -/
def R_down (X Y Z W : C.V) (f : C.F) : ℝ :=
  C.R_up X Y Z (f • W)

end TestCalculus

theorem main :
    ∀ (C : TestCalculus),
      (∀ X Y W : C.V, C.bnabla X Y W = C.int (C.ip (C.cov X Y) W)) ∧
      (∀ (h f : C.F) (X Y : C.V),
        C.int (f * C.divBr h X Y) = - C.int (h * C.act (C.bracket X Y) f)) ∧
      (∀ (X : C.V) (dX : C.F) (Y : C.V) (f g : C.F),
        (∀ h : C.F, C.int (h * dX) = - C.int (C.act X h)) →
        C.distrlieExt X dX Y (g • C.grad f) =
          C.int (- C.act X g * C.act Y f - g * C.act Y f * dX +
            C.act Y g * C.act X f + g * C.act X f * C.div Y)) ∧
      (∀ (X Y Z : C.V) (W : C.V),
        C.distrlieExt (C.bracket X Y) (C.divBr 1 X Y) Z W +
          C.distrlieExt (C.bracket Y Z) (C.divBr 1 Y Z) X W +
          C.distrlieExt (C.bracket Z X) (C.divBr 1 Z X) Y W = 0) ∧
      (∀ (X Y Z W : C.V) (f g : C.F),
        C.R_down X Y Z W f = - C.R_down Y X Z W f ∧
        C.R_down X Y Z W f = - C.R_down X Y W Z f ∧
        C.R_down X Y Z W f = C.R_down Z W X Y f ∧
        C.R_up X Y Z W + C.R_up Y Z X W + C.R_up Z X Y W = 0 ∧
        C.R_down X Y Z W (f * g) = C.R_down (f • X) Y Z W g ∧
        C.R_down X Y Z W (f * g) = C.R_down X (f • Y) Z W g ∧
        C.R_down X Y Z W (f * g) = C.R_down X Y (f • Z) W g ∧
        C.R_down X Y Z W (f * g) = C.R_down X Y Z (f • W) g) := by
  sorry

end OMA.S_arxiv_1902_02282
