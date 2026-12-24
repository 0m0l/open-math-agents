import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Perturbations of the d-bar-Neumann Laplacian

Let `Omega` in `C^n` (`n >= 2`) be a smooth, bounded, strongly pseudoconvex domain, let `H_0` be
the Hilbert space of square-integrable `(0, 1)`-forms on `Omega`, and let `L : D(L) -> H_0` be the
unbounded self-adjoint d-bar-Neumann Laplacian `dbar dbar* + dbar* dbar` (Taylor, PDE II, Ch. 12.3).
For any smooth first-order differential operator `X` sending `(0, 1)`-forms to `(0, 1)`-forms, is
the perturbed operator `L + X : D(L) -> H_0` necessarily Fredholm?

Source: https://mathoverflow.net/questions/403871
-/

namespace OMA.S_mo_403871

/-- Real Euclidean space `R^(2n)` underlying `C^n` via `z_j = x_(2j) + i x_(2j+1)`. -/
abbrev Rn (n : ℕ) : Type := EuclideanSpace ℝ (Fin (2 * n))

/-- Index `2j` of the real part of the `j`-th complex coordinate in `R^(2n)`. -/
def coordRe (n : ℕ) (j : Fin n) : Fin (2 * n) :=
  ⟨2 * j.1, Nat.mul_lt_mul_of_pos_left j.2 Nat.two_pos⟩

/-- Index `2j + 1` of the imaginary part of the `j`-th complex coordinate in `R^(2n)`. -/
def coordIm (n : ℕ) (j : Fin n) : Fin (2 * n) :=
  ⟨2 * j.1 + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * j.1 + 1))
    (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt j.2))⟩

/-- Real directional derivative of `f : R^(2n) -> C` along the `alpha`-th standard basis vector. -/
noncomputable def realPartial (n : ℕ) (f : Rn n → ℂ) (α : Fin (2 * n)) (x : Rn n) : ℂ :=
  fderiv ℝ f x (EuclideanSpace.single α (1 : ℝ))

/-- Holomorphic Wirtinger derivative `(1/2)(d/dx_(2j) - i d/dx_(2j+1))`. -/
noncomputable def wirtingerZ (n : ℕ) (f : Rn n → ℂ) (j : Fin n) (x : Rn n) : ℂ :=
  (2 : ℂ)⁻¹ * (realPartial n f (coordRe n j) x - Complex.I * realPartial n f (coordIm n j) x)

/-- Antiholomorphic Wirtinger derivative `(1/2)(d/dx_(2j) + i d/dx_(2j+1))`. -/
noncomputable def wirtingerZBar (n : ℕ) (f : Rn n → ℂ) (j : Fin n) (x : Rn n) : ℂ :=
  (2 : ℂ)⁻¹ * (realPartial n f (coordRe n j) x + Complex.I * realPartial n f (coordIm n j) x)

/-- A smooth, bounded, strongly pseudoconvex domain `Omega` in `C^n`: a bounded connected open set
admitting a smooth defining function `rho` with `Omega = {rho < 0}`, `bdry Omega = {rho = 0}`,
nonvanishing differential on `bdry Omega`, and strictly positive-definite Levi form on the complex
tangent space at every boundary point. -/
def IsSmoothBoundedStronglyPseudoconvexDomain (n : ℕ) (Ω : Set (Rn n)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
  ∃ ρ : Rn n → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) ρ ∧
    Ω = {x | ρ x < 0} ∧
    frontier Ω = {x | ρ x = 0} ∧
    (∀ x ∈ frontier Ω, fderiv ℝ ρ x ≠ 0) ∧
    (∀ x ∈ frontier Ω, ∀ w : Fin n → ℂ, w ≠ 0 →
      (∑ j : Fin n, wirtingerZ n (fun y => (ρ y : ℂ)) j x * w j = 0) →
      0 < (∑ j : Fin n, ∑ k : Fin n,
        wirtingerZ n (wirtingerZBar n (fun y => (ρ y : ℂ)) k) j x *
          w j * starRingEnd ℂ (w k)).re)

/-- Smooth complex-valued test functions compactly supported inside `Omega`. -/
def IsSmoothCompactSupp (n : ℕ) (Ω : Set (Rn n)) (ψ : Rn n → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ω

/-- Fiber of `(0, 1)`-forms on `C^n` in the standard orthonormal basis `dzbar_j`. -/
abbrev Form01 (n : ℕ) : Type := EuclideanSpace ℂ (Fin n)

/-- Strictly increasing index pairs `(j, k)` with `j < k` indexing `dzbar_j ^ dzbar_k`. -/
abbrev Pair02 (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

/-- Fiber of `(0, 2)`-forms on `C^n` in the standard orthonormal basis `dzbar_j ^ dzbar_k`. -/
abbrev Form02 (n : ℕ) : Type := EuclideanSpace ℂ (Pair02 n)

/-- Hilbert space of square-integrable `(0, 0)`-forms (functions) on `Omega`. -/
abbrev H00 (n : ℕ) (Ω : Set (Rn n)) : Type :=
  MeasureTheory.Lp ℂ 2 (MeasureTheory.volume.restrict Ω)

/-- Hilbert space `H_0` of square-integrable `(0, 1)`-forms on `Omega`. -/
abbrev H01 (n : ℕ) (Ω : Set (Rn n)) : Type :=
  MeasureTheory.Lp (Form01 n) 2 (MeasureTheory.volume.restrict Ω)

/-- Hilbert space of square-integrable `(0, 2)`-forms on `Omega`. -/
abbrev H02 (n : ℕ) (Ω : Set (Rn n)) : Type :=
  MeasureTheory.Lp (Form02 n) 2 (MeasureTheory.volume.restrict Ω)

/-- Maximal closed weak `dbar` operator from `L^2(Omega)` to `L^2(Omega, Lambda^(0, 1))`. -/
def HasDBar0 (n : ℕ) (Ω : Set (Rn n)) (f : H00 n Ω) (u : H01 n Ω) : Prop :=
  ∀ (j : Fin n) (ψ : Rn n → ℂ), IsSmoothCompactSupp n Ω ψ →
    (∫ x in Ω, u x j * ψ x) = - ∫ x in Ω, f x * wirtingerZBar n ψ j x

/-- Maximal closed weak `dbar` operator from `L^2(Omega, Lambda^(0, 1))` to
`L^2(Omega, Lambda^(0, 2))`. -/
def HasDBar1 (n : ℕ) (Ω : Set (Rn n)) (u : H01 n Ω) (w : H02 n Ω) : Prop :=
  ∀ (p : Pair02 n) (ψ : Rn n → ℂ), IsSmoothCompactSupp n Ω ψ →
    (∫ x in Ω, w x p * ψ x) =
      - ∫ x in Ω, (u x p.1.2 * wirtingerZBar n ψ p.1.1 x -
        u x p.1.1 * wirtingerZBar n ψ p.1.2 x)

/-- Hilbert-space adjoint `dbar*` from `L^2(Omega, Lambda^(0, 1))` to `L^2(Omega)`, encoding the
first d-bar-Neumann boundary condition. -/
def HasDBar0Adj (n : ℕ) (Ω : Set (Rn n)) (u : H01 n Ω) (g : H00 n Ω) : Prop :=
  ∀ (f : H00 n Ω) (v : H01 n Ω), HasDBar0 n Ω f v → inner ℂ v u = inner ℂ f g

/-- Hilbert-space adjoint `dbar*` from `L^2(Omega, Lambda^(0, 2))` to `L^2(Omega, Lambda^(0, 1))`,
encoding the second d-bar-Neumann boundary condition. -/
def HasDBar1Adj (n : ℕ) (Ω : Set (Rn n)) (w : H02 n Ω) (y : H01 n Ω) : Prop :=
  ∀ (u : H01 n Ω) (v : H02 n Ω), HasDBar1 n Ω u v → inner ℂ v w = inner ℂ u y

/-- Graph relation `L u = y` of the unbounded self-adjoint d-bar-Neumann Laplacian
`L = dbar dbar* + dbar* dbar` on `H_0 = L^2(Omega, Lambda^(0, 1))` with domain
`D(L) = {u in D(dbar) cap D(dbar*) : dbar* u in D(dbar) and dbar u in D(dbar*)}`. -/
def HasDBarNeumannLap (n : ℕ) (Ω : Set (Rn n)) (u y : H01 n Ω) : Prop :=
  ∃ (g : H00 n Ω) (y₀ : H01 n Ω) (w : H02 n Ω) (y₁ : H01 n Ω),
    HasDBar0Adj n Ω u g ∧ HasDBar0 n Ω g y₀ ∧
    HasDBar1 n Ω u w ∧ HasDBar1Adj n Ω w y₁ ∧
    y = y₀ + y₁

/-- Weak `L^2` first-order real coordinate derivative `d_(alpha) u_k = g` on `Omega`. -/
def HasWeakPartial (n : ℕ) (Ω : Set (Rn n)) (u : H01 n Ω) (k : Fin n)
    (α : Fin (2 * n)) (g : H00 n Ω) : Prop :=
  ∀ ψ : Rn n → ℂ, IsSmoothCompactSupp n Ω ψ →
    (∫ x in Ω, g x * ψ x) = - ∫ x in Ω, u x k * realPartial n ψ α x

/-- A smooth first-order linear differential operator `X` sending `(0, 1)`-forms to `(0, 1)`-forms:
`(X u)_j = sum_(k, alpha) a_(j, k, alpha)(x) d_(alpha) u_k + sum_k b_(j, k)(x) u_k`. -/
structure FirstOrderDiffOp01 (n : ℕ) where
  firstCoeff : Fin n → Fin n → Fin (2 * n) → Rn n → ℂ
  zeroCoeff : Fin n → Fin n → Rn n → ℂ
  smooth_first : ∀ j k α, ContDiff ℝ (⊤ : ℕ∞) (firstCoeff j k α)
  smooth_zero : ∀ j k, ContDiff ℝ (⊤ : ℕ∞) (zeroCoeff j k)

/-- Action `X u = z` in `H_0` of a smooth first-order differential operator `X` on a `(0, 1)`-form
`u` in `H^1(Omega, Lambda^(0, 1))` (which contains `D(L)` by elliptic-subelliptic regularity). -/
def HasFirstOrderAction (n : ℕ) (Ω : Set (Rn n)) (X : FirstOrderDiffOp01 n)
    (u z : H01 n Ω) : Prop :=
  ∃ du : Fin n → Fin (2 * n) → H00 n Ω,
    (∀ k α, HasWeakPartial n Ω u k α (du k α)) ∧
    ∀ᵐ x ∂(MeasureTheory.volume.restrict Ω), ∀ j : Fin n,
      z x j = (∑ k : Fin n, ∑ α : Fin (2 * n), X.firstCoeff j k α x * du k α x) +
        ∑ k : Fin n, X.zeroCoeff j k x * u x k

/-- Graph relation `(L + X) u = w` of the perturbed d-bar-Neumann operator
`L + X : D(L) -> H_0`. -/
def HasPerturbedAction (n : ℕ) (Ω : Set (Rn n)) (X : FirstOrderDiffOp01 n)
    (u w : H01 n Ω) : Prop :=
  ∃ y z : H01 n Ω,
    HasDBarNeumannLap n Ω u y ∧ HasFirstOrderAction n Ω X u z ∧ w = y + z

/-- An operator on a complex Hilbert space `H` (given by its graph relation `R`) is Fredholm if its
kernel is finite-dimensional and its range is closed with finite codimension. -/
def IsFredholmOperator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (R : H → H → Prop) : Prop :=
  ∃ (K S : Submodule ℂ H),
    (K : Set H) = {u : H | R u 0} ∧
    (S : Set H) = {w : H | ∃ u : H, R u w} ∧
    Module.Finite ℂ K ∧
    IsClosed (S : Set H) ∧
    Module.Finite ℂ (H ⧸ S)

/-- Is `L + X : D(L) -> H_0` Fredholm for every smooth bounded strongly pseudoconvex domain
`Omega` in `C^n` (`n >= 2`) and every smooth first-order differential operator `X` on
`(0, 1)`-forms? -/
theorem main :
    ∀ (n : ℕ), 2 ≤ n →
    ∀ (Ω : Set (Rn n)), IsSmoothBoundedStronglyPseudoconvexDomain n Ω →
    ∀ (X : FirstOrderDiffOp01 n),
      IsFredholmOperator (HasPerturbedAction n Ω X) := by sorry

end OMA.S_mo_403871
