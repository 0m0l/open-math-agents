import Mathlib

/-!
Problem: mo-176435 — Positively invariant set
Source: https://mathoverflow.net/questions/176435
LeftToSolve: https://lefttosolve.com/p/mo-176435

The post considers, for `n ≥ 1` and nonnegative bounds `c_1, ..., c_n`, the compact subset
  `S = { x_i ∈ [0, 1], y_i ∈ [0, c_i] (i = 1, ..., n) : ∑_{i=1}^n (x_i + y_i) = 1 }`
and the coupled system of ordinary differential equations (`i = 1, ..., n`):
  `dx_i / dt = -∑_{j ≠ i} a_{ij} x_i + ∑_{j ≠ i} a_{ji} x_j + f_i(x_i, y_i)`,
  `dy_i / dt = -∑_{j ≠ i} b_{ij} y_i + ∑_{j ≠ i} b_{ji} y_j + g_i(x_i, y_i)`,
where `a_{ij} ≥ 0` and `b_{ij} ≥ 0`, and each `f_i, g_i : ℝ × ℝ → ℝ` is genuinely nonlinear and
continuously differentiable (`C¹`).

In the comments, after Robert Israel noted that preserving `∑_{i=1}^n (x_i + y_i) = 1` requires the
sum of the derivatives to vanish, the author added the hypothesis `f_i + g_i = 0` for all
`i = 1, ..., n` and asked whether that condition suffices for `S` to be positively invariant with
respect to the system.

Conventions:
* Coordinates are indexed by `Fin n` (`1 ≤ n`), with `0 ≤ c i`, `0 ≤ a i j`, and `0 ≤ b i j`.
* Off-diagonal sums `∑_{j ≠ i}` are formalized as sums over `Finset.univ.erase i`.
* Genuine nonlinearity (`IsNonlinear h`) means `h : ℝ × ℝ → ℝ` is not globally affine
  (`¬ ∃ α β γ : ℝ, ∀ u v : ℝ, h (u, v) = α * u + β * v + γ`), and `C¹` regularity is formalized via
  `ContDiff ℝ 1`.
* Positive invariance (`IsPositivelyInvariant`) means every classical trajectory `(x, y)` solving
  the system on `[0, T]` (`T > 0`) with `(x 0, y 0) ∈ S` satisfies `(x t, y t) ∈ S` for all
  `t ∈ [0, T]`.
-/

namespace OMA.S_mo_176435

open scoped ContDiff

/-- Membership of a state `(x, y)` in
`S = { x_i ∈ [0, 1], y_i ∈ [0, c_i] (i = 1, ..., n) : ∑_i (x_i + y_i) = 1 }`. -/
def InStateSet {n : ℕ} (c : Fin n → ℝ) (x y : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, (0 ≤ x i ∧ x i ≤ 1) ∧ (0 ≤ y i ∧ y i ≤ c i)) ∧
  ∑ i : Fin n, (x i + y i) = 1

/-- Right-hand side of `dx_i / dt`:
`-∑_{j ≠ i} a_{ij} x_i + ∑_{j ≠ i} a_{ji} x_j + f_i(x_i, y_i)`. -/
def xRHS {n : ℕ} (a : Fin n → Fin n → ℝ) (f : Fin n → ℝ × ℝ → ℝ)
    (x y : Fin n → ℝ) (i : Fin n) : ℝ :=
  -(∑ j ∈ Finset.univ.erase i, a i j * x i) +
    (∑ j ∈ Finset.univ.erase i, a j i * x j) +
    f i (x i, y i)

/-- Right-hand side of `dy_i / dt`:
`-∑_{j ≠ i} b_{ij} y_i + ∑_{j ≠ i} b_{ji} y_j + g_i(x_i, y_i)`. -/
def yRHS {n : ℕ} (b : Fin n → Fin n → ℝ) (g : Fin n → ℝ × ℝ → ℝ)
    (x y : Fin n → ℝ) (i : Fin n) : ℝ :=
  -(∑ j ∈ Finset.univ.erase i, b i j * y i) +
    (∑ j ∈ Finset.univ.erase i, b j i * y j) +
    g i (x i, y i)

/-- `(x, y)` is a classical solution of the coupled ODE system on a time set `I ⊆ ℝ`. -/
def IsSolutionOn {n : ℕ} (a b : Fin n → Fin n → ℝ) (f g : Fin n → ℝ × ℝ → ℝ)
    (I : Set ℝ) (x y : ℝ → Fin n → ℝ) : Prop :=
  ∀ t ∈ I, ∀ i : Fin n,
    HasDerivWithinAt (fun s : ℝ => x s i) (xRHS a f (x t) (y t) i) I t ∧
    HasDerivWithinAt (fun s : ℝ => y s i) (yRHS b g (x t) (y t) i) I t

/-- Positive invariance of `S` under the ODE system on forward time intervals `[0, T]`. -/
def IsPositivelyInvariant {n : ℕ} (c : Fin n → ℝ) (a b : Fin n → Fin n → ℝ)
    (f g : Fin n → ℝ × ℝ → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T →
    ∀ x y : ℝ → Fin n → ℝ,
      IsSolutionOn a b f g (Set.Icc 0 T) x y →
      InStateSet c (x 0) (y 0) →
      ∀ t ∈ Set.Icc 0 T, InStateSet c (x t) (y t)

/-- A two-variable function `h : ℝ × ℝ → ℝ` is genuinely nonlinear (not globally affine). -/
def IsNonlinear (h : ℝ × ℝ → ℝ) : Prop :=
  ¬ ∃ α β γ : ℝ, ∀ u v : ℝ, h (u, v) = α * u + β * v + γ

theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (c : Fin n → ℝ), (∀ i, 0 ≤ c i) →
    ∀ (a b : Fin n → Fin n → ℝ), (∀ i j, 0 ≤ a i j) → (∀ i j, 0 ≤ b i j) →
    ∀ (f g : Fin n → ℝ × ℝ → ℝ),
      (∀ i, ContDiff ℝ 1 (f i)) → (∀ i, ContDiff ℝ 1 (g i)) →
      (∀ i, IsNonlinear (f i)) → (∀ i, IsNonlinear (g i)) →
      (∀ i u v, f i (u, v) + g i (u, v) = 0) →
      IsPositivelyInvariant c a b f g := by
  sorry

end OMA.S_mo_176435
