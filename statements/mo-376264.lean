import Mathlib

/-!
Problem: mo-376264 — regularity; elliptic pde
Source: https://mathoverflow.net/questions/376264
LeftToSolve: https://lefttosolve.com/p/mo-376264

For `N ≥ 3`, let `B_R^+ := {x ∈ ℝ^N : |x| < R, x_N > 0}` denote the open upper half-ball of
radius `R > 0` in `ℝ^N`. Consider a sequence of smooth solutions `u^m` (`m ∈ ℕ`) to the boundary
value problem
  `-Δ u^m(x) - α u^m_{x_N}(x) / (x_N + ε_m) = f^m(x)`   in `B_2^+`,
  `u^m = 0`                                             on `∂(B_2^+)`,
where `α > 0` lies in an admissible open parameter range `(a, b) ⊆ (0, ∞)` (left unspecified in
the source to allow for potential kernel restrictions) and `0 < ε_m → 0` as `m → ∞`.

Assume the uniform Lipschitz bound `|∇ u^m(x)| ≤ 1` and uniform source bound `|f^m(x)| ≤ C`
(with `C > 0` independent of `m`) across `B_2^+`. The post asks whether there exist a Hölder
exponent `δ ∈ (0, 1]` and a constant `C_1 > 0` (independent of `m`) such that
  `‖u^m‖_{C^{1,δ}(B_1^+)} ≤ C_1`   for all `m ∈ ℕ`.
-/

namespace OMA.S_mo_376264

open scoped Topology ContDiff
open Filter

/-- The open upper half-ball `B_R^+ = {x ∈ ℝ^N : ‖x‖ < R ∧ x_N > 0}` in Euclidean `N`-space,
where `x_N` is indexed by `N - 1 : Fin N`. -/
def halfBall {N : ℕ} (hN : 3 ≤ N) (R : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | ‖x‖ < R ∧ 0 < x.ofLp ⟨N - 1, by omega⟩}

/-- First directional derivative along the `i`-th standard basis vector `e_i` of `ℝ^N`. -/
noncomputable def coordDeriv {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (i : Fin N) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  deriv (fun t : ℝ => u (x + t • EuclideanSpace.single i (1 : ℝ))) 0

/-- Second pure directional derivative `∂²u / ∂x_i²` at `x ∈ ℝ^N`. -/
noncomputable def coordDeriv2 {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (i : Fin N) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  deriv (fun t : ℝ => coordDeriv u i (x + t • EuclideanSpace.single i (1 : ℝ))) 0

/-- Euclidean gradient vector `∇u(x) ∈ ℝ^N` with `i`-th component `∂u / ∂x_i(x)`. -/
noncomputable def gradVec {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i : Fin N => coordDeriv u i x)

/-- Euclidean Laplacian `Δu(x) = ∑_{i=1}^N ∂²u / ∂x_i²(x)`. -/
noncomputable def laplacian {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ i : Fin N, coordDeriv2 u i x

/-- `u` is `C^∞`-smooth up to the boundary of `B_R^+` (smooth on an open neighborhood of
`closure (B_R^+)`). -/
def SmoothUpToBoundary {N : ℕ} (hN : 3 ≤ N) (R : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∃ U : Set (EuclideanSpace ℝ (Fin N)),
    IsOpen U ∧ closure (halfBall hN R) ⊆ U ∧ ContDiffOn ℝ ∞ u U

/-- `u` is a smooth classical solution on `B_2^+` of
`-Δu(x) - α u_{x_N}(x) / (x_N + ε) = f(x)` with homogeneous Dirichlet condition `u = 0` on
`∂(B_2^+)`. -/
def IsHalfBallSolution {N : ℕ} (hN : 3 ≤ N) (α ε : ℝ)
    (u f : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  SmoothUpToBoundary hN 2 u ∧
  (∀ x ∈ halfBall hN 2,
    -laplacian u x -
      α * coordDeriv u ⟨N - 1, by omega⟩ x / (x.ofLp ⟨N - 1, by omega⟩ + ε) = f x) ∧
  (∀ x ∈ frontier (halfBall hN 2), u x = 0)

/-- Standard `C^{1,δ}(B_1^+)` norm bound `‖u‖_{C^0(B_1^+)} + ‖∇u‖_{C^0(B_1^+)} + [∇u]_{C^{0,δ}(B_1^+)} ≤ C₁`. -/
def C1HolderNormLe {N : ℕ} (hN : 3 ≤ N) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (δ C₁ : ℝ) : Prop :=
  ∀ x₁ ∈ halfBall hN 1, ∀ x₂ ∈ halfBall hN 1,
    ∀ y ∈ halfBall hN 1, ∀ z ∈ halfBall hN 1, y ≠ z →
      |u x₁| + ‖gradVec u x₂‖ + ‖gradVec u y - gradVec u z‖ / ‖y - z‖ ^ δ ≤ C₁

/-- Uniform `C^{1,δ}(B_1^+)` regularity for every sequence of smooth solutions on `B_2^+` with
`|∇u^m| ≤ 1`, uniformly bounded right-hand sides `|f^m| ≤ C`, and `0 < ε_m → 0`. -/
def HasUniformC1HolderEstimate {N : ℕ} (hN : 3 ≤ N) (α : ℝ) : Prop :=
  ∀ (u f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (ε : ℕ → ℝ),
    (∀ m : ℕ, 0 < ε m) →
    Tendsto ε atTop (𝓝 0) →
    (∀ m : ℕ, IsHalfBallSolution hN α (ε m) (u m) (f m)) →
    (∀ m : ℕ, ∀ x ∈ halfBall hN 2, ‖gradVec (u m) x‖ ≤ 1) →
    (∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∀ x ∈ halfBall hN 2, |f m x| ≤ C) →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ m : ℕ, C1HolderNormLe hN (u m) δ C₁

theorem main :
    ∀ (N : ℕ) (hN : 3 ≤ N),
      ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧
        ∀ α : ℝ, a < α → α < b → HasUniformC1HolderEstimate hN α := by
  sorry

end OMA.S_mo_376264
