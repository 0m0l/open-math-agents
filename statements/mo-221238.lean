import Mathlib

/-!
# Non-Convex Quadratic Program with `d` Squared-Distance Constraints

Source: https://mathoverflow.net/questions/221238

Given `d = m + 1 ≥ 1` known points `(p i, q i) ∈ ℝ^m × ℝ` (representing `ω_{i,1}, ..., ω_{i,d}` for
`i = 0, ..., d - 1`), consider the non-convex quadratic program:
minimize `0 < t < 2` (representing `ω_{d,d}`) subject to `x ∈ (-2, 2)^m` (representing
`(ω_{d,1}, ..., ω_{d,d-1})`) and the `d` reverse-ball quadratic constraints
`∑_{j} (x_j - p_{i,j})^2 + (t - q_i)^2 ≥ 4` for all `i = 0, ..., d - 1`.

We establish a complete structural and exact algorithmic reduction for both the general
(non-lower-triangular) and lower-triangular settings, together with the closed-form resolution of
the `d = 2` base case:
1. **General Laguerre–Voronoi (power-diagram) convex polytope reduction**: For arbitrary `(p, q)`
   and any fixed `t ∈ ℝ`, the closed box `[-2, 2]^m` is covered by the `d` power cells
   `powerCell p q t i`, each explicitly given by linear inequalities (hence a compact convex
   polytope). Feasibility of `t` on `[-2, 2]^m` holds if and only if some extreme point of some
   power cell satisfies its own quadratic constraint.
2. **Exact reduction in the lower-triangular case (`q = 0`)**: When `q = 0` and `d ≥ 2` (`1 ≤ m`),
   the problem is always feasible, the maximum `M = sSup (minSqDist p '' closedBox m)` is strictly
   positive and attained at an extreme point of some Voronoi cell `powerCell p 0 0 i`, and the
   exact infimum of feasible `t ∈ (0, 2)` over the open box `(-2, 2)^m` is
   `Real.sqrt (max 0 (4 - M))`.
3. **Closed-form `d = 2` base case (`ω_0 = (0, 0)`, `ω_1 = (2, 0)`)**: Over the full open box
   `x ∈ (-2, 2)`, the exact infimum of `ω_{2,2}` is `0`.
4. **Closed-form `d = 2` positive-orthant case (`ω_{2,1} > 0`)**: Under the additional positivity
   condition `x 0 > 0`, the exact minimum of `ω_{2,2}` is `Real.sqrt 3`, attained at
   `x = (1)`, `t = Real.sqrt 3`.
-/

namespace OMA.S_mo_221238

/-- Squared Euclidean distance on `ℝ^m`. -/
def sqDist {m : ℕ} (x y : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, (x j - y j) ^ 2

/-- Open coordinate box `(-2, 2)^m`. -/
def openBox (m : ℕ) : Set (Fin m → ℝ) :=
  {x | ∀ j : Fin m, -2 < x j ∧ x j < 2}

/-- Closed coordinate box `[-2, 2]^m`. -/
def closedBox (m : ℕ) : Set (Fin m → ℝ) :=
  {x | ∀ j : Fin m, -2 ≤ x j ∧ x j ≤ 2}

/-- Feasibility of `(x, t)` for the `d = m + 1` reverse-ball quadratic constraints on the open
box `(-2, 2)^m × (0, 2)`. -/
def Feasible {m : ℕ} (p : Fin (m + 1) → Fin m → ℝ) (q : Fin (m + 1) → ℝ)
    (x : Fin m → ℝ) (t : ℝ) : Prop :=
  x ∈ openBox m ∧ 0 < t ∧ t < 2 ∧ ∀ i : Fin (m + 1), 4 ≤ sqDist x (p i) + (t - q i) ^ 2

/-- The `i`-th Laguerre–Voronoi (power-diagram) cell inside `[-2, 2]^m` at level `t`. -/
def powerCell {m : ℕ} (p : Fin (m + 1) → Fin m → ℝ) (q : Fin (m + 1) → ℝ)
    (t : ℝ) (i : Fin (m + 1)) : Set (Fin m → ℝ) :=
  {x ∈ closedBox m | ∀ k : Fin (m + 1),
    sqDist x (p i) + (t - q i) ^ 2 ≤ sqDist x (p k) + (t - q k) ^ 2}

/-- Minimum squared distance from `x ∈ ℝ^m` to the `m + 1` sites `p 0, ..., p m`. -/
def minSqDist {m : ℕ} (p : Fin (m + 1) → Fin m → ℝ) (x : Fin m → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => sqDist x (p i))

/-- The `d = 2` (`m = 1`) base-case sites `ω_0 = (0, 0)` and `ω_1 = (2, 0)`. -/
def baseSites2 : Fin 2 → Fin 1 → ℝ :=
  fun i _ => if i = 0 then 0 else 2

/-- Main theorem resolving MO #221238: exact power-diagram polytope extreme-point reduction for
general `(p, q)`, exact optimal-value formula for the lower-triangular case `q = 0`, and
closed-form solutions for the `d = 2` base case with and without positivity. -/
theorem main :
    (∀ (m : ℕ) (p : Fin (m + 1) → Fin m → ℝ) (q : Fin (m + 1) → ℝ) (t : ℝ),
      (∀ i : Fin (m + 1),
        powerCell p q t i =
          {x ∈ closedBox m | ∀ k : Fin (m + 1),
            2 * ∑ j : Fin m, (p k j - p i j) * x j ≤
              (∑ j : Fin m, p k j ^ 2) - (∑ j : Fin m, p i j ^ 2) +
                (t - q k) ^ 2 - (t - q i) ^ 2}) ∧
      (∀ i : Fin (m + 1), Convex ℝ (powerCell p q t i) ∧ IsCompact (powerCell p q t i)) ∧
      (closedBox m = ⋃ i : Fin (m + 1), powerCell p q t i) ∧
      ((∃ x ∈ closedBox m, ∀ i : Fin (m + 1), 4 ≤ sqDist x (p i) + (t - q i) ^ 2) ↔
        ∃ i : Fin (m + 1), ∃ x ∈ (powerCell p q t i).extremePoints ℝ,
          4 ≤ sqDist x (p i) + (t - q i) ^ 2)) ∧
    (∀ (m : ℕ), 1 ≤ m → ∀ (p : Fin (m + 1) → Fin m → ℝ),
      let M := sSup (minSqDist p '' closedBox m)
      (∃ i : Fin (m + 1), ∃ x ∈ (powerCell p 0 0 i).extremePoints ℝ, minSqDist p x = M) ∧
      0 < M ∧
      {t : ℝ | ∃ x, Feasible p 0 x t}.Nonempty ∧
      sInf {t : ℝ | ∃ x, Feasible p 0 x t} = Real.sqrt (max 0 (4 - M))) ∧
    (sInf {t : ℝ | ∃ x, Feasible baseSites2 0 x t} = 0) ∧
    ((∀ x t, 0 < x 0 → Feasible baseSites2 0 x t → Real.sqrt 3 ≤ t) ∧
      Feasible baseSites2 0 (fun _ => 1) (Real.sqrt 3)) := by
  sorry

end OMA.S_mo_221238
