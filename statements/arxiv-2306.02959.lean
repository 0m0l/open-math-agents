import Mathlib

namespace OMA.S_arxiv_2306_02959

open scoped BigOperators

/-- Spatial coordinates in the hyperboloid model of curvature −1. The
remaining coordinate is the positive square root of 1 + |x|². -/
abbrev Point (d : ℕ) := Fin d → ℝ

def dot {d : ℕ} (x y : Point d) : ℝ :=
  ∑ i, x i * y i

noncomputable def timeCoord {d : ℕ} (x : Point d) : ℝ :=
  Real.sqrt (1 + dot x x)

noncomputable def hyperDist {d : ℕ} (x y : Point d) : ℝ :=
  Real.arcosh (timeCoord x * timeCoord y - dot x y)

noncomputable def geodesic {d : ℕ} (x y : Point d) (t : ℝ) : Point d :=
  let r := hyperDist x y
  if r = 0 then x else
    (Real.sinh ((1 - t) * r) / Real.sinh r) • x +
      (Real.sinh (t * r) / Real.sinh r) • y

/-- Pairing of a tangent vector g with log_x(y). In spatial coordinates,
the time component of g is dot(x,g) / timeCoord(x). -/
noncomputable def logPairing {d : ℕ} (x g y : Point d) : ℝ :=
  let r := hyperDist x y
  (r / Real.sinh r) *
    (dot g y - (dot x g / timeCoord x) * timeCoord y)

def IsSubgradient {d : ℕ} (f : Point d → ℝ) (x g : Point d) : Prop :=
  ∀ y, f x + logPairing x g y ≤ f y

def IsObjective {d : ℕ} (r : ℝ) (f : Point d → ℝ) (minimizer : Point d) : Prop :=
  hyperDist 0 minimizer ≤ r ∧ (∀ x, f minimizer ≤ f x) ∧
  (∀ x y, |f x - f y| ≤ hyperDist x y) ∧
  ∀ x y, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    f (geodesic x y t) ≤ (1 - t) * f x + t * f y

/-- The query point, objective value and subgradient in a first-order reply. -/
abbrev Reply (d : ℕ) := Point d × ℝ × Point d

def history {d : ℕ} (algorithm : List (Reply d) → Point d)
    (f : Point d → ℝ) (oracle : Point d → Point d) : ℕ → List (Reply d)
  | 0 => []
  | k + 1 =>
    let previous := history algorithm f oracle k
    let x := algorithm previous
    previous ++ [(x, f x, oracle x)]

/-- There is a deterministic strategy whose first successful query has
index at most N, with query indices starting at zero as in Section 1.1. -/
def SolvesWithin (d : ℕ) (r ε : ℝ) (N : ℕ) : Prop :=
  ∃ algorithm : List (Reply d) → Point d,
    ∀ (f : Point d → ℝ) (minimizer : Point d) (oracle : Point d → Point d),
      IsObjective r f minimizer → (∀ x, IsSubgradient f x (oracle x)) →
      ∃ k ≤ N, f (algorithm (history algorithm f oracle k)) - f minimizer ≤ ε * r

noncomputable def curvatureFactor (r : ℝ) : ℝ :=
  r / Real.tanh r

/-- The conjectured order Θ(ζ_r d) for problem P1 of Criscitiello and
Boumal, https://arxiv.org/abs/2306.02959, §7. The Lipschitz constant is
normalized to one. Relative tolerances up to 1/2 express the linear
convergence rate while keeping log(1/ε) bounded away from zero. -/
theorem main : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (d : ℕ) (r : ℝ), 2 ≤ d → 0 < r →
    let factor := curvatureFactor r * d
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∃ N : ℕ, (N : ℝ) ≤ C * factor * Real.log (1 / ε) ∧ SolvesWithin d r ε N) ∧
    (∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∀ N : ℕ, (N : ℝ) < c * factor * Real.log (1 / ε) → ¬ SolvesWithin d r ε N) := by
  sorry

end OMA.S_arxiv_2306_02959
