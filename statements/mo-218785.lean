import Mathlib

namespace OMA.S_mo_218785

/-- The coefficient of the equation
`y''(t) + (3/(16 t^2) + a/t - b t^(-5/4) cos(2t)) y(t) = 0`. -/
noncomputable def coeff (a b t : ℝ) : ℝ :=
  3 / (16 * t ^ 2) + a / t - b / t ^ ((5 : ℝ) / 4) * Real.cos (2 * t)

/-- `y` is a twice differentiable solution of the equation on `(1, ∞)`, with
first derivative `y'` and second derivative `y''`. -/
def IsSolution (a b : ℝ) (y : ℝ → ℝ) : Prop :=
  ∃ y' y'' : ℝ → ℝ, ∀ t : ℝ, 1 < t →
    HasDerivAt y (y' t) t ∧ HasDerivAt y' (y'' t) t ∧ y'' t + coeff a b t * y t = 0

/-- The question asks for an explicit upper bound for `|y(t)|` on `(1, ∞)` (numerics had
suggested `|y(t)| < exp((b/√a)^n)` when `a ≪ b`, `b ≫ 1`). The answer is that no upper bound
exists: for every `a, b > 0` (in particular when `a ≪ b`, `b ≫ 1`), every solution that is not
identically zero on `(1, ∞)` is unbounded there (it grows like `t^(1/4)`). -/
theorem main :
    ∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (y : ℝ → ℝ) (hy : IsSolution a b y) (hne : ∃ t₀ : ℝ, 1 < t₀ ∧ y t₀ ≠ 0),
     
    ¬ ∃ M : ℝ, ∀ t : ℝ, 1 < t → |y t| ≤ M := by
  sorry

end OMA.S_mo_218785
