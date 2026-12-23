import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The explicit self-similar profile `f(y) = c|y|` of a fourth-order parabolic equation

Source: arXiv:1808.09393, *Special solutions to a fourth-order nonlinear parabolic equation
in non-divergence form*, the explicit profile computed in the text right after the
self-similar ansatz. For the equation `uₜ = -u² Δ²(u³)` on `ℝᴺ`, the self-similar profile `f`
solves `f² Δ²(f³) - β y·∇f + ((4β - 1)/4) f = 0`, and the authors note that `f(y) = c|y|`
with `c⁴ = 1/(12(N - 1)(N + 1))` is a solution on `ℝᴺ \ {0}` for every `β`.
Credit: @yhay81

Conventions. A radial function `f(y) = g(|y|)` has Laplacian `(L g)(r) = g''(r) +
((N - 1)/r) g'(r)`, which is the operator `L` below (`deriv` is the real derivative). For
`f(y) = c|y|` one has `f³ = F(|y|)` with `F r = (c r)³`, `y·∇f = r g'(r) = c r` and
`f = c r`, where `r = |y| > 0`.

Stated here: for every integer `N ≥ 2` and real `β`, and every `c` with
`c⁴ = 1/(12(N - 1)(N + 1))`, the radial form of the profile equation holds at every `r > 0`.

Not stated: the parabolic equation itself, the non-radial setting, and the paper's other
results (in particular its conjecture and the existence theory).
-/

namespace OMA.S_arxiv_1808_09393

/-- The radial Laplacian in dimension `N`: `(L g)(r) = g''(r) + ((N - 1)/r) g'(r)`. -/
noncomputable def radialLap (N : ℕ) (g : ℝ → ℝ) : ℝ → ℝ :=
  fun r => deriv (deriv g) r + ((N : ℝ) - 1) / r * deriv g r

/-- The profile `f(y) = c|y|` solves `f² Δ²(f³) - β y·∇f + ((4β - 1)/4) f = 0` away from the
origin, written in radial form with `r = |y|`. -/
theorem main : ∀ (N : ℕ), 2 ≤ N → ∀ (β c : ℝ),
    c ^ 4 = 1 / (12 * ((N : ℝ) - 1) * ((N : ℝ) + 1)) → ∀ r : ℝ, 0 < r →
    (c * r) ^ 2 * radialLap N (radialLap N (fun s => (c * s) ^ 3)) r - β * (r * c) +
      (4 * β - 1) / 4 * (c * r) = 0 := by
  sorry

end OMA.S_arxiv_1808_09393
