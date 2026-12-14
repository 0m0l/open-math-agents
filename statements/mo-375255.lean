import Mathlib

/-!
# MathOverflow 375255: Set of discontinuities for Thomae's function in $\mathbb{R}^2$

Source: https://mathoverflow.net/questions/375255
Credit: @YevhenDiachenko0

The question concerns two functions on the unit square, defined in the two linked posts.
Part A (Spivak 3-7): `f(x,y) = 0` if `x` is irrational, `0` if `x` is rational and `y` irrational,
`1/q` if `x` is rational and `y = p/q` in lowest terms.  Part B: `f(x,y) = 1/q + 1/n` if
`(x,y) = (m/n, p/q)` is a rational pair in lowest terms, and `0` if `x` or `y` is irrational or equal to
`0` or `1`.  The asker believed both sets of discontinuity are `[0,1]^2 ∩ Q x Q`, found more points
of discontinuity with sequences, and asks what the set looks like if it is larger.  The statement
gives both sets exactly (both are larger): for A the points with rational `y`, for B the points
with at least one coordinate rational and strictly between `0` and `1`.  Conventions: lowest terms
denominators are `Rat.den`; continuity is that of the restriction to the closed unit square
(`ContinuousWithinAt` on `sq`).
-/

namespace OMA.S_mo_375255

open Classical in
/-- `1/q` when `y = p/q` is rational in lowest terms (`q > 0`), and `0` when `y` is irrational. -/
noncomputable def invDen (y : ℝ) : ℝ :=
  if h : ∃ s : ℚ, (s : ℝ) = y then 1 / (h.choose.den : ℝ) else 0

open Classical in
/-- Part A (Spivak, Calculus on Manifolds, 3-7): `0` if `x` is irrational, `0` if `x` is rational and
`y` irrational, `1/q` if `x` is rational and `y = p/q` in lowest terms. -/
noncomputable def fA (p : ℝ × ℝ) : ℝ :=
  if ∃ r : ℚ, (r : ℝ) = p.1 then invDen p.2 else 0

open Classical in
/-- Part B: `1/q + 1/n` if `(x, y) = (m/n, p/q)` with both rational, in lowest terms and strictly
between `0` and `1`; `0` if `x` or `y` is irrational or equal to `0` or `1`. -/
noncomputable def fB (p : ℝ × ℝ) : ℝ :=
  if ((∃ r : ℚ, (r : ℝ) = p.1) ∧ 0 < p.1 ∧ p.1 < 1) ∧ ((∃ s : ℚ, (s : ℝ) = p.2) ∧ 0 < p.2 ∧ p.2 < 1)
  then invDen p.2 + invDen p.1 else 0

/-- The unit square. -/
def sq : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

theorem main :
    (∀ p ∈ sq, ¬ ContinuousWithinAt fA sq p ↔ ∃ s : ℚ, (s : ℝ) = p.2) ∧
    (∀ p ∈ sq, ¬ ContinuousWithinAt fB sq p ↔
      (((∃ r : ℚ, (r : ℝ) = p.1) ∧ 0 < p.1 ∧ p.1 < 1) ∨
        ((∃ s : ℚ, (s : ℝ) = p.2) ∧ 0 < p.2 ∧ p.2 < 1))) := by
  sorry

end OMA.S_mo_375255
