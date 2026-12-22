import Mathlib

/-!
# Improving lower and upper bounds for the Heilbronn triangle problem

Source: https://en.wikipedia.org/wiki/Heilbronn_triangle_problem
Credit: @whiteblueman

The Heilbronn triangle problem asks how to place `n` points in a planar region so that the
smallest triangle spanned by three of the points is as large as possible. For a region `D`,
`Delta_D(n)` is the largest achievable value of that smallest triangle area. Heilbronn
conjectured `Delta(n) = O(1 / n ^ 2)`; Komlos, Pintz and Szemeredi disproved this in 1982,
and the asymptotic growth rate of `Delta(n)` remains unknown. This file states the problem
for the unit square (the classical case; any two compact convex regions of nonzero area
give growth rates that differ by at most a constant factor, so bounds up to constants do
not depend on the region) together with the best bounds known:

* lower bound (Komlos, Pintz, Szemeredi 1982): `Delta(n) = Omega(log n / n ^ 2)`;
* upper bound (Cohen, Pohoata, Zakharov): `Delta(n) <= n ^ (-7/6 + o(1))`, stated here in
  the quantitative form: for every `epsilon > 0` there is `C > 0` with
  `Delta(n) <= C / n ^ (7/6 - epsilon)` for all large `n`. Their earlier quantitative bound
  was `Delta(n) <= n ^ (-8/7 - 1/2000)` (2023), improving on Komlos, Pintz, Szemeredi 1981
  (`exp(c sqrt(log n)) / n ^ (8/7)`) and Roth 1951 (`1 / (n sqrt(log log n))`).

Improving either bound, and determining the asymptotic growth rate, is open.
-/

namespace OMA.S_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem

open Filter Set

/-- The area of the triangle spanned by three points of the plane: half the absolute value
of the determinant of the two difference vectors. Collinear triples give area zero. -/
noncomputable def triArea (p q r : Fin 2 → ℝ) : ℝ :=
  |((q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0))| / 2

/-- The unit square in the plane. -/
def unitSquare : Set (Fin 2 → ℝ) :=
  {p | p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 ∈ Icc (0 : ℝ) 1}

/-- `Delta(n)` for the unit square: the largest area `a` such that some placement of `n`
points in the unit square makes every triangle spanned by three distinct placed points have
area at least `a`. Meaningful for `n ≥ 3`; for `n < 3` there are no triangles and the value
is set to zero. -/
noncomputable def delta (n : ℕ) : ℝ :=
  if 3 ≤ n then
    sSup {a : ℝ | 0 ≤ a ∧ ∃ S : Finset (Fin 2 → ℝ), S.card = n ∧ (∀ p ∈ S, p ∈ unitSquare) ∧
      ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → q ≠ r → p ≠ r → a ≤ triArea p q r}
  else 0

/-- The frontier of the Heilbronn triangle problem for the unit square: the
Komlos-Pintz-Szemeredi lower bound and the Cohen-Pohoata-Zakharov upper bound. Improving
either, and determining the asymptotic growth rate of `delta`, is the open problem. -/
theorem main :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      c * Real.log (n : ℝ) / (n : ℝ) ^ 2 ≤ delta n) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      delta n ≤ C / (n : ℝ) ^ (7 / 6 - ε)) := by
  sorry

end OMA.S_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem
