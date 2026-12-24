import Mathlib

/-!
# Hyperbolicity phase transition for stacky curves: the exact list of non-hyperbolic compact stacky curves

Source: https://mathoverflow.net/questions/362628
Question (quoted): "There is this recurrent phenomenon in the arithmetic of curves (possibly stacky,affine) where
there is a "phase transition" associated with the euler characteristic being positive, zero or negative. [...]
Question: Is there some key set of features in the "hyperbolic" case that come up often in proofs?"
Proved here: for a compact stacky (orbifold) curve of genus `g` whose cone points have orders given by the multiset
`s` (each order `≥ 2`), with orbifold Euler characteristic `χ = 2 - 2g - Σ (1 - 1/n)`:
`χ > 0` iff `g = 0` and the orders are `∅`, `{n}`, `{m, n}`, `{2, 2, n}`, `{2, 3, 3}`, `{2, 3, 4}` or `{2, 3, 5}`;
`χ = 0` iff `g = 1` with no cone points, or `g = 0` with orders `{2, 2, 2, 2}`, `{3, 3, 3}`, `{2, 4, 4}` or
`{2, 3, 6}`.  Hence every other compact stacky curve has `χ < 0` (is "hyperbolic").
Relation to the question: a structural fact about the post's objects: it determines exactly where the phase
transition the post describes happens for compact stacky curves, i.e. exactly which ones fall in the
"hyperbolic" case the question asks about (e.g. the Darmon–Granville curves behind `x^p + y^q = z^r`).
Not settled here: the question itself (which arithmetic techniques recur in the hyperbolic case) is a request for
methods and is not addressed; affine curves (punctures) are not modelled.
Modelling choices: a compact stacky curve is recorded only by its genus `g : ℕ` and the multiset `s` of orders of
its stacky points; `orbEulerChar g s` is the standard orbifold Euler characteristic formula, computed in `ℚ`.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_362628

/-- Orbifold Euler characteristic `2 - 2g - Σ_{n ∈ s} (1 - 1/n)` of a compact stacky curve of genus `g`
whose stacky points have orders given by the multiset `s`. -/
def orbEulerChar (g : ℕ) (s : Multiset ℕ) : ℚ :=
  2 - 2 * g - (s.map fun n : ℕ => 1 - 1 / (n : ℚ)).sum

theorem main : ∀ (g : ℕ) (s : Multiset ℕ), (∀ n ∈ s, 2 ≤ n) →
    (0 < orbEulerChar g s ↔
      g = 0 ∧ (s = 0 ∨ (∃ n, s = {n}) ∨ (∃ m n, s = {m, n}) ∨ (∃ n, s = {2, 2, n}) ∨
        s = {2, 3, 3} ∨ s = {2, 3, 4} ∨ s = {2, 3, 5})) ∧
    (orbEulerChar g s = 0 ↔
      (g = 1 ∧ s = 0) ∨
        (g = 0 ∧ (s = {2, 2, 2, 2} ∨ s = {3, 3, 3} ∨ s = {2, 4, 4} ∨ s = {2, 3, 6}))) := by
  sorry

end OMA.S_mo_362628
