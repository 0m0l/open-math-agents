import Mathlib

/-!
# Polynomials whose second-iterate periodic points are well separated in the unit disk

Source: https://mathoverflow.net/questions/513379
Credit: Sudharsan Rajendiran

The asker wants to show: for each sufficiently large `k` there is a polynomial `P` of degree `k`
such that (1) all roots, or at least `k^2 - k - o(k)` of them, of
`A(z) = (P(P(z)) - z) / (P(z) - z)` lie in the unit disk, and (2) any two of the roots lying
in the unit disk are at distance at least `1 / (1000 k)`.

Formalisation conventions:
* `P : ℂ[X]` with `natDegree P = k`; `A` is the polynomial quotient `(P ∘ P - X) / (P - X)`
  (the division is exact, since `P - X` divides `P ∘ P - X`).
* We state the weaker of the two alternatives in (1), which covers the stronger one:
  there is a single function `g = o(k)` such that, for all large `k`, some `P` of degree `k`
  has at least `k^2 - k - g(k)` roots of `A` (counted with multiplicity) in the closed unit disk.
* (2) is read as: the roots of `A` in the closed unit disk are simple (a repeated root would be
  two roots at distance `0`) and distinct ones are at distance at least `1 / (1000 k)`.
* The unit disk is taken closed (`‖z‖ ≤ 1`); the question does not specify.
-/

namespace OMA.S_mo_513379

open Polynomial Filter Asymptotics

/-- `A(z) = (P(P(z)) - z) / (P(z) - z)` as a polynomial. -/
noncomputable def quotA (P : ℂ[X]) : ℂ[X] := (P.comp P - X) / (P - X)

/-- The roots of `A`, with multiplicity, lying in the closed unit disk. -/
noncomputable def diskRoots (P : ℂ[X]) : Multiset ℂ :=
  (quotA P).roots.filter (fun z => ‖z‖ ≤ 1)

theorem main :
    ∃ g : ℕ → ℝ, (g =o[atTop] (fun k : ℕ => (k : ℝ))) ∧
      ∀ᶠ k : ℕ in atTop, ∃ P : ℂ[X], P.natDegree = k ∧
        ((k : ℝ) ^ 2 - k - g k ≤ ((diskRoots P).card : ℝ)) ∧
        (diskRoots P).Nodup ∧
        ∀ z ∈ diskRoots P, ∀ w ∈ diskRoots P, z ≠ w → 1 / (1000 * (k : ℝ)) ≤ ‖z - w‖ := by
  sorry

end OMA.S_mo_513379
