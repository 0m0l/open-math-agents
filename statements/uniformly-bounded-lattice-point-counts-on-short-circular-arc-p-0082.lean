import Mathlib

/-!
# Uniformly bounded lattice point counts on short circular arcs

Source: https://dms.umontreal.ca/~andrew/PDF/closelattice.pdf#page=25 (Conjecture 12.1, in
Section 12 of J. Cilleruelo and A. Granville, Close lattice points on circles,
Canad. J. Math. 61 (2009), 1214-1238)

The paper asks how many lattice points (x, y) ∈ ℤ² can lie on a short arc of the circle
x² + y² = R² centered at the origin (if the circle contains a lattice point then R² is an
integer, which the paper assumes throughout). Conjecture 12.1 reads:

For every ε > 0 there exists a constant B_ε such that there are no more than B_ε lattice
points on an arc of length R^(1-ε) of a circle of radius R that is centered at the origin.

The constant B_ε depends on ε only: the bound is uniform in the radius R and in the position
of the arc on the circle.

Conventions:
- A lattice point is a pair (x, y) : ℤ × ℤ, placed in the plane through the casts ℤ → ℝ.
- The closed arc of arc length L on the circle of radius R > 0 centered at the origin that
  starts at the angle a is the set of points (R cos t, R sin t) with a ≤ t ≤ a + L / R
  (Real.cos, Real.sin). Every closed arc of length L < 2πR has this form for some real a, and
  main quantifies over every real a. Arcs are closed (both endpoints included): the source does
  not say, the proposer's wording on the site does.
- The arc has length exactly R^(1-ε), as in the source (R ^ (1 - ε) is Real.rpow, with R > 0).
  A shorter arc lies inside such an arc, so this also bounds every arc of length at most
  R^(1-ε), which is the site's wording.
- The radius R ranges over all reals R > 0, without assuming that R² is an integer: for any
  other R the circle carries no lattice point, so the count is 0 there.
- ε ranges over all reals ε > 0, as in the source. The site's wording uses δ = 1 - ε with
  0 < δ < 1 and R ≥ 1; the two forms agree, since for ε ≥ 1 and R ≥ 1 the arc has length at
  most 1 and so holds at most one lattice point, and circles with 0 < R < 1 hold none.
- The number of lattice points is Set.encard (a value in ℕ∞, so an infinite set could not meet
  the bound), and B_ε is a natural number; counts are natural numbers, so a real constant would
  give the same statement.

Not stated here: Problems 1 and 2 of Section 12, and the remark after the conjecture that B_ε
would have to be at least e^(C/ε).

Credit: @cenyejinxi
-/

namespace OMA.S_uniformly_bounded_lattice_point_counts_on_short_circular_arc_p_0082

/-- The lattice points on the closed arc of the circle `x² + y² = R²` that starts at the angle
`a` and has arc length `L`: the pairs `(x, y) : ℤ × ℤ` with `(x, y) = (R cos t, R sin t)` for
some real `t` with `a ≤ t ≤ a + L / R`. -/
def arcLatticePoints (R a L : ℝ) : Set (ℤ × ℤ) :=
  {p | ∃ t ∈ Set.Icc a (a + L / R), (p.1 : ℝ) = R * Real.cos t ∧ (p.2 : ℝ) = R * Real.sin t}

/-- Conjecture 12.1 of Cilleruelo and Granville: for every `ε > 0` there is a bound `B` such
that every closed arc of length `R ^ (1 - ε)` on every circle of radius `R > 0` centered at the
origin contains at most `B` lattice points. -/
theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ R : ℝ, 0 < R → ∀ a : ℝ,
      (arcLatticePoints R a (R ^ (1 - ε))).encard ≤ (B : ℕ∞) := by
  sorry

end OMA.S_uniformly_bounded_lattice_point_counts_on_short_circular_arc_p_0082
