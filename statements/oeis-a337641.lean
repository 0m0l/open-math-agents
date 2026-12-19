import Mathlib

/-!
# OEIS A337641

[Source](https://oeis.org/A337641). The diagram is defined in
[OEIS A331456](https://oeis.org/A331456).

Take the central unit square with lower left corner at the origin, with four arms of
`n` unit squares. Draw a segment between each pair of lattice vertices whenever it
stays inside the cross. The regions of interest are the components of the central open
square after those segments are removed. Each segment that meets the open square
cuts it across from boundary to boundary, since its endpoints are lattice vertices.
The number of sides of a region is the number of extreme points of its polygonal closure.
Blomberg conjectures that the maximum over all arm lengths and regions is seven.
-/

namespace OMA.S_oeis_a337641

abbrev Point := ℝ × ℝ

/-- The union of the horizontal and vertical rectangles forming the cross. -/
def cross (n : ℕ) : Set Point :=
  {p | (-(n : ℝ) ≤ p.1 ∧ p.1 ≤ (n : ℝ) + 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) ∨
    (-(n : ℝ) ≤ p.2 ∧ p.2 ≤ (n : ℝ) + 1 ∧ 0 ≤ p.1 ∧ p.1 ≤ 1)}

def fromLattice (v : ℤ × ℤ) : Point := (v.1, v.2)

/-- The segments drawn between distinct lattice vertices of the cross. -/
def drawing (n : ℕ) : Set Point :=
  {p | ∃ u v : ℤ × ℤ, u ≠ v ∧
    segment ℝ (fromLattice u) (fromLattice v) ⊆ cross n ∧
    p ∈ segment ℝ (fromLattice u) (fromLattice v)}

def openRegions (n : ℕ) : Set Point :=
  {p | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1} \ drawing n

noncomputable def sideCount (n : ℕ) (p : Point) : ℕ∞ :=
  ((closure (connectedComponentIn (openRegions n) p)).extremePoints ℝ).encard

theorem main :
    (∀ n : ℕ, ∀ p ∈ openRegions n, sideCount n p ≤ 7) ∧
      (∃ n : ℕ, ∃ p ∈ openRegions n, sideCount n p = 7) := by
  sorry

end OMA.S_oeis_a337641
