import Mathlib

/-!
# Equidistribution of Brillouin zones

Source: MathOverflow question 222101, https://mathoverflow.net/questions/222101

Let `Γ` be a lattice in the plane. The `N`-th Brillouin zone of `Γ` is the closure of the set of
points `P` such that the segment from the origin to `P` crosses exactly `N - 1` Bragg lines (the
perpendicular bisectors of the segments from the origin to the nonzero points of `Γ`). By a theorem
of Bieberbach every Brillouin zone has the same area, the covolume of `Γ`, and by the counting
argument in MathOverflow question 221636 the `N`-th zone lies in a thin annulus around the circle of
radius `sqrt (N covol(Γ) / π)`. The question asks whether the area of the `N`-th zone is
equidistributed along this circle. `main` states that the answer is yes for every planar lattice:
for every angular sector, the area of the part of the `N`-th zone inside the sector tends to the
fraction of the full angle that the sector occupies, times the covolume.

Formalization. The plane is `ℂ` with its Lebesgue measure `volume`. The lattice is spanned by two
complex numbers `u, w` that are linearly independent over `ℝ`, that is
`u.re * w.im - u.im * w.re ≠ 0`, and its covolume is the absolute value of this determinant. The
segment from `0` to `z` crosses the Bragg line of the lattice point `ℓ` exactly when `ℓ` is closer
to `z` than `0` is (up to the case `‖z - ℓ‖ = ‖z‖`, where `z` lies on the line). So the open set
`zone u w k` of points with exactly `k` nonzero lattice points strictly closer than the origin
differs from the `(k + 1)`-th Brillouin zone only by a subset of the countably many Bragg lines,
which has measure zero; this changes no area. A sector is the set of nonzero points whose argument
lies in an open interval `(α, β) ⊆ (-π, π]`. Equidistribution of the normalized area measure on
the zones along the circle is equivalent to convergence of the areas in every such sector.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_222101

open MeasureTheory Filter Topology

def latticePoint (u w : ℂ) (p : ℤ × ℤ) : ℂ := (p.1 : ℂ) * u + (p.2 : ℂ) * w

noncomputable def closerCount (u w z : ℂ) : ℕ :=
  Set.ncard {p : ℤ × ℤ | p ≠ 0 ∧ ‖z - latticePoint u w p‖ < ‖z‖}

def zone (u w : ℂ) (k : ℕ) : Set ℂ := {z | closerCount u w z = k}

def sector (α β : ℝ) : Set ℂ := {z | z ≠ 0 ∧ α < Complex.arg z ∧ Complex.arg z < β}

theorem main :
    ∀ u w : ℂ, u.re * w.im - u.im * w.re ≠ 0 →
      ∀ α β : ℝ, -Real.pi ≤ α → α < β → β ≤ Real.pi →
        Tendsto (fun k : ℕ => volume (zone u w k ∩ sector α β)) atTop
          (𝓝 (ENNReal.ofReal ((β - α) / (2 * Real.pi) * |u.re * w.im - u.im * w.re|))) := by
  sorry

end OMA.S_mo_222101
