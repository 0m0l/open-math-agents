import Mathlib

/-!
# Boundary behavior of a harmonic function on the square

There is no universal constant controlling the absolute difference of the two
bottom half-edge integrals by the four-dimensional integral of the absolute
pairwise difference. For each proposed constant the statement supplies a globally
harmonic real function whose absolute value on the square is at most one and
whose value at the origin is one.

The complex plane represents the real plane, with coordinates mapped to x + iy.
The bottom edge is the real segment from zero to one. The product of two unit
squares represents the four integration variables, with ordinary Lebesgue measure.
The statement answers the sole question, including its optional boundary bound
and smoothness conditions.

Mateusz Kwaśnicki gives a different harmonic-measure counterexample on MathOverflow.
This proof takes real parts of holomorphic polynomials.
https://mathoverflow.net/questions/241627/boundary-behavior-of-harmonic-function-on-the-square
-/

namespace OMA.S_mo_241627

open MeasureTheory Set

def unitSquare : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

def planePoint (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

noncomputable def bottomDifference (u : ℂ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..(1 / 2 : ℝ), u (t : ℂ)) -
    (∫ t in (1 / 2 : ℝ)..(1 : ℝ), u (t : ℂ))

noncomputable def squareDifference (u : ℂ → ℝ) : ℝ :=
  ∫ p in unitSquare ×ˢ unitSquare, |u (planePoint p.1) - u (planePoint p.2)|

theorem main : ∀ C : ℝ, ∃ u : ℂ → ℝ,
    InnerProductSpace.HarmonicOnNhd u Set.univ ∧
    (∀ p ∈ unitSquare, |u (planePoint p)| ≤ 1) ∧
    u 0 = 1 ∧
    C * squareDifference u < |bottomDifference u| := by
  sorry

end OMA.S_mo_241627
