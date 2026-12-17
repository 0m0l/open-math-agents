import Mathlib

/-!
# Does a nodal tropical limit force a node on the complex limit?

Source: https://mathoverflow.net/questions/120786
The post asks whether the limiting complex hypersurface must be nodal when a
real one-parameter family of smooth tropical curves degenerates to a nodal
tropical curve. We state this implication in the post's local model
`τ + x + y + x*y = 0`. One counterexample in this model suffices to disprove
necessity. The separate question about a canonical choice of fibration
requires a meaning for canonical and is outside this implication.

Use the minimum convention for tropical coordinates, so the two coordinates
are the orders of the two nonzero coordinates over the complex Hahn field
with real exponents. The tropical family `localSmoothing t`, for `t ≥ 0`,
has vertex positions `(0,0)` and `(t,t)` and a segment between them.
For `t > 0` the vertices are trivalent with primitive directions of
determinant of absolute value one. At `t = 0` the segment collapses and
the curve is the transverse crossing of the two axes. All edge weights
are one.

The lifted constant term is `a(t) T^t`, where `a(t) ≠ 0`. To reconstruct
complex curves, substitute `T = exp(-s)` for any fixed real scale `s > 0`.
The coefficient limit as `t → 0` through nonnegative reals is `a(0)`
by continuity at zero. The same complex hypersurfaces can be transported
by the radial rescaling of Mikhalkin, arXiv:math/0312530v4, §6.1, to
the rescaled complex structure, which preserves ordinary nodes.
We ask if every such reconstruction whose tropicalization is the specified
family has a node on the limiting complex hypersurface in `(ℂ*)²`.
-/

namespace OMA.S_mo_120786

abbrev Series := HahnSeries ℝ ℂ

/-- The exact tropicalization as the image under the two orders.
The orders are used only on nonzero coordinates. -/
def tropicalization (c : Series) : Set (ℝ × ℝ) :=
  {p | ∃ x y : Series, x ≠ 0 ∧ y ≠ 0 ∧
    c + x + y + x * y = 0 ∧ (x.order, y.order) = p}

/-- Two negative rays from the origin, the diagonal segment, and two
positive rays from `(t,t)`. -/
def localSmoothing (t : ℝ) : Set (ℝ × ℝ) :=
  {p | (p.1 ≤ 0 ∧ p.2 = 0) ∨
       (p.1 = 0 ∧ p.2 ≤ 0) ∨
       (0 ≤ p.1 ∧ p.1 ≤ t ∧ p.2 = p.1) ∨
       (t ≤ p.1 ∧ p.2 = t) ∨
       (p.1 = t ∧ t ≤ p.2)}

/-- Complex constant term obtained at the positive rescaling parameter. -/
noncomputable def complexCoeff (a : ℝ → ℂ) (s t : ℝ) : ℂ :=
  a t * (Real.exp (-s * t) : ℂ)

/-- A node of this bilinear hypersurface is a torus point where both first
partials vanish on the hypersurface. At such a point translation makes
the equation exactly `u*v = 0`, giving two transverse branches. -/
def HasNode (c : ℂ) : Prop :=
  ∃ x y : ℂ, x ≠ 0 ∧ y ≠ 0 ∧
    c + x + y + x * y = 0 ∧ 1 + y = 0 ∧ 1 + x = 0

theorem main :
    ∀ a : ℝ → ℂ,
      (∀ t : ℝ, 0 ≤ t → a t ≠ 0) →
      (∀ s : ℝ, 0 < s → ContinuousWithinAt (complexCoeff a s) (Set.Ici 0) 0) →
      (∀ t : ℝ, 0 ≤ t →
        tropicalization (HahnSeries.single t (a t)) = localSmoothing t) →
      HasNode (a 0) := by
  sorry

end OMA.S_mo_120786
