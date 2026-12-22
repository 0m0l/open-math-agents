import Mathlib

/-!
# Closure theorem for weak limits of foliation currents

Source: https://mathoverflow.net/questions/359583

The answer is negative already for one-dimensional leaves in R³. Use
two oriented straight lines, one in the x direction at height 0 and
one in the y direction at height 1/(n+1). The disjoint lines form a
closed smooth foliated subset with one unit atom of transverse measure
for each leaf. The weak limit is integration over both coordinate
axes. In testing on a one-form, only its dx and dy components are
needed; the integration interval can be any [-R,R] enclosing its
compact support along the lines.

The support of each such integration current is the union of the two
lines: away from this union the current vanishes, and at each point
of the union a nonnegative bump times the relevant coordinate
one-form gives a nonzero test. Any one-dimensional smooth foliation
of the limiting support would have a continuous leaf tangent line.
Away from the crossing the support forces that line to be the
corresponding axis. The squared first component of a unit tangent
would give the continuous scalar function ruled out below. It does
not depend on the choice of sign of the unit tangent.
-/

namespace OMA.S_mo_359583

open Filter Set
open scoped Topology

abbrev Space := ℝ × ℝ × ℝ

def lineX (t : ℝ) : Space := (t, 0, 0)
def lineY (z t : ℝ) : Space := (0, t, z)
noncomputable def height (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

def trace (z : ℝ) : Set Space := range lineX ∪ range (lineY z)

def onX (t : ℝ) : trace 0 := ⟨lineX t, Or.inl ⟨t, rfl⟩⟩
def onY (t : ℝ) : trace 0 := ⟨lineY 0 t, Or.inr ⟨t, rfl⟩⟩

noncomputable def current (z R : ℝ) (a b : Space → ℝ) : ℝ :=
  (∫ t in (-R)..R, a (lineX t)) + ∫ t in (-R)..R, b (lineY z t)

/-- A point is in the support if every surrounding ball detects the
current on a test form supported there. The two coefficient functions
measure the dx and dy components separately. -/
def visible (z : ℝ) (p : Space) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (R : ℝ) (a b : Space → ℝ),
    Continuous a ∧ Continuous b ∧
    (∀ q, ε ≤ dist q p → a q = 0 ∧ b q = 0) ∧ current z R a b ≠ 0

theorem main :
    (∀ n, IsClosed (trace (height n)) ∧
      Disjoint (range lineX) (range (lineY (height n)))) ∧
    (∀ z p, visible z p ↔ p ∈ trace z) ∧
    (∀ (R : ℝ) (a b : Space → ℝ), Continuous a → Continuous b →
      Tendsto (fun n => current (height n) R a b) atTop (𝓝 (current 0 R a b))) ∧
    ¬ ∃ tangent : trace 0 → ℝ, Continuous tangent ∧
      (∀ t : ℝ, t ≠ 0 → tangent (onX t) = 1) ∧
      (∀ t : ℝ, t ≠ 0 → tangent (onY t) = 0) := by
  sorry

end OMA.S_mo_359583
