import Mathlib

/-!
# MathOverflow 425438: holes in two truncated eta orbits

Source: https://mathoverflow.net/questions/425438
The question asks which of four plotted Dirichlet eta truncations have a
persistent hole, and explicitly invites treating an individual plot. We
treat both plots with four terms, real part 0.99, and the inverse parameter
equal to either 0.60 or 0.80. The four-term formula is written out with
the same signs and logarithmic phases as in the question, and the second
coefficient has magnitude β to the power σ.
The set of late limit points is the intersection of the closures of all
time tails. A persistent hole is a bounded connected component of its
complement containing a real center with an open disk of positive radius.
There was no posted MathOverflow answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_425438

open Set

noncomputable def phase (k t : ℝ) : Circle := Circle.exp (-t * Real.log k)

noncomputable def orbit (s b t : ℝ) : ℂ :=
  1 - (↑(b ^ s) : ℂ) * ↑(phase 2 t) +
    (↑(((3 : ℝ)⁻¹) ^ s) : ℂ) * ↑(phase 3 t) -
    (↑(((4 : ℝ)⁻¹) ^ s) : ℂ) * ↑(phase 4 t)

def lateOrbit (s b : ℝ) : Set ℂ :=
  ⋂ T : ℝ, closure (orbit s b '' Ici T)

def HasHole (K : Set ℂ) : Prop :=
  ∃ (c r : ℝ), 0 < r ∧ Disjoint (Metric.ball (c : ℂ) r) K ∧
    Bornology.IsBounded (connectedComponentIn Kᶜ (c : ℂ))

theorem main :
    ∀ b ∈ ({3 / 5, 4 / 5} : Set ℝ), HasHole (lateOrbit (99 / 100) b) := by
  sorry

end OMA.S_mo_425438
