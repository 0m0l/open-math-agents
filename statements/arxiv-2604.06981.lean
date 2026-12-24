import Mathlib

/-!
# Coordinate generators for the unique-continuation density argument

Harsh Prasad, *Global UCP For Parabolic Fractional p-Laplace Equation With
Very Rough Potentials*, proof of Theorem 1.1, Step 4.
https://arxiv.org/abs/2604.06981

On the exterior of a positive-radius ball, the coordinates of
`y / ‖y‖²` are continuous and vanish at infinity. These coordinate
functions separate points and have no common zero, as required in
the application of Stone–Weierstrass.
-/

open Filter
open scoped Topology

namespace OMA.S_arxiv_2604_06981

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Exterior (n : ℕ) (ε : ℝ) := {y : Space n // ε ≤ ‖y‖}

noncomputable def generator {n : ℕ} {ε : ℝ} (i : Fin n) (y : Exterior n ε) : ℝ :=
  y.val i / ‖y.val‖ ^ (2 : ℕ)

theorem main : ∀ (n : ℕ) (ε : ℝ), 0 < ε →
    (∀ i : Fin n, Continuous (generator (ε := ε) i) ∧
      Tendsto (generator (ε := ε) i) (cocompact (Exterior n ε)) (𝓝 0)) ∧
    (∀ x y : Exterior n ε, x ≠ y → ∃ i, generator i x ≠ generator i y) ∧
    (∀ x : Exterior n ε, ∃ i, generator i x ≠ 0) := by
  sorry

end OMA.S_arxiv_2604_06981
