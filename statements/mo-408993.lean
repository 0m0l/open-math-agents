import Mathlib

/-!
# Weak convergence of atomic measure to Lebesgue measure

Source: https://mathoverflow.net/questions/408993
Credit: @marcusbuffett

Use the stated fixed-width shell (G^Delta setminus G) with the open
unit disk (G), (Delta=3), and dimension two. At positive integer
scale (T), each lattice point contributes weight (1/T).
Testing weak convergence with the constant function one tests the total
mass, which polar coordinates preserve. This addresses the shell and
normalization as defined in the question.
-/

namespace OMA.S_mo_408993

open Filter

/-- Integer pairs whose scaled positions lie in the annulus of radii one and four. -/
noncomputable def latticeAtoms (T : ℕ) : Finset (ℤ × ℤ) :=
  let bound := Finset.Icc (-4 * (T : ℤ)) (4 * (T : ℤ))
  (bound ×ˢ bound).filter (fun z =>
    (T : ℤ) ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 ∧ z.1 ^ 2 + z.2 ^ 2 < (4 * (T : ℤ)) ^ 2)

/-- Total mass of the atomic measure at integer scale. -/
noncomputable def totalMass (T : ℕ) : ℝ := (latticeAtoms T).card / (T : ℝ)

theorem main :
    Tendsto (fun n : ℕ => totalMass (n + 1)) atTop atTop := by
  sorry

end OMA.S_mo_408993
