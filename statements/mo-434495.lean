import Mathlib

open Asymptotics Filter MeasureTheory

namespace OMA.S_mo_434495

/-- The Cauchy principal-value logarithmic integral for x > 1. Pairing the
pieces on either side of 1 gives the integral up to 2. -/
private noncomputable def li (x : ℝ) : ℝ :=
  (∫ u in Set.Ioo (0 : ℝ) 1, (1 / Real.log (1 - u) + 1 / Real.log (1 + u))) +
    ∫ t in (2 : ℝ)..x, 1 / Real.log t

/-- For y > 0, the prime with one-based index ceil(y). -/
private noncomputable def primeAt (y : ℝ) : ℝ :=
  Nat.nth Nat.Prime (⌈y⌉₊ - 1)

private noncomputable def approximationError (x : ℝ) : ℝ :=
  (Nat.primeCounting ⌊x⌋₊ : ℝ) - x / primeAt (li x) * li x

/-- MathOverflow 434495. Is there a real logarithmic exponent for which
the proposed prime-counting approximation fails the stated big-O bound? -/
theorem main :
    ∃ t : ℝ, ¬ (approximationError =O[atTop]
      (fun x : ℝ => Real.sqrt x * Real.log x ^ t)) := by
  sorry

end OMA.S_mo_434495
