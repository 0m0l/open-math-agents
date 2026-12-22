import Mathlib

/-!
# What is 'arch' in Vershik-Kerov's 1984 paper?
Source: https://mathoverflow.net/questions/84019

The notation denotes the inverse hyperbolic cosine: on its real domain the
logarithmic formula gives exactly the unique nonnegative preimage under cosh.
-/

namespace OMA.S_mo_84019

theorem main : ∀ x : ℝ, 1 ≤ x → ∀ y : ℝ,
    y = Real.log (x + Real.sqrt (x ^ 2 - 1)) ↔ 0 ≤ y ∧ Real.cosh y = x := by
  sorry

end OMA.S_mo_84019
