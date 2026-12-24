import Mathlib

/-!
Source: https://mathoverflow.net/questions/452079
Credit: @Kay0k1

Single-level Borel-Laplace summation example, not general acceleration: the exponential Borel kernel for a geometric series gives the rational sum by an explicit primitive and its limit at infinity for real z greater than a.
-/

namespace OMA.S_mo_452079

theorem main :
  ∀ a z : ℝ, a < z →
    let P := fun t : ℝ => (1 - Real.exp ((a-z)*t))/(z-a)
    P 0 = 0 ∧ (∀ t, HasDerivAt P (Real.exp (-z*t) * Real.exp (a*t)) t) ∧
    Filter.Tendsto P Filter.atTop (nhds (1/(z-a))) := by
  sorry

end OMA.S_mo_452079
