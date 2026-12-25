import Mathlib

/-!
Source: https://mathoverflow.net/questions/184208
Credit: @Kay0k1

Rank one standard lattice in the normalization 2 zeta(2s): every bounded vertical window in Re s >= 1/2 has exactly zero zeros. No higher rank or interior strip estimate.
-/

namespace OMA.S_mo_184208

theorem main :
  ∀ (a b T : ℝ), 1/2 ≤ a →
    {s : ℂ | a ≤ s.re ∧ s.re ≤ b ∧ |s.im| ≤ T ∧ 2 * riemannZeta (2*s) = 0} = ∅ := by
  sorry

end OMA.S_mo_184208
