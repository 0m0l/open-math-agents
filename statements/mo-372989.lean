import Mathlib

/-!
Source: https://mathoverflow.net/questions/372989
Credit: @Kay0k1

Polynomial solutions of the quintic Y² = X⁵ + AX + B with odd degree X. Degree parity prevents leading cancellation and forces 4 deg X ≤ max(deg A, deg B). No claim for even degree or rational denominators.
-/

namespace OMA.S_mo_372989

theorem main :
  ∀ X Y A B : Polynomial ℂ, Odd X.natDegree →
    Y^2 = X^5 + (A*X+B) → 4*X.natDegree ≤ max A.natDegree B.natDegree := by
  sorry

end OMA.S_mo_372989
