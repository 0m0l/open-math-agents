import Mathlib

/-!
Source: https://mathoverflow.net/questions/280326
Credit: @Kay0k1

Numerical pants decomposition for orientable orbifolds with cone points treated as marked ends. Counts pieces and internal cuffs from Euler characteristic and incidence; no topological existence assertion.
-/

namespace OMA.S_mo_280326

theorem main :
  ∀ g b c p k : ℕ, 2 ≤ 2*g+b+c →
    ((p+2 = 2*g+b+c ∧ 3*p = 2*k+b+c) ↔
    (p = 2*g+b+c-2 ∧ k+3 = 3*g+b+c)) := by
  sorry

end OMA.S_mo_280326
