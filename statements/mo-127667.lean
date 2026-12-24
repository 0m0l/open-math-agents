import Mathlib

/-!
Source: https://mathoverflow.net/questions/127667
Credit: @Kay0k1

Genus-four banana graph specialization only. On two rational components meeting at five nodes, classify degree-three multidegrees of graph rank at least one modulo component twists. Each is the hyperelliptic pair plus one vertex. This does not lift sections or construct a smoothing.
-/

namespace OMA.S_mo_127667

theorem main :
  ∀ a : ℤ,
    ((∃ k : ℤ, 0 ≤ a - 1 + 5*k ∧ 0 ≤ 3 - a - 5*k) ∧
     (∃ k : ℤ, 0 ≤ a + 5*k ∧ 0 ≤ 2 - a - 5*k)) ↔
    ∃ k : ℤ, a + 5*k = 1 ∨ a + 5*k = 2 := by
  sorry

end OMA.S_mo_127667
