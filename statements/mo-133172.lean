import Mathlib
/- Source: https://mathoverflow.net/questions/133172
Credit: @Kay0k1
Temperley-Lieb A-infinity principal graph: the positive dimension recurrence forces graph parameter at least two, hence index at least four. No classification beyond this graph.
-/

namespace OMA.S_mo_133172

theorem main :
  ∀ (d : ℝ) (v : ℕ → ℝ), (∀ n, 0 < v n) →
    (∀ n, v (n+2) + v n = d * v (n+1)) → 4 ≤ d^2 := by
  sorry

end OMA.S_mo_133172
