import Mathlib

/-!
Source: https://mathoverflow.net/questions/204529
Credit: @Kay0k1

Regular singular Euler operator t d/dt - k for any natural resonance k. Formal solvability is precisely vanishing of coefficient k. The normalized solution inherits every geometric coefficient bound, giving the same obstruction for analytic germs. Not a general equivalence theorem.
-/

namespace OMA.S_mo_204529

theorem main :
  ∀ (k : ℕ) (b : ℕ → ℂ),
    let D := fun (a : ℕ → ℂ) (n : ℕ) => ((n : ℂ) - k)*a n
    ((∃ a, D a = b) ↔ b k = 0) ∧
    (b k = 0 → ∃ a, D a = b ∧ a k = 0 ∧ ∀ n, ‖a n‖ ≤ ‖b n‖) := by
  sorry

end OMA.S_mo_204529
