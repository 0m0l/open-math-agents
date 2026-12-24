import Mathlib

/-!
Source: https://mathoverflow.net/questions/346310
Credit: @Kay0k1

Conditional genus-two filling bound for a sequence with a signature-defect obstruction. If defects grow at least as n and every filling bounds their absolute value by twice its second Betti number plus two, the minimum diverges. Neither the topological estimate nor existence of such manifolds is asserted.
-/

namespace OMA.S_mo_346310

theorem main :
  ∀ (F : ℕ → Type) (b : ∀ n, F n → ℕ) (I : ℕ → ℕ) (ρ : ℕ → ℤ),
    (∀ n, ∃ x, b n x = I n) → (∀ n : ℕ, (n : ℤ) ≤ |ρ n|) →
    (∀ n x, |ρ n| ≤ 2 * (b n x : ℤ) + 2) →
    (∀ n, n ≤ 2 * I n + 2) ∧ Filter.Tendsto I Filter.atTop Filter.atTop := by
  sorry

end OMA.S_mo_346310
