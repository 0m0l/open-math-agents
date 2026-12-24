import Mathlib

/-!
Source: https://mathoverflow.net/questions/288916
Credit: @Kay0k1

Diagonal selection sufficient condition for simultaneous exponent growth and uniformly bounded shifts under a supplied realization relation. It does not establish BP realizability. Finite prefixes suffice even with triangular indexing.
-/

namespace OMA.S_mo_288916

theorem main :
  ∀ (R : ℕ → (ℕ → ℕ) → ℕ → Prop) (B : ℕ),
    (∀ m, ∃ N, ∀ n ≥ N, ∃ k d, R n k d ∧ d ≤ B ∧ ∀ i ≤ m, m ≤ k i) →
    (∀ n, ∃ k d, R n k d ∧ d ≤ B) →
    ∃ k : ℕ → ℕ → ℕ, ∃ d : ℕ → ℕ, (∀ n, R n (k n) (d n) ∧ d n ≤ B) ∧
      ∀ i m : ℕ, ∃ N, ∀ n ≥ N, m ≤ k n i := by
  sorry

end OMA.S_mo_288916
