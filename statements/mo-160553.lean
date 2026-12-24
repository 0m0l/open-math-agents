import Mathlib

/-!
Source: https://mathoverflow.net/questions/160553
Credit: @Kay0k1

Mathias forcing application: the dense requirements that a generic real be almost contained in each reservoir yield an infinite pseudointersection. Countable ground-model families here; no relative consistency theorem.
-/

namespace OMA.S_mo_160553

theorem main :
  ∀ (A : ℕ → Set ℕ) (r : ℕ → ℕ), StrictMono r →
    (∀ i, ∃ N, ∀ n ≥ N, r n ∈ A i) →
    (Set.range r).Infinite ∧ ∀ i, (Set.range r \ A i).Finite := by
  sorry

end OMA.S_mo_160553
