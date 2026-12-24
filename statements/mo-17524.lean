import Mathlib

/-!
Source: https://mathoverflow.net/questions/17524
Credit: @Kay0k1

Point base, diagonal spectral sections with a finite adjustable eigenmode window s and identical fixed tails. Relative to the reference subset r the K-zero index is the difference in occupied dimensions. Its image is exactly the full integer interval between the empty and full window indices. No classification of nondiagonal families is asserted.
-/

namespace OMA.S_mo_17524

theorem main :
    ∀ (ι : Type) (s r : Finset ι), r ⊆ s → ∀ k : ℤ,
      (∃ p : Finset ι, p ⊆ s ∧ (p.card : ℤ) - r.card = k) ↔
        -(r.card : ℤ) ≤ k ∧ k ≤ (s.card : ℤ) - r.card := by
  sorry

end OMA.S_mo_17524
