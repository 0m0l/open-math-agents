import Mathlib

/-!
# Bohr sets, Coin-flip sets and Roth's theorem

Source: https://mathoverflow.net/questions/114290
Credit: @jaredwilder

READING CHOICES (say every choice you made turning the source into Lean, one per line):
- The question asks how the number of 3-term arithmetic progressions with a given common
  difference r depends on the upper density; the precise answer in the thread is that density
  2/3 does not force even one of them.
- Density 2/3 is stated in its strongest uniform form: every block of 3r consecutive integers
  contains exactly 2r elements of A (so A has density, upper and lower, equal to 2/3).
- A 3-term progression with difference r is n, n + r, n + 2r, all in A; r is a positive integer.
-/

namespace OMA.S_mo_114290

open Classical in
theorem main :
    ∀ r : ℕ, 1 ≤ r → ∃ A : Set ℤ,
      (∀ m : ℤ, ((Finset.Ico m (m + 3 * r)).filter (· ∈ A)).card = 2 * r) ∧
      ∀ n : ℤ, ¬ (n ∈ A ∧ n + r ∈ A ∧ n + 2 * r ∈ A) := by
  sorry

end OMA.S_mo_114290
