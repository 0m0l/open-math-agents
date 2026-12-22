import Mathlib

/-!
# k! l! divides (k + l)!

The question asks about the status of open questions on Bhargava's generalized factorial `n!_S`. The
post lists the first classical result that factorial generalizes: for nonnegative integers `k, l`,
`k! · l!` divides `(k + l)!`. Formalized here: that result.

Source: https://mathoverflow.net/questions/201419
-/

namespace OMA.S_mo_201419

theorem main : ∀ k l : ℕ, Nat.factorial k * Nat.factorial l ∣ Nat.factorial (k + l) := by
  sorry

end OMA.S_mo_201419
