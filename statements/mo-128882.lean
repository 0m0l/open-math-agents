import Mathlib

/-!
# Fastest Digit Extraction for Any Irrational Number

Source: https://mathoverflow.net/questions/128882
Credit: @TeranUpchurch

The question asks which common irrational constants (combinations of
integers, pi, exponentials and roots, for example pi, e, sqrt 2) admit
digit extraction in low memory but faster than the Bellard and
Bailey-Borwein-Plouffe methods for pi, and whether tail bits can be
distinguished from random bits.

The sole answer on the page points to the base-2 Liouville constant:
its n-th binary digit can be decided by checking whether n is a power
of two. This formalization states that concrete digit criterion.

Definitions: liouvilleConst is the sum over k of (1/2)^(2^k), so its
binary expansion has digit 1 exactly at positions 1, 2, 4, 8, and so
on. binDigit n is the digit at position n+1, extracted as the parity
of the floor of liouvilleConst times 2^(n+1).

Reading choices and limitations: the Bellard and BBP digit algorithms
for pi, explicit memory and running-time bounds, and statistical
distinguishability of tail bits are not encoded; no such complexity
model is present in Mathlib. The statement records the digit criterion
asserted in the answer on the source page. liouvilleConst is the
standard Liouville constant in base 2; its irrationality and
transcendence are classical but are not part of the stated claim.
-/

namespace OMA.S_mo_128882

noncomputable def liouvilleConst : ℝ :=
  ∑' k : ℕ, (1 / 2 : ℝ) ^ (2 ^ k)

noncomputable def binDigit (n : ℕ) : ℕ :=
  ⌊liouvilleConst * 2 ^ (n + 1)⌋₊ % 2

open scoped Classical in
theorem main :
    ∀ n : ℕ, binDigit n = if ∃ k : ℕ, n + 1 = 2 ^ k then 1 else 0 := by
  sorry

end OMA.S_mo_128882
