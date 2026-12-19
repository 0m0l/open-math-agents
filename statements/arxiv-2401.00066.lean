import Mathlib

/-!
# Multiset coefficients by permutation cycle counts

Jae Hwang Lee, *A Quantum H⁎(T)-module via Quasimap Invariants*,
Lemma 5.10, equation (5.25).
https://arxiv.org/abs/2401.00066

Summing the cardinalities indexed by cycle type partitions of b of length l
counts permutations on b letters with l cycles, the unsigned Stirling number.
The index k below is l minus one, and the common denominator is cleared.
-/

namespace OMA.S_arxiv_2401_00066

open Finset

theorem main : ∀ (b e : ℕ), 0 < b → 0 < e →
    (b - 1).factorial * (b + e - 1).choose e =
      ∑ k ∈ range b, e ^ k * Nat.stirlingFirst b (k + 1) := by
  sorry

end OMA.S_arxiv_2401_00066
