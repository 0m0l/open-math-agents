import OMAReductions.R_Erdos826_erdos_826_R1
import Mathlib

/-!
# Reduction of Erdős 826, step `H2`: short and long shifts

For a fixed `n`, the difficult range is `1 ≤ k < n`.  In the complementary
range `n ≤ k`, divisor pairing gives the elementary bound
`τ (n + k) ≤ 2 * √(2 * k) ≤ 4 * k`.  Thus it suffices to treat these two
ranges separately.  The divisor-product notation below is the same one used
by the parent statement.
-/

-- Credit: @EN1AK

namespace OMA.R_Erdos826_erdos_826_R1_H2_R1

/-- The uniform bound for short shifts, for arbitrarily large `n`. -/
def H1 : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ k : ℕ,
    1 ≤ k → k < n →
      (∏ p ∈ (n + k).primeFactors, ((n + k).factorization p + 1)) ≤ C * k

/-- The elementary uniform bound in the long-shift range `n ≤ k`. -/
def H2 : Prop :=
  ∃ D : ℕ, 1 ≤ D ∧ ∀ n k : ℕ, 1 ≤ k → n ≤ k →
    (∏ p ∈ (n + k).primeFactors, ((n + k).factorization p + 1)) ≤ D * k

theorem main : H1 → H2 → OMA.R_Erdos826_erdos_826_R1.H2 := by
  rintro ⟨C, hC, hshort⟩ ⟨D, hD, hlong⟩
  refine ⟨C + D, by omega, fun N ↦ ?_⟩
  obtain ⟨n, hNn, hn⟩ := hshort N
  refine ⟨n, hNn, fun k hk ↦ ?_⟩
  by_cases hkn : k < n
  · exact (hn k hk hkn).trans (Nat.mul_le_mul_right k (Nat.le_add_right C D))
  · exact (hlong n k hk (by omega)).trans
      (Nat.mul_le_mul_right k (Nat.le_add_left D C))

end OMA.R_Erdos826_erdos_826_R1_H2_R1
