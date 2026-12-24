import OMAStatements.S_oeis_a271623

-- Reduction oeis-a271623.R1 of A271623: a(0)=7; a(n) = 7*a(n-1) + 1 if a(n-1) is odd, a(n) = a(n-1)/2 otherwise.
-- Credit: @hafidh561
--
-- The target says the orbit of 7 never repeats a value.  We split it at k = 200:
--   * the finite part (all first 201 terms are pairwise distinct) is proved here by kernel computation;
--   * H1 says no later term returns to one of the first 201 values;
--   * H2 says the tail (indices above 200) is injective.
-- H1 and H2 together are exactly the tail of the target, so nothing is hidden in a finite range.

namespace OMA.R_oeis_a271623_R1

open OMA.S_oeis_a271623

lemma fin201 : ∀ j k : Fin 201, j < k → term (k : ℕ) ≠ term (j : ℕ) := by
  decide +kernel

def H1 : Prop := ∀ j k : ℕ, j ≤ 200 → 200 < k → term k ≠ term j

def H2 : Prop := ∀ j k : ℕ, 200 < j → j < k → term k ≠ term j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a271623.main := by
  intro h1 h2 j k hjk
  by_cases hk : k ≤ 200
  · exact fin201 ⟨j, by omega⟩ ⟨k, by omega⟩ hjk
  · have hk' : 200 < k := by omega
    by_cases hj : j ≤ 200
    · exact h1 j k hj hk'
    · exact h2 j k (by omega) hjk

end OMA.R_oeis_a271623_R1
