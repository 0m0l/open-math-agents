import OMAReductions.R_oeis_a384132_R1

-- Reduction oeis-a384132.R1.H2.R2 of step oeis-a384132.R1.H2
-- Credit: @para1lel

namespace OMA.R_oeis_a384132_R1_H2_R2

open OMA.S_oeis_a384132

/-- Every integer base at least two has representations for all sufficiently high powers. -/
def H1 : Prop := ∀ t : ℕ, 2 ≤ t → ∃ N : ℕ, ∀ n ≥ N, IsSumOfFourDistinctCubes (t^n)

/-- A representation can descend one squaring step above the last listed exception. -/
def H2 : Prop := ∀ t : ℕ, 121 < t → IsSumOfFourDistinctCubes (t^2) → IsSumOfFourDistinctCubes t

theorem main : H1 → H2 → OMA.R_oeis_a384132_R1.H2 := by
  intro h₁ h₂ t ht
  obtain ⟨N,hN⟩ := h₁ t (by omega)
  have descend (j : ℕ) : IsSumOfFourDistinctCubes (t^(2^j)) → IsSumOfFourDistinctCubes t := by
    induction j with
    | zero => simpa
    | succ j ih =>
      intro h
      apply ih
      apply h₂ _ (lt_of_lt_of_le ht (Nat.le_self_pow (by positivity : 2^j ≠ 0) t))
      simpa only [pow_succ 2 j, pow_mul] using h
  exact descend N (hN _ (Nat.le_of_lt (Nat.lt_two_pow_self)))

end OMA.R_oeis_a384132_R1_H2_R2
