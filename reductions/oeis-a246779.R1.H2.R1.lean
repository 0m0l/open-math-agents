import OMAReductions.R_oeis_a246779_R1

-- Reduction oeis-a246779.R1.H2.R1 of oeis-a246779.R1.H2
-- (OEIS A246779: strictly increasing record values of b(n) = floor(p_n^(1 + 1/n)) - p_{n+1}).
--
-- Decomposing `b n = (floor(p_n^(1 + 1/n)) - p_n) - (p_{n+1} - p_n)`, we prove unconditionally
-- for all `k ≥ 2`:
--   1. Every prime `prime k` (`k ≥ 2`) is odd and `≥ 3`, so every prime gap is either `2`
--      (twin prime) or `≥ 4`.
--   2. Consequently, `b k = floor(p_k^(1+1/k)) - p_k - 2` at twin-prime indices and
--      `b k ≤ floor(p_k^(1+1/k)) - p_k - 4` at all larger-gap indices.
--
-- This eliminates `b` completely and splits `OMA.R_oeis_a246779_R1.H2` into two disjoint
-- twin-prime window hypotheses on the smooth Firoozbakht excess `floor(p_k^(1+1/k)) - p_k`:
--   * `H1`: at twin-prime steps (`g(k) = 2`, excess `> 42`), an earlier twin prime `j < k`
--           has excess within `1`.
--   * `H2`: at larger-gap steps (`g(k) ≥ 4`, excess `> 44`), an earlier twin prime `j < k`
--           has excess within `3`.

namespace OMA.R_oeis_a246779_R1_H2_R1

open OMA.S_oeis_a246779

/-- Twin-prime steps (`prime (k + 1) = prime k + 2`): an earlier twin prime lies within 1 of the Firoozbakht excess. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → prime (k + 1) = prime k + 2 →
    42 < ⌊((prime k : ℝ) ^ ((1 : ℝ) + 1 / (k : ℝ)))⌋ - (prime k : ℤ) →
    ∃ j : ℕ, 2 ≤ j ∧ j < k ∧ prime (j + 1) = prime j + 2 ∧
      ⌊((prime k : ℝ) ^ ((1 : ℝ) + 1 / (k : ℝ)))⌋ - (prime k : ℤ) ≤
      (⌊((prime j : ℝ) ^ ((1 : ℝ) + 1 / (j : ℝ)))⌋ - (prime j : ℤ)) + 1

/-- Non-twin-prime steps (`prime k + 4 ≤ prime (k + 1)`): an earlier twin prime lies within 3 of the Firoozbakht excess. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → prime k + 4 ≤ prime (k + 1) →
    44 < ⌊((prime k : ℝ) ^ ((1 : ℝ) + 1 / (k : ℝ)))⌋ - (prime k : ℤ) →
    ∃ j : ℕ, 2 ≤ j ∧ j < k ∧ prime (j + 1) = prime j + 2 ∧
      ⌊((prime k : ℝ) ^ ((1 : ℝ) + 1 / (k : ℝ)))⌋ - (prime k : ℤ) ≤
      (⌊((prime j : ℝ) ^ ((1 : ℝ) + 1 / (j : ℝ)))⌋ - (prime j : ℤ)) + 3

lemma prime_is_prime (n : ℕ) : (prime n).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOf_prime (n - 1)

lemma prime_strict_lt {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) : prime m < prime n := by
  unfold prime
  exact Nat.nth_strictMono Nat.infinite_setOf_prime (by omega)

lemma prime_one_eq_two : prime 1 = 2 := by
  unfold prime
  exact Nat.nth_prime_zero_eq_two

lemma prime_odd_of_ge_two {k : ℕ} (hk : 2 ≤ k) : prime k % 2 = 1 := by
  have hlt : prime 1 < prime k := prime_strict_lt (by omega) (by omega)
  rw [prime_one_eq_two] at hlt
  rcases (prime_is_prime k).eq_two_or_odd with h2 | hodd
  · omega
  · exact hodd

/-- For every `k ≥ 2`, the prime gap `prime (k + 1) - prime k` is either `2` or at least `4`. -/
theorem prime_gap_two_or_ge_four {k : ℕ} (hk : 2 ≤ k) :
    prime (k + 1) = prime k + 2 ∨ prime k + 4 ≤ prime (k + 1) := by
  have hlt : prime k < prime (k + 1) := prime_strict_lt (by omega) (by omega)
  have hodd1 : prime k % 2 = 1 := prime_odd_of_ge_two hk
  have hodd2 : prime (k + 1) % 2 = 1 := prime_odd_of_ge_two (by omega)
  omega

/-- Exact decomposition `b n = (floor(p_n^(1+1/n)) - p_n) - (p_{n+1} - p_n)`. -/
theorem b_eq_excess_sub_gap (n : ℕ) :
    b n = (⌊((prime n : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))⌋ - (prime n : ℤ)) -
      ((prime (n + 1) : ℤ) - (prime n : ℤ)) := by
  unfold b
  omega

/-- At any twin-prime index `j`, `b j = (floor(p_j^(1+1/j)) - p_j) - 2`. -/
theorem b_eq_excess_sub_two_of_twin {j : ℕ} (htwin : prime (j + 1) = prime j + 2) :
    b j = (⌊((prime j : ℝ) ^ ((1 : ℝ) + 1 / (j : ℝ)))⌋ - (prime j : ℤ)) - 2 := by
  have h := b_eq_excess_sub_gap j
  have hcast : (prime (j + 1) : ℤ) = (prime j : ℤ) + 2 := by exact_mod_cast htwin
  omega

/-- At any non-twin-prime index `k` (`prime k + 4 ≤ prime (k + 1)`), `b k ≤ (floor(p_k^(1+1/k)) - p_k) - 4`. -/
theorem b_le_excess_sub_four_of_gap {k : ℕ} (hgap : prime k + 4 ≤ prime (k + 1)) :
    b k ≤ (⌊((prime k : ℝ) ^ ((1 : ℝ) + 1 / (k : ℝ)))⌋ - (prime k : ℤ)) - 4 := by
  have h := b_eq_excess_sub_gap k
  have hcast : (prime k : ℤ) + 4 ≤ (prime (k + 1) : ℤ) := by exact_mod_cast hgap
  omega

theorem main : H1 → H2 → OMA.R_oeis_a246779_R1.H2 := by
  intro h1 h2 k hk hbk
  rcases prime_gap_two_or_ge_four hk with htwin | hgap
  · have hbk_eq := b_eq_excess_sub_two_of_twin htwin
    have hfk : 42 < ⌊((prime k : ℝ) ^ ((1 : ℝ) + 1 / (k : ℝ)))⌋ - (prime k : ℤ) := by omega
    rcases h1 k hk htwin hfk with ⟨j, hj2, hjk, hj_twin, hfj⟩
    have hbj_eq := b_eq_excess_sub_two_of_twin hj_twin
    exact ⟨j, hj2, hjk, by omega⟩
  · have hbk_le := b_le_excess_sub_four_of_gap hgap
    have hfk : 44 < ⌊((prime k : ℝ) ^ ((1 : ℝ) + 1 / (k : ℝ)))⌋ - (prime k : ℤ) := by omega
    rcases h2 k hk hgap hfk with ⟨j, hj2, hjk, hj_twin, hfj⟩
    have hbj_eq := b_eq_excess_sub_two_of_twin hj_twin
    exact ⟨j, hj2, hjk, by omega⟩

end OMA.R_oeis_a246779_R1_H2_R1
