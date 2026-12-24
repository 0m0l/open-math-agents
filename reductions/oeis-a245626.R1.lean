import OMAStatements.S_oeis_a245626

-- Reduction oeis-a245626.R1 of A245626 (Shevelev's prime race conjecture).
-- The hard content is the race inequality for unbounded `n` (H2). Here we split off the
-- finite range `4 <= n <= 12`, whose values are checked computationally (H1), and show that
-- the inequality `race 3 1 n <= race 1 3 n` forces `a n` to be `0` or `1`.

open OMA.S_oeis_a245626

namespace OMA.R_oeis_a245626_R1

/-- Verified finite range: for every `n` with `4 <= n <= 12`, at most as many primes `p <= 2^n`
have more digits `3` than `1` as have more digits `1` than `3`. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → n ≤ 12 → race 3 1 n ≤ race 1 3 n

/-- The remaining unbounded range of Shevelev's conjecture. -/
def H2 : Prop := ∀ n : ℕ, 12 < n → race 3 1 n ≤ race 1 3 n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a245626.main := by
  intro h1 h2 n hn
  have hle : race 3 1 n ≤ race 1 3 n := by
    by_cases h12 : n ≤ 12
    · exact h1 n hn h12
    · exact h2 n (by omega)
  refine ⟨?_, hle⟩
  unfold a
  by_cases heq : race 3 1 n = race 1 3 n
  · simp [heq]
  · rw [if_neg heq, if_neg (Nat.not_lt.mpr hle)]
    simp

end OMA.R_oeis_a245626_R1
