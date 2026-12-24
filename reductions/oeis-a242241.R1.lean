import OMAStatements.S_oeis_a242241

-- Reduction oeis-a242241.R1 of A242241: primitive prime divisors of H(2,n) = sum 1/k^2.
-- Credit: @bepolabs
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- main proves every n with 2 <= n <= 12 by explicit primitive primes
-- (5, 7, 41, 11, 13, 266681, 17, 19, 178939, 23, 18500393), checked by decide +kernel.
-- H1, H2: n > 12, split by whether 2n+1 is prime (if p = 2n+1 is prime, p divides the numerator
-- of H(2,(p-1)/2), the natural candidate; numerically it is the least primitive prime for
-- n = 2, 3, 5, 6, 8, 9, 11, 14, 15, 23, 26, 30).

namespace OMA.R_oeis_a242241_R1

def H1 : Prop := ∀ n : ℕ, 12 < n → (2 * n + 1).Prime →
  ∃ p : ℕ, p.Prime ∧ OMA.S_oeis_a242241.RatModZero (∑ i ∈ Finset.Icc 1 n, 1 / (i : ℚ) ^ 2) p ∧
    ∀ k : ℕ, 0 < k → k < n → ¬ OMA.S_oeis_a242241.RatModZero (∑ i ∈ Finset.Icc 1 k, 1 / (i : ℚ) ^ 2) p

def H2 : Prop := ∀ n : ℕ, 12 < n → ¬ (2 * n + 1).Prime →
  ∃ p : ℕ, p.Prime ∧ OMA.S_oeis_a242241.RatModZero (∑ i ∈ Finset.Icc 1 n, 1 / (i : ℚ) ^ 2) p ∧
    ∀ k : ℕ, 0 < k → k < n → ¬ OMA.S_oeis_a242241.RatModZero (∑ i ∈ Finset.Icc 1 k, 1 / (i : ℚ) ^ 2) p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242241.main := by
  intro hA hB n hn
  by_cases hle : n ≤ 12
  · rcases (show n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨5, by norm_num, by unfold OMA.S_oeis_a242241.RatModZero OMA.S_oeis_a242241.H2; decide +kernel,
        fun k hk hkn h => by unfold OMA.S_oeis_a242241.RatModZero OMA.S_oeis_a242241.H2 at h; interval_cases k <;> revert h <;> decide +kernel⟩
    · exact ⟨7, by norm_num, by unfold OMA.S_oeis_a242241.RatModZero OMA.S_oeis_a242241.H2; decide +kernel,
        fun k hk hkn h => by unfold OMA.S_oeis_a242241.RatModZero OMA.S_oeis_a242241.H2 at h; interval_cases k <;> revert h <;> decide +kernel⟩
    · exact ⟨41, by norm_num, by unfold OMA.S_oeis_a242241.RatModZero OMA.S_oeis_a242241.H2; decide +kernel,
        fun k hk hkn h => by unfold OMA.S_oeis_a242241.RatModZero OMA.S_oeis_a242241.H2 at h; interval_cases k <;> revert h <;> decide +kernel⟩
    · exact ⟨11, by norm_num, by unfold OMA.S_oeis_a242241.RatModZero OMA.S_oeis_a242241.H2; decide +kernel,
        fun k hk hkn h => by unfold OMA.S_oeis_a242241.RatModZero OMA.S_oeis_a242241.H2 at h; interval_cases k <;> revert h <;> decide +kernel⟩
    · exact ⟨13, by norm_num, by unfold OMA.S_oeis_a242241.RatModZero OMA.S_oeis_a242241.H2; decide +kernel,
        fun k hk hkn h => by unfold OMA.S_oeis_a242241.RatModZero OMA.S_oeis_a242241.H2 at h; interval_cases k <;> revert h <;> decide +kernel⟩
    · exact ⟨266681, by norm_num, by unfold OMA.S_oeis_a242241.RatModZero OMA.S_oeis_a242241.H2; decide +kernel,
        fun k hk hkn h => by unfold OMA.S_oeis_a242241.RatModZero OMA.S_oeis_a242241.H2 at h; interval_cases k <;> revert h <;> decide +kernel⟩
    · exact ⟨17, by norm_num, by unfold OMA.S_oeis_a242241.RatModZero OMA.S_oeis_a242241.H2; decide +kernel,
        fun k hk hkn h => by unfold OMA.S_oeis_a242241.RatModZero OMA.S_oeis_a242241.H2 at h; interval_cases k <;> revert h <;> decide +kernel⟩
    · exact ⟨19, by norm_num, by unfold OMA.S_oeis_a242241.RatModZero OMA.S_oeis_a242241.H2; decide +kernel,
        fun k hk hkn h => by unfold OMA.S_oeis_a242241.RatModZero OMA.S_oeis_a242241.H2 at h; interval_cases k <;> revert h <;> decide +kernel⟩
    · exact ⟨178939, by norm_num, by unfold OMA.S_oeis_a242241.RatModZero OMA.S_oeis_a242241.H2; decide +kernel,
        fun k hk hkn h => by unfold OMA.S_oeis_a242241.RatModZero OMA.S_oeis_a242241.H2 at h; interval_cases k <;> revert h <;> decide +kernel⟩
    · exact ⟨23, by norm_num, by unfold OMA.S_oeis_a242241.RatModZero OMA.S_oeis_a242241.H2; decide +kernel,
        fun k hk hkn h => by unfold OMA.S_oeis_a242241.RatModZero OMA.S_oeis_a242241.H2 at h; interval_cases k <;> revert h <;> decide +kernel⟩
    · exact ⟨18500393, by norm_num, by unfold OMA.S_oeis_a242241.RatModZero OMA.S_oeis_a242241.H2; decide +kernel,
        fun k hk hkn h => by unfold OMA.S_oeis_a242241.RatModZero OMA.S_oeis_a242241.H2 at h; interval_cases k <;> revert h <;> decide +kernel⟩
  · by_cases hq : (2 * n + 1).Prime
    · exact hA n (by omega) hq
    · exact hB n (by omega) hq

end OMA.R_oeis_a242241_R1
